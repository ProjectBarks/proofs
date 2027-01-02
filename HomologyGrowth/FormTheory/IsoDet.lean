/-
Copyright 2026 Brandon Barker.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import HomologyGrowth.FormTheory.Quad
public import HomologyGrowth.Shared.Clamp
public import TauCeti.Algebra.CentralSimple.SkolemNoether

@[expose] public section

/-!
# From the full unitary group to `SU`: `IsoDetC`
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace FormTheory

open Module Submodule HomologyGrowth Shared NumberField MulOpposite
open scoped TensorProduct Matrix

noncomputable section

/-! ### General lemmas -/

section Gen

attribute [local instance] Algebra.IsCentral.matrix

/-- Every homomorphism of matrix algebras of the same size preserves determinants. -/
theorem det_algHom {E K : Type} [Field E] [Field K] [Algebra E K] {m : ℕ} [NeZero m]
    (ψ : Mat E m →ₐ[E] Mat K m) (A : Mat E m) : (ψ A).det = algebraMap E K A.det := by
  let f := AlgHom.liftEquiv E K _ _ ((Algebra.ofId E K).mapMatrix (m := Fin m))
  have hb : Function.Bijective f := ⟨f.toRingHom.injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.toLinearMap)
      (by simp [Module.finrank_matrix])).1 f.toRingHom.injective⟩
  let e := AlgEquiv.ofBijective f hb
  obtain ⟨u, hu⟩ := TauCeti.skolemNoether K (AlgHom.id K _)
    ((AlgHom.liftEquiv E K _ _ ψ).comp e.symm.toAlgHom)
  have := hu (e (1 ⊗ₜ A))
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply,
    AlgHom.liftEquiv_tmul, one_smul, AlgHom.id_apply] at this
  rw [this, Matrix.det_units_conj, RingHom.map_det]
  simp [e, f]; rfl

theorem pow_torsionOrder {E : Type} [Field E] [NumberField E] {z : E} {k : ℕ} (hk : k ≠ 0)
    (hz : z ^ k = 1) : z ^ NumberField.Units.torsionOrder E = 1 := by
  have hfin : IsOfFinOrder z := isOfFinOrder_iff_pow_eq_one.2 ⟨k, Nat.pos_of_ne_zero hk, hz⟩
  have : NeZero (orderOf z) := ⟨hfin.orderOf_pos.ne'⟩
  exact (orderOf_dvd_iff_pow_eq_one).1
    (NumberField.Units.dvd_torsionOrder_of_isPrimitiveRoot (IsPrimitiveRoot.orderOf z))

theorem commens_inf {Γ : Type} [Group Γ] {H K : Subgroup Γ} (h : H.Commensurable K)
    (M : Subgroup Γ) : (H ⊓ M).Commensurable (K ⊓ M) := by
  have key : ∀ {H K : Subgroup Γ}, H.IsFiniteRelIndex K → (H ⊓ M).IsFiniteRelIndex (K ⊓ M) :=
    fun {H K} _ ↦ (Subgroup.isFiniteRelIndex_of_le_right H (inf_le_left : K ⊓ M ≤ K)).inf
      (Subgroup.isFiniteRelIndex_of_le_right M inf_le_right)
  exact ⟨key h.1, key h.2⟩

end Gen

/-! ### `S`-integers -/

section SInt

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {S : Finset (FinPlace F)}

theorem isIntegral_fe (a : 𝓞 F) : IsIntegral ℤ (algebraMap F E (oi a)) :=
  (isIntegral_oi a).algebraMap

theorem exists_suppIn_common {ι : Type*} (t : Finset ι) (P : ι → 𝓞 F → Prop)
    (hP : ∀ i a b, P i a → P i (a * b)) (h : ∀ i ∈ t, ∃ a, SuppIn S a ∧ P i a) :
    ∃ a, SuppIn S a ∧ ∀ i ∈ t, P i a := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨1, suppIn_one, by simp⟩
  | insert x t _ ih =>
    obtain ⟨a, ha, ht⟩ := ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    obtain ⟨b, hb, hx⟩ := h x (Finset.mem_insert_self x t)
    refine ⟨a * b, SuppIn.mul' ha hb, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · rw [mul_comm]; exact hP _ _ _ hx
    · exact hP _ _ _ (ht i hi)

/-- An element whose powers have bounded denominators is integral. -/
theorem isIntegral_of_pow_bounded {w c : E} (hc : c ≠ 0)
    (h : ∀ r : ℕ, IsIntegral ℤ (c * w ^ r)) : IsIntegral ℤ w := by
  let N : Submodule ℤ E := span ℤ (Set.range fun r : ℕ ↦ c * w ^ r)
  have hle : N ≤ (Subalgebra.toSubmodule (integralClosure ℤ E)) := by
    rw [span_le]; rintro _ ⟨r, rfl⟩; exact h r
  have hfg : (Subalgebra.toSubmodule (integralClosure ℤ E)).FG :=
    Module.Finite.iff_fg.1 (inferInstanceAs (Module.Finite ℤ (𝓞 E)))
  refine isIntegral_of_smul_mem_submodule N ?_ (hfg.of_le hle) w fun x hx ↦ ?_
  · intro h0
    have : c * w ^ 0 ∈ N := subset_span ⟨0, rfl⟩
    rw [h0] at this; simp [hc] at this
  · induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨r, rfl⟩ := hx
      exact subset_span ⟨r + 1, by rw [smul_eq_mul]; ring⟩
    | zero => simp
    | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
    | smul a x _ hx => rw [smul_comm]; exact N.smul_mem a hx

/-- A common denominator for the values of a linear functional on a lattice. -/
theorem exists_nat_integral_fg {V : Type} [AddCommGroup V] [Module F V] [Module (𝓞 F) V]
    [IsScalarTower (𝓞 F) F V] {L : Submodule (𝓞 F) V} (hL : L.FG) (f : V →ₗ[F] E) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ x ∈ L, IsIntegral ℤ ((n : E) * f x) := by
  obtain ⟨t, rfl⟩ := hL
  obtain ⟨n, hn, h⟩ := common_mult t (fun x n ↦ IsIntegral ℤ ((n : E) * f x))
    (fun x n k h ↦ by
      convert h.mul (isIntegral_natCast (R := ℤ) (B := E) k) using 1; push_cast; ring)
    (fun x _ ↦ by
      obtain ⟨n, hn, a, ha⟩ := exists_nat_integral (f x)
      exact ⟨n, hn, ha ▸ isIntegral_oi a⟩)
  refine ⟨n, hn, fun x hx ↦ ?_⟩
  induction hx using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simpa using isIntegral_zero
  | add x y _ _ hx hy => rw [map_add, mul_add]; exact hx.add hy
  | smul a x _ hx =>
    rw [← algebraMap_smul F a x, map_smul, Algebra.smul_def, mul_left_comm]
    exact (isIntegral_fe a).mul hx

end SInt

/-! ### Coordinates over `E` -/

section Coord

variable {X : Sp} (e : X.E ≃ₐ[X.E] X.D)

/-- The matrix over `E`. -/
def toE : Mat X.D X.m →ₐ[X.E] Mat X.E X.m := e.symm.toAlgHom.mapMatrix

theorem toE_apply (A : Mat X.D X.m) (i j : Fin X.m) : toE e A i j = e.symm (A i j) := rfl

theorem alg_symm (c : X.D) : algebraMap X.E X.D (e.symm c) = c := by
  rw [← e.commutes]; exact e.apply_symm_apply c


/-- The determinant over `E`. -/
def detE : X.GLV →* X.Eˣ :=
  Units.map ((Matrix.detMonoidHom (n := Fin X.m) (R := X.E)).comp (toE e).toMonoidHom)

theorem coe_detE (g : X.GLV) : (detE e g : X.E) = (toE e g).det := rfl

theorem det_splitting [NeZero X.m] (hd : X.d = 1) (φ : Splitting X.E X.D X.d X.m)
    (A : Mat X.D X.m) : (φ A).det = algebraMap X.E _ (toE e A).det := by
  let r := Matrix.reindexAlgEquiv X.E (AlgebraicClosure X.E)
    (finCongr (show X.m * X.d = X.m by rw [hd, mul_one]))
  have := det_algHom (r.toAlgHom.comp (φ.comp e.toAlgHom.mapMatrix)) (toE e A)
  have hA : e.toAlgHom.mapMatrix (toE e A) = A := by ext i j; exact e.apply_symm_apply _
  rw [← this]
  simp [r, hA]

theorem mem_G_iff_detE [NeZero X.m] (hd : X.d = 1) (hD : finrank X.E X.D = X.d ^ 2)
    {g : X.GLV} : g ∈ G X.E X.d X.h ↔ g ∈ X.h.isom ∧ detE e g = 1 := by
  rw [mem_G, Units.ext_iff, coe_detE, Units.val_one]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h φ ↦ by rw [det_splitting e hd, h, map_one]⟩
  obtain ⟨φ⟩ := nonempty_splitting (m := X.m) hd.ge hD
  have := h φ
  rw [det_splitting e hd] at this
  exact (algebraMap X.E (AlgebraicClosure X.E)).injective (by rw [this, map_one])

/-- Scalar matrices. -/
def scal (X : Sp) : X.Eˣ →* X.GLV :=
  Units.map (algebraMap X.E (Mat X.D X.m)).toMonoidHom

theorem coe_scal (z : X.Eˣ) : (scal X z : Mat X.D X.m) = algebraMap X.E _ (z : X.E) := rfl

theorem act_scal (z : X.Eˣ) (x : X.V) : X.act (scal X z) x = (z : X.E) • x := by
  rw [Sp.act, coe_scal, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]

theorem detE_scal (z : X.Eˣ) : detE e (scal X z) = z ^ X.m := by
  ext
  rw [coe_detE, coe_scal, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
  simp

theorem e_smul_eq (c : X.E) (x : X.V) : c • x = rmul x (algebraMap X.E X.D c) := by
  ext i; simp [rmul, Algebra.smul_def, Algebra.commutes]

theorem h_e_right (c : X.E) (x y : X.V) : X.h.h x (c • y) = c • X.h.h x y := by
  rw [e_smul_eq, X.h.smul_right, Algebra.smul_def, Algebra.commutes]

variable (τ : X.E ≃ₐ[X.F] X.E)
  (hτ : ∀ c, X.ι.toFun (algebraMap X.E X.D c) = algebraMap X.E X.D (τ c))
include hτ

theorem h_e_left (c : X.E) (x y : X.V) : X.h.h (c • x) y = τ c • X.h.h x y := by
  rw [e_smul_eq, form_smul_left, hτ, Algebra.smul_def]

theorem scal_mem_isom {z : X.Eˣ} (hz : (z : X.E) * τ z = 1) : scal X z ∈ X.h.isom := by
  intro x y
  change X.h.h (X.act _ x) (X.act _ y) = _
  rw [act_scal, act_scal, h_e_left τ hτ, h_e_right, smul_smul, mul_comm, hz, one_smul]

/-- The Gram matrix over `E`. -/
def gram : Mat X.E X.m := Matrix.of fun i j ↦ e.symm (X.h.h (Pi.single i 1) (Pi.single j 1))

omit hτ in
theorem vec_expand (x : X.V) : x = ∑ i, e.symm (x i) • (Pi.single i 1 : X.V) := by
  conv_lhs => rw [vec_eq_sum x]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [e_smul_eq, alg_symm]; rfl

theorem h_expand (x y : X.V) : e.symm (X.h.h x y) =
    ((fun i ↦ τ (e.symm (x i))) ᵥ* gram e) ⬝ᵥ fun j ↦ e.symm (y j) := by
  let l : X.V → X.V →+ X.D := fun y ↦
    AddMonoidHom.mk' (fun x ↦ X.h.h x y) fun a b ↦ X.h.add_left a b y
  let r : X.V → X.V →+ X.D := fun x ↦ AddMonoidHom.mk' (X.h.h x) (X.h.add_right x)
  have hr : ∀ x y : X.V, e.symm (X.h.h x y) =
      ∑ j, e.symm (X.h.h x (Pi.single j 1)) * e.symm (y j) := fun x y ↦ by
    conv_lhs => rw [vec_expand e y]
    change e.symm (r x _) = _
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change e.symm (X.h.h _ _) = _
    rw [h_e_right, map_smul, smul_eq_mul, mul_comm]
  rw [hr]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  conv_lhs => rw [vec_expand e x]
  change e.symm (l _ _) = _
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change e.symm (X.h.h _ _) = _
  rw [h_e_left τ hτ, map_smul]; rfl

theorem det_gram_ne_zero (hn : X.h.Nondeg) : (gram e).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  have := hn (fun i ↦ algebraMap X.E X.D (τ.symm (v i))) fun y ↦ e.symm.injective (by
    rw [h_expand e τ hτ, map_zero]
    simp [hv0])
  exact hv (funext fun i ↦ by simpa using congrFun this i)

/-- The determinant of an isometry has norm one. -/
theorem detE_norm (hn : X.h.Nondeg) {g : X.GLV} (hg : g ∈ X.h.isom) :
    (detE e g : X.E) * τ (detE e g) = 1 := by
  have hcol : ∀ k i, e.symm (X.act g (Pi.single k 1) i) = toE e g i k := fun k i ↦ by
    simp [Sp.act, toE_apply]
  have key : ((toE e g).map τ)ᵀ * gram e * toE e g = gram e := by
    ext k l
    have := h_expand e τ hτ (X.act g (Pi.single k 1)) (X.act g (Pi.single l 1))
    simp only [hcol] at this
    rw [show X.h.h (X.act g _) (X.act g _) = _ from hg _ _] at this
    rw [Matrix.mul_assoc, ← Matrix.dotProduct_mulVec] at *
    exact this.symm
  have := congrArg Matrix.det key
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    show ((toE e g).map τ).det = τ (toE e g).det from ((τ : X.E →+* X.E).map_det _).symm] at this
  rw [coe_detE]
  apply mul_right_cancel₀ (det_gram_ne_zero e τ hτ hn)
  linear_combination this

omit hτ in
/-- The determinant of an element preserving `L_S` is an `S`-integer. -/
theorem inLoc_detE {S : Finset (FinPlace X.F)} {L : X.Lat} (hL : X.IsLat L) {g : X.GLV}
    (hg : ∀ x, InLS S L x → InLS S L (X.act g x)) :
    ∃ s : 𝓞 X.F, SuppIn S s ∧ InLoc (algebraMap X.F X.E (oi s)) (detE e g : X.E) := by
  let c : Fin X.m → X.V →ₗ[X.F] X.E := fun i ↦
    (e.symm.toLinearMap.restrictScalars X.F) ∘ₗ LinearMap.proj i
  obtain ⟨n, hn, h1⟩ := common_mult Finset.univ
    (fun i n ↦ ∀ x ∈ L, IsIntegral ℤ ((n : X.E) * c i x))
    (fun i n k h x hx ↦ by
      convert (h x hx).mul (isIntegral_natCast (R := ℤ) (B := X.E) k) using 1; push_cast; ring)
    (fun i _ ↦ exists_nat_integral_fg hL.1 (c i))
  obtain ⟨k, hk, h2⟩ := common_mult Finset.univ (fun j n ↦ n • (Pi.single j 1 : X.V) ∈ L)
    (fun j n k h ↦ by rw [mul_comm, mul_smul]; exact nsmul_mem h k)
    (fun j _ ↦ exists_nsmul_mem hL.2 _)
  obtain ⟨t, ht⟩ := hL.1
  obtain ⟨s, hs, h3⟩ := exists_suppIn_common t (fun x a ↦ oi a • X.act g x ∈ L)
    (fun x a b h ↦ by rw [mul_comm, oi, map_mul, mul_smul]; exact smul_int_mem L b h)
    (fun x hx ↦ hg x (inLS_of_mem (ht ▸ subset_span hx)))
  have h4 : ∀ x ∈ L, oi s • X.act g x ∈ L := by
    intro x hx
    rw [← ht] at hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact h3 x hx
    | zero => simp [Sp.act]
    | add x y _ _ hx hy => rw [Sp.act, Matrix.mulVec_add, smul_add]; exact add_mem hx hy
    | smul a x _ hx =>
      rw [← algebraMap_smul X.F a x, Sp.act, Matrix.mulVec_smul, smul_comm]
      exact smul_int_mem L a hx
  have h5 : ∀ (r : ℕ), ∀ x ∈ L, (oi s) ^ r • X.act (g ^ r) x ∈ L := by
    intro r
    induction r with
    | zero => intro x hx; simpa [Sp.act_one] using hx
    | succ r ih =>
      intro x hx
      have := h4 _ (ih x hx)
      rw [Sp.act, Matrix.mulVec_smul, smul_smul, ← pow_succ'] at this
      rwa [_root_.pow_succ' g, Sp.act_mul]
  refine ⟨s, hs, X.m, isIntegral_of_pow_bounded (c := ((n * k : ℕ) : X.E) ^ X.m)
    (by exact_mod_cast pow_ne_zero _ (mul_ne_zero hn hk)) fun r ↦ ?_⟩
  have := IsIntegral.det (R := ℤ)
    (M := (((n * k : ℕ) : X.E) * algebraMap X.F X.E (oi s) ^ r) • toE e (g ^ r : X.GLV))
    fun i j ↦ by
      have := h1 i (Finset.mem_univ _) _ (h5 r _ (h2 j (Finset.mem_univ _)))
      rw [map_smul, Sp.act, Matrix.mulVec_smul, map_nsmul, Matrix.mulVec_single_one,
        Algebra.smul_def, map_pow] at this
      change IsIntegral ℤ (_ * (_ * (_ • e.symm (((g ^ r : X.GLV) : Mat X.D X.m) i j)))) at this
      rw [nsmul_eq_mul] at this
      convert this using 1
      change _ * e.symm _ = _
      push_cast; ring
  rw [Matrix.det_smul, Fintype.card_fin, ← coe_detE, map_pow, Units.val_pow_eq_pow_val] at this
  convert this using 1; ring

variable {B : Set X.Sub} {S : Finset (FinPlace X.F)} {L : X.Lat}

omit hτ in
theorem mem_sgrp {g : X.GLV} : g ∈ X.sgrp B S L ↔
    (g ∈ X.h.isom ∧ ∀ W ∈ B, ∀ x, X.act g x ∈ W ↔ x ∈ W) ∧
      ∀ x, InLS S L (X.act g x) ↔ InLS S L x :=
  ⟨fun h ↦ ⟨⟨h.1.1, fun W hW ↦ h.1.2 ⟨W, hW⟩⟩, h.2 ()⟩,
    fun h ↦ ⟨⟨h.1.1, fun W ↦ h.1.2 W W.2⟩, fun _ ↦ h.2⟩⟩

/-- Some power of the determinant of `g` acts as a scalar in `sgrp`. -/
theorem exists_pow_scal_mem (hn : X.h.Nondeg) (hL : X.IsLat L) {g : X.GLV}
    (hg : g ∈ X.sgrp B S L) : ∃ k, k ≠ 0 ∧ scal X (detE e g ^ k) ∈ X.sgrp B S L := by
  obtain ⟨⟨hgi, -⟩, hgL⟩ := mem_sgrp.1 hg
  obtain ⟨s, hs, hl⟩ := inLoc_detE e hL fun x ↦ (hgL x).2
  have hz := detE_norm e τ hτ hn hgi
  set z : X.E := (detE e g : X.E) with hzdef
  have hz0 : z ≠ 0 := Units.ne_zero _
  have hsi := isIntegral_fe (E := X.E) s
  have hl' : InLoc (algebraMap X.F X.E (oi s)) z⁻¹ := by
    obtain ⟨k, hk⟩ := hl
    refine ⟨k, ?_⟩
    have := hk.map τ.toAlgHom
    rwa [map_mul, map_pow, AlgEquiv.coe_toAlgHom, AlgEquiv.commutes,
      eq_inv_of_mul_eq_one_right hz] at this
  obtain ⟨n, hn0, hf⟩ := exists_nsmul_smul_map_mem (E := X.E) hL.2 hL.1 LinearMap.id
  obtain ⟨k, hk, hc⟩ := exists_pow_congr_one (algebraMap (𝓞 X.F) (𝓞 X.E) s)
    (by simpa using hs.1) hl hl' hz0 hn0
  have hc' := congr_one_pow hsi (hl.pow k) (by rw [← inv_pow]; exact hl'.pow k)
    (pow_ne_zero k hz0) hc 1
  rw [pow_one] at hc'
  have key : ∀ c : X.E, InLoc (algebraMap X.F X.E (oi s)) ((c - 1) / n) →
      ∀ x, InLS S L x → InLS S L (c • x) := fun c hc x hx ↦
    inLS_map ((DistribSMul.toLinearMap X.E X.V c).restrictScalars X.F) (fun x hx ↦ by
      have := inLS_add (inLS_of_mem hx) (inLS_smul_of_inLoc hs hn0 hf hc hx)
      change InLS S L (c • x)
      rwa [LinearMap.id_apply, sub_smul, one_smul, add_sub_cancel] at this) hx
  refine ⟨k, hk.ne', mem_sgrp.2 ⟨⟨scal_mem_isom τ hτ ?_, fun W _ x ↦ ?_⟩, fun x ↦ ?_⟩⟩
  · rw [Units.val_pow_eq_pow_val, map_pow, ← mul_pow, hz, one_pow]
  · rw [act_scal, e_smul_eq]
    exact W.smul_mem_iff_of_isUnit (r := op (algebraMap X.E X.D _))
      (((detE e g ^ k).isUnit.map (algebraMap X.E X.D)).op)
  · rw [act_scal, Units.val_pow_eq_pow_val]
    refine ⟨fun h ↦ ?_, key _ hc'.1 x⟩
    have := key _ hc'.2 _ h
    rwa [inv_smul_smul₀ (pow_ne_zero k hz0)] at this

omit hτ in
theorem bgrp_eq_inf (Γ : Subgroup X.Grp) (B : Set X.Sub) :
    X.bgrp Γ B ⊥ = Γ ⊓ X.bgrp ⊤ B ⊥ := by
  ext g
  exact ⟨fun h ↦ ⟨h.1, trivial, h.2⟩, fun h ↦ ⟨h.1, h.2.2⟩⟩

include e in
/-- The core of `IsoDetC`. -/
theorem isoDet_core [NeZero X.m] (hd : X.d = 1) (hD : finrank X.E X.D = X.d ^ 2)
    (hn : X.h.Nondeg) (hL : X.IsLat L) (T : Theory) (hT : RetrC T)
    (hG : T.FP (X.sgrp B S L)) (Γ : Subgroup X.Grp)
    (hΓ : Γ.Commensurable (stab (G X.E X.d X.h) S L)) : T.FP (X.bgrp Γ B ⊥) := by
  let χ : X.sgrp B S L →* X.Eˣ := (detE e).comp (Subgroup.subtype _)
  let N := NumberField.Units.torsionOrder X.E
  let C : Subgroup (X.sgrp B S L) :=
    ((((X.sgrp B S L).comap (scal X)).map (powMonoidHom N)).map (scal X)).subgroupOf _
  have hχ : ∀ (c : X.sgrp B S L) (z : X.Eˣ), scal X z = c → χ c = z ^ X.m := fun c z h ↦ by
    change detE e c = _; rw [← h, detE_scal]
  have hker : T.FP χ.ker := by
    refine fp_ker' T hT hG χ C ?_ ?_ ?_
    · rintro c ⟨_, ⟨z, -, rfl⟩, hc⟩ g
      replace hc : _ = (c : X.GLV) := hc
      apply Subtype.ext; apply Units.ext
      change ((c : X.GLV) : Mat X.D X.m) * _ = _ * ((c : X.GLV) : Mat X.D X.m)
      rw [← hc, coe_scal]; exact Algebra.commutes _ _
    · rintro c ⟨_, ⟨z, -, rfl⟩, hc⟩ h1
      replace hc : _ = (c : X.GLV) := hc
      rw [hχ c _ hc] at h1
      have h2 : (z : X.E) ^ (N * X.m) = 1 := by
        rw [pow_mul]; exact congrArg Units.val h1
      have h3 : z ^ N = 1 := Units.ext (pow_torsionOrder
        (mul_ne_zero (NumberField.Units.torsionOrder_ne_zero _) (NeZero.ne _)) h2)
      apply Subtype.ext
      rw [← hc]; change scal X (z ^ N) = 1; rw [h3, map_one]
    · intro g
      obtain ⟨k, hk, hmem⟩ := exists_pow_scal_mem e τ hτ hn hL g.2
      refine ⟨k * N * X.m, mul_ne_zero (mul_ne_zero hk
        (NumberField.Units.torsionOrder_ne_zero _)) (NeZero.ne _),
        ⟨scal X ((χ g ^ k) ^ N), by rw [map_pow]; exact pow_mem hmem N⟩, ⟨_, ⟨_, hmem, rfl⟩, rfl⟩, ?_⟩
      rw [hχ _ _ rfl, ← pow_mul, ← pow_mul, mul_assoc]
  let K := X.bgrp (stab (G X.E X.d X.h) S L) B ⊥
  have hmemG : ∀ g : χ.ker, ((g : X.sgrp B S L) : X.GLV) ∈ G X.E X.d X.h := fun g ↦
    (mem_G_iff_detE e hd hD).2 ⟨(mem_sgrp.1 g.1.2).1.1, g.2⟩
  let f : χ.ker →* K :=
    { toFun := fun g ↦ ⟨⟨_, hmemG g⟩, fun x hx ↦ ⟨(mem_sgrp.1 g.1.2).2 x |>.2 hx,
        ((mem_sgrp.1 (inv_mem g.1.2)).2 x).2 hx⟩, (mem_sgrp.1 g.1.2).1.2,
        fun x hx ↦ by rw [(mem_bot _).1 hx]; exact Matrix.mulVec_zero _⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  have hf : Function.Bijective f := by
    refine ⟨fun a b h ↦ Subtype.ext (Subtype.ext (congrArg (fun g : K ↦ (g.1 : X.GLV)) h)),
      fun g ↦ ?_⟩
    obtain ⟨hi, hdet⟩ := (mem_G_iff_detE e hd hD).1 g.1.2
    refine ⟨⟨⟨g.1, mem_sgrp.2 ⟨⟨hi, g.2.2.1⟩, fun x ↦ ⟨fun h ↦ ?_, fun h ↦ (g.2.1 x h).1⟩⟩⟩,
      hdet⟩, rfl⟩
    have := (g.2.1 _ h).2
    change InLS S L (X.act (g.1 : X.GLV)⁻¹ (X.act g.1 x)) at this
    rwa [← Sp.act_mul, inv_mul_cancel, Sp.act_one] at this
  have hK : T.FP K := T.fp_iso _ _ (MulEquiv.ofBijective f hf) hker
  rw [bgrp_eq_inf]
  rw [show K = _ from bgrp_eq_inf _ B] at hK
  exact fp_commens T (commens_inf hΓ _) hK

end Coord

theorem isoDetC : ∀ T, Shared.RetrC T → Shared.IsoDetC T := by
  rintro T hT X ⟨hE, -, hD, hmv, -, hm, hn, ha⟩ hna S L hL B - hG Γ hΓ
  have hd : X.d = 1 := ha.resolve_left hna
  have : NeZero X.m := ⟨by omega⟩
  obtain ⟨τ, -, hall, -⟩ := exists_gal hE
  let e : X.E ≃ₐ[X.E] X.D := AlgEquiv.ofBijective (Algebra.ofId X.E X.D)
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.1 (by rw [hD, hd, one_pow]))
  exact isoDet_core e τ (inv_eq_gal X hmv hall) hd hD hn hL T hT hG Γ hΓ

end

end FormTheory
