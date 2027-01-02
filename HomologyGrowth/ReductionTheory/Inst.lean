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

public import HomologyGrowth.ReductionTheory.Grp

@[expose] public section

/-!
# Instantiating the uniform model: the full unitary block group carries a combing
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ReductionTheory

open NumberField HomologyGrowth Module Shared FormTheory
open scoped Matrix

noncomputable section

/-! ### Generic tools -/

theorem exists_basis_int {V : Type} [AddCommGroup V] [Module ℚ V] {L : Submodule ℤ V}
    (hfg : L.FG) (hsp : Submodule.span ℚ (L : Set V) = ⊤) :
    ∃ (n : ℕ) (b : Basis (Fin n) ℚ V), ∀ x, InB b x ↔ x ∈ L := by
  have : Submodule.IsFullLattice ℚ L :=
    { Submodule.IsLattice.of_fg ℚ hfg with span_eq_top := hsp }
  have := Submodule.IsLattice.free ℚ L
  have := Submodule.IsLattice.finite ℚ L
  let b := Module.finBasis ℤ L
  let b' := b.extendOfIsFullLattice ℚ
  have hb : ∀ i, b' i = b i := fun i => Basis.extendOfIsFullLattice_apply ℚ b i
  have hsum : ∀ x, ∑ i, co b' x i • (b i : V) = x := fun x => by
    simp only [← hb]; exact b'.sum_equivFun x
  refine ⟨_, b', fun x => ⟨fun h => ?_, fun hx i => ?_⟩⟩
  · rw [← hsum x]
    refine L.sum_mem fun i _ => ?_
    obtain ⟨z, hz⟩ := h i
    rw [← hz, Int.cast_smul_eq_zsmul]; exact L.smul_mem z (b i).2
  · refine ⟨b.repr ⟨x, hx⟩ i, ?_⟩
    have e : x = ∑ i, ((b.repr ⟨x, hx⟩ i : ℤ) : ℚ) • b' i := by
      have := congrArg L.subtype (b.sum_repr ⟨x, hx⟩)
      rw [map_sum] at this
      simp only [hb, Int.cast_smul_eq_zsmul]
      exact this.symm
    change _ = b'.repr x i
    conv_rhs => rw [e]
    rw [b'.repr_sum_self]

/-- A finite subset of `T` with the same span. -/
theorem exists_fin_span {K W : Type} [DivisionRing K] [AddCommGroup W] [Module K W]
    [Module.Finite K W] (T : Set W) :
    ∃ t : Finset W, (t : Set W) ⊆ T ∧ T ⊆ Submodule.span K (t : Set W) := by
  obtain ⟨t, ht, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := K) T).1
    (IsNoetherian.noetherian _)
  exact ⟨t, ht, e ▸ Submodule.subset_span⟩

theorem span_comm {V : Type} [AddCommGroup V] [Module ℚ V] {t : Set (Module.End ℚ V)}
    {f : Module.End ℚ V} (h : ∀ j ∈ t, f * j = j * f) {j : Module.End ℚ V}
    (hj : j ∈ Submodule.span ℚ t) : f * j = j * f := by
  induction hj using Submodule.span_induction with
  | mem j hj => exact h j hj
  | zero => simp
  | add j j' _ _ h h' => rw [mul_add, add_mul, h, h']
  | smul a j _ h => rw [mul_smul_comm, smul_mul_assoc, h]

theorem span_zero {V : Type} [AddCommGroup V] [Module ℚ V] {t : Set (Module.End ℚ V)}
    (β : V →ₗ[ℚ] ℚ) (x : V) (h : ∀ j ∈ t, β (j x) = 0) {j : Module.End ℚ V}
    (hj : j ∈ Submodule.span ℚ t) : β (j x) = 0 := by
  induction hj using Submodule.span_induction with
  | mem j hj => exact h j hj
  | zero => simp
  | add j j' _ _ h h' => rw [LinearMap.add_apply, map_add, h, h', add_zero]
  | smul a j _ h => rw [LinearMap.smul_apply, map_smul, h, smul_zero]

/-- An additive map as a `ℚ`-linear map. -/
def ql {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (f : V → W) (hf : ∀ x y, f (x + y) = f x + f y) : V →ₗ[ℚ] W :=
  (AddMonoidHom.mk' f hf).toRatLinearMap

@[simp] theorem ql_apply {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (f : V → W) (hf : ∀ x y, f (x + y) = f x + f y) (x : V) : ql f hf x = f x := rfl

/-! ### The rational structure -/

local instance algQ (X : Sp) : Algebra ℚ X.D :=
  ((algebraMap X.F X.D).comp (algebraMap ℚ X.F)).toAlgebra' fun _ _ => Algebra.commutes _ _

local instance towQ (X : Sp) : IsScalarTower ℚ X.F X.D := IsScalarTower.of_algebraMap_eq fun _ => rfl

abbrev EQ (X : Sp) := Module.End ℚ X.V

variable {X : Sp}

/-- Right multiplication. -/
def rm (c : X.D) : EQ X := ql (fun x => rmul x c) fun x y => funext fun i => add_mul _ _ _

/-- Scalar multiplication by `F`. -/
def sc (a : X.F) : EQ X := ql (fun x => a • x) (smul_add a)

theorem sc_pow (a : X.F) (k : ℕ) (x : X.V) : (sc a ^ k : EQ X) x = a ^ k • x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', pow_succ', mul_smul, ← ih]; rfl

/-- An endomorphism over `ℚ`. -/
def eq' (f : EndV X.D X.m) : EQ X := ql f (map_add f)

theorem h_smulF_r (a : X.F) (x y : X.V) : X.h.h x (a • y) = a • X.h.h x y := by
  have : a • y = rmul y (algebraMap X.F X.D a) := funext fun i => by
    rw [Pi.smul_apply, rmul, Algebra.smul_def, Algebra.commutes]
  rw [this, X.h.smul_right, Algebra.smul_def, Algebra.commutes]

theorem h_smulF_l (a : X.F) (x y : X.V) : X.h.h (a • x) y = a • X.h.h x y := by
  have : a • x = rmul x (algebraMap X.F X.D a) := funext fun i => by
    rw [Pi.smul_apply, rmul, Algebra.smul_def, Algebra.commutes]
  rw [this, form_smul_left, X.ι.map_algebraMap, Algebra.smul_def]

/-- The symmetrized rational form. -/
def bf (τ : X.D →ₗ[ℚ] ℚ) : X.V →ₗ[ℚ] X.V →ₗ[ℚ] ℚ :=
  ql (fun x => ql (fun y => τ (X.h.h x y) + τ (X.h.h y x)) fun y y' => by
      rw [X.h.add_right, X.h.add_left, map_add, map_add]; ring)
    fun x x' => LinearMap.ext fun y => by
      simp only [ql_apply, LinearMap.add_apply]
      rw [X.h.add_right, X.h.add_left, map_add, map_add]; ring

theorem bf_apply (τ : X.D →ₗ[ℚ] ℚ) (x y : X.V) :
    bf τ x y = τ (X.h.h x y) + τ (X.h.h y x) := rfl

/-- The value of `bf` as a function of `h x y`. -/
def psi (τ : X.D →ₗ[ℚ] ℚ) (a : X.D) : ℚ := τ a + τ (X.ε • X.ι.toFun a)

theorem bf_eq (τ : X.D →ₗ[ℚ] ℚ) (x y : X.V) : bf τ x y = psi τ (X.h.h x y) := by
  rw [bf_apply, psi, ← X.h.symm]

theorem psi_sub (τ : X.D →ₗ[ℚ] ℚ) (a b : X.D) : psi τ (a - b) = psi τ a - psi τ b := by
  have : X.ι.toFun (a - b) = X.ι.toFun a - X.ι.toFun b :=
    map_sub (AddMonoidHom.mk' X.ι.toFun X.ι.map_add) a b
  simp only [psi, this, smul_sub, map_sub]; ring

/-- A functional detecting all values of the form. -/
theorem exists_tau (ha : X.h.Aniso) : ∃ τ : X.D →ₗ[ℚ] ℚ,
    ∀ x y x' y', (∀ c : X.D, bf τ x (rmul y c) = bf τ x' (rmul y' c)) →
      X.h.h x y = X.h.h x' y' := by
  by_cases h0 : ∃ x : X.V, x ≠ 0
  · obtain ⟨x0, hx0⟩ := h0
    obtain ⟨τ, hτ⟩ := Module.Projective.exists_dual_ne_zero ℚ (mt (ha x0) hx0)
    refine ⟨τ, fun x y x' y' H => ?_⟩
    by_contra hne
    have hne' := sub_ne_zero.2 hne
    set c := (X.h.h x y - X.h.h x' y')⁻¹ * X.h.h x0 x0
    have := H c
    rw [bf_eq, bf_eq, X.h.smul_right, X.h.smul_right, ← sub_eq_zero, ← psi_sub, ← sub_mul,
      mul_inv_cancel_left₀ hne', ← bf_eq, bf_apply] at this
    exact hτ (by linarith)
  · push Not at h0
    exact ⟨0, fun x y x' y' _ => by rw [h0 x, h0 y, h0 x', h0 y']⟩

variable [Eps X]

/-- The orthogonal projection onto `W`. -/
def prj (ha : X.h.Aniso) (W : X.Sub) : EndV X.D X.m :=
  W.projection _ ((toForm_aniso X.h Eps.cases ha).nondeg W).isCompl

theorem prj_mem (ha : X.h.Aniso) (W : X.Sub) (x : X.V) : prj ha W x ∈ W :=
  Submodule.projection_apply_mem _ x

theorem prj_self (ha : X.h.Aniso) {W : X.Sub} {x : X.V} (hx : x ∈ W) : prj ha W x = x :=
  Submodule.projection_apply_of_mem_left _ hx

theorem prj_comm (ha : X.h.Aniso) {W : X.Sub} {g : X.GLV} (hg : g ∈ X.h.isom)
    (hW : ∀ x ∈ W, X.act g x ∈ W) (x : X.V) : X.act g (prj ha W x) = prj ha W (X.act g x) := by
  have hC := ((toForm_aniso X.h Eps.cases ha).nondeg W).isCompl
  have hg' : toAut g ∈ (fm X).isom := (toAut_mem_isom X.h Eps.cases).2 hg
  have hW' : Form.act (toAut g) W = W := (Form.act_eq_iff (g := toAut g) (W := W)).2 hW
  obtain ⟨u, hu, v, hv, rfl⟩ := Form.exists_split hC x
  have hv' : X.act g v ∈ (fm X).perp W :=
    Form.act_perp hg' hW' ▸ (Form.mem_act (g := toAut g)).2 hv
  have z : ∀ {y}, y ∈ (fm X).perp W → prj ha W y = 0 := fun hy =>
    (Submodule.projection_apply_eq_zero_iff hC).2 hy
  have e : ∀ y y', X.act g (y + y') = X.act g y + X.act g y' := fun _ _ => Matrix.mulVec_add _ _ _
  rw [e, map_add, map_add, e, prj_self ha hu, prj_self ha (hW u hu), z hv, z hv', add_zero,
    show X.act g 0 = 0 from Matrix.mulVec_zero _, add_zero]

/-! ### The main statement -/

/-- The action of `grp` over `ℚ`. -/
def actQ (H : Subgroup X.GLV) : H →* EQ X where
  toFun g := eq' (toAut g.1)
  map_one' := LinearMap.ext fun x => X.act_one x
  map_mul' g k := LinearMap.ext fun x => X.act_mul g.1 k.1 x

theorem exists_basis_lat {L : X.Lat} (hL : X.IsLat L) :
    ∃ (n : ℕ) (b : Basis (Fin n) ℚ X.V), ∀ x, InB b x ↔ x ∈ L := by
  refine exists_basis_int (L := L.restrictScalars ℤ) (hL.1.restrictScalars) ?_
  rw [eq_top_iff]
  intro x _
  obtain ⟨n, hn, hx⟩ := exists_nsmul_mem hL.2 x
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  have := Submodule.smul_mem (Submodule.span ℚ ((L.restrictScalars ℤ : Submodule ℤ X.V) : Set X.V))
    (n : ℚ)⁻¹ (Submodule.subset_span hx)
  rwa [← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ hn'] at this

theorem combed_grp (ha : X.h.Aniso) {S : Finset (FinPlace X.F)} {L : X.Lat} (hL : X.IsLat L)
    (B : Set X.Sub) (Z : X.Sub) : Combed (grp X S L B Z) := by
  obtain ⟨n, b, hb⟩ := exists_basis_lat hL
  have : Module.Finite ℚ X.V := Module.Finite.of_basis b
  obtain ⟨τ, hτ⟩ := exists_tau ha
  obtain ⟨s, hs⟩ := exists_isShift S
  have hs0 : (s : X.F) ≠ 0 := by simpa using hs.1.1
  let T : Set (EQ X) := Set.range rm ∪ (fun W => eq' (prj ha W)) '' B
  obtain ⟨t, htT, hTt⟩ := exists_fin_span (K := ℚ) T
  obtain ⟨w, hwZ, hZw⟩ := exists_fin_span (K := X.Dᵐᵒᵖ) (Z : Set X.V)
  have hsc : ∀ j : t, sc (s : X.F) * j.1 = j.1 * sc (s : X.F) := fun ⟨j, hj⟩ => by
    rcases htT hj with ⟨c, rfl⟩ | ⟨W, -, rfl⟩
    · exact LinearMap.ext fun x => funext fun i => (smul_mul_assoc (s : X.F) (x i) c).symm
    · exact LinearMap.ext fun x => (LinearMap.map_smul_of_tower (prj ha W) (s : X.F) x).symm
  let Q : Abs X.V n t w :=
    { b := b
      β := bf τ
      symm := fun x y => add_comm _ _
      c := fun j => j.1
      s := sc (s : X.F)
      t := sc (s : X.F)⁻¹
      st := LinearMap.ext fun x => smul_inv_smul₀ hs0 x
      sint := fun x hx => (hb _).2 (smul_int_mem L s ((hb x).1 hx))
      sadj := fun x y => by
        change bf τ ((s : X.F) • x) y = bf τ x ((s : X.F) • y)
        rw [bf_apply, bf_apply, h_smulF_l, h_smulF_r, h_smulF_l, h_smulF_r]
      scomm := hsc
      w := fun l => l.1
      aniso := fun x hx => by
        by_contra H
        push Not at H
        refine mt (ha x) hx ?_
        have h1 : X.h.h x x = X.h.h x 0 := hτ x x x 0 fun c => by
          rw [show rmul (0 : X.V) c = 0 from funext fun i => zero_mul _, map_zero]
          exact span_zero (bf τ x) x (fun f hf => H ⟨f, hf⟩) (hTt (.inl ⟨c, rfl⟩))
        rw [h1]
        have := X.h.add_right x 0 0
        rw [add_zero] at this
        exact left_eq_add.1 this }
  have hsh : ∀ (k : ℕ) x, (Q.s ^ k) x = ((s ^ k : 𝓞 X.F) : X.F) • x := fun k x => by
    change (sc (s : X.F) ^ k : EQ X) x = _
    rw [sc_pow]; push_cast; rfl
  have hcomm : ∀ f : EQ X, Q.Ok f → ∀ j ∈ T, ∀ x, f (j x) = j (f x) := fun f hf j hj x =>
    LinearMap.congr_fun (span_comm (f := f) (fun j hj => hf.comm ⟨j, hj⟩) (hTt hj)) x

  have hden : ∀ f : EQ X, Q.Ok f → ∀ x ∈ L, InLS S L (f x) := fun f hf x hx => by
    obtain ⟨k, hk⟩ := hf.den
    have := (hb _).1 (hk x ((hb x).2 hx))
    rw [hsh] at this
    exact (inLS_iff hs).2 ⟨k, this⟩
  refine Q.combed (actQ _) (fun g k e => Subtype.ext (glv_ext (LinearMap.congr_fun e)))
    (fun ⟨g, hg⟩ => ?_) fun f f' h1 h2 hf hf' => ?_
  · obtain ⟨hi, hB, -, hZ⟩ := mem_grp.1 hg
    refine ⟨fun x y => ?_, fun ⟨j, hj⟩ => LinearMap.ext fun x => ?_,
      LinearMap.ext fun x => (linF g).map_smul (s : X.F) x,
      fun l => hZ _ (hwZ l.2), ?_⟩
    · change bf τ (X.act g x) (X.act g y) = bf τ x y
      rw [bf_apply, bf_apply]
      exact congrArg₂ (fun a b => τ a + τ b) (hi x y) (hi y x)
    · rcases htT hj with ⟨c, rfl⟩ | ⟨W, hW, rfl⟩
      · exact (toAut g).map_smul (MulOpposite.op c) x
      · exact prj_comm ha hi (fun x hx => (hB W hW x).2 hx) x
    · obtain ⟨k, hk⟩ := exists_shift_all hs hL.1 (linF g) fun x hx => inLS_act hg hx
      exact ⟨k, fun x hx => (hb _).2 (by rw [hsh]; exact hk x ((hb x).1 hx))⟩
  · let mk : ∀ f : EQ X, Q.Ok f → EndV X.D X.m := fun f hf =>
      { toFun := f
        map_add' := map_add f
        map_smul' := fun c x => hcomm f hf _ (.inl ⟨c.unop, rfl⟩) x }
    let g : X.GLV := ofAut (LinearEquiv.ofLinearMap (mk f hf) (mk f' hf')
      (LinearMap.ext fun x => LinearMap.congr_fun h1 x)
      (LinearMap.ext fun x => LinearMap.congr_fun h2 x))
    have g1 : ∀ x, X.act g x = f x := act_ofAut _
    have g2 : ∀ x, X.act g⁻¹ x = f' x := fun x => ofEnd_mulVec (mk f' hf') x
    have hrm : ∀ c x, f (rmul x c) = rmul (f x) c := fun c x => hcomm f hf _ (.inl ⟨c, rfl⟩) x
    have hg : g ∈ grp X S L B Z := by
      refine mem_grp' (fun x y => ?_) (fun W hW x hx => ?_) (fun x hx => ?_) (fun x hx => ?_)
        fun x hx => ?_
      · change X.h.h (X.act g x) (X.act g y) = _
        rw [g1, g1]
        exact hτ _ _ _ _ fun c => by rw [← hrm]; exact hf.isom _ _
      · rw [g1, ← prj_self ha hx]
        have := hcomm f hf _ (.inr ⟨W, hW, rfl⟩) x
        change f (prj ha W x) = prj ha W (f x) at this
        rw [this]; exact prj_mem ha W _
      · rw [g1]; exact hden f hf x hx
      · rw [g2]; exact hden f' hf' x hx
      · rw [g1]
        have hx' : x ∈ Submodule.span X.Dᵐᵒᵖ (w : Set X.V) := hZw hx
        clear hx
        induction hx' using
 Submodule.span_induction with
        | mem x hx => exact hf.fix ⟨x, hx⟩
        | zero => exact map_zero f
        | add x y _ _ hx hy => rw [map_add, hx, hy]
        | smul c x _ hx =>
          change f (rmul x c.unop) = rmul x c.unop
          rw [hrm, hx]
    exact ⟨⟨g, hg⟩, LinearMap.ext g1⟩

end

end ReductionTheory
