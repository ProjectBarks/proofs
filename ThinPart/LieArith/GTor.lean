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

public import ThinPart.LieArith.SplitC

@[expose] public section

set_option linter.all false

set_option autoImplicit false
set_option linter.all false

namespace LieArith

open Module Finset Matrix ThinPart

noncomputable section

/-! # The torus of a strongly regular element over its splitting field -/

section Gen
variable {D : ℕ} {k L : Type} [Field k] [Field L]

/-- Base change of invertible matrices. -/
def upUf (f : k →+* L) : (Mat D k)ˣ →* (Mat D L)ˣ := Units.map (f.mapMatrix (m := Fin D)).toMonoidHom

theorem coe_upUf (f : k →+* L) (g : (Mat D k)ˣ) : (upUf f g : Mat D L) = (g : Mat D k).map f := rfl

/-- Base change of units. -/
abbrev upF (f : k →+* L) : kˣ →* Lˣ := Units.map (f : k →* L)

theorem exists_eig_of_isRoot {M : Mat D L} {l : L} (h : M.charpoly.IsRoot l) :
    ∃ v : Vec D L, v ≠ 0 ∧ M *ᵥ v = l • v := by
  rw [Polynomial.IsRoot, eval_charpoly] at h
  obtain ⟨v, hv, hMv⟩ := exists_mulVec_eq_zero_iff.2 h
  refine ⟨v, hv, ?_⟩
  rw [sub_mulVec, sub_eq_zero] at hMv
  rw [← hMv]; ext i; simp [mulVec_diagonal]

theorem DBas.exists_eq_of_isRoot {ι : Type} [Fintype ι] [DecidableEq ι] (B : DBas ι D L)
    {d : ι → L} {l : L} (h : (B.dg d).charpoly.IsRoot l) : ∃ a, d a = l := by
  obtain ⟨v, hv, hMv⟩ := exists_eig_of_isRoot h
  obtain ⟨a, ha⟩ : ∃ a, B.co a v ≠ 0 := by
    by_contra! h0; exact hv (B.ext fun a => by rw [h0, map_zero])
  have := congrArg (B.co a) hMv
  rw [B.co_dg, map_smul, smul_eq_mul] at this
  exact ⟨a, mul_right_cancel₀ ha this⟩

theorem bracket_map_map {F : Type} [Field F] (f : k →+* L) (f' : L →+* F) (c : Bracket D k) :
    (c.map f).map f' = c.map (f'.comp f) := rfl

variable [Algebra k L]

theorem gal_map (σ : L ≃ₐ[k] L) (M : Mat D k) :
    (M.map (algebraMap k L)).map (σ : L →+* L) = M.map (algebraMap k L) :=
  Matrix.ext fun _ _ => σ.commutes _

theorem gal_bracket (σ : L ≃ₐ[k] L) (c : Bracket D k) :
    (c.map (algebraMap k L)).map (σ.toRingEquiv : L →+* L) = c.map (algebraMap k L) :=
  funext fun _ => funext fun _ => funext fun _ => σ.commutes _

theorem exists_down [FiniteDimensional k L] [IsGalois k L] {M : Mat D L}
    (h : ∀ σ : L ≃ₐ[k] L, M.map (σ : L →+* L) = M) : ∃ a : Mat D k, a.map (algebraMap k L) = M := by
  have : ∀ i j, ∃ x, algebraMap k L x = M i j := fun i j =>
    (IsGalois.mem_range_algebraMap_iff_fixed _).2 fun σ => congrFun (congrFun (h σ) i) j
  choose a ha using this
  exact ⟨Matrix.of a, Matrix.ext ha⟩

theorem exists_downU [FiniteDimensional k L] [IsGalois k L] {M : (Mat D L)ˣ}
    (h : ∀ σ : L ≃ₐ[k] L, (M : Mat D L).map (σ : L →+* L) = M) :
    ∃ a : (Mat D k)ˣ, upUf (algebraMap k L) a = M := by
  obtain ⟨a, ha⟩ := exists_down h
  have hu : IsUnit a := by
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro h0
    have := ((isUnit_iff_isUnit_det _).1 M.isUnit).ne_zero
    rw [← ha, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero] at this
    exact this rfl
  exact ⟨hu.unit, Units.ext ha⟩

end Gen

/-! ### The splitting field -/

section SF
variable {D : ℕ} {k : Type} [Field k] [NumberField k]

/-- The splitting field of the characteristic polynomial of `g`. -/
def SF (g : Mat D k) : Type := g.charpoly.SplittingField

instance (g : Mat D k) : Field (SF g) := inferInstanceAs (Field g.charpoly.SplittingField)
instance (g : Mat D k) : Algebra k (SF g) :=
  inferInstanceAs (Algebra k g.charpoly.SplittingField)
instance (g : Mat D k) : g.charpoly.IsSplittingField k (SF g) :=
  inferInstanceAs (g.charpoly.IsSplittingField k g.charpoly.SplittingField)
instance (g : Mat D k) : FiniteDimensional k (SF g) :=
  Polynomial.IsSplittingField.finiteDimensional _ g.charpoly
instance (g : Mat D k) : NumberField (SF g) := NumberField.of_module_finite k _
instance (g : Mat D k) : IsGalois k (SF g) :=
  { to_normal := Normal.of_isSplittingField g.charpoly }

end SF

/-! ### The torus -/

/-- The torus of a strongly regular automorphism `g` over `k`, split over `L`. -/
structure GTor {D : ℕ} {k : Type} [Field k] {c : Bracket D k} (hc : IsSemisimple c)
    (L : Type) [Field L] [CharZero L] [Algebra k L] (g : Mat D k) where
  C : SplitC (sbrAt hc (algebraMap k L))
  z : Fin C.S.r → Lˣ
  reg : RFr.SReg (S := C.S) z
  eq : g.map (algebraMap k L) = C.R.T z

theorem exists_gtor {D : ℕ} {k : Type} [Field k] [NumberField k] {c : Bracket D k}
    (hc : IsSemisimple c) (hD : 0 < D) {g : (Mat D k)ˣ} (hg : g ∈ autGroup c)
    (ht : regTest c (sbrAt hc (algebraMap k (AlgebraicClosure k))).nr g ≠ 0) :
    ∃ G : GTor hc (SF (g : Mat D k)) g,
      G.C.S.r = (sbrAt hc (algebraMap k (AlgebraicClosure k))).rk ∧
      G.C.S.m = (sbrAt hc (algebraMap k (AlgebraicClosure k))).nr := by
  let L := SF (g : Mat D k)
  let f : L →ₐ[k] AlgebraicClosure k := Polynomial.IsSplittingField.lift L (g : Mat D k).charpoly
    (IsAlgClosed.splits _)
  have hf : (f : L →+* AlgebraicClosure k).comp (algebraMap k L) = algebraMap k _ :=
    f.comp_algebraMap
  have hc' := isSemisimple_map (algebraMap k L) hc
  have key : ∀ (f' : k →+* AlgebraicClosure k), (f : L →+* AlgebraicClosure k).comp
      (algebraMap k L) = f' → ∀ hc'' : IsSemisimple (c.map (algebraMap k L)), (sbrAt hc'' (f : L →+* AlgebraicClosure k)).nr = (sbrAt hc f').nr ∧
        (sbrAt hc'' (f : L →+* AlgebraicClosure k)).rk = (sbrAt hc f').rk := by
    rintro _ rfl _; exact ⟨rfl, rfl⟩
  obtain ⟨hn, hr⟩ := key _ hf hc'
  obtain ⟨C, w, h1, h2, h3, h4⟩ := exists_splitC (hc := hc') (f := (f : L →+* AlgebraicClosure k)) hD
    (g := upUf (algebraMap k L) g) (preserves_map _ hg)
    (by rw [hn, coe_upUf, regTest_map hc]; exact (map_ne_zero _).2 ht)
    (fun l hl => by
      rw [coe_upUf, charpoly_map, charpoly_map] at hl
      exact (Polynomial.IsSplittingField.splits L (g : Mat D k).charpoly).mem_range_of_isRoot
        ((g : Mat D k).charpoly_monic.map _).ne_zero hl)
  exact ⟨⟨C, w, h3, (congrArg Units.val h4).symm⟩, h1.trans hr, h2.trans hn⟩

namespace GTor
variable {D : ℕ} {k L : Type} [Field k] [Field L] [CharZero L] [Algebra k L] {c : Bracket D k}
  {hc : IsSemisimple c} {g : Mat D k} (G : GTor hc L g)

/-- The root system. -/
abbrev S : RSys := G.C.S

/-- The root frame. -/
abbrev R : RFr G.S (c.map (algebraMap k L)) := G.C.R

include G in
theorem ss : IsSemisimple (c.map (algebraMap k L)) := isSemisimple_map _ hc

/-- The value of the `i`-th root at `g`. -/
def lam (i : Fin G.S.m) : L := (mono G.z (G.S.A i) : Lˣ)

theorem lam_inj : Function.Injective G.lam := fun _ _ h => G.reg.1 (Units.ext h)

theorem lam_ne_one (i : Fin G.S.m) : G.lam i ≠ 1 := fun h => G.reg.2 i (Units.ext h)

theorem lam_neg (i : Fin G.S.m) : G.lam (G.S.neg i) = (G.lam i)⁻¹ := by
  rw [lam, lam, G.S.A_neg, mono_neg, Units.val_inv_eq_inv_val]

/-- The transport given by a Galois automorphism. -/
def tr (σ : L ≃ₐ[k] L) : RFr.Tr G.R G.R :=
  G.R.trGal σ.toRingEquiv (gal_bracket σ c) G.reg G.reg (by
    rw [← G.eq]; exact gal_map σ g)

theorem tr_f (σ : L ≃ₐ[k] L) (x : Vec D L) : (G.tr σ).f x = σ ∘ x := rfl

theorem g_e (i : Fin G.S.m) : g.map (algebraMap k L) *ᵥ G.R.e i = G.lam i • G.R.e i := by
  rw [G.eq, RFr.T_e]; rfl

theorem lam_tr (σ : L ≃ₐ[k] L) (i : Fin G.S.m) : G.lam ((G.tr σ).perm i) = σ (G.lam i) := by
  obtain ⟨u, hu, e⟩ := (G.tr σ).rt_spec i
  rw [tr_f] at e
  have h1 : g.map (algebraMap k L) *ᵥ (σ ∘ G.R.e i) = σ ∘ (g.map (algebraMap k L) *ᵥ G.R.e i) := by
    conv_lhs => rw [← gal_map σ g]
    exact map_mulVec' (σ : L →+* L) _ _
  have h2 : σ ∘ (G.lam i • G.R.e i) = σ (G.lam i) • (σ ∘ G.R.e i) := comp_smul' (σ : L →+* L) _ _
  rw [G.g_e, h2, e, mulVec_smul, G.g_e, smul_comm (σ (G.lam i)), smul_smul, smul_smul] at h1
  exact mul_left_cancel₀ hu (smul_left_injective L (G.R.e_ne_zero _) h1)

/-- The action of the Galois group on the roots. -/
def π : (L ≃ₐ[k] L) →* Equiv.Perm (Fin G.S.m) where
  toFun σ := (G.tr σ).perm
  map_one' := Equiv.ext fun i => G.lam_inj (G.lam_tr 1 i)
  map_mul' σ τ := Equiv.ext fun i => G.lam_inj (by
    rw [Equiv.Perm.mul_apply, lam_tr, lam_tr, lam_tr]; rfl)

theorem lam_π (σ : L ≃ₐ[k] L) (i : Fin G.S.m) : G.lam (G.π σ i) = σ (G.lam i) := G.lam_tr σ i

theorem isAut (σ : L ≃ₐ[k] L) : G.S.IsAut (G.π σ) := (G.tr σ).isAut G.ss G.ss

/-- The action of the Galois group on torus points. -/
def tw (σ : L ≃ₐ[k] L) (w : Fin G.S.r → Lˣ) : Fin G.S.r → Lˣ :=
  fun j => upF (σ : L →+* L) (monoM G.S.A w ((G.π σ).symm (G.S.s j)))

theorem monoM_tw (σ : L ≃ₐ[k] L) (w : Fin G.S.r → Lˣ) (i : Fin G.S.m) :
    monoM G.S.A (G.tw σ w) (G.π σ i) = upF (σ : L →+* L) (monoM G.S.A w i) := by
  have := (G.isAut σ).monoM_act w (G.π σ i)
  rw [Equiv.symm_apply_apply] at this
  rw [← this]
  exact (map_mono _ _ _).symm

theorem map_T (σ : L ≃ₐ[k] L) (w : Fin G.S.r → Lˣ) :
    (G.R.T w : Mat D L).map (σ : L →+* L) = G.R.T (G.tw σ w) :=
  G.R.gal_T G.ss σ.toRingEquiv (gal_bracket σ c) G.reg G.reg _ w

/-- `w` is a `k`-point of the torus. -/
def Rat' (w : Fin G.S.r → Lˣ) : Prop :=
  ∀ (σ : L ≃ₐ[k] L) i, ((monoM G.S.A w (G.π σ i) : Lˣ) : L) = σ ((monoM G.S.A w i : Lˣ) : L)

theorem tw_eq_iff (σ : L ≃ₐ[k] L) (w : Fin G.S.r → Lˣ) :
    G.tw σ w = w ↔ ∀ i, ((monoM G.S.A w (G.π σ i) : Lˣ) : L) = σ ((monoM G.S.A w i : Lˣ) : L) := by
  constructor
  · intro h i
    have := G.monoM_tw σ w i
    rw [h] at this
    exact congrArg Units.val this
  · intro h
    have : monoM G.S.A (G.tw σ w) = monoM G.S.A w := funext fun i => by
      obtain ⟨i, rfl⟩ := (G.π σ).surjective i
      rw [monoM_tw]; exact Units.ext (h i).symm
    rw [← G.S.comp_monoM (G.tw σ w), this, G.S.comp_monoM]

theorem exists_down_iff [FiniteDimensional k L] [IsGalois k L] (w : Fin G.S.r → Lˣ) :
    (∃ a : (Mat D k)ˣ, (a : Mat D k).map (algebraMap k L) = G.R.T w) ↔ G.Rat' w := by
  constructor
  · rintro ⟨a, ha⟩ σ
    rw [← tw_eq_iff]
    exact G.R.T_injective (Units.ext (by rw [← map_T, ← ha, gal_map]))
  · intro h
    obtain ⟨a, ha⟩ := exists_downU (k := k) (M := G.R.T w) fun σ => by
      rw [map_T, (G.tw_eq_iff σ w).2 (h σ)]
    exact ⟨a, congrArg Units.val ha⟩

theorem rat'_z : G.Rat' G.z := fun σ i => G.lam_π σ i

/-- Galois automorphisms carry coroots to coroots. -/
theorem act_cor (σ : L ≃ₐ[k] L) (i : Fin G.S.m) :
    RSys.act (G.π σ) (G.S.cor i) = G.S.cor (G.π σ i) := by
  obtain ⟨u, hu, e⟩ := (G.tr σ).rt_spec i
  obtain ⟨u', hu', e'⟩ := (G.tr σ).rt_spec (G.S.neg i)
  have h1 := (G.tr σ).br (G.R.e i) (G.R.e (G.S.neg i))
  rw [RFr.br_opp, (G.tr σ).map_cart_eq G.ss G.ss, e, e', (G.tr σ).perm_neg G.ss,
    br_smul_left, br_smul_right, RFr.br_opp, smul_smul, ← RFr.cart_smul] at h1
  have h2 := G.R.cart_injective h1
  simp only [map_intCast] at h2
  have hcast : ∀ (t : Fin G.S.r → ℤ) l, G.S.ev (fun j => (t j : L)) l = (G.S.ev t l : ℤ) :=
    fun t l => by simp [RSys.ev_apply]
  have h3 : RSys.act (G.tr σ).perm (fun j => (G.S.cor i j : L)) =
      fun j => ((RSys.act (G.π σ) (G.S.cor i) : Fin G.S.r → ℤ) j : L) := funext fun j => hcast _ _
  rw [h3] at h2
  have h4 := congrArg (fun t => G.S.ev t (G.π σ i)) h2
  have h5 : ∀ t : Fin G.S.r → L, G.S.ev ((u * u') • t) (G.π σ i) = u * u' * G.S.ev t (G.π σ i) :=
    fun t => congrFun (mulVec_smul _ _ _) _
  simp only [h5, hcast, (G.isAut σ).ev_act, RSys.ev_cor] at h4
  rw [show G.π σ i = (G.tr σ).rt i from rfl, RSys.ev_cor] at h4
  have h6 : u * u' = 1 := by push_cast at h4; linear_combination -h4 / 2
  rw [h6, one_smul] at h2
  exact funext fun j => Int.cast_injective (α := L) (congrFun h2 j)

end GTor

/-- The action on coweights as a matrix. -/
def RSys.actM (S : RSys) (π : Equiv.Perm (Fin S.m)) : Matrix (Fin S.r) (Fin S.r) ℤ :=
  Matrix.of fun j => S.A (π.symm (S.s j))

theorem RSys.actM_mulVec (S : RSys) (π : Equiv.Perm (Fin S.m)) (z : Fin S.r → ℤ) :
    S.actM π *ᵥ z = RSys.act π z := rfl

theorem RSys.inQ_iff (S : RSys) (z : Fin S.r → ℤ) :
    S.InQ z ↔ z ∈ Submodule.span ℤ (Set.range fun j => S.cor (S.s j)) := by
  have : ∀ w, S.C *ᵥ w = ∑ j, w j • S.cor (S.s j) := fun w => by
    ext l; simp [mulVec, dotProduct, RSys.cor_s, mul_comm]
  rw [Submodule.mem_span_range_iff_exists_fun]
  simp only [RSys.InQ, this]

theorem RSys.inQ_act {S : RSys} {π : Equiv.Perm (Fin S.m)}
    (h : ∀ i, RSys.act π (S.cor i) = S.cor (π i)) {z : Fin S.r → ℤ} (hz : S.InQ z) :
    S.InQ (RSys.act π z) := by
  rw [← RSys.actM_mulVec, RSys.inQ_iff]
  rw [RSys.inQ_iff] at hz
  refine (Submodule.span_le (p := Submodule.comap (S.actM π).mulVecLin (Submodule.span ℤ (Set.range fun j => S.cor (S.s j))))).2 ?_ hz
  rintro _ ⟨j, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, mulVecLin_apply, RSys.actM_mulVec, h,
    ← RSys.inQ_iff]
  exact S.inQ_cor _


end

end LieArith
