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

public import ThinPart.LieArith.Reg

@[expose] public section

set_option linter.all false

set_option autoImplicit false
set_option linter.all false

namespace LieArith

open Module Finset Matrix ThinPart

noncomputable section

/-! # Split Cartan subalgebras attached to strongly regular elements -/

section Down
variable {D : ℕ} {F K : Type} [Field F] [Field K] (f : F →+* K)

theorem map_mulVec' (M : Mat D F) (x : Vec D F) : M.map f *ᵥ (f ∘ x) = f ∘ (M *ᵥ x) :=
  funext fun i => (f.map_mulVec _ _ i).symm

theorem comp_inj : Function.Injective fun x : Vec D F => f ∘ x :=
  fun _ _ h => funext fun i => f.injective (congrFun h i)

theorem comp_smul' (r : F) (x : Vec D F) : f ∘ (r • x) = f r • (f ∘ x) :=
  funext fun _ => map_mul f _ _

theorem comp_zero' : f ∘ (0 : Vec D F) = 0 := funext fun _ => map_zero f

theorem comp_eq_zero {x : Vec D F} : f ∘ x = 0 ↔ x = 0 := by
  rw [← comp_zero' f]; exact (comp_inj f).eq_iff

/-- The spectral projector of `M` at `l` for the spectrum `s`. -/
def specProj (M : Mat D F) (s : Finset F) (l : F) : Mat D F :=
  open Classical in ((s.erase l).toList.map fun μ => (l - μ)⁻¹ • (M - μ • 1)).prod

theorem DBas.dg_prod {ι : Type} [Fintype ι] [DecidableEq ι] (B : DBas ι D K) {α : Type}
    (L : List α) (d : α → ι → K) : (L.map fun a => B.dg (d a)).prod = B.dg (L.map d).prod := by
  induction L with
  | nil => exact B.dg_one.symm
  | cons a L ih => rw [List.map_cons, List.prod_cons, ih, B.dg_mul, List.map_cons, List.prod_cons]

theorem DBas.dg_sum {ι : Type} [Fintype ι] [DecidableEq ι] (B : DBas ι D K) {α : Type}
    (s : Finset α) (d : α → ι → K) : ∑ a ∈ s, B.dg (d a) = B.dg (∑ a ∈ s, d a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (B.eq_dg fun a => by simp)
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, ih, B.dg_add]

theorem DBas.shift {ι : Type} [Fintype ι] [DecidableEq ι] (B : DBas ι D K) (d : ι → K)
    (r μ : K) : r • (B.dg d - μ • 1) = B.dg fun a => r * (d a - μ) := by
  rw [← B.dg_one, B.dg_smul, B.dg_sub, B.dg_smul]; congr 1; ext a; simp

variable {ι : Type} [Fintype ι] [DecidableEq ι] (B : DBas ι D K) {M : Mat D F} {d : ι → F}

theorem specProj_map (hM : M.map f = B.dg (f ∘ d)) (s : Finset F) (l : F) (hs : ∀ a, d a ∈ s) :
    (specProj M s l).map f = B.dg fun a => open Classical in if d a = l then 1 else 0 := by
  classical
  rw [specProj, ← RingHom.mapMatrix_apply, map_list_prod, List.map_map]
  have : (⇑f.mapMatrix ∘ fun μ => (l - μ)⁻¹ • (M - μ • (1 : Mat D F))) =
      fun μ => B.dg fun a => (f l - f μ)⁻¹ * (f (d a) - f μ) := funext fun μ => by
    rw [← B.shift]
    change (RingHom.mapMatrix f) _ = _
    rw [← show f ∘ d = fun a => f (d a) from rfl, ← hM]
    ext i j
    simp [Matrix.one_apply, apply_ite f]
  rw [this, B.dg_prod]
  congr 1
  ext a
  rw [Finset.prod_map_toList, Finset.prod_apply]
  split_ifs with h
  · subst h
    refine prod_eq_one fun μ hμ => inv_mul_cancel₀ (sub_ne_zero.2 fun e => ?_)
    exact (ne_of_mem_erase hμ) (f.injective e).symm
  · exact prod_eq_zero (mem_erase.2 ⟨h, hs a⟩) (by simp)

theorem map_mat_inj : Function.Injective fun M : Mat D F => M.map f :=
  Matrix.map_injective f.injective

/-- If `M` is diagonalizable after extending scalars, with eigenvalues in `F`, then its
eigenvectors span. -/
theorem span_eig (hM : M.map f = B.dg (f ∘ d)) :
    Submodule.span F {v | ∃ a, M *ᵥ v = d a • v} = ⊤ := by
  classical
  set s := univ.image d
  have hs : ∀ a, d a ∈ s := fun a => mem_image_of_mem d (mem_univ a)
  have h1 : ∑ l ∈ s, specProj M s l = 1 := map_mat_inj f (by
    change (RingHom.mapMatrix f) _ = (RingHom.mapMatrix f) _
    rw [map_sum, map_one]
    simp only [RingHom.mapMatrix_apply, specProj_map f B hM s _ hs]
    rw [B.dg_sum, ← B.dg_one]
    congr 1; ext a; simp [hs a])
  have h2 : ∀ l, M * specProj M s l = l • specProj M s l := fun l => map_mat_inj f (by
    change (M * _).map f = (l • specProj M s l).map f
    rw [Matrix.map_mul, Matrix.map_smul' _ _ _ (map_mul f), specProj_map f B hM s _ hs, hM,
      B.dg_mul, B.dg_smul]
    congr 1; ext a; simp only [Pi.mul_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul]
    split_ifs with h <;> simp [h])
  rw [eq_top_iff]
  intro v _
  rw [← one_mulVec v, ← h1, sum_mulVec]
  refine Submodule.sum_mem _ fun l hl => Submodule.subset_span ?_
  obtain ⟨a, -, rfl⟩ := mem_image.1 hl
  exact ⟨a, by rw [mulVec_mulVec, h2, smul_mulVec]⟩

end Down

section Split
open LieAlgebra LieSubalgebra LieAlgebra.IsKilling LieModule
variable {D : ℕ} {F K : Type} [Field F] [CharZero F] [Field K] [CharZero K] [IsAlgClosed K]
  {c : Bracket D F} (hc : IsSemisimple c) (f : F →+* K)

/-- The bundle after extending scalars. -/
abbrev sbrAt {F' : Type} [Field F'] (f : F →+* F') : SBr D F' := ⟨c.map f, isSemisimple_map f hc⟩

variable {hc f}

/-- The centralizer of `x` in the Lie algebra. -/
def centL (B : SBr D F) (x : Vec D F) : LieSubalgebra F (LieOf B) where
  toSubmodule := LinearMap.ker (LieAlgebra.ad F (LieOf B) ((LieOf.vec B).symm x))
  lie_mem' {y z} hy hz := by
    change ⁅(LieOf.vec B).symm x, y⁆ = 0 at hy
    change ⁅(LieOf.vec B).symm x, z⁆ = 0 at hz
    change ⁅(LieOf.vec B).symm x, ⁅y, z⁆⁆ = 0
    rw [leibniz_lie, hy, hz, zero_lie, lie_zero, add_zero]

theorem mem_centL {B : SBr D F} {x y : Vec D F} :
    (LieOf.vec B).symm y ∈ centL B x ↔ br B.c x y = 0 := Iff.rfl

/-- A split Cartan subalgebra of a bracket over `F`. -/
structure SplitC (B : SBr D F) where
  H : LieSubalgebra F (LieOf B)
  [cartan : H.IsCartanSubalgebra]
  [tri : IsTriangularizable F H (LieOf B)]
  b : (rootSystem H).Base
  x : Weight F H (LieOf B) → LieOf B
  hx : TauCeti.IsSl2System x

attribute [instance] SplitC.cartan SplitC.tri

/-- The root system of a split Cartan subalgebra. -/
abbrev SplitC.S {B : SBr D F} (C : SplitC B) : RSys := rsysOf C.b

/-- The root frame of a split Cartan subalgebra. -/
def SplitC.R {B : SBr D F} (C : SplitC B) : RFr C.S B.c := rfrOf C.b C.hx

theorem SplitC.mem_H {B : SBr D F} (C : SplitC B) (y : Vec D F) :
    (LieOf.vec B).symm y ∈ C.H ↔ ∃ t, y = C.R.cart t := by
  have hv : ∀ j, C.R.h j = LieOf.vec B (fcw C.b ((sIx C.b).symm j)) := fun j =>
    congrArg (LieOf.vec B) (rfrB_apply C.hx _)
  constructor
  · intro hy
    refine ⟨_, C.R.eq_cart_of_comm fun j => ?_⟩
    rw [hv]
    exact congrArg Subtype.val (trivial_lie_zero C.H C.H (fcw C.b ((sIx C.b).symm j)) ⟨_, hy⟩)
  · rintro ⟨t, rfl⟩
    change (∑ j, t j • (LieOf.vec B).symm (C.R.h j)) ∈ C.H
    refine Submodule.sum_mem C.H.toSubmodule fun j _ => Submodule.smul_mem _ _ ?_
    rw [hv]; exact (fcw C.b _).2

theorem RFr.r_pos {S : RSys} {c' : Bracket D F} (R : RFr S c') (hD : 0 < D) : 0 < S.r := by
  by_contra h
  have := R.card_eq
  obtain ⟨j, -⟩ := Function.ne_iff.1 (S.ne ⟨0, by omega⟩)
  exact absurd j.2 (by omega)

/-- The rank is read off the fixed space of a torus element without fixed root vectors. -/
theorem RFr.finrank_fix {S : RSys} {c' : Bracket D F} (R : RFr S c') {z : Fin S.r → Fˣ}
    (hz : ∀ i, monoM S.A z i ≠ 1) :
    finrank F (LinearMap.ker (toLin' ((R.T z : Mat D F) - 1))) = S.r := by
  let L : (Fin S.r → F) →ₗ[F] Vec D F :=
    { toFun := R.cart
      map_add' := R.cart_add
      map_smul' := R.cart_smul }
  have : LinearMap.ker (toLin' ((R.T z : Mat D F) - 1)) = LinearMap.range L := by
    ext y
    rw [LinearMap.mem_ker, toLin'_apply, sub_mulVec, one_mulVec, sub_eq_zero]
    refine ⟨fun h => ⟨_, (R.eq_cart fun i => ?_).symm⟩, ?_⟩
    · by_contra ha
      exact hz i (Units.ext (R.co_T_eq (u := 1) (by rw [h, one_smul]) ha))
    · rintro ⟨t, rfl⟩; exact R.T_cart z t
  rw [this, LinearMap.finrank_range_of_inj (f := L) R.cart_injective, finrank_fin_fun]

/-- If the eigenvalues of a strongly regular `g` lie in `F`, then the centralizer of its
projection is a split Cartan subalgebra over `F` and `g` lies in its torus. -/
theorem exists_splitC (hD : 0 < D) {g : (Mat D F)ˣ} (hg : g ∈ autGroup c)
    (ht : regTest c (sbrAt hc f).nr g ≠ 0)
    (hd : ∀ l : K, ((g : Mat D F).map f).charpoly.IsRoot l → ∃ l' : F, f l' = l) :
    ∃ (C : SplitC ⟨c, hc⟩) (w : Fin C.S.r → Fˣ), C.S.r = (sbrAt hc f).rk ∧
      C.S.m = (sbrAt hc f).nr ∧ RFr.SReg (S := C.S) w ∧ C.R.T w = g := by
  let B : SBr D F := ⟨c, hc⟩
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 ht
  let gK : (Mat D K)ˣ := Units.map (f.mapMatrix (m := Fin D)).toMonoidHom g
  obtain ⟨S, R, z, hr, hm, hz, e⟩ := exists_rfr_of_regTest (B := sbrAt hc f) hD (g := gK)
    (preserves_map f hg) (by
      change regTest (c.map f) _ ((g : Mat D F).map f) ≠ 0
      rw [regTest_map hc]; exact (map_ne_zero f).2 ht)
  have hgz : (R.T z : Mat D K) = (g : Mat D F).map f := congrArg Units.val e
  have hr0 : 0 < S.r := hr ▸ SBr.rk_pos hD
  set x := lproj c g
  obtain ⟨t, hxt⟩ : ∃ t, f ∘ x = R.cart t := ⟨_, R.eq_cart_of_fix hz (by
    rw [hgz, map_mulVec', lproj_fix hc hg])⟩
  have h1' : hgram ((sbrAt hc f).nr + 1) (ad (c.map f) (f ∘ x)) ≠ 0 := by
    rw [ad_map, ← map_hgram]; exact (map_ne_zero f).2 h1
  rw [hxt, ← hm] at h1'
  have hreg := (R.hgram_cart_iff hr0 t).1 h1'
  have hup : ∀ y : LieOf B, y ∈ centL B x → ∃ u, f ∘ LieOf.vec B y = R.cart u := fun y hy =>
    ⟨_, R.eq_cart_of_br hreg.2 (by
      rw [← hxt, br_map, show br c x (LieOf.vec B y) = 0 from hy, comp_zero'])⟩
  have hab : IsLieAbelian (centL B x) := ⟨fun y y' => by
    obtain ⟨u, hu⟩ := hup _ y.2
    obtain ⟨u', hu'⟩ := hup _ y'.2
    refine Subtype.ext ((comp_eq_zero f).1 ?_)
    change f ∘ br c (LieOf.vec B y) (LieOf.vec B y') = 0
    rw [← br_map, hu, hu', RFr.br_cart_cart]⟩
  have hxx : (LieOf.vec B).symm x ∈ centL B x := hc.alt x
  have hC : (centL B x).IsCartanSubalgebra := ⟨inferInstance, le_antisymm (fun y hy => by
    obtain ⟨u, hu⟩ := hup _ ((mem_normalizer_iff' _ _).1 hy _ hxx)
    refine (comp_eq_zero f).1 ?_
    change f ∘ br c x (LieOf.vec B y) = 0
    change f ∘ br c x (LieOf.vec B y) = _ at hu
    rw [← br_map, hxt] at hu ⊢
    refine R.toDBas.ext fun a => ?_
    rw [R.co_br_cart, map_zero]
    rcases a with j | i
    · exact zero_mul _
    · have := R.co_br_cart t (f ∘ LieOf.vec B y) (.inr i)
      rwa [hu, RFr.co_cart_inr, eq_comm] at this) (le_normalizer _)⟩
  have hd' : ∀ a, ∃ l : F, f l = ((RFr.tor z a : Kˣ) : K) := fun a => hd _ (by
    rw [← hgz, ← Matrix.charpoly_toLin', ← End.hasEigenvalue_iff_isRoot_charpoly]
    refine End.hasEigenvalue_of_hasEigenvector (x := R.v a) ⟨?_, fun h => ?_⟩
    · rw [End.mem_eigenspace_iff, toLin'_apply, RFr.coe_T, R.dg_v]
    · simpa using congrArg (R.co a) h)
  choose d hd using hd'
  have hM : (g : Mat D F).map f = R.dg (f ∘ d) := by
    rw [← hgz, RFr.coe_T]; congr 1; exact funext fun a => (hd a).symm
  have hT : IsTriangularizable F (centL B x) (LieOf B) := ⟨fun y => by
    obtain ⟨u, hu⟩ := hup _ y.2
    rw [eq_top_iff]
    refine le_trans (le_of_eq (span_eig f R.toDBas hM).symm) (Submodule.span_le.2 ?_)
    rintro v ⟨a, hv⟩
    by_cases hv0 : v = 0
    · subst hv0; exact zero_mem _
    have hv' : (R.T z : Mat D K) *ᵥ (f ∘ v) = ((RFr.tor z a : Kˣ) : K) • (f ∘ v) := by
      rw [hgz, map_mulVec', hv, comp_smul', hd]
    obtain ⟨l, hl⟩ : ∃ l : K, br (c.map f) (R.cart u) (f ∘ v) = l • (f ∘ v) := by
      rcases a with j | i
      · refine ⟨0, ?_⟩
        rw [R.eq_cart_of_fix hz (x := f ∘ v) (by simpa using hv'), RFr.br_cart_cart, zero_smul]
      · refine ⟨S.ev u i, ?_⟩
        rw [R.eq_smul_e_of_T hz hv', br_smul_right, RFr.br_cart_e, smul_comm]
    rw [← hu, br_map] at hl
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hv0
    set l' := br c (LieOf.vec B y) v i / v i
    have hl' : f l' = l := by
      have := congrFun hl i
      simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at this
      rw [map_div₀, this, mul_div_cancel_right₀ _ ((map_ne_zero f).2 hi)]
    have e' : br c (LieOf.vec B y) v = l' • v := comp_inj f (by dsimp only; rw [hl, comp_smul', hl'])
    have e'' : (LieOf.vec B).symm v ∈ (toEnd F (centL B x) (LieOf B) y).maxGenEigenspace l' :=
      End.eigenspace_le_maxGenEigenspace (End.mem_eigenspace_iff.2 e')
    exact (le_iSup (fun φ => (toEnd F (centL B x) (LieOf B) y).maxGenEigenspace φ) l') e''⟩
  obtain ⟨b⟩ := (rootSystem (centL B x)).nonempty_base
  obtain ⟨y, hy⟩ := TauCeti.exists_isSl2System F (centL B x)
  let C : SplitC B := ⟨centL B x, b, y, hy⟩
  have hfix : ∀ j, (g : Mat D F) *ᵥ C.R.h j = C.R.h j := fun j => by
    obtain ⟨u, hu⟩ : ∃ u, f ∘ C.R.h j = R.cart u := hup _ ((C.mem_H _).2 ⟨_, (C.R.cart_single j).symm⟩)
    exact comp_inj f (by dsimp only; rw [← map_mulVec', ← hgz, hu, RFr.T_cart])
  obtain ⟨w, hw⟩ : g ∈ C.R.T.range := by
    refine C.R.mem_range_T hc RFr.sreg_genT hg (Units.ext (C.R.mat_ext fun a => ?_))
    rw [Units.val_mul, Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec]
    rcases a with j | i
    · rw [RFr.T_h, hfix, RFr.T_h]
    · have := C.R.eq_smul_e (i := i) (x := (g : Mat D F) *ᵥ C.R.e i) fun j => by
        conv_lhs => rw [← hfix j]
        rw [← (show PreservesBracket c (g : Mat D F) from hg), C.R.act, mulVec_smul]
      rw [RFr.T_e, mulVec_smul, this, mulVec_smul, RFr.T_e, smul_comm]
  have hw' : (C.R.T w : Mat D F) = g := congrArg Units.val hw
  have hne : ∀ i, monoM C.S.A (fun j => Units.map (f : F →* K) (w j)) i ≠ 1 := fun i e => by
    have e' : mono w (C.S.A i) = 1 := Units.map_injective (f := (f : F →* K)) f.injective
      ((map_mono _ _ _).trans (e.trans (map_one _).symm))
    have : f ∘ C.R.e i = R.cart fun j => R.co (.inl j) (f ∘ C.R.e i) :=
      R.eq_cart_of_fix hz (by rw [hgz, map_mulVec', ← hw', RFr.T_e, e']; simp)
    obtain ⟨u, hu⟩ := (C.mem_H (C.R.e i)).1 ((comp_eq_zero f (x := br c x (C.R.e i))).1 (by
      rw [← br_map, hxt, this, RFr.br_cart_cart]))
    simpa using congrArg (C.R.co (.inr i)) hu
  have hr' : C.S.r = (sbrAt hc f).rk := by
    rw [← hr, ← (C.R.map f).finrank_fix hne, ← R.finrank_fix hz.2, RFr.map_T, hgz, hw']
  have hm' : C.S.m = (sbrAt hc f).nr := by
    have := C.R.card_eq; have := R.card_eq; omega
  refine ⟨C, w, hr', hm', ?_, hw⟩
  rw [← C.R.hgram_T_iff (C.R.r_pos hD), hm', hw']; exact h2

end Split

end

end LieArith
