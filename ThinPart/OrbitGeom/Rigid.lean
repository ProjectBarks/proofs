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

public import ThinPart.GapTheory.Casimir
public import ThinPart.LieArith.Rational
public import ThinPart.Shared.Defs

@[expose] public section

set_option linter.all false

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.openClassical false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace OrbitGeom

open Matrix Finset ThinPart Module LieArith Shared
open scoped Classical ENNReal

noncomputable section

/-! # Conjugators between rich families of automorphisms are automorphisms

If the conjugation
operators of a spanning family of automorphisms of an absolutely simple Lie algebra `c` span
all the derivations `X ↦ [ad z, X]`, then every element of `GL_D` conjugating the family to
automorphisms differs from an automorphism by a scalar. -/

open GapTheory (eb chg br_chg IsHom isHom_chg IsDer)

variable {D : ℕ} {F : Type} [Field F]

/-! ### Operators on matrices -/

/-- Endomorphisms of `M_D(F)`. -/
abbrev Tab (D : ℕ) (F : Type) [Field F] : Type := Module.End F (Mat D F)

/-- Conjugation by group elements, as a representation on `M_D(F)`. -/
def conjTab {Γ : Type*} [Group Γ] (ρ : Γ →* Mat D F) : Γ →* Tab D F where
  toFun g := LinearMap.mulRight F (ρ g⁻¹) ∘ₗ LinearMap.mulLeft F (ρ g)
  map_one' := LinearMap.ext fun X => by simp
  map_mul' g h := LinearMap.ext fun X => by simp [mul_assoc]

theorem conjTab_apply {Γ : Type*} [Group Γ] (ρ : Γ →* Mat D F) (g : Γ) (X : Mat D F) :
    conjTab ρ g X = ρ g * X * ρ g⁻¹ := rfl

/-- The derivation `X ↦ [A, X]`. -/
def derTab (A : Mat D F) : Tab D F := LinearMap.mulLeft F A - LinearMap.mulRight F A

theorem derTab_apply (A X : Mat D F) : derTab A X = A * X - X * A := rfl

theorem derTab_ad_add (c : Bracket D F) (x y : Vec D F) :
    derTab (ad c (x + y)) = derTab (ad c x) + derTab (ad c y) := by
  refine LinearMap.ext fun X => ?_; simp only [derTab_apply, ad_add, add_mul, mul_add, LinearMap.add_apply]; abel

theorem derTab_ad_smul (c : Bracket D F) (r : F) (x : Vec D F) :
    derTab (ad c (r • x)) = r • derTab (ad c x) := by
  refine LinearMap.ext fun X => ?_; simp [derTab_apply, ad_smul, smul_sub]

/-- The vectors whose derivation lies in `W`. -/
def derSpace (c : Bracket D F) (W : Submodule F (Tab D F)) : Submodule F (Vec D F) where
  carrier := {z | derTab (ad c z) ∈ W}
  add_mem' {x y} hx hy := by
    change derTab (ad c (x + y)) ∈ W; rw [derTab_ad_add]; exact add_mem hx hy
  zero_mem' := by
    change derTab (ad c 0) ∈ W
    have : derTab (ad c 0) = 0 := LinearMap.ext fun X => by simp [derTab_apply, ad_zero]
    rw [this]; exact zero_mem _
  smul_mem' r x hx := by
    change derTab (ad c (r • x)) ∈ W; rw [derTab_ad_smul]; exact Submodule.smul_mem _ r hx

/-! ### Schur's lemma -/

theorem exists_smul_one_of_commute {T : Mat D F} (h : ∀ X, Commute T X) :
    ∃ s : F, T = s • 1 := by
  obtain ⟨s, hs⟩ := mem_range_scalar_of_commute_single (M := T) fun i j _ => (h _).symm
  exact ⟨s, by rw [← hs, smul_one_eq_diagonal]; rfl⟩

theorem exists_smul_one_of_span {S : Set (Mat D F)} (hS : Submodule.span F S = ⊤) {T : Mat D F}
    (h : ∀ X ∈ S, Commute T X) : ∃ s : F, T = s • 1 := by
  refine exists_smul_one_of_commute fun X => ?_
  have hX : X ∈ Submodule.span F S := hS ▸ Submodule.mem_top
  induction hX using Submodule.span_induction with
  | mem X hX => exact h X hX
  | zero => exact Commute.zero_right _
  | add X Y _ _ hX hY => exact hX.add_right hY
  | smul r X _ hX => exact hX.smul_right r

theorem exists_smul_one_of_ad {c : Bracket D F} (hc : IsAbsSimple c) {T : Mat D F}
    (h : ∀ z, Commute T (ad c z)) : ∃ s : F, T = s • 1 := by
  refine exists_smul_one_of_span (span_adWords hc) fun X hX => ?_
  induction hX using Subsemigroup.closure_induction with
  | mem X hX => obtain ⟨z, rfl⟩ := hX; exact h z
  | mul X Y _ _ hX hY => exact hX.mul_right hY

/-! ### Bilinear forms -/

variable {c : Bracket D F}

/-- The matrix `S` with `B(x, S y) = xᵀ M y`. -/
def relMat (c : Bracket D F) (M : Mat D F) : Mat D F := (killingMat c)⁻¹ * M

theorem killing_relMat (hc : IsSemisimple c) (M : Mat D F) (x y : Vec D F) :
    killing c x (relMat c M *ᵥ y) = x ⬝ᵥ M *ᵥ y := by
  rw [killing_eq_dot, mulVec_mulVec, relMat, ← mul_assoc, mul_nonsing_inv _ hc.nondeg, one_mul]

theorem dot_pull (a M : Mat D F) (x y : Vec D F) :
    x ⬝ᵥ (aᵀ * M * a) *ᵥ y = (a *ᵥ x) ⬝ᵥ M *ᵥ (a *ᵥ y) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec,
    dotProduct_comm]

theorem eq_of_killing_right (hc : IsSemisimple c) {x y : Vec D F}
    (h : ∀ z, killing c z x = killing c z y) : x = y := by
  rw [← sub_eq_zero]
  exact eq_zero_of_killing hc fun z => by
    rw [killing_comm, ← killL_apply, map_sub, killL_apply, killL_apply, h, sub_self]

theorem killing_add_left (x y z : Vec D F) :
    killing c (x + y) z = killing c x z + killing c y z := by
  rw [← killL_apply, map_add]; rfl

theorem killing_sub_left (x y z : Vec D F) :
    killing c (x - y) z = killing c x z - killing c y z := by
  rw [← killL_apply, map_sub]; rfl

theorem killing_neg_left (x z : Vec D F) : killing c (-x) z = -killing c x z := by
  rw [← killL_apply, map_neg]; rfl

theorem killing_neg_right (x z : Vec D F) : killing c x (-z) = -killing c x z :=
  (killL c x).map_neg z

theorem killing_smul_right (r : F) (x y : Vec D F) : killing c x (r • y) = r * killing c x y :=
  (killL c x).map_smul r y

theorem eq_mat_of_killing (hc : IsSemisimple c) {M N : Mat D F}
    (h : ∀ x y, killing c x (M *ᵥ y) = killing c x (N *ᵥ y)) : M = N :=
  ext_iff_mulVec.2 fun y => eq_of_killing_right hc fun x => h x y

/-! ### Invariant brackets -/

/-- The bracket `d` is invariant under the adjoint action of `c`. -/
def InvBr (c d : Bracket D F) : Prop :=
  ∀ z x y, br c z (br d x y) = br d (br c z x) y + br d x (br c z y)

/-- The trilinear form of `d`. -/
def tri (c d : Bracket D F) (x y z : Vec D F) : F := killing c (br d x y) z

section Inv

variable [CharZero F] {d : Bracket D F} (hc : IsSemisimple c) (hd : IsSemisimple d)
  (hinv : InvBr c d) (hassoc : ∀ x y z, killing c (br d x y) z = killing c x (br d y z))

include hd in
theorem tri_swap (x y z : Vec D F) : tri c d y x z = -tri c d x y z := by
  rw [tri, tri, br_swap hd, killing_neg_left]

include hassoc in
theorem tri_cyc (x y z : Vec D F) : tri c d y z x = tri c d x y z := by
  rw [tri, tri, hassoc x, killing_comm]

include hd hassoc in
theorem tri_swap' (x y z : Vec D F) : tri c d x z y = -tri c d x y z := by
  rw [← tri_cyc hassoc x z y, tri_swap hd, tri_cyc hassoc]

include hc hd hinv hassoc in
theorem tri_inv (w x y z : Vec D F) :
    tri c d (br c w x) y z + tri c d (br c w y) z x + tri c d (br c w z) x y = 0 := by
  rw [tri_cyc hassoc x, ← tri_cyc hassoc _ x y]
  simp only [tri]
  rw [← killing_add_left, ← hinv, br_swap hc (br d x y) w,
    killing_neg_left, killing_br hc, neg_add_cancel]

include hc hd hinv hassoc in
theorem tri_aux (x y z w : Vec D F) :
    tri c d (br c x y) z w + tri c d (br c z x) y w - tri c d (br c w x) y z = 0 := by
  have := tri_inv hc hd hinv hassoc x y z w
  rw [br_swap hc z x, br_swap hc w x] at this
  simp only [tri, br_neg_left, killing_neg_left] at this ⊢
  rw [show killing c (br d (br c z x) w) y = -killing c (br d (br c z x) y) w from
    tri_swap' hd hassoc _ _ _] at this
  linear_combination this

include hc hd hinv hassoc in
/-- An invariant semisimple bracket with the same Killing form acts by derivations. -/
theorem isDer_of_invBr (x : Vec D F) : IsDer c (ad d x) := fun y z => by
  simp only [ad_mulVec]
  rw [← sub_eq_zero]
  refine eq_zero_of_killing hc fun w => ?_
  have h0 := tri_inv hc hd hinv hassoc w x y z
  have h1 := tri_aux hc hd hinv hassoc x y z w
  have h2 := tri_aux hc hd hinv hassoc y z x w
  have h3 := tri_aux hc hd hinv hassoc z x y w
  simp only [tri] at h0 h1 h2 h3
  rw [killing_sub_left, killing_add_left, hinv y, killing_add_left,
    br_swap hc x y, br_neg_left, killing_neg_left, br_swap hc z (br d x y), hinv z,
    killing_neg_left, killing_add_left, br_swap hd (br c y z) x, br_swap hd (br c z y) x,
    br_swap hc y z, br_neg_left, killing_neg_left, killing_neg_left, killing_neg_left]
  linear_combination (1 / 2 : F) * (h0 + h1 + h2 + h3)

end Inv

/-- An invariant semisimple bracket with the same Killing form is a multiple of `c`. -/
theorem exists_smul_of_invBr [CharZero F] {d : Bracket D F} (hc : IsAbsSimple c) (hd : IsSemisimple d)
    (hinv : InvBr c d) (hassoc : ∀ x y z, killing c (br d x y) z = killing c x (br d y z)) :
    ∃ s : F, ∀ x, ad d x = s • ad c x := by
  choose T hT using fun x => IsDer.exists_ad hc.2.1 (isDer_of_invBr hc.2.1 hd hinv hassoc x)
  have hT' : ∀ x y, br d x y = br c (T x) y := fun x y => by rw [← ad_mulVec, hT, ad_mulVec]
  have hcomm : ∀ z x, T (br c z x) = br c z (T x) := fun z x => ad_injective hc.2.1 <|
    ext_iff_mulVec.2 fun y => by
      rw [ad_mulVec, ad_mulVec, ← hT']
      have := hinv z x y
      rw [hT', hT' x, hc.2.1.jacobi] at this
      exact (add_right_cancel this).symm
  let M : Mat D F := relMat c (of fun i j => killing c (eb i) (T (eb j)))
  have hM : ∀ x, T x = M *ᵥ x := fun x => by
    have key : ∀ x, ad d x = ad c (M *ᵥ x) := fun x => by
      have : adL d = adL c ∘ₗ mulVecLin M := (Pi.basisFun F (Fin D)).ext fun j => by
        simp only [Pi.basisFun_apply, LinearMap.comp_apply, adL_apply, mulVecLin_apply, hT]
        congr 1
        refine eq_of_killing_right hc.2.1 fun y => ?_
        have : (killL c).flip (T (eb j)) = (killL c).flip (M *ᵥ eb j) :=
          (Pi.basisFun F (Fin D)).ext fun i => by
            simp only [Pi.basisFun_apply, LinearMap.flip_apply, killL_apply, M,
              killing_relMat hc.2.1]
            simp
        exact LinearMap.congr_fun this y
      exact LinearMap.congr_fun this x
    exact ad_injective hc.2.1 ((hT x).symm.trans (key x))
  obtain ⟨s, hs⟩ := exists_smul_one_of_ad hc (T := M) fun z =>
    ext_iff_mulVec.2 fun x => by
      simp only [← mulVec_mulVec, ad_mulVec, ← hM, hcomm]
  exact ⟨s, fun x => by rw [hT, hM, hs, smul_mulVec, one_mulVec, ad_smul]⟩

/-! ### Conjugators -/

variable {Γ : Type*} [Group Γ] {ρ : Γ →* Mat D F}

/-- The operator `t` acts on the adjoint operators of `c` and `d` through one matrix. -/
def compat (c d : Bracket D F) : Submodule F (Tab D F) where
  carrier := {t | ∃ M : Mat D F, ∀ x, t (ad c x) = ad c (M *ᵥ x) ∧
    t (ad d x) = ad d (M *ᵥ x)}
  add_mem' := by
    rintro s t ⟨M, hM⟩ ⟨N, hN⟩
    exact ⟨M + N, fun x => by simp [ add_mulVec, ad_add, hM, hN]⟩
  zero_mem' := ⟨0, fun x => by simp [ ad_zero]⟩
  smul_mem' := by
    rintro r t ⟨M, hM⟩
    exact ⟨r • M, fun x => by simp [ smul_mulVec, ad_smul, hM]⟩

theorem conj_ad {e : Bracket D F} {g : Γ} (hg : PreservesBracket e (ρ g)) (x : Vec D F) :
    ρ g * ad e x * ρ g⁻¹ = ad e (ρ g *ᵥ x) := by
  rw [← ad_mulVec_of_preserves hg, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]

theorem invBr_of_derTab {d : Bracket D F} (hc : IsSemisimple c) {S : Set Γ}
    (hS : ∀ g ∈ S, PreservesBracket c (ρ g) ∧ PreservesBracket d (ρ g))
    (hder : ∀ z, derTab (ad c z) ∈ Submodule.span F (conjTab ρ '' S)) : InvBr c d := by
  intro z x y
  have hle : Submodule.span F (conjTab ρ '' S) ≤ compat c d := by
    rw [Submodule.span_le]
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨ρ g, fun x => by
      rw [conjTab_apply, conjTab_apply, conj_ad (hS g hg).1, conj_ad (hS g hg).2]
      exact ⟨rfl, rfl⟩⟩
  obtain ⟨M, hM⟩ := hle (hder z)
  have e : M *ᵥ x = br c z x := ad_injective hc (by
    rw [← (hM x).1, derTab_apply, ad_br hc])
  have := congrArg (· *ᵥ y) (hM x).2
  simp only [derTab_apply, e, sub_mulVec, ← mulVec_mulVec, ad_mulVec] at this
  rw [← this, sub_add_cancel]

theorem killing_rep {e : Bracket D F} {g : Γ} (hg : PreservesBracket e (ρ g)) (x y : Vec D F) :
    killing e (ρ g *ᵥ x) (ρ g *ᵥ y) = killing e x y :=
  killing_mulVec (g := ρ.toHomUnits g) hg x y

/-- Two semisimple brackets with a common spanning set of automorphisms have proportional
Killing forms. -/
theorem assoc_of_span {d : Bracket D F} (hD : 0 < D) (hc : IsSemisimple c) (hd : IsSemisimple d) {S : Set Γ}
    (hS : ∀ g ∈ S, PreservesBracket c (ρ g) ∧ PreservesBracket d (ρ g))
    (hspan : Submodule.span F (ρ '' S) = ⊤) (x y z : Vec D F) :
    killing c (br d x y) z = killing c x (br d y z) := by
  let M := relMat c (killingMat d)
  have hM : ∀ x y, killing c x (M *ᵥ y) = killing d x y := fun x y => by
    rw [killing_relMat hc, killing_eq_dot]
  obtain ⟨s, hs⟩ := exists_smul_one_of_span hspan (T := M) <| by
    rintro _ ⟨g, hg, rfl⟩
    refine eq_mat_of_killing hc fun x y => ?_
    obtain ⟨x, rfl⟩ : ∃ x', ρ g *ᵥ x' = x := ⟨ρ g⁻¹ *ᵥ x, by
      rw [mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one, one_mulVec]⟩
    rw [← mulVec_mulVec, ← mulVec_mulVec, hM, killing_rep (hS g hg).1, killing_rep (hS g hg).2,
      hM]
  have hs' : ∀ x y, killing d x y = s * killing c x y := fun x y => by
    rw [← hM, hs, smul_mulVec, one_mulVec, killing_smul_right]
  have h0 : s ≠ 0 := by
    rintro rfl
    have : (eb ⟨0, hD⟩ : Vec D F) = 0 := eq_zero_of_killing hd fun y => by rw [hs', zero_mul]
    simpa using congrFun this ⟨0, hD⟩
  apply mul_left_cancel₀ h0
  rw [← hs', ← hs', killing_br hd]

/-- The family `S` spans `M_D(F)` and its conjugation operators span all derivations
`X ↦ [ad z, X]`. -/
def Rich (c : Bracket D F) (ρ : Γ →* Mat D F) (S : Set Γ) : Prop :=
  Submodule.span F (ρ '' S) = ⊤ ∧ ∀ z, derTab (ad c z) ∈ Submodule.span F (conjTab ρ '' S)

/-- **Rigidity.** An element of `GL_D` conjugating a rich family of automorphisms to
automorphisms acts by conjugation as an automorphism. -/
theorem exists_aut_of_rich [CharZero F] (hc : IsAbsSimple c)
    (hρ : ∀ g, PreservesBracket c (ρ g)) {S : Set Γ} (hS : Rich c ρ S) (a : (Mat D F)ˣ)
    (ha : ∀ g ∈ S, PreservesBracket c (cju a (ρ g))) :
    ∃ f : (Mat D F)ˣ, PreservesBracket c (f : Mat D F) ∧ ∀ M, cju f M = cju a M := by
  let d := chg ((a⁻¹ : (Mat D F)ˣ) : Mat D F) a c
  have H : IsHom c d ((a⁻¹ : (Mat D F)ˣ) : Mat D F) := isHom_chg a.mul_inv c
  have H' : IsHom d c a := H.inv a.inv_mul a.mul_inv
  have hd : IsSemisimple d := H.isSemisimple a.inv_mul hc.2.1
  have hinj : Function.Injective (a : Mat D F).mulVec :=
    mulVec_injective_iff_isUnit.2 a.isUnit
  have hSd : ∀ g ∈ S, PreservesBracket c (ρ g) ∧ PreservesBracket d (ρ g) := fun g hg =>
    ⟨hρ g, fun x y => hinj (by
      have e : ∀ v, (a : Mat D F) *ᵥ (ρ g *ᵥ v) = cju a (ρ g) *ᵥ ((a : Mat D F) *ᵥ v) :=
        fun v => by rw [mulVec_mulVec, mulVec_mulVec, (cju_eq_iff a).1 rfl]
      rw [e, H', H', e, e, ha g hg])⟩
  obtain ⟨s, hs⟩ := exists_smul_of_invBr hc hd (invBr_of_derTab hc.2.1 hSd hS.2)
    (assoc_of_span hc.1 hc.2.1 hd hSd hS.1)
  have had : ∀ x, ad c ((a : Mat D F) *ᵥ x) = s • cju a (ad c x) := fun x => by
    rw [← cju_smul, ← hs, eq_comm, cju_eq_iff, H'.ad_mul]
  obtain ⟨x, y, hxy⟩ := exists_br_ne_zero hc
  have hs0 : s ≠ 0 := by
    rintro rfl
    refine hxy ((mulVec_injective_iff_isUnit.2 a⁻¹.isUnit) ?_)
    rw [H, ← ad_mulVec, hs, zero_smul, zero_mulVec, mulVec_zero]
  obtain ⟨f, hf, hfa⟩ := exists_aut_of_cju_ad hc.2.1 a fun x =>
    ⟨s⁻¹ • ((a : Mat D F) *ᵥ x), by rw [ad_smul, had, inv_smul_smul₀ hs0]⟩
  refine ⟨f, hf, fun M => ?_⟩
  have : (cjuHom f).toLinearMap = (cjuHom a).toLinearMap := by
    refine LinearMap.ext_on (span_adWords hc) fun X hX => ?_
    change cju f X = cju a X
    induction hX using Subsemigroup.closure_induction with
    | mem X hX => obtain ⟨x, rfl⟩ := hX; rw [← ad_mulVec_cju hf, hfa]
    | mul X Y _ _ hX hY => rw [cju_mul, cju_mul, hX, hY]
  exact LinearMap.congr_fun this M

end

end OrbitGeom
