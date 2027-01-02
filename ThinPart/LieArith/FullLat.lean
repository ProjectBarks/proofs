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

public import ThinPart.LieArith.Rational
public import ThinPart.LieArith.CongLat

@[expose] public section

set_option linter.all false

/-!
# Lattices in a full real realization
-/

set_option autoImplicit false
set_option linter.all false

namespace LieArith

open Module Finset Matrix ThinPart NumberField

noncomputable section

variable {k : Type} [Field k] [NumberField k] {D n : ℕ} {ck : Bracket D k} {c : Bracket n ℝ}
  {φ : Vec D k →+ Vec n ℝ}

/-- The image of a lattice. -/
def imgLat (φ : Vec D k →+ Vec n ℝ) (L : Submodule (𝓞 k) (Vec D k)) : Submodule ℤ (Vec n ℝ) :=
  (L.restrictScalars ℤ).map φ.toIntLinearMap

theorem mem_imgLat {L : Submodule (𝓞 k) (Vec D k)} {v : Vec n ℝ} :
    v ∈ imgLat φ L ↔ ∃ x ∈ L, φ x = v := Iff.rfl

theorem map_nat_smul (φ : Vec D k →+ Vec n ℝ) (d : ℕ) (x : Vec D k) :
    φ ((d : k) • x) = (d : ℝ) • φ x := by
  rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_nsmul]

/-- A common denominator for a finitely generated module. -/
theorem exists_zsmul_mem_span {ι : Type*} [Fintype ι] (b : Basis ι ℚ (Vec D k))
    {L : Submodule ℤ (Vec D k)} (hL : L.FG) :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ x ∈ L, d • x ∈ Submodule.span ℤ (Set.range b) := by
  classical
  obtain ⟨s, rfl⟩ := hL
  obtain ⟨⟨d, hd⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    fun p : s × ι => b.repr p.1 p.2
  refine ⟨d, nonZeroDivisors.ne_zero hd, fun x hx => ?_⟩
  have : Submodule.span ℤ (s : Set (Vec D k)) ≤
      (Submodule.span ℤ (Set.range b)).comap (d • LinearMap.id) := by
    rw [Submodule.span_le]
    intro y hy
    change d • y ∈ Submodule.span ℤ (Set.range b)
    rw [← b.sum_repr y, smul_sum]
    refine sum_mem fun i _ => ?_
    obtain ⟨z, hz⟩ := h (⟨y, hy⟩, i)
    rw [← smul_assoc]
    change (d • b.repr y i) • b i ∈ _
    rw [show d • b.repr y i = algebraMap ℤ ℚ z from hz.symm, algebraMap_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact this hx

namespace Proj

variable (P : Proj ck c φ)
include P

/-- The image of a finitely generated module in a full realization is discrete. -/
theorem discrete_imgLat (hdim : n = D * finrank ℚ k) {L : Submodule (𝓞 k) (Vec D k)}
    (hL : L.FG) : DiscreteTopology (imgLat φ L) := by
  let b : Basis (Σ _ : Fin D, Fin (finrank ℚ k)) ℚ (Vec D k) := Pi.basis fun _ => finBasis ℚ k
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range fun i => φ (b i)) := by
    rw [← P.span, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    rw [← b.sum_repr x, map_sum]
    refine sum_mem fun i _ => ?_
    rw [map_rat_smul, ← Rat.cast_smul_eq_qsmul ℝ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let b' := basisOfTopLeSpanOfCardEqFinrank _ hsp (by simp [hdim])
  obtain ⟨d, hd, h⟩ := exists_zsmul_mem_span b (hL.restrictScalars (R := ℤ))
  have hmap : (Submodule.span ℤ (Set.range b)).map φ.toIntLinearMap =
      Submodule.span ℤ (Set.range b') := by
    rw [Submodule.map_span, ← Set.range_comp]; simp [b']; rfl
  have : DiscreteTopology (Submodule.span ℤ (Set.range b') : Set (Vec n ℝ)) :=
    inferInstanceAs (DiscreteTopology (Submodule.span ℤ (Set.range b')))
  have : DiscreteTopology ((fun v : Vec n ℝ => d • v) ⁻¹'
      (Submodule.span ℤ (Set.range b') : Set (Vec n ℝ))) :=
    DiscreteTopology.preimage_of_continuous_injective _ (continuous_const_smul d)
      (smul_right_injective _ hd)
  refine DiscreteTopology.of_subset this ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [Set.mem_preimage, ← hmap]
  exact ⟨d • x, h x hx, map_zsmul φ d x⟩

theorem span_imgLat {L : Submodule (𝓞 k) (Vec D k)}
    (hL : ∀ x, ∃ d : ℕ, 0 < d ∧ (d : k) • x ∈ L) :
    Submodule.span ℝ (imgLat φ L : Set (Vec n ℝ)) = ⊤ := by
  rw [eq_top_iff, ← P.span, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  obtain ⟨d, hd, h⟩ := hL x
  rw [SetLike.mem_coe, ← Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 hd.ne' : (d : ℝ) ≠ 0),
    ← map_nat_smul]
  exact Submodule.subset_span ⟨_, h, rfl⟩

theorem scal_mulVec' (r : k) (x : Vec D k) : P.scal r *ᵥ φ x = φ (r • x) := by
  rw [P.scal_apply, P.real_mulVec, smul_mulVec, one_mulVec]

/-- A `k`-linear operator mapping the image of `φ` into itself is rational. -/
theorem exists_real_eq {A : Mat n ℝ} (hA : ∀ r, Commute A (P.scal r))
    (h : ∀ x, ∃ y, A *ᵥ φ x = φ y) : ∃ a, P.real a = A := by
  choose f hf using h
  let a : Mat D k := (Matrix.of fun j => f (Pi.single j 1))ᵀ
  have ha : ∀ j, a *ᵥ Pi.single j 1 = f (Pi.single j 1) := fun j => by
    rw [mulVec_single_one]; rfl
  refine ⟨a, P.ext fun x => ?_⟩
  rw [P.real_mulVec]
  symm
  have key : ∀ (r : k) y, A *ᵥ φ y = φ (a *ᵥ y) → A *ᵥ φ (r • y) = φ (a *ᵥ (r • y)) :=
    fun r y hy => by
      rw [mulVec_smul, ← P.scal_mulVec', ← P.scal_mulVec', mulVec_mulVec, (hA r).eq,
        ← mulVec_mulVec, hy]
  have hx : x = ∑ j, x j • (Pi.single j 1 : Vec D k) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  rw [hx]
  refine Finset.sum_induction _ (fun y => (A *ᵥ φ y = φ (a *ᵥ y))) (fun y z hy hz => ?_)
    (by simp) fun j _ => key _ _ (by rw [ha, hf])
  rw [map_add, mulVec_add, mulVec_add, map_add, hy, hz]

theorem preserves_real {a : Mat D k} (ha : PreservesBracket ck a) :
    PreservesBracket c (P.real a) := by
  have : (brL c).compr₂ (P.real a).mulVecLin =
      (brL c).compl₁₂ (P.real a).mulVecLin (P.real a).mulVecLin :=
    LinearMap.ext_on_range P.span fun x => LinearMap.ext_on_range P.span fun y => by
      simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, brL_apply, mulVecLin_apply,
        P.real_mulVec, ← P.br_eq, ha x y]
  exact LinearMap.congr_fun₂ this

theorem preserves_of_real (hn : 0 < n) {a : Mat D k} (ha : PreservesBracket c (P.real a)) :
    PreservesBracket ck a := fun x y => P.injective hn (by
  have := ha (φ x) (φ y)
  rwa [← P.br_eq, P.real_mulVec, P.real_mulVec, P.real_mulVec, ← P.br_eq] at this)

end Proj

end

end LieArith
