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

public import CubicKernel.Base
public import CubicKernel.Interface

@[expose] public section

/-! # Separated points modulo the unit lattice -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace CubicKernel.Core.Sh

noncomputable section

open MeasureTheory Metric Set NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem
open scoped Pointwise

/- Adapted from the Lean development for quaternion division algebras cited in README.md. -/
section Lattice

variable {ι : Type} [Fintype ι] (Λ : Submodule ℤ (ι → ℝ)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]

/-- A fundamental domain of a lattice, with its volume. -/
theorem exists_domain : ∃ F : Set (ι → ℝ), IsAddFundamentalDomain Λ F volume ∧
    ZLattice.covolume Λ = (volume F).toReal ∧ volume F ≠ ⊤ := by
  let b := Module.Free.chooseBasis ℤ Λ
  have h := ZLattice.isAddFundamentalDomain b volume
  exact ⟨_, h, ZLattice.covolume_eq_measure_fundamentalDomain Λ volume h,
    (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne⟩

/-- The volume of a closed sup-norm ball. -/
theorem vol_closedBall (x : ι → ℝ) {R : ℝ} (hR : 0 ≤ R) :
    volume (closedBall x R) = ENNReal.ofReal ((2 * R) ^ Fintype.card ι) := by
  rw [volume_pi_closedBall x hR]
  simp [Real.volume_closedBall, ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 2 * R)]

/-- If balls of radius `R` around the points of `S`, translated by `Λ`, cover the space,
then the covolume of `Λ` is at most their total volume. -/
theorem covolume_le_of_cover {α : Type*} (S : Finset α) (c : α → ι → ℝ) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ x, ∃ a ∈ S, ∃ l ∈ Λ, ‖x - l - c a‖ ≤ R) :
    ZLattice.covolume Λ ≤ S.card * (2 * R) ^ Fintype.card ι := by
  have : MeasurableVAdd Λ (ι → ℝ) := (inferInstance : MeasurableVAdd Λ.toAddSubgroup (ι → ℝ))
  have : VAddInvariantMeasure Λ (ι → ℝ) volume :=
    (inferInstance : VAddInvariantMeasure Λ.toAddSubgroup (ι → ℝ) volume)
  obtain ⟨F, hF, hcov, -⟩ := exists_domain Λ
  let B : Set (ι → ℝ) := ⋃ a ∈ S, closedBall (c a) R
  have hB : volume B ≤ ENNReal.ofReal (S.card * (2 * R) ^ Fintype.card ι) := by
    refine (measure_biUnion_finset_le S _).trans ?_
    simp only [vol_closedBall _ hR, Finset.sum_const, nsmul_eq_mul]
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hsub : F ⊆ ⋃ l : Λ, (l +ᵥ B) ∩ F := by
    intro x hx
    obtain ⟨a, ha, l, hl, hd⟩ := h x
    refine mem_iUnion.2 ⟨⟨l, hl⟩, ?_, hx⟩
    refine ⟨x - l, mem_iUnion₂.2 ⟨a, ha, ?_⟩, ?_⟩
    · rwa [mem_closedBall, dist_eq_norm]
    · change l + (x - l) = x
      abel
  have hle : volume F ≤ volume B := by
    rw [hF.measure_eq_tsum B]
    exact (measure_mono hsub).trans (measure_iUnion_le _)
  rw [hcov]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hle.trans hB)

end Lattice

/-- `P` is `r`-separated modulo the set `Λ`: distinct points stay farther than `r` apart
after any translation by an element of `Λ`. -/
def Separated {E : Type*} [SeminormedAddCommGroup E] (Λ : Set E) (r : ℝ) (P : Finset E) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ∀ l ∈ Λ, r < ‖p - q - l‖

/-- Growing a separated set greedily: either it reaches size `N`, or it covers. -/
theorem exists_separated {E : Type*} [SeminormedAddCommGroup E] (Λ : AddSubgroup E) {r : ℝ}
    (hr : 0 ≤ r) (N : ℕ) :
    ∃ P : Finset E, Separated (Λ : Set E) r P ∧
      (N ≤ P.card ∨ ∀ x, ∃ p ∈ P, ∃ l ∈ Λ, ‖x - p - l‖ ≤ r) := by
  classical
  induction N with
  | zero => exact ⟨∅, by simp [Separated], Or.inl le_rfl⟩
  | succ N ih =>
    obtain ⟨P, hP, h | h⟩ := ih
    · by_cases hc : ∀ x, ∃ p ∈ P, ∃ l ∈ Λ, ‖x - p - l‖ ≤ r
      · exact ⟨P, hP, Or.inr hc⟩
      push Not at hc
      obtain ⟨x, hx⟩ := hc
      have hxP : x ∉ P := fun hm => by
        have := hx x hm 0 Λ.zero_mem
        simp at this
        linarith
      refine ⟨insert x P, ?_, Or.inl ?_⟩
      · intro p hp q hq hpq l hl
        rw [Finset.mem_insert] at hp hq
        rcases hp with rfl | hp <;> rcases hq with rfl | hq
        · exact absurd rfl hpq
        · exact hx q hq l hl
        · have := hx p hp (-l) (Λ.neg_mem hl)
          rwa [show p - q - l = -(q - p - -l) by abel, norm_neg]
        · exact hP p hp q hq hpq l hl
      · rw [Finset.card_insert_of_notMem hxP]; omega
    · exact ⟨P, hP, Or.inr h⟩

/-- If every separated cover has at least `M / C` points, there is a separated set of
that size. -/
theorem exists_separated_card {E : Type*} [SeminormedAddCommGroup E] (Λ : AddSubgroup E)
    {r M C : ℝ} (hr : 0 ≤ r) (hC : 0 < C)
    (h : ∀ P : Finset E, (∀ x, ∃ p ∈ P, ∃ l ∈ Λ, ‖x - p - l‖ ≤ r) → M ≤ P.card * C) :
    ∃ P : Finset E, Separated (Λ : Set E) r P ∧ M / C ≤ P.card := by
  obtain ⟨P, hP, hN | hc⟩ := exists_separated Λ hr ⌈M / C⌉₊
  · exact ⟨P, hP, (Nat.le_ceil _).trans (by exact_mod_cast hN)⟩
  · exact ⟨P, hP, (div_le_iff₀ hC).2 (h P hc)⟩

open scoped Classical in
/-- The coordinate of a point of `logSpace L` at any place, extended with sum zero. -/
def ext3 {L : Type} [Field L] [NumberField L] (p : logSpace L) (w : InfinitePlace L) : ℝ :=
  if h : w ≠ w₀ then p ⟨w, h⟩ else -∑ v, p v

open scoped Classical in
theorem sum_ext3 {L : Type} [Field L] [NumberField L] (p : logSpace L) : ∑ w, ext3 p w = 0 := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀]
  have : ∀ v : {w : InfinitePlace L // w ≠ w₀}, ext3 p v = p v := fun v ↦ dif_pos v.2
  simp only [this]
  simp [ext3]

open scoped Classical in
theorem ext3_log {L : Type} [Field L] [NumberField L] (hm : ∀ w : InfinitePlace L, w.mult = 1)
    (u : (𝓞 L)ˣ) (w : InfinitePlace L) :
    ext3 (logEmbedding L (Additive.ofMul u)) w = Real.log (w (u : L)) := by
  unfold ext3
  split_ifs with h
  · simp [hm]
  · rw [sum_logEmbedding_component, not_not.1 h, hm]; simp

open scoped Classical in
/-- At least `c Reg(L)` points of the log space, `r`-separated modulo the unit lattice. -/
theorem exists_sep (r : ℝ) (hr : 0 ≤ r) : ∃ c : ℝ, 0 < c ∧
    ∀ (L : Type) [Field L] [NumberField L], Module.finrank ℚ L = 3 →
      ∃ P : Finset (logSpace L), c * regulator L ≤ P.card ∧
        ∀ p ∈ P, ∀ q ∈ P, ∀ u : (𝓞 L)ˣ,
          (∀ w : {w : InfinitePlace L // w ≠ w₀},
            |p w - q w - logEmbedding L (Additive.ofMul u) w| ≤ r) → p = q := by
  let R := max r 1
  have hR : 1 ≤ R := le_max_right _ _
  refine ⟨1 / (2 * R) ^ 3, by positivity, fun L _ _ h3 ↦ ?_⟩
  have hcard : Fintype.card {w : InfinitePlace L // w ≠ w₀} ≤ 3 := by
    refine (Fintype.card_subtype_le _).trans (h3 ▸ ?_)
    rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      ← InfinitePlace.card_add_two_mul_card_eq_rank]
    omega
  obtain ⟨P, hP, hc⟩ := exists_separated_card (unitLattice L).toAddSubgroup (r := r)
    (M := regulator L) (C := (2 * R) ^ 3) hr (by positivity) fun P hP ↦ by
      refine (covolume_le_of_cover (unitLattice L) P id hr fun x ↦ ?_).trans ?_
      · obtain ⟨p, hp, l, hl, h⟩ := hP x
        exact ⟨p, hp, l, hl, by rwa [sub_right_comm]⟩
      · gcongr
        calc (2 * r) ^ _ ≤ (2 * R) ^ Fintype.card {w : InfinitePlace L // w ≠ w₀} := by
              gcongr; exact le_max_left _ _
          _ ≤ _ := pow_le_pow_right₀ (by linarith) hcard
  refine ⟨P, by rwa [one_div_mul_eq_div], fun p hp q hq u h ↦ ?_⟩
  by_contra hne
  refine (hP p hp q hq hne _ ⟨Additive.ofMul u, trivial, rfl⟩).not_ge ?_
  exact (pi_norm_le_iff_of_nonneg hr).2 h

end

end CubicKernel.Core.Sh
