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

public import Mathlib

/-!
# Covolumes, coverings and separated sets

Elementary comparisons between the covolume of a lattice in `ι → ℝ` and finite
families of balls that cover, or are separated, modulo the lattice.
-/

@[expose] public section

open MeasureTheory Metric Set
open scoped Pointwise

namespace QuaternionKernel.Orbital

noncomputable section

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

/-- Every lattice has a finite covering radius. -/
theorem exists_cover_radius : ∃ R : ℝ, 0 ≤ R ∧ ∀ x, ∃ l ∈ Λ, ‖x - l‖ ≤ R := by
  let b := (Module.Free.chooseBasis ℤ Λ).ofZLatticeBasis ℝ Λ
  refine ⟨∑ i, ‖b i‖, by positivity, fun x => ⟨ZSpan.floor b x, ?_, ZSpan.norm_fract_le b x⟩⟩
  exact ((Module.Free.chooseBasis ℤ Λ).ofZLatticeBasis_span ℝ).le (ZSpan.floor b x).2

/-- If balls of radius `R` around the points of `S` stay disjoint after translation by `Λ`,
their total volume is at most the covolume. -/
theorem le_covolume_of_separated (S : Finset (ι → ℝ)) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ p ∈ S, ∀ q ∈ S, ∀ l ∈ Λ, ‖p - q - l‖ ≤ 2 * R → p = q ∧ l = 0) :
    S.card * (2 * R) ^ Fintype.card ι ≤ ZLattice.covolume Λ := by
  have : MeasurableVAdd Λ (ι → ℝ) := (inferInstance : MeasurableVAdd Λ.toAddSubgroup (ι → ℝ))
  have : VAddInvariantMeasure Λ (ι → ℝ) volume :=
    (inferInstance : VAddInvariantMeasure Λ.toAddSubgroup (ι → ℝ) volume)
  obtain ⟨F, hF, hcov, hfin⟩ := exists_domain Λ
  let B : Set (ι → ℝ) := ⋃ a ∈ S, closedBall a R
  have hnear : ∀ p q x y : ι → ℝ, x ∈ closedBall p R → y ∈ closedBall q R →
      ‖(p - q) - (x - y)‖ ≤ 2 * R := by
    intro p q x y hx hy
    rw [mem_closedBall, dist_eq_norm] at hx hy
    calc ‖(p - q) - (x - y)‖ = ‖(y - q) - (x - p)‖ := by congr 1; abel
      _ ≤ ‖y - q‖ + ‖x - p‖ := norm_sub_le _ _
      _ ≤ 2 * R := by linarith
  have hB : volume B = ENNReal.ofReal (S.card * (2 * R) ^ Fintype.card ι) := by
    rw [measure_biUnion_finset]
    · simp only [vol_closedBall _ hR, Finset.sum_const, nsmul_eq_mul]
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    · intro p hp q hq hpq
      refine Set.disjoint_left.2 fun x hx hy => hpq (h p hp q hq 0 Λ.zero_mem ?_).1
      simpa using hnear p q x x hx hy
    · exact fun _ _ => measurableSet_closedBall
  have hBm : MeasurableSet B := Finset.measurableSet_biUnion _ fun _ _ => measurableSet_closedBall
  have hle : volume B ≤ volume F := by
    refine hF.measure_le_of_pairwise_disjoint hBm.nullMeasurableSet ?_
    refine Pairwise.aedisjoint fun l₁ l₂ hne => ?_
    refine (Disjoint.inf_left _ ?_).inf_right _
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    obtain ⟨p, hp, hx⟩ := mem_iUnion₂.1 hx
    obtain ⟨q, hq, hy⟩ := mem_iUnion₂.1 hy
    have hxy' : (l₂ : ι → ℝ) + y = l₁ + x := hxy
    have he : x - y = l₂ - l₁ := by
      rw [sub_eq_sub_iff_add_eq_add, add_comm x, hxy']
    have := hnear p q x y hx hy
    rw [he] at this
    exact hne (Subtype.ext (sub_eq_zero.1 (h p hp q hq _ (Λ.sub_mem l₂.2 l₁.2) this).2).symm)
  rw [hcov, ← ENNReal.ofReal_le_iff_le_toReal hfin, ← hB]
  exact hle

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

end

end QuaternionKernel.Orbital
