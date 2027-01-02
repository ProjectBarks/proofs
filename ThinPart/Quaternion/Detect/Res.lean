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

-- Copied from an earlier Lean development on quaternion groups from the same proof search.

public import ThinPart.Quaternion.Detect.Zeta

@[expose] public section

set_option linter.all false

/-!
# Quadratic residues modulo primes of a number field
-/

set_option linter.unusedSectionVars false
set_option linter.style.openClassical false

namespace GapTheory.QF.Detect

open NumberField Ideal IsDedekindDomain Filter Topology

noncomputable section

open Classical

variable {K : Type} [Field K] [NumberField K]

/-- `b` is a square modulo `v`. -/
def ResSq (v : Prime' K) (b : 𝓞 K) : Prop := ∃ x : 𝓞 K, x * x - b ∈ v.asIdeal

/-- `v` divides neither `2` nor `b`. -/
def Good (v : Prime' K) (b : 𝓞 K) : Prop := (2 : 𝓞 K) ∉ v.asIdeal ∧ b ∉ v.asIdeal

/-- The quadratic character of `b` modulo `v`. -/
def chi (v : Prime' K) (b : 𝓞 K) : ℝ := if ResSq v b then 1 else -1

theorem resSq_iff (v : Prime' K) (b : 𝓞 K) :
    ResSq v b ↔ IsSquare (Ideal.Quotient.mk v.asIdeal b) := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨Ideal.Quotient.mk _ x, by rw [← map_mul, eq_comm, Ideal.Quotient.eq]; exact hx⟩
  · rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨x, by rw [← Ideal.Quotient.eq, map_mul, hy]⟩

theorem chi_one (v : Prime' K) : chi v 1 = 1 := by
  rw [chi, ite_eq_left ⟨1, by simp⟩]

theorem chi_mul {v : Prime' K} {a b : 𝓞 K} (ha : a ∉ v.asIdeal) (hb : b ∉ v.asIdeal) :
    chi v (a * b) = chi v a * chi v b := by
  let _ : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field _
  have : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  let _ : Fintype (𝓞 K ⧸ v.asIdeal) := Fintype.ofFinite _
  have key : ∀ c : 𝓞 K, c ∉ v.asIdeal →
      chi v c = (quadraticChar (𝓞 K ⧸ v.asIdeal) (Ideal.Quotient.mk _ c) : ℝ) := by
    intro c hc
    have hc' : Ideal.Quotient.mk v.asIdeal c ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.1 hc
    unfold chi
    rw [resSq_iff]
    rcases quadraticChar_dichotomy hc' with h | h
    · rw [ite_eq_left ((quadraticChar_one_iff_isSquare hc').1 h), h]; simp
    · rw [ite_eq_right (quadraticChar_neg_one_iff_not_isSquare.1 h), h]; simp
  rw [key a ha, key b hb, key _ fun h => (v.isPrime.mem_or_mem h).elim ha hb, map_mul, map_mul,
    Int.cast_mul]

theorem chi_prod {ι : Type} {v : Prime' K} (T : Finset ι) (b : ι → 𝓞 K)
    (h : ∀ i ∈ T, b i ∉ v.asIdeal) :
    (∏ i ∈ T, b i) ∉ v.asIdeal ∧ chi v (∏ i ∈ T, b i) = ∏ i ∈ T, chi v (b i) := by
  induction T using Finset.induction_on with
  | empty => simpa [chi_one] using fun h => v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h)
  | insert i T hi ih =>
    obtain ⟨h1, h2⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    have h0 := h i (Finset.mem_insert_self i T)
    rw [Finset.prod_insert hi, Finset.prod_insert hi, chi_mul h0 h1, h2]
    exact ⟨fun h => (v.isPrime.mem_or_mem h).elim h0 h1, rfl⟩

theorem resSq_of_isSquare {v : Prime' K} {b : 𝓞 K} (h : IsSquare (b : K)) : ResSq v b := by
  obtain ⟨x, hx⟩ := h
  have hi : IsIntegral ℤ x := by
    refine IsIntegral.of_pow (n := 2) two_pos ?_
    rw [sq, ← hx]; exact b.2
  let y : 𝓞 K := ⟨x, hi⟩
  refine ⟨y, ?_⟩
  have : y * y - b = 0 := by
    rw [sub_eq_zero]; exact RingOfIntegers.ext hx.symm
  rw [this]; exact zero_mem _

theorem finite_mem {b : 𝓞 K} (hb : b ≠ 0) : {v : Prime' K | b ∈ v.asIdeal}.Finite :=
  (Ideal.finite_factors (I := Ideal.span {b}) (by simpa using hb)).subset fun v hv => by
    simpa using hv

theorem finite_not_good {b : 𝓞 K} (hb : b ≠ 0) : {v : Prime' K | ¬ Good v b}.Finite :=
  ((finite_mem (two_ne_zero : (2 : 𝓞 K) ≠ 0)).union (finite_mem hb)).subset fun v hv => by
    simpa [Good, or_iff_not_imp_left] using hv

/-! ### Bounded weighted sums -/

/-- The sums `∑_{v ∈ F} f v N(v)^{-s}` over large finite `F` stay bounded as `s → 1`. -/
def Bounded (f : Prime' K → ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ), ∃ F₀ : Finset (Prime' K), ∀ F, F₀ ⊆ F →
    |∑ v ∈ F, f v * wt s v.asIdeal| ≤ C

theorem Bounded.mono {f g : Prime' K → ℝ} (hf : Bounded f) (h : ∀ v, f v = g v) : Bounded g :=
  funext h ▸ hf

theorem Bounded.add {f g : Prime' K → ℝ} (hf : Bounded f) (hg : Bounded g) :
    Bounded fun v => f v + g v := by
  obtain ⟨C, hf⟩ := hf
  obtain ⟨D, hg⟩ := hg
  refine ⟨C + D, ?_⟩
  filter_upwards [hf, hg] with s ⟨F, h1⟩ ⟨G, h2⟩
  refine ⟨F ∪ G, fun H hH => ?_⟩
  rw [Finset.union_subset_iff] at hH
  simp only [add_mul, Finset.sum_add_distrib]
  exact (abs_add_le _ _).trans (add_le_add (h1 H hH.1) (h2 H hH.2))

theorem Bounded.smul {f : Prime' K → ℝ} (hf : Bounded f) (c : ℝ) : Bounded fun v => c * f v := by
  obtain ⟨C, hf⟩ := hf
  refine ⟨|c| * C, hf.mono fun s ⟨F, h⟩ => ⟨F, fun H hH => ?_⟩⟩
  simp only [mul_assoc, ← Finset.mul_sum, abs_mul]
  exact mul_le_mul_of_nonneg_left (h H hH) (abs_nonneg c)

theorem Bounded.sum {ι : Type} (T : Finset ι) (f : ι → Prime' K → ℝ)
    (h : ∀ i ∈ T, Bounded (f i)) : Bounded fun v => ∑ i ∈ T, f i v := by
  induction T using Finset.induction_on with
  | empty => exact ⟨0, Eventually.of_forall fun _ => ⟨∅, fun _ _ => by simp⟩⟩
  | insert i T hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i T)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- A function supported on a finite set has bounded sums. -/
theorem bounded_of_finite {f : Prime' K → ℝ} {A : Set (Prime' K)} (hA : A.Finite)
    (h : ∀ v ∉ A, f v = 0) : Bounded f := by
  refine ⟨∑ v ∈ hA.toFinset, |f v|, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
  refine ⟨∅, fun F _ => ?_⟩
  rw [← Finset.sum_filter_of_ne (p := (· ∈ hA.toFinset)) fun v _ hv =>
    hA.mem_toFinset.2 (by_contra fun hn => hv (by rw [h v hn, zero_mul]))]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum fun v _ => ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg (fun v hv => (Finset.mem_filter.1 hv).2)
      fun _ _ _ => abs_nonneg _))
  rw [abs_mul, abs_of_nonneg (wt_nonneg _ _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (by linarith [wt_le_half hs.le v])

end

end GapTheory.QF.Detect
