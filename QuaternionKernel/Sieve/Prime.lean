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

public import QuaternionKernel.Sieve.Ideals
public import QuaternionKernel.Boxes.Mertens

/-!
# The abstract sieve for prime ideals of a number field
-/

@[expose] public section

namespace QuaternionKernel.Sieve

open Finset Real NumberField IsDedekindDomain

variable {K : Type} [Field K] [NumberField K]

/-- The mass `∑ 1 / N q` of the prime ideals in a block `[y, y²)` is bounded. -/
theorem block_mass_primes (y : ℝ) (hy : 5 ≤ y) (Q : Finset (HeightOneSpectrum (𝓞 K)))
    (hQ : ∀ q ∈ Q, y ≤ pnorm q ∧ pnorm q < y ^ 2) :
    ∑ q ∈ Q, 1 / pnorm q ≤ 90 * (Module.finrank ℚ K : ℝ) :=
  (sum_le_sum fun _ _ => div_le_div_of_nonneg_right one_le_two (Nat.cast_nonneg _)).trans
    (Boxes.sum_two_div_primes_le (by linarith) Q fun q hq => ⟨(hQ q hq).1, (hQ q hq).2.le⟩)

variable (K)

/-- Brun's sieve for prime ideals of `K` and an arbitrary finite set `S`, with an error
`E ∏_{q ∈ J} N q` for each set `J` of primes. -/
theorem prime_sieve : ∃ κ : ℕ, 1 ≤ κ ∧
    ∀ {α : Type} (w : ℝ) (S : Finset α) (Y E : ℝ) (P : Finset (HeightOneSpectrum (𝓞 K)))
      (bad : HeightOneSpectrum (𝓞 K) → α → Prop) [∀ q x, Decidable (bad q x)]
      (g : HeightOneSpectrum (𝓞 K) → ℝ),
      5 ≤ w → 0 ≤ Y → 0 ≤ E →
      (∀ q ∈ P, 5 ≤ (Ideal.absNorm q.asIdeal : ℝ) ∧ (Ideal.absNorm q.asIdeal : ℝ) < w) →
      (∀ q ∈ P, 0 ≤ g q ∧ g q ≤ 2 / (Ideal.absNorm q.asIdeal : ℝ)) →
      (∀ J ⊆ P, |((S.filter fun x => ∀ q ∈ J, bad q x).card : ℝ) - Y * ∏ q ∈ J, g q| ≤
        E * ∏ q ∈ J, (Ideal.absNorm q.asIdeal : ℝ)) →
      |((S.filter fun x => ∀ q ∈ P, ¬ bad q x).card : ℝ) - Y * ∏ q ∈ P, (1 - g q)| ≤
        Y * (∏ q ∈ P, (1 - g q)) / 2 + E * w ^ κ := by
  obtain ⟨κ, hκ, h⟩ := brun_sieve (90 * (Module.finrank ℚ K : ℝ))
  refine ⟨κ, hκ, ?_⟩
  intro α w S Y E P bad _ g hw hY hE hN hg hc
  refine h (ι := HeightOneSpectrum (𝓞 K)) (fun q => (Ideal.absNorm q.asIdeal : ℝ)) w S Y E P
    bad g hw hY hE hN hg (fun y hy => ?_) hc
  exact block_mass_primes y hy _ fun q hq => (mem_filter.mp hq).2

end QuaternionKernel.Sieve
