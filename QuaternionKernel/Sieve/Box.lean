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

public import QuaternionKernel.Sieve.Prime
public import QuaternionKernel.Boxes.Count

/-!
# Lemma 8 for boxes
-/

@[expose] public section

namespace QuaternionKernel.Sieve

open Finset Real NumberField IsDedekindDomain Boxes

set_option linter.style.openClassical false
open scoped Classical

variable (K : Type) [Field K] [NumberField K]

/-- **Lemma 8** for boxes: each prime `q ∈ P` excludes at most two cosets of `q * I₀` inside
`z₀ + I₀`. -/
theorem box_sieve :
    ∃ κ : ℕ, 1 ≤ κ ∧ ∀ (B : Box K) (I₀ : Ideal (𝓞 K)) (z₀ : 𝓞 K) (w : ℝ)
      (P : Finset (HeightOneSpectrum (𝓞 K))) (Rq : HeightOneSpectrum (𝓞 K) → Finset (𝓞 K)),
      I₀ ≠ ⊥ → 5 ≤ w → (∀ q ∈ P, 5 ≤ pnorm q ∧ pnorm q < w) →
      (∀ q ∈ P, (Rq q).card ≤ 2 ∧ GoodReps q.asIdeal I₀ z₀ (Rq q)) →
      |(((B.pts I₀ z₀).filter fun z => ∀ q ∈ P, ¬ InCosets q.asIdeal I₀ (Rq q) z).card : ℝ) -
          B.size I₀ * ∏ q ∈ P, (1 - ((Rq q).card : ℝ) / pnorm q)| ≤
        B.size I₀ * (∏ q ∈ P, (1 - ((Rq q).card : ℝ) / pnorm q)) / 2 +
          (B.size I₀ ^ (1 - 1 / (Module.finrank ℚ K : ℝ)) + 1) * w ^ κ := by
  obtain ⟨C, -, hC⟩ := exists_abs_card_pts_sub_size_le K
  exact ideal_sieve (K := K) Box.pts Box.size C _ (fun B I c z _ => by simp)
    (fun B I _ => B.size_nonneg I) (fun B J I _ _ => B.size_mul J I) hC block_mass_primes

/-- **Lemma 8** for boxes: each prime `q ∈ P`, coprime to `I₀`, excludes at most two residue
classes modulo `q`. -/
theorem box_residue_sieve :
    ∃ κ : ℕ, 1 ≤ κ ∧ ∀ (B : Box K) (I₀ : Ideal (𝓞 K)) (z₀ : 𝓞 K) (w : ℝ)
      (P : Finset (HeightOneSpectrum (𝓞 K))) (T : HeightOneSpectrum (𝓞 K) → Finset (𝓞 K)),
      I₀ ≠ ⊥ → 5 ≤ w → (∀ q ∈ P, 5 ≤ pnorm q ∧ pnorm q < w) →
      (∀ q ∈ P, IsCoprime q.asIdeal I₀ ∧ (T q).card ≤ 2 ∧
        ∀ r ∈ T q, ∀ s ∈ T q, r - s ∈ q.asIdeal → r = s) →
      |(((B.pts I₀ z₀).filter fun z => ∀ q ∈ P, ∀ r ∈ T q, z - r ∉ q.asIdeal).card : ℝ) -
          B.size I₀ * ∏ q ∈ P, (1 - ((T q).card : ℝ) / pnorm q)| ≤
        B.size I₀ * (∏ q ∈ P, (1 - ((T q).card : ℝ) / pnorm q)) / 2 +
          (B.size I₀ ^ (1 - 1 / (Module.finrank ℚ K : ℝ)) + 1) * w ^ κ := by
  obtain ⟨C, -, hC⟩ := exists_abs_card_pts_sub_size_le K
  exact residue_sieve (K := K) Box.pts Box.size C _ (fun B I c z _ => by simp)
    (fun B I _ => B.size_nonneg I) (fun B J I _ _ => B.size_mul J I) hC block_mass_primes

end QuaternionKernel.Sieve
