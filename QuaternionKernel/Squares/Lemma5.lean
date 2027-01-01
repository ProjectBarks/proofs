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

public import QuaternionKernel.Squares.Fresh
public import QuaternionKernel.Squares.Detect

/-!
# Lemma 5
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace QuaternionKernel.Squares

open NumberField

variable {K : Type} [Field K] [NumberField K] {T Q S : Finset (Pl K)} {A c z h : K}

theorem nm_pow {F : K} (α : QF F) (n : ℕ) : nm (α ^ n) = nm α ^ n := by simp [nm_eq]

theorem quo_pow {F : K} (α : QF F) (n : ℕ) : quo (α ^ n) = quo α ^ n := by
  induction n with
  | zero => simpa using quo_sc (F := F) (one_ne_zero (α := K))
  | succ n ih => rw [pow_succ, pow_succ, quo_mul, ih]

theorem Good.pow {F : K} {α : QF F} (hα : Good S α) (n : ℕ) : Good S (α ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact good_one
  | succ n ih => rw [pow_succ]; exact ih.mul hα

theorem not_sqAt_pow {v : Pl K} {x : K} (hx : x ≠ 0) (h : ¬ SqAt v x) {e : ℕ} (he : Odd e) :
    ¬ SqAt v (x ^ e) := by
  obtain ⟨k, rfl⟩ := he
  rwa [show x ^ (2 * k + 1) = x * (x ^ k * x ^ k) by ring, sqAt_mul_sq v (pow_ne_zero _ hx)]

variable (hf : Fam T Q S A c z h) (hns : ¬ IsSquare (z * h))
    (hS : ∀ p ∈ S, SplitAt p (z * h)) (hr : 2 ≤ S.card + nInf (z * h))
include hf hns hS hr

theorem Fam.exists_good : ∃ α : QF (z * h), Good S α ∧ ∃ v ∈ Q, ¬ SqAt v (nm α) := by
  have : Fact (¬ IsSquare (z * h)) := ⟨hns⟩
  obtain ⟨α, hα, h1, h2, h3, h4⟩ := exists_fresh hS hr hf.good
  exact ⟨α, hα, hf.exists_nonsq hα h1 h2 h3 h4⟩

/-- **Lemma 5.** A clean member of the family whose field `K(√(z h))` splits at the places of
`S` and at two places of `S ∪ Inf` in total has a norm-one `S`-unit that is shallow at some
place of `Q`. -/
theorem Fam.lemma5 : ∃ x y : K, ∃ v ∈ Q, SUnit S (z * h) x y ∧ ShallowTr v (2 * x) := by
  obtain ⟨α, hα, v, hv, hn⟩ := hf.exists_good hns hS hr
  exact ⟨(quo α).re, (quo α).im, v, hv, ⟨nm_quo hα.1, hα.2⟩, hf.shallow hα hv hn⟩

/-- **Lemma 5** for a fixed odd power of the witness. -/
theorem Fam.lemma5_pow {e : ℕ} (he : Odd e) :
    ∃ (s : QF (z * h)), ∃ v ∈ Q, SUnit S (z * h) s.re s.im ∧
      SUnit S (z * h) (s ^ e).re (s ^ e).im ∧ ShallowTr v (2 * (s ^ e).re) := by
  obtain ⟨α, hα, v, hv, hn⟩ := hf.exists_good hns hS hr
  refine ⟨quo α, v, hv, ⟨nm_quo hα.1, hα.2⟩, ?_⟩
  rw [← quo_pow]
  exact ⟨⟨nm_quo (hα.pow e).1, (hα.pow e).2⟩, hf.shallow (hα.pow e) hv
    (by rw [nm_pow]; exact not_sqAt_pow hα.1 hn he)⟩

end QuaternionKernel.Squares
