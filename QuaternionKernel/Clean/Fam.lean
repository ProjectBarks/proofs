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

public import QuaternionKernel.Clean.Ideal

/-!
# The family `(z, A + c² z)` on a coset in a region
-/

@[expose] public section

namespace QuaternionKernel.Clean

open Finset Real Filter
open scoped Finset
set_option linter.style.openClassical false
open scoped Classical

noncomputable section

open NumberField Ideal IsDedekindDomain

variable {K : Type} [Field K] [NumberField K]
set_option linter.unusedSectionVars false

variable (K) in
/-- A class of regions with a lattice point count (Lemma 7). -/
structure Regions (β : Type) where
  pts : β → Ideal (𝓞 K) → 𝓞 K → Finset (𝓞 K)
  size : β → Ideal (𝓞 K) → ℝ
  mem : ∀ B I c z, I ≠ ⊥ → (z ∈ pts B I c ↔ z - c ∈ I ∧ z ∈ pts B ⊤ 0)
  size_nonneg : ∀ B I, I ≠ ⊥ → 0 ≤ size B I
  size_mul : ∀ B J I, J ≠ ⊥ → I ≠ ⊥ → size B (J * I) = size B I / absNorm J
  C : ℝ
  C_nonneg : 0 ≤ C
  count : ∀ B I c, I ≠ ⊥ → |((pts B I c).card : ℝ) - size B I| ≤
    C * (size B I ^ (1 - 1 / (Module.finrank ℚ K : ℝ)) + 1)

/-- Lemma 8 for a class of regions. -/
def Regions.Sieve {β : Type} (Rg : Regions K β) (κ : ℕ) : Prop :=
  ∀ (B : β) (I₀ : Ideal (𝓞 K)) (z₀ : 𝓞 K) (w : ℝ)
    (P : Finset (HeightOneSpectrum (𝓞 K))) (T : HeightOneSpectrum (𝓞 K) → Finset (𝓞 K)),
    I₀ ≠ ⊥ → 5 ≤ w → (∀ q ∈ P, 5 ≤ absNm q.asIdeal ∧ absNm q.asIdeal < w) →
    (∀ q ∈ P, IsCoprime q.asIdeal I₀ ∧ (T q).card ≤ 2 ∧
      ∀ r ∈ T q, ∀ s ∈ T q, r - s ∈ q.asIdeal → r = s) →
    |(((Rg.pts B I₀ z₀).filter fun z => ∀ q ∈ P, ∀ r ∈ T q, z - r ∉ q.asIdeal).card : ℝ) -
        Rg.size B I₀ * ∏ q ∈ P, (1 - ((T q).card : ℝ) / absNm q.asIdeal)| ≤
      Rg.size B I₀ * (∏ q ∈ P, (1 - ((T q).card : ℝ) / absNm q.asIdeal)) / 2 +
        (Rg.size B I₀ ^ (1 - 1 / (Module.finrank ℚ K : ℝ)) + 1) * w ^ κ

/-- The lower bound for Euler products with two classes per prime. -/
def Mertens (K : Type) [Field K] [NumberField K] (c : ℝ) : Prop :=
  0 < c ∧ ∀ y y' : ℝ, 5 ≤ y → y ≤ y' →
    ∀ (P : Finset (HeightOneSpectrum (𝓞 K))) (g : HeightOneSpectrum (𝓞 K) → ℝ),
      (∀ q ∈ P, y ≤ absNm q.asIdeal ∧ absNm q.asIdeal ≤ y') →
      (∀ q ∈ P, 0 ≤ g q ∧ g q ≤ ((2 : ℕ) : ℝ) / absNm q.asIdeal) →
        c * (log y / log y') ^ (2 * Module.finrank ℚ K) ≤ ∏ q ∈ P, (1 - g q)

/-! ### Congruences -/

lemma mem_mul_of {a b : Ideal (𝓞 K)} (h : IsCoprime a b) {x : 𝓞 K} (ha : x ∈ a) (hb : x ∈ b) :
    x ∈ a * b := by
  obtain ⟨s, hs, t, ht, hst⟩ := isCoprime_iff_exists.1 h
  rw [← one_mul x, ← hst, add_mul]
  exact add_mem (mul_mem_mul hs hb) (mul_comm a b ▸ mul_mem_mul ht ha)

lemma disj_prime {q a : Ideal (𝓞 K)} (hq : Prime q) (h : ¬ q ∣ a) : Disj q a := fun r hr hrq =>
  by rwa [associated_iff_eq.1 (hr.associated_of_dvd hq hrq)]

/-- `A ∉ q` for every prime `q` not dividing `M`. -/
def SuppM (M : Ideal (𝓞 K)) (A : 𝓞 K) : Prop := ∀ q, Prime q → A ∈ q → q ∣ M

lemma not_mem_c {M q : Ideal (𝓞 K)} {A c z : 𝓞 K} (hA : SuppM M A) (hq : Prime q)
    (hqM : ¬ q ∣ M) (h : A + c ^ 2 * z ∈ q) : c ∉ q := fun hc =>
  hqM (hA q hq ((q.add_mem_iff_left (mul_mem_right z _ (pow_mem_of_mem _ hc 2 two_pos))).1 h))

lemma not_both {M q : Ideal (𝓞 K)} {A c z : 𝓞 K} (hA : SuppM M A) (hq : Prime q)
    (hqM : ¬ q ∣ M) (hz : z ∈ q) (h : A + c ^ 2 * z ∈ q) : False :=
  hqM (hA q hq ((q.add_mem_iff_left (mul_mem_left _ _ hz)).1 h))

lemma sub_mem_of_h {M b : Ideal (𝓞 K)} {A c z z' : 𝓞 K} (hA : SuppM M A) (hb : b ≠ 0)
    (hbM : Disj b M) (h : A + c ^ 2 * z ∈ b) (h' : A + c ^ 2 * z' ∈ b) : z - z' ∈ b := by
  have h1 : c ^ 2 * (z - z') ∈ b := by
    convert sub_mem h h' using 1; ring
  rw [← dvd_span, ← span_singleton_mul_span_singleton] at h1
  refine dvd_span.1 (dvd_of_dvd_mul_of_disj hb (disj_span.2 fun q hq hqb hc => ?_) h1)
  exact not_mem_c hA hq (hbM q hq hqb) (le_of_dvd hqb h)
    ((isPrime_of_prime hq).mem_of_pow_mem _ hc)

/-! ### Excluded residues -/

/-- A root of `A + c² z` modulo `q`. -/
def root (q : Ideal (𝓞 K)) (A c : 𝓞 K) : 𝓞 K := Classical.epsilon fun r => A + c ^ 2 * r ∈ q

lemma root_spec {q : Ideal (𝓞 K)} [q.IsMaximal] {A c : 𝓞 K} (hc : c ∉ q) :
    A + c ^ 2 * root q A c ∈ q := by
  obtain ⟨y, i, hi, hy⟩ := IsMaximal.exists_inv ‹_› (fun h => hc
    ((Ideal.IsMaximal.isPrime ‹_›).mem_of_pow_mem _ h) : c ^ 2 ∉ q)
  refine Classical.epsilon_spec (p := fun r => A + c ^ 2 * r ∈ q) ⟨-(y * A), ?_⟩
  convert mul_mem_left q A hi using 1
  linear_combination (-A) * hy

/-- The residues modulo `q` at which `q` divides `z (A + c² z)`. -/
def roots (q : Ideal (𝓞 K)) (A c : 𝓞 K) : Finset (𝓞 K) :=
  if c ∈ q then {0} else {0, root q A c}

lemma card_roots_le (q : Ideal (𝓞 K)) (A c : 𝓞 K) : #(roots q A c) ≤ 2 := by
  unfold roots; split_ifs
  · simp
  · exact card_le_two

lemma roots_inj {M q : Ideal (𝓞 K)} {A c : 𝓞 K} (hA : SuppM M A) (hq : Prime q)
    (hqM : ¬ q ∣ M) : ∀ r ∈ roots q A c, ∀ s ∈ roots q A c, r - s ∈ q → r = s := by
  have := (isPrime_of_prime hq).isMaximal hq.ne_zero
  unfold roots; split_ifs with hc
  · simp
  · have hne : root q A c ∉ q := fun h => not_both hA hq hqM h (root_spec hc)
    simp only [mem_insert, mem_singleton]
    rintro r (rfl | rfl) s (rfl | rfl) h
    · rfl
    · exact absurd (by simpa using h) hne
    · exact absurd (by simpa using h) hne
    · rfl

lemma roots_iff {M q : Ideal (𝓞 K)} {A c z : 𝓞 K} (hA : SuppM M A) (hq : Prime q)
    (hqM : ¬ q ∣ M) : (∃ r ∈ roots q A c, z - r ∈ q) ↔ z ∈ q ∨ A + c ^ 2 * z ∈ q := by
  have := (isPrime_of_prime hq).isMaximal hq.ne_zero
  unfold roots; split_ifs with hc
  · simp only [mem_singleton, exists_eq_left, sub_zero]
    exact ⟨Or.inl, fun h => h.resolve_right fun h => not_mem_c hA hq hqM h hc⟩
  · simp only [mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left, sub_zero]
    refine or_congr_right ⟨fun h => ?_, fun h => sub_mem_of_h hA hq.ne_zero
      (disj_prime hq hqM) h (root_spec hc)⟩
    convert add_mem (root_spec (A := A) hc) (mul_mem_left q (c ^ 2) h) using 1; ring

end

end QuaternionKernel.Clean
