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

public import GapLabelling.Sobolev.Patch

@[expose] public section

section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace GapLabelling.Sobolev

open GapLabelling.Oper GapLabelling.Shared MeasureTheory Set Filter Topology ContinuousLinearMap Prof Finset
open scoped InnerProductSpace ENNReal ComplexConjugate

noncomputable section

/-! ### Sums of almost orthogonal families -/

section gram
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ι : Type} (S : Finset ι)
  (e : ι → E) {M : ℝ}

theorem gram_le (hM : ∀ k ∈ S, ∑ l ∈ S, ‖⟪e k, e l⟫_ℂ‖ ≤ M) (c : ι → ℂ) :
    ‖∑ k ∈ S, c k • e k‖ ^ 2 ≤ M * ∑ k ∈ S, ‖c k‖ ^ 2 := by
  have h1 : ‖∑ k ∈ S, c k • e k‖ ^ 2 ≤ ∑ k ∈ S, ∑ l ∈ S, ‖⟪e k, e l⟫_ℂ‖ * ((‖c k‖ ^ 2 + ‖c l‖ ^ 2) / 2) := by
    rw [← re_inner_self]
    refine (Complex.re_le_norm _).trans ?_
    rw [sum_inner]
    refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
    rw [inner_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun l _ => ?_)
    rw [inner_smul_left, inner_smul_right, norm_mul, norm_mul, Complex.norm_conj]
    have := mul_le_mul_of_nonneg_left (two_mul_le_add_sq ‖c k‖ ‖c l‖) (norm_nonneg ⟪e k, e l⟫_ℂ)
    linarith
  have h2 : ∑ k ∈ S, ∑ l ∈ S, ‖⟪e k, e l⟫_ℂ‖ * ‖c l‖ ^ 2 =
      ∑ k ∈ S, ∑ l ∈ S, ‖⟪e k, e l⟫_ℂ‖ * ‖c k‖ ^ 2 := by
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by rw [norm_inner_symm]
  have h3 : ∑ k ∈ S, ∑ l ∈ S, ‖⟪e k, e l⟫_ℂ‖ * ((‖c k‖ ^ 2 + ‖c l‖ ^ 2) / 2) =
      ∑ k ∈ S, ∑ l ∈ S, ‖⟪e k, e l⟫_ℂ‖ * ‖c k‖ ^ 2 := by
    have : ∀ k l, ‖⟪e k, e l⟫_ℂ‖ * ((‖c k‖ ^ 2 + ‖c l‖ ^ 2) / 2) =
        (‖⟪e k, e l⟫_ℂ‖ * ‖c k‖ ^ 2 + ‖⟪e k, e l⟫_ℂ‖ * ‖c l‖ ^ 2) / 2 := fun _ _ => by ring
    simp only [this, ← sum_div, sum_add_distrib, h2]; ring
  rw [h3] at h1
  refine h1.trans ?_
  rw [mul_sum]
  exact sum_le_sum fun k hk => by
    rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hM k hk) (sq_nonneg _)

theorem bessel_le (hM0 : 0 ≤ M) (hM : ∀ k ∈ S, ∑ l ∈ S, ‖⟪e k, e l⟫_ℂ‖ ≤ M) (v : E) :
    ∑ k ∈ S, ‖⟪e k, v⟫_ℂ‖ ^ 2 ≤ M * ‖v‖ ^ 2 := by
  set c : ι → ℂ := fun k => ⟪e k, v⟫_ℂ
  set X := ∑ k ∈ S, ‖c k‖ ^ 2
  have hX : 0 ≤ X := sum_nonneg fun _ _ => sq_nonneg _
  have h1 : ⟪∑ k ∈ S, c k • e k, v⟫_ℂ = (X : ℂ) := by
    rw [sum_inner]; simp only [X]; push_cast
    exact sum_congr rfl fun k _ => by rw [inner_smul_left, Complex.conj_mul']
  have h2 : X ≤ ‖∑ k ∈ S, c k • e k‖ * ‖v‖ := by
    have := norm_inner_le_norm (𝕜 := ℂ) (∑ k ∈ S, c k • e k) v
    rwa [h1, Complex.norm_real, Real.norm_of_nonneg hX] at this
  have h3 := gram_le S e hM c
  have h4 : X ^ 2 ≤ M * X * ‖v‖ ^ 2 := by
    calc X ^ 2 ≤ (‖∑ k ∈ S, c k • e k‖ * ‖v‖) ^ 2 := pow_le_pow_left₀ hX h2 2
      _ = ‖∑ k ∈ S, c k • e k‖ ^ 2 * ‖v‖ ^ 2 := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
  rcases hX.eq_or_lt with h | h
  · rw [← h]; positivity
  · exact le_of_mul_le_mul_left (by linarith) h

end gram

/-! ### Nonnegative families of bounded functions -/

theorem Bf.I_nonneg {a : Bf} (h : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ a x) : 0 ≤ a.I :=
  integral_nonneg_of_ae (ae_mu1.mono h)

theorem Bf.I_mono {a b : Bf} (h : ∀ x ∈ Icc (0 : ℝ) 1, a x ≤ b x) : a.I ≤ b.I :=
  integral_mono_ae a.integrable b.integrable (ae_mu1.mono h)

/-- A family of nonnegative functions with controlled overlap. -/
structure Fam (S : Finset ℕ) (a : ℕ → Bf) (M : ℝ) : Prop where
  nonneg : ∀ i ∈ S, ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ a i x
  le : ∀ i ∈ S, ∑ k ∈ S, (a i * a k).I ≤ M

theorem Fam.gram {S T : Finset ℕ} {a b : ℕ → Bf} {M M' : ℝ} (ha : Fam S a M) (hb : Fam T b M') :
    ∀ k ∈ S ×ˢ T, ∑ l ∈ S ×ˢ T, ‖⟪tp (a k.1) (b k.2), tp (a l.1) (b l.2)⟫_ℂ‖ ≤ M * M' := by
  rintro ⟨i, j⟩ hij
  rw [mem_product] at hij
  have na : ∀ k ∈ S, 0 ≤ (a i * a k).I := fun k hk =>
    Bf.I_nonneg fun x hx => mul_nonneg (ha.nonneg i hij.1 x hx) (ha.nonneg k hk x hx)
  have nb : ∀ k ∈ T, 0 ≤ (b j * b k).I := fun k hk =>
    Bf.I_nonneg fun x hx => mul_nonneg (hb.nonneg j hij.2 x hx) (hb.nonneg k hk x hx)
  have : ∑ l ∈ S ×ˢ T, ‖⟪tp (a i) (b j), tp (a l.1) (b l.2)⟫_ℂ‖ =
      (∑ k ∈ S, (a i * a k).I) * ∑ l ∈ T, (b j * b l).I := by
    rw [sum_mul_sum, sum_product]
    exact sum_congr rfl fun k hk => sum_congr rfl fun l hl => by
      rw [inner_tp, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (na k hk) (nb l hl))]
  rw [this]
  exact mul_le_mul (ha.le i hij.1) (hb.le j hij.2) (sum_nonneg nb)
    ((sum_nonneg na).trans (ha.le i hij.1))

/-- Building a family from a pointwise bound on the sum. -/
theorem Fam.of_sum {S : Finset ℕ} {a : ℕ → Bf} {α β : ℝ} (hα : 0 ≤ α)
    (h0 : ∀ i ∈ S, ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ a i x)
    (hs : ∀ x ∈ Icc (0 : ℝ) 1, ∑ k ∈ S, a k x ≤ α) (hI : ∀ i ∈ S, (a i).I ≤ β) :
    Fam S a (α * β) := ⟨h0, fun i hi => by
  have : ∑ k ∈ S, (a i * a k).I = ∫ x, ∑ k ∈ S, a i x * a k x ∂mu1 :=
    (integral_finsetSum _ fun k _ => (a i * a k).integrable).symm
  rw [this]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hI i hi) hα)
  rw [← Bf.I_smul]
  refine integral_mono_ae (integrable_finsetSum _ fun k _ => (a i * a k).integrable)
    ((a i).smul α).integrable (ae_mu1.mono fun x hx => ?_)
  simp only [Bf.smul_apply, ← mul_sum]
  rw [mul_comm α]
  exact mul_le_mul_of_nonneg_left (hs x hx) (h0 i hi x hx)⟩

end
end GapLabelling.Sobolev
end
