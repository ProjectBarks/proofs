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

public import Fried.Full.Span.Limit

/-! Lemma 8.2: the limit columns span `W(q)`. -/

@[expose] public section


set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Fried.Full.Span

open Finset Filter Topology

noncomputable section

/-- Interpolation by polynomials of degree less than `n` on at most `n` points. -/
lemma exists_interp {K : Type} [Fintype K] [DecidableEq K] (S : Finset K) {x : K → ℂ} (hx : Set.InjOn x S)
    (y : K → ℂ) : ∃ c : Fin (Fintype.card K) → ℂ, ∀ k ∈ S, ∑ s, c s * x k ^ (s : ℕ) = y k := by
  refine ⟨fun s => (Lagrange.interpolate S x y).coeff s, fun k hk => ?_⟩
  rw [← Lagrange.eval_interpolate_at_node y hx hk, Polynomial.eval_eq_sum_range' (n := Fintype.card K),
    ← Fin.sum_univ_eq_sum_range]
  by_cases h : Lagrange.interpolate S x y = 0
  · rw [h]; exact Fintype.card_pos_iff.2 ⟨k⟩
  · exact ((Polynomial.natDegree_lt_iff_degree_lt h).2
      (Lagrange.degree_interpolate_lt y hx)).trans_le (card_le_univ S)

variable (R : Roots)

/-- The coefficients of the columns span all functions on the roots. -/
lemma exists_cf {ω : R.E} (hω : R.Phase ω) (z : R.E) :
    ∃ c : Fin (Fintype.card R.Θ) → Bool → ℂ,
      ∀ θ, ∑ s, (c s true * cf R ω s true θ + c s false * cf R ω s false θ) = z θ := by
  classical
  obtain ⟨c₀, h₀⟩ := exists_interp (univ.filter fun θ => ‖R.b θ‖ < 1) R.inj.injOn z
  let w : R.E := fun θ => ∑ s, c₀ s * cf R ω s false θ
  have hw : ∀ θ, ω θ ≠ 0 := fun θ => by
    by_cases h : R.onCircle θ
    · exact norm_ne_zero_iff.1 (by rw [(hω.2 θ).1 h]; norm_num)
    · rw [(hω.2 θ).2 h]; exact one_ne_zero
  obtain ⟨c₁, h₁⟩ := exists_interp (univ.filter fun θ => ¬ ‖R.b θ‖ < 1) (x := fun θ => (R.b θ)⁻¹)
    (fun a _ b _ h => R.inj (inv_injective h)) fun θ => (z θ - w θ) / ω θ
  have key : ∀ θ, ¬ ‖R.b θ‖ < 1 → ∀ s, cf R ω s true θ = ω θ * (R.b θ)⁻¹ ^ (s : ℕ) := by
    intro θ h s
    rcases (not_lt.1 h).eq_or_lt with h | h
    · simp [cf_circle R h.symm]
    · rw [cf_gt R h, (hω.2 θ).2 h.ne']; simp
  refine ⟨fun s e => if e then c₁ s else c₀ s, fun θ => ?_⟩
  simp only [ite_true, Bool.false_eq_true, ite_false, sum_add_distrib]
  by_cases h : ‖R.b θ‖ < 1
  · simpa [cf_lt R h] using h₀ θ (by simpa using h)
  · have : ∑ s, c₁ s * cf R ω s true θ = z θ - w θ := by
      rw [← mul_div_cancel₀ (z θ - w θ) (hw θ), ← h₁ θ (by simpa using h), mul_sum]
      exact sum_congr rfl fun s _ => by rw [key θ h]; ring
    rw [this]; exact sub_add_cancel _ _

/-- The span of the limit columns. -/
def spanL (q : Bool → R.E) (ω : R.E) : Submodule ℂ R.V := Submodule.span ℂ (Set.range (R.L q ω))

lemma gen_mem {ω : R.E} (hω : R.Phase ω) (q : Bool → R.E) (i j : Bool) (z : R.E) :
    R.gen q i j z ∈ spanL R q ω := by
  obtain ⟨c, hc⟩ := exists_cf R hω z
  have : R.gen q i j z = ∑ s, (c s true • R.L q ω (i, j, s, true) +
      c s false • R.L q ω (i, j, s, false)) := by
    funext ⟨⟨side, r⟩, θ⟩
    simp only [L_eq R hω, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, gen_apply, smul_eq_mul]
    split_ifs <;> simp [← hc, sum_mul, add_mul, mul_assoc]
  rw [this]
  exact Submodule.sum_mem _ fun s _ => add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))

/-- Lemma 7.5 in coordinates. -/
lemma eq_sum_gen {q : Bool → R.E} (hq : R.Adm q) {Z : R.V} (hZ : R.W q Z) :
    ∃ z : Bool → Bool → R.E, Z = R.gen q false false (z false false) +
      R.gen q true false (z true false) + R.gen q false true (z false true) := by
  let a : R.E := fun θ => Z ((true, true), R.iv θ) / q false (R.iv θ)
  let c : R.E := fun θ => Z ((false, true), θ) / q false θ
  let d : R.E := fun θ => (Z ((false, false), θ) - a θ * q true θ) / q false θ
  refine ⟨fun i j => if i then c else if j then a else d, ?_⟩
  funext ⟨⟨side, r⟩, θ⟩
  have h2 := hq false (R.iv θ)
  have hW := congrFun hZ (R.iv θ)
  simp [Roots.ι, Roots.X, Roots.Y, iv_iv] at hW
  have ha : ∀ θ, a θ * q false (R.iv θ) = Z ((true, true), R.iv θ) := fun θ =>
    div_mul_cancel₀ _ (hq _ _)
  have hc : ∀ θ, c θ * q false θ = Z ((false, true), θ) := fun θ => div_mul_cancel₀ _ (hq _ _)
  have hd : ∀ θ, d θ * q false θ = Z ((false, false), θ) - a θ * q true θ := fun θ =>
    div_mul_cancel₀ _ (hq _ _)
  cases side <;> cases r <;> simp [gen_apply, iv_iv]
  · rw [hd, sub_add_cancel]
  · exact (hc θ).symm
  · refine mul_left_cancel₀ h2 ?_
    have := ha (R.iv θ)
    rw [iv_iv] at this
    linear_combination -hW - q false θ * hd (R.iv θ) - q true θ * hc (R.iv θ) +
      q true (R.iv θ) * this
  · have := ha (R.iv θ)
    rw [iv_iv] at this
    exact this.symm

lemma exists_comb {ω : R.E} (hω : R.Phase ω) {q : Bool → R.E} (hq : R.Adm q) {Z : R.V}
    (hZ : R.W q Z) : ∃ c, comb (R.L q ω) c = Z := by
  refine (Submodule.mem_span_range_iff_exists_fun ℂ).1 (?_ : Z ∈ spanL R q ω)
  obtain ⟨z, rfl⟩ := eq_sum_gen R hq hZ
  exact add_mem (add_mem (gen_mem R hω q _ _ _) (gen_mem R hω q _ _ _)) (gen_mem R hω q _ _ _)

/-- Lemmas 8.1 and 8.2. -/
theorem span : Contract.Span := fun R q hq hs =>
  ⟨exists_limit_bound R q, phase_phase R, isCompact_phase R, fun ω hω =>
    ⟨fun τ => by
      rw [L_eq R hω]
      exact ⟨W_gen R q _ _ _, sym_gen R hs _ _ (sym_cf R hω _ _)⟩,
    fun Z hZ => exists_comb R hω hq hZ⟩⟩

end
end Fried.Full.Span
