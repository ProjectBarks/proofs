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

public import SuperApproximation.Expansion.Flatten
public import SuperApproximation.Expansion.Multiplicity

/-!
# The Bourgain–Gamburd machine on one finite group

`Grows w C n₀ a b` says that every symmetric set carrying mass at least `a` of the walk at some
time `n ≥ n₀` has at least `b` products of length at most `C`.

`bound_of_grows`: given `δ > 0` there is `τ > 0` such that for all `ε > 0` and all constants
`C, B, M` there is a uniform bound `1 - c < 1` for the averaging operator on any bi-invariant
space whose invariant subspaces have dimension at least `q ^ δ`, for every large `q`, every
group of order at most `q ^ M` and every symmetric walk satisfying the growth hypothesis with
`a = q ^ (-ε)`, `b = q ^ (-τ) |G|` and `n₀ ≤ B log q`.
-/

@[expose] public section

set_option linter.all false

namespace Expansion

open Finset Module Real

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

universe u

section
variable {G : Type u} [Fintype G] [Group G] [DecidableEq G]

/-- Every symmetric set `A ∋ 1` of mass at least `a` for the walk at a time `n ≥ n₀` has at
least `b` products of at most `C` of its elements. -/
def Grows (w : G → ℝ) (C n₀ : ℕ) (a b : ℝ) : Prop :=
  ∀ (A : Finset G) (n : ℕ), (1 : G) ∈ A → (∀ g ∈ A, g⁻¹ ∈ A) → n₀ ≤ n →
    a ≤ ∑ g ∈ A, cpow w n g → b ≤ (Calculus.wordBall (A : Set G) C).ncard

/-- The conclusion of `flattening` for given `C` and `R`. -/
def Flattens (C R : ℕ) : Prop :=
  ∀ (G : Type u) [Fintype G] [Group G] [DecidableEq G]
    (μ : G → ℝ), IsProb μ → IsSymm μ → ∀ K : ℝ, 2 ≤ K →
    nsq μ ≤ K * nsq (cpow μ 4) →
    ∃ S : Finset G, (1 : G) ∈ S ∧ (∀ g ∈ S, g⁻¹ ∈ S) ∧ 1 ≤ K ^ R * ∑ g ∈ S, cpow μ 4 g ∧
      nsq μ * (Calculus.wordBall (S : Set G) C).ncard ≤ K ^ R

/-- One step of the iteration: either the squared norm drops by the factor `K`, or it is
already at most `T`. -/
theorem flatten_step {C R n₀ n : ℕ} (hF : Flattens.{u} C R) {w : G → ℝ} (hw : IsProb w)
    (hs : IsSymm w) {K a b T : ℝ} (hK : 2 ≤ K) (ha : K ^ R * a ≤ 1) (hb : 0 < b)
    (hT : K ^ R ≤ T * b) (H : Grows w C n₀ a b) (hn : n₀ ≤ n) :
    nsq (cpow w (n * 4)) ≤ max T (nsq (cpow w n) / K) := by
  have hK0 : 0 < K := by linarith
  have hKR : 0 < K ^ R := pow_pos hK0 _
  rw [cpow_mul]
  by_cases hflat : nsq (cpow w n) ≤ K * nsq (cpow (cpow w n) 4)
  · obtain ⟨S, h1, hS, hmass, hsize⟩ :=
      hF G _ (isProb_cpow hw n) (isSymm_cpow hs n) K hK hflat
    have hmass' : a ≤ ∑ g ∈ S, cpow w (n * 4) g := by
      rw [cpow_mul]; exact le_of_mul_le_mul_left (ha.trans hmass) hKR
    have hgrow := H S (n * 4) h1 hS (by omega) hmass'
    have hE : nsq (cpow w n) ≤ T := le_of_mul_le_mul_right
      (((mul_le_mul_of_nonneg_left hgrow (nsq_nonneg _)).trans hsize).trans hT) hb
    have := (isProb_cpow hw n).nsq_cpow_anti (m := 1) (n := 4) (by norm_num)
    rw [cpow_one] at this
    exact le_max_of_le_left (this.trans hE)
  · refine le_max_of_le_right ?_
    rw [le_div_iff₀ hK0, mul_comm]
    exact (not_le.1 hflat).le

/-- Iterated flattening. -/
theorem flatten_iter {C R n₀ : ℕ} (hF : Flattens.{u} C R) {w : G → ℝ} (hw : IsProb w)
    (hs : IsSymm w) {K a b T : ℝ} (hK : 2 ≤ K) (ha : K ^ R * a ≤ 1) (hb : 0 < b)
    (hT : K ^ R ≤ T * b) (H : Grows w C n₀ a b) (J : ℕ) :
    nsq (cpow w (n₀ * 4 ^ J)) ≤ max T (1 / K ^ J) := by
  have hK0 : 0 < K := by linarith
  induction J with
  | zero => exact le_max_of_le_right (by simpa using (isProb_cpow hw n₀).nsq_le_one)
  | succ J ih =>
    rw [pow_succ, ← mul_assoc, pow_succ]
    refine (flatten_step hF hw hs hK ha hb hT H
      (Nat.le_mul_of_pos_right _ (by positivity))).trans (max_le (le_max_left _ _) ?_)
    rw [div_le_iff₀ hK0]
    refine ih.trans (max_le ?_ ?_)
    · have hT0 : 0 < T := pos_of_mul_pos_left ((pow_pos hK0 R).trans_le hT) hb.le
      calc T ≤ T * K := le_mul_of_one_le_right hT0.le (by linarith)
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left T _) hK0.le
    · calc 1 / K ^ J = 1 / (K ^ J * K) * K := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right T _) hK0.le

end

/-- The Bourgain–Gamburd machine with the Sarnak–Xue bound. All powers of the scale `q` are
written as `exp (x * ℓ)` with `ℓ = log q`. -/
theorem bound_of_grows {δ : ℝ} (hδ : 0 < δ) : ∃ τ : ℝ, 0 < τ ∧
    ∀ ε : ℝ, 0 < ε → ∀ (C : ℕ) (B M : ℝ), 0 < B → 0 < M →
    ∃ c : ℝ, 0 < c ∧ ∃ ℓ₀ : ℝ, ∀ (G : Type u) [Fintype G] [Group G] [DecidableEq G]
      (w : G → ℝ), IsProb w → IsSymm w → ∀ (V : Submodule ℝ (G → ℝ)) (ℓ : ℝ) (n₀ : ℕ),
      ℓ₀ ≤ ℓ → 0 < n₀ → (n₀ : ℝ) ≤ B * ℓ → (Fintype.card G : ℝ) ≤ exp (M * ℓ) →
      Grows w C n₀ (exp (-ε * ℓ)) (exp (-τ * ℓ) * Fintype.card G) →
      (∀ f ∈ V, avg w f ∈ V) → RInv V →
      (∀ E ≤ V, E ≠ ⊥ → RInv E → exp (δ * ℓ) ≤ finrank ℝ E) →
      BoundOn w V (1 - c) := by
  refine ⟨δ / 4, by positivity, fun ε hε C B M hB hM => ?_⟩
  obtain ⟨R, hR⟩ := flattening.{u} C
  set η : ℝ := min ε (δ / 4) / (R + 1) with hη
  have hη0 : 0 < η := by positivity
  have hRη : (R : ℝ) * η ≤ min ε (δ / 4) := by
    rw [hη, mul_div_assoc', div_le_iff₀ (by positivity)]
    have : 0 < min ε (δ / 4) := lt_min hε (by positivity)
    nlinarith
  have hRε : (R : ℝ) * η ≤ ε := hRη.trans (min_le_left _ _)
  have hRδ : (R : ℝ) * η ≤ δ / 4 := hRη.trans (min_le_right _ _)
  obtain ⟨J, hJ⟩ := exists_nat_ge (M / η)
  rw [div_le_iff₀ hη0] at hJ
  set γ : ℝ := δ / (4 * (B * 4 ^ J)) with hγ
  have hγ0 : 0 < γ := by positivity
  have hγe : 4 * (B * 4 ^ J) * γ = δ := by rw [hγ]; field_simp
  refine ⟨1 - exp (-γ), by simpa using hγ0, 1 / η, ?_⟩
  intro G _ _ _ w hw hs V ℓ n₀ hℓ hn₀ hnB hG H hV hRV hmult
  rw [sub_sub_cancel]
  rw [div_le_iff₀ hη0, mul_comm] at hℓ
  have hℓ0 : 0 < ℓ := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos hη0.le (not_lt.1 h)
    linarith
  have hN : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  set K := exp (η * ℓ) with hKdef
  have hK : 2 ≤ K := by linarith [add_one_le_exp (η * ℓ)]
  have hKR : K ^ R = exp (R * η * ℓ) := by rw [hKdef, ← exp_nat_mul]; ring_nf
  set T := exp (δ / 2 * ℓ) / Fintype.card G with hTdef
  have hT : K ^ R ≤ T * (exp (-(δ / 4) * ℓ) * Fintype.card G) := by
    rw [hKR, hTdef, show exp (δ / 2 * ℓ) / Fintype.card G * (exp (-(δ / 4) * ℓ) *
      Fintype.card G) = exp (δ / 2 * ℓ) * exp (-(δ / 4) * ℓ) by field_simp, ← exp_add,
      exp_le_exp]
    nlinarith
  have ha : K ^ R * exp (-ε * ℓ) ≤ 1 := by
    rw [hKR, ← exp_add, exp_le_one_iff]; nlinarith
  have hflat := flatten_iter hR hw hs hK ha (by positivity) hT H J
  have hJT : 1 / K ^ J ≤ T := by
    rw [hTdef, hKdef, ← exp_nat_mul, div_le_div_iff₀ (exp_pos _) hN, one_mul]
    refine hG.trans ?_
    rw [← exp_add, exp_le_exp]
    nlinarith
  rw [max_eq_left hJT, hTdef, le_div_iff₀' hN] at hflat
  refine bound_of_mult hs hV hRV (exp_pos _).le (n := n₀ * 4 ^ J) (by positivity) hmult
    (hflat.trans ?_)
  rw [← exp_nat_mul, ← exp_add, exp_le_exp]
  have hn : ((n₀ * 4 ^ J : ℕ) : ℝ) ≤ B * 4 ^ J * ℓ := by
    push_cast
    calc (n₀ : ℝ) * 4 ^ J ≤ B * ℓ * 4 ^ J := by gcongr
      _ = _ := by ring
  have := mul_le_mul_of_nonneg_right hn hγ0.le
  have e : B * 4 ^ J * ℓ * γ = δ / 4 * ℓ := by rw [← hγe]; ring
  push_cast at this ⊢
  linarith

end

end Expansion
