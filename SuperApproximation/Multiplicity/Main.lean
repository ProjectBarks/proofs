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

public import SuperApproximation.Multiplicity.Deep
public import SuperApproximation.Multiplicity.Shallow
public import SuperApproximation.Multiplicity.Complex

/-!
# The multiplicity bound
-/

@[expose] public section

set_option linter.all false

namespace StrongApprox.Mu

open Finset
open SuperApproximation (gen)
open Shared (Model moduli Linked prime_of_mem_pf)
open scoped commutatorElement

noncomputable section

variable {q₀ d c B : ℕ} {Ω : Finset (GL (Fin d) ℚ)} {M : Model q₀ d Ω}
  {J : ℕ → Subgroup (gen Ω)}

theorem comm_loc₂ (hL : Linked M c B J) {q i j : ℕ} (hq : q ∈ moduli q₀)
    (hi : i ∈ q.primeFactors) (hj : j ∈ q.primeFactors) (hij : i ≠ j) {g h : gen Ω}
    (hg : g ∈ loc M.ker q i) (hh : h ∈ loc M.ker q j) : ⁅g, h⁆ ∈ J q :=
  let ⟨_, hF⟩ := hL.fam
  mem_of_loc hF hq (comm_loc hL hq hg h)
    (j_comm' hL (prime_of_mem_pf hq hi).1 (prime_of_mem_pf hq hi).2 (mem_loc.1 hh i hi hij) g)

theorem le_pow_three {p m : ℕ} (hp : 6 < p) (h : p ≤ 3 * m) : p ≤ m ^ 3 := by
  have : 3 ≤ m := by omega
  calc p ≤ 3 * m := h
    _ ≤ m * m * m := by nlinarith
    _ = m ^ 3 := by ring

theorem mult_of (hO : Shared.OpenC) (hL : Linked M c B J) :
    ∃ δ : ℝ, 0 < δ ∧ Shared.KMult (moduli q₀) J δ := by
  obtain ⟨N₀, hdeep⟩ := exists_deep hO hL
  obtain ⟨P, hsh⟩ := exists_shallow hL
  obtain ⟨_, hF⟩ := hL.fam
  set K := 3 * (N₀ + 10) with hK
  set C : ℕ → ℕ := fun p => if p ≤ P + 6 then (p + 1) ^ (N₀ + 10) else 1 with hCdef
  refine kmult_of_le_pow (∏ p ∈ range (P + 7), C p) K fun q hq G _ _ π hπ E hE0 hnew hE => ?_
  have hw : ∀ p, ∃ (D : Subgroup (gen Ω)) (m : ℕ), p ∈ q.primeFactors →
      D ≤ loc M.ker q p ∧ p ^ q.factorization p ≤ C p * m ^ K ∧
        ∀ F, Acts J q p F → Wit (J q) F D m := fun p => by
    by_cases hp : p ∈ q.primeFactors
    swap; · exact ⟨⊥, 1, fun h => absurd h hp⟩
    have hpr := (prime_of_mem_pf hq hp).1
    have hC : 0 < C p := by
      simp only [hCdef]; split_ifs
      all_goals positivity
    by_cases hn : N₀ + 10 ≤ q.factorization p
    · refine ⟨_, _, fun _ => ⟨inf_le_left, ?_, hdeep q hq p hp (by omega)⟩⟩
      refine le_trans ?_ (Nat.le_mul_of_pos_left _ hC)
      rw [← pow_mul]
      refine Nat.pow_le_pow_right hpr.pos ?_
      have : q.factorization p ≤ q.factorization p / 10 * 20 := by omega
      exact this.trans (Nat.mul_le_mul_left _ (by omega))
    by_cases hP : P + 6 < p
    · obtain ⟨D, m, hD, hm, hw⟩ := hsh q hq p hp (by omega)
      refine ⟨D, m, fun _ => ⟨hD, ?_, hw⟩⟩
      refine le_trans ?_ (Nat.le_mul_of_pos_left _ hC)
      calc p ^ q.factorization p ≤ (m ^ 3) ^ q.factorization p :=
            Nat.pow_le_pow_left (le_pow_three (by omega) hm) _
        _ = m ^ (3 * q.factorization p) := (pow_mul _ _ _).symm
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
    · refine ⟨⊥, 1, fun _ => ⟨bot_le, ?_, fun _ _ => Or.inl le_rfl⟩⟩
      simp only [hCdef, ite_eq_left (not_lt.1 hP), one_pow, mul_one]
      exact (Nat.pow_le_pow_right hpr.pos (by omega)).trans (Nat.pow_le_pow_left p.le_succ _)
  choose D m hw using hw
  have h1 := prod_le_finrank_of_wit hF hq D m
    (fun i hi j hj hij _ hg _ hh => comm_loc₂ hL hq hi hj hij ((hw i hi).1 hg) ((hw j hj).1 hh))
    (fun i hi => (hw i hi).2.2) hπ hE0 hnew hE
  have h2 : ∏ p ∈ q.primeFactors, C p ≤ ∏ p ∈ range (P + 7), C p := by
    rw [← prod_filter_of_ne (p := fun p => p ≤ P + 6) fun p _ h => by
      by_contra h'; exact h (ite_eq_right h')]
    refine prod_le_prod_of_subset_of_one_le (fun p hp => mem_range.2
      (Nat.lt_succ_of_le (mem_filter.1 hp).2)) fun p hp _ => ?_
    simp only [hCdef, ite_eq_left (Nat.le_of_lt_succ (mem_range.1 hp))]
    exact Nat.one_le_pow _ _ p.succ_pos
  calc q = ∏ p ∈ q.primeFactors, p ^ q.factorization p :=
        (Nat.prod_factorization_pow_eq_self hq.1.ne').symm
    _ ≤ ∏ p ∈ q.primeFactors, C p * m p ^ K := prod_le_prod fun p hp => (hw p hp).2.1
    _ = (∏ p ∈ q.primeFactors, C p) * (∏ p ∈ q.primeFactors, m p) ^ K := by
        rw [prod_mul_distrib, prod_pow]
    _ ≤ _ := Nat.mul_le_mul h2 (Nat.pow_le_pow_left h1 _)

end

end StrongApprox.Mu

namespace StrongApprox

/-- The multiplicity bound. -/
theorem mult : Shared.MultC := fun _ _ _ _ _ _ _ hL =>
  Mu.mult_of (Calculus.openness strong layers) hL

end StrongApprox
