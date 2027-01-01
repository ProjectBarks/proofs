/-
Original code: Peter W. Murphy, The Boundaries of Class (2026),
https://github.com/DrMurphyIsIn/boundaries-of-class, commit d7d82c36, Apache License 2.0.
Copyright 2026 Brandon Barker (modifications).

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

-- Adapted from github.com/DrMurphyIsIn/boundaries-of-class (commit d7d82c36, Apache-2.0), file ELEM/Nonvanishing/Hermite.lean.
-- Changes: module and namespace names, linter options.
-- Trimmed to the generic part; `two_mul_sum_rows` is added.
-- This file was also given a `module` header and its declarations were made public.

public import OddDegreeKernel.Prelude

/-! # Hermite interpolation for the nonvanishing step -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace CountPart.Zeta.Det

open Polynomial

/-- Vanishing of the derivatives of orders `0, …, J - 1` at `t` gives root multiplicity at
least `J`, when `1, …, J - 1` are nonzero in `K`. -/
theorem le_rootMultiplicity_of_iterate_derivative {K : Type*} [Field K] {G : K[X]}
    (hG : G ≠ 0) {t : K} {J : ℕ} (hJ : ∀ m, m < J → m ≠ 0 → (m : K) ≠ 0)
    (hvan : ∀ k < J, (derivative^[k] G).eval t = 0) : J ≤ G.rootMultiplicity t := by
  rcases J with _ | n
  · exact Nat.zero_le _
  · refine Nat.succ_le_of_lt
      (lt_rootMultiplicity_of_isRoot_iterate_derivative_of_mem_nonZeroDivisors' hG
        (fun m hm => hvan m (Nat.lt_succ_of_le hm)) ?_)
    intro m hm hm0
    exact mem_nonZeroDivisors_of_ne_zero (hJ m (Nat.lt_succ_of_le hm) hm0)

/-- The root count: order-`J` vanishing at the points of `Z` forces `natDegree ≥ #Z * J`. -/
theorem card_mul_le_natDegree_of_iterate_derivative {K : Type*} [Field K] {G : K[X]}
    (hG : G ≠ 0) (Z : Finset K) {J : ℕ} (hJ : ∀ m, m < J → m ≠ 0 → (m : K) ≠ 0)
    (hvan : ∀ z ∈ Z, ∀ k < J, (derivative^[k] G).eval z = 0) :
    Z.card * J ≤ G.natDegree := by
  classical
  have hle : J • Z.val ≤ G.roots := by
    rw [Multiset.le_iff_count]
    intro a
    rw [Multiset.count_nsmul, count_roots]
    by_cases ha : a ∈ Z
    · rw [Multiset.count_eq_one_of_mem Z.nodup ha, mul_one]
      exact le_rootMultiplicity_of_iterate_derivative hG hJ (hvan a ha)
    · rw [Multiset.count_eq_zero_of_notMem ha, mul_zero]
      exact Nat.zero_le _
  calc Z.card * J = Multiset.card (J • Z.val) := by
        rw [Multiset.card_nsmul, mul_comm]; rfl
    _ ≤ Multiset.card G.roots := Multiset.card_le_card hle
    _ ≤ G.natDegree := card_roots' G

/-- The derivative matrix over a ring `K`: rows `(r, s)`, columns `(i, k)` with `i` a node,
entry `(r)_k x_i^(r-k) w_i^s`. -/
def derivMatrix {K : Type*} [CommRing K] {ι : Type*} (R S J : ℕ) (x w : ι → K) :
    Matrix (Fin R × Fin S) (ι × Fin J) K :=
  fun p c => (((p.1 : ℕ).descFactorial c.2 : ℕ) : K) * x c.1 ^ ((p.1 : ℕ) - c.2)
    * w c.1 ^ (p.2 : ℕ)

open Finset in
theorem two_mul_sum_rows (R S : ℕ) :
    2 * ∑ i : Fin R × Fin S, ((i.1 : ℕ) + (i.2 : ℕ)) ≤ R * S * (R + S) := by
  have hR := sum_range_id_mul_two R
  have hS := sum_range_id_mul_two S
  have e : ∑ i : Fin R × Fin S, ((i.1 : ℕ) + (i.2 : ℕ)) =
      S * ∑ i ∈ range R, i + R * ∑ i ∈ range S, i := by
    rw [Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range (fun i => i) R,
      ← Fin.sum_univ_eq_sum_range (fun i => i) S]
    simp [sum_add_distrib, mul_sum]
  rw [e]
  calc 2 * (S * ∑ i ∈ range R, i + R * ∑ i ∈ range S, i)
      = S * ((∑ i ∈ range R, i) * 2) + R * ((∑ i ∈ range S, i) * 2) := by ring
    _ = S * (R * (R - 1)) + R * (S * (S - 1)) := by rw [hR, hS]
    _ ≤ S * (R * R) + R * (S * S) := by gcongr <;> omega
    _ = _ := by ring

end CountPart.Zeta.Det
