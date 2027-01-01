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

public import OddDegreeKernel.Sieve.Fam
public import OddDegreeKernel.Sieve.Grid
import all OddDegreeKernel.Sieve.Fam

/-! A box of members of the family inside the region. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace CountPart.Sv

open Polynomial Finset Inputs Filter

noncomputable section

variable (n N : ℕ)

/-- The step in the coefficient of `x^(j+1)`. -/
def stp (j : ℕ) : ℤ := (N : ℤ) ^ (n - j) * rad N

/-- The center of the coefficient of `x^(j+1)`. -/
def ctr (X : ℝ) (j : ℕ) : ℝ := (hPoly n).coeff (j + 1) * X ^ (n - (j + 1))

/-- The coefficient of `x^(j+1)`. -/
def cf (c : ℕ → ℤ) (j : ℕ) : ℤ := (fPoly N (gOf n N c)).coeff (j + 1)

/-- The shift bringing the coefficient near its center. -/
def shift (X : ℝ) (c : ℕ → ℤ) (j : ℕ) : ℤ := ⌈(ctr n X j - cf n N c j) / stp n N j⌉

/-- Coordinates with the top `k` filled in. -/
def fill (c₀ : ℕ → ℤ) (X : ℝ) (v : ℕ → ℕ) : ℕ → ℕ → ℤ
  | 0 => c₀
  | k + 1 => Function.update (fill c₀ X v k) (n - 2 - k)
      (fill c₀ X v k (n - 2 - k) + rad N * (shift n N X (fill c₀ X v k) (n - 2 - k) +
        v (n - 2 - k)))

/-- The side lengths. -/
def side (η X : ℝ) (j : ℕ) : ℕ := ⌊η * X ^ (n - (j + 1)) / stp n N j⌋₊

variable {n N}

theorem stp_pos (hN : N ≠ 0) (j : ℕ) : 0 < stp n N j := by
  have := rad_pos N; have := Nat.pos_of_ne_zero hN; unfold stp; positivity

theorem fill_dvd (c₀ : ℕ → ℤ) (X : ℝ) (v : ℕ → ℕ) (k j : ℕ) :
    (rad N : ℤ) ∣ fill n N c₀ X v k j - c₀ j := by
  induction k with
  | zero => simp [fill]
  | succ k ih =>
    rw [fill]
    by_cases e : j = n - 2 - k
    · subst e; rw [Function.update_self, add_sub_right_comm]
      exact dvd_add ih (dvd_mul_right _ _)
    · rwa [Function.update_of_ne e]

theorem fill_low (hn : 2 ≤ n) (c₀ : ℕ → ℤ) (X : ℝ) (v : ℕ → ℕ) {k l j : ℕ} (hkl : k ≤ l)
    (hl : l ≤ n - 1) (hj : n - 1 - k ≤ j) : fill n N c₀ X v l j = fill n N c₀ X v k j := by
  induction l, hkl using Nat.le_induction with
  | base => rfl
  | succ l hkl ih => rw [fill, Function.update_of_ne (by omega), ih (by omega)]

theorem fill_congr (hn : 2 ≤ n) (c₀ : ℕ → ℤ) (X : ℝ) {v w : ℕ → ℕ} {k : ℕ} (hk : k ≤ n - 1)
    (h : ∀ i, n - 1 - k ≤ i → i < n - 1 → v i = w i) :
    fill n N c₀ X v k = fill n N c₀ X w k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [fill, fill, ih (by omega) fun i a b => h i (by omega) b, h (n - 2 - k) (by omega) (by omega)]

theorem cf_fill (hn : 2 ≤ n) (c₀ : ℕ → ℤ) (X : ℝ) (v : ℕ → ℕ) {j : ℕ} (hj : j < n - 1) :
    cf n N (fill n N c₀ X v (n - 1)) j =
      cf n N (fill n N c₀ X v (n - 2 - j)) j +
        stp n N j * (shift n N X (fill n N c₀ X v (n - 2 - j)) j + v j) := by
  rw [cf, coeff_congr (c' := fill n N c₀ X v (n - 2 - j + 1)) (by omega) N fun i hi _ =>
    fill_low hn c₀ X v (by omega) le_rfl (by omega)]
  rw [fill, show n - 2 - (n - 2 - j) = j by omega, fPoly_update (by omega) N _ hj, coeff_add,
    coeff_C_mul, bump_coeff, cf, stp]
  ring

/-- The grid of the family. -/
def grid (hn : 2 ≤ n) (N : ℕ) (c₀ : ℕ → ℤ) (η X : ℝ) : Grid (n - 1) where
  I := side n N η X
  val v := cf n N (fill n N c₀ X v (n - 1))
  step := stp n N
  dep v w j hj h := by
    rw [cf, cf]; exact coeff_congr (by omega) N fun i hi him => by
      rw [fill_low hn c₀ X v (k := n - 1 - j) (by omega) le_rfl (by omega),
        fill_low hn c₀ X w (k := n - 1 - j) (by omega) le_rfl (by omega),
        fill_congr hn c₀ X (w := w) (by omega) fun i a b => h i (by omega) b]
  lin v w j hj h := by
    rw [cf_fill hn c₀ X v hj, cf_fill hn c₀ X w hj,
      fill_congr hn c₀ X (w := w) (k := n - 2 - j) (by omega) fun i a b => h i (by omega) b]
    ring

theorem inRegion_fill (hn : Deg n) (hN : N ≠ 0) (c₀ : ℕ → ℤ) {η X : ℝ} (hη : 0 ≤ η)
    (hX : 0 ≤ X) {v : ℕ → ℕ} (hv : v ∈ ibox (n - 1) (side n N η X)) :
    InRegion n η X (fPoly N (gOf n N (fill n N c₀ X v (n - 1)))) := by
  obtain ⟨hm, hd⟩ := gOf_spec hn.1.pos N (fill n N c₀ X v (n - 1))
  refine ⟨fPoly_monic N hm, (fPoly_deg N _).trans hd, fPoly_gOf_zero hn.1 N _, fun i hi hin => ?_⟩
  have h2 : 2 ≤ n := by have := hn.2; omega
  obtain ⟨j, e, rfl⟩ : ∃ j, n - i = j + 1 ∧ i = n - (j + 1) := ⟨n - i - 1, by omega, by omega⟩
  rw [e]
  have hj : j < n - 1 := by omega
  have hs : (0 : ℝ) < stp n N j := by exact_mod_cast stp_pos (n := n) hN j
  change |((cf n N _ j : ℤ) : ℝ) - ctr n X j| ≤ _
  rw [cf_fill h2 c₀ X v hj]
  set c := fill n N c₀ X v (n - 2 - j)
  have a1 := Int.le_ceil ((ctr n X j - cf n N c j) / stp n N j)
  have a2 := Int.ceil_lt_add_one ((ctr n X j - cf n N c j) / stp n N j)
  rw [div_le_iff₀ hs] at a1
  rw [← sub_lt_iff_lt_add, lt_div_iff₀ hs] at a2
  have hvj : (v j : ℝ) + 1 ≤ side n N η X j := by exact_mod_cast (mem_ibox.1 hv).1 j hj
  have hside : (side n N η X j : ℝ) ≤ η * X ^ (n - (j + 1)) / stp n N j :=
    Nat.floor_le (by positivity)
  rw [le_div_iff₀ hs] at hside
  have b1 : ((v j : ℝ) + 1) * stp n N j ≤ side n N η X j * stp n N j := by gcongr
  have b0 : (0 : ℝ) ≤ v j * stp n N j := by positivity
  unfold shift
  push_cast
  rw [abs_le]; constructor <;> linarith

theorem sum_exps (n : ℕ) (hn : Odd n) (h1 : 1 ≤ n) :
    ∑ j ∈ range (n - 1), (n - (j + 1)) = pairs n ∧
      ∑ j ∈ range (n - 1), (n - j) = pairs n + n - 1 := by
  obtain ⟨r, rfl⟩ := hn
  have hp : pairs (2 * r + 1) = (2 * r + 1) * r := by
    unfold pairs
    rw [Nat.add_sub_cancel, mul_left_comm, Nat.mul_div_cancel_left _ two_pos]
  have key : ∀ m : ℕ, 2 * ∑ j ∈ range m, (m - j) = m * (m + 1) := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ']
      simp only [Nat.add_sub_add_right, Nat.sub_zero]
      nlinarith
  have e1 : ∑ j ∈ range (2 * r + 1 - 1), (2 * r + 1 - (j + 1)) = (2 * r + 1) * r := by
    have := key (2 * r)
    simp only [Nat.add_sub_cancel, Nat.add_sub_add_right]
    nlinarith
  refine ⟨e1.trans hp.symm, ?_⟩
  rw [sum_congr rfl (g := fun j => 2 * r + 1 - (j + 1) + 1) fun j hj => by
    have := mem_range.1 hj; omega, sum_add_distrib, e1, hp]
  simp; omega

/-- The size of the box. -/
theorem side_spec (hn : Deg n) (hN : N ≠ 0) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ X in atTop, (∀ j < n - 1, η / (2 * stp n N j) * X ^ (n - (j + 1)) ≤ side n N η X j ∧
      1 ≤ side n N η X j) ∧
      (η / 2) ^ (n - 1) * X ^ pairs n *
        (1 / ((N : ℝ) ^ (pairs n + n - 1) * ((rad N : ℕ) : ℝ) ^ (n - 1))) ≤
        ∏ j ∈ range (n - 1), (side n N η X j : ℝ) := by
  have hs : ∀ j, (0 : ℝ) < stp n N j := fun j => by exact_mod_cast stp_pos (n := n) hN j
  have hev : ∀ᶠ X in atTop, ∀ j ∈ range (n - 1), 2 ≤ η * X ^ (n - (j + 1)) / stp n N j := by
    rw [eventually_all_finset]
    intro j hj
    have hj := mem_range.1 hj
    have : Tendsto (fun X : ℝ => η * X ^ (n - (j + 1)) / stp n N j) atTop atTop :=
      ((tendsto_pow_atTop (by omega)).const_mul_atTop hη).atTop_div_const (hs j)
    exact this.eventually_ge_atTop 2
  filter_upwards [hev] with X hX
  have H : ∀ j < n - 1, η / (2 * stp n N j) * X ^ (n - (j + 1)) ≤ side n N η X j ∧
      1 ≤ side n N η X j := fun j hj => by
    have h2 := hX j (mem_range.2 hj)
    have h3 := Nat.lt_floor_add_one (η * X ^ (n - (j + 1)) / stp n N j)
    refine ⟨?_, Nat.le_floor (by push_cast; linarith)⟩
    rw [show η / (2 * stp n N j) * X ^ (n - (j + 1)) = η * X ^ (n - (j + 1)) / stp n N j / 2 by
      ring, side]
    linarith
  refine ⟨H, ?_⟩
  obtain ⟨e1, e2⟩ := sum_exps n hn.1 hn.1.pos
  calc _ = ∏ j ∈ range (n - 1), η / (2 * stp n N j) * X ^ (n - (j + 1)) := by
        simp only [stp]; push_cast
        simp only [prod_mul_distrib, prod_div_distrib, prod_const, card_range,
          prod_pow_eq_pow_sum, e1, e2, div_pow]
        ring
    _ ≤ _ := prod_le_prod₀ (fun j hj => ?_) fun j hj => (H j (mem_range.1 hj)).1
  have := hX j hj
  have := hs j
  rw [show η / (2 * stp n N j) * X ^ (n - (j + 1)) = η * X ^ (n - (j + 1)) / stp n N j / 2 by
      ring]
  linarith

end

end CountPart.Sv
