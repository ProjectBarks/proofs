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

public import GapLabelling.Arith.CobExpand

@[expose] public section

section
/-!
# The odd class vanishes

`alt g` is an alternating tensor of weights on triples of source vectors of family `g + 1`.
In the weighted sum of the relations `rel g r s t` over `r < s < t` the classes `sym` cancel
and the total charge is odd.
-/

noncomputable section

namespace GapLabelling.Arith.CobAlg

open GapLabelling.Shared Finset

/-- Weights of the cycle, as an alternating tensor. The relation `rel g r s t` has weight
`alt g r t s`. -/
def alt : Fin 7 → Fin 6 → Fin 6 → Fin 6 → ℤ :=
![  ![![![0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 23, -22, 7],
      ![0, 0, 0, 3, 33, -17],
      ![0, -23, -3, 0, 4, -13],
      ![0, 22, -33, -4, 0, 5],
      ![0, -7, 17, 13, -5, 0]],
    ![![0, 0, 0, -23, 22, -7],
      ![0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 26, -14, 8],
      ![23, 0, -26, 0, -31, 18],
      ![-22, 0, 14, 31, 0, -1],
      ![7, 0, -8, -18, 1, 0]],
    ![![0, 0, 0, -3, -33, 17],
      ![0, 0, 0, -26, 14, -8],
      ![0, 0, 0, 0, 0, 0],
      ![3, 26, 0, 0, 13, -2],
      ![33, -14, 0, -13, 0, 16],
      ![-17, 8, 0, 2, -16, 0]],
    ![![0, 23, 3, 0, -4, 13],
      ![-23, 0, 26, 0, 31, -18],
      ![-3, -26, 0, 0, -13, 2],
      ![0, 0, 0, 0, 0, 0],
      ![4, -31, 13, 0, 0, 0],
      ![-13, 18, -2, 0, 0, 0]],
    ![![0, -22, 33, 4, 0, -5],
      ![22, 0, -14, -31, 0, 1],
      ![-33, 14, 0, 13, 0, -16],
      ![-4, 31, -13, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0],
      ![5, -1, 16, 0, 0, 0]],
    ![![0, 7, -17, -13, 5, 0],
      ![-7, 0, 8, 18, -1, 0],
      ![17, -8, 0, -2, 16, 0],
      ![13, -18, 2, 0, 0, 0],
      ![-5, 1, -16, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0]]],
  ![![![0, 0, 0, 0, 0, 0],
      ![0, 0, 0, -4, 24, -17],
      ![0, 0, 0, -2, -13, 14],
      ![0, 4, 2, 0, -13, -3],
      ![0, -24, 13, 13, 0, -3],
      ![0, 17, -14, 3, 3, 0]],
    ![![0, 0, 0, 4, -24, 17],
      ![0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 4, 22, -12],
      ![-4, 0, -4, 0, -3, 3],
      ![24, 0, -22, 3, 0, 2],
      ![-17, 0, 12, -3, -2, 0]],
    ![![0, 0, 0, 2, 13, -14],
      ![0, 0, 0, -4, -22, 12],
      ![0, 0, 0, 0, 0, 0],
      ![-2, 4, 0, 0, 6, -8],
      ![-13, 22, 0, -6, 0, -8],
      ![14, -12, 0, 8, 8, 0]],
    ![![0, -4, -2, 0, 13, 3],
      ![4, 0, 4, 0, 3, -3],
      ![2, -4, 0, 0, -6, 8],
      ![0, 0, 0, 0, 0, 0],
      ![-13, -3, 6, 0, 0, 0],
      ![-3, 3, -8, 0, 0, 0]],
    ![![0, 24, -13, -13, 0, 3],
      ![-24, 0, 22, -3, 0, -2],
      ![13, -22, 0, 6, 0, 8],
      ![13, 3, -6, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0],
      ![-3, 2, -8, 0, 0, 0]],
    ![![0, -17, 14, -3, -3, 0],
      ![17, 0, -12, 3, 2, 0],
      ![-14, 12, 0, -8, -8, 0],
      ![3, -3, 8, 0, 0, 0],
      ![3, -2, 8, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0]]],
  ![![![0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 33, -21, -10],
      ![0, 0, 0, -55, -9, 40],
      ![0, -33, 55, 0, 18, -10],
      ![0, 21, 9, -18, 0, 1],
      ![0, 10, -40, 10, -1, 0]],
    ![![0, 0, 0, -33, 21, 10],
      ![0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 1, 8, 6],
      ![33, 0, -1, 0, 10, -8],
      ![-21, 0, -8, -10, 0, -7],
      ![-10, 0, -6, 8, 7, 0]],
    ![![0, 0, 0, 55, 9, -40],
      ![0, 0, 0, -1, -8, -6],
      ![0, 0, 0, 0, 0, 0],
      ![-55, 1, 0, 0, -9, 10],
      ![-9, 8, 0, 9, 0, -10],
      ![40, 6, 0, -10, 10, 0]],
    ![![0, 33, -55, 0, -18, 10],
      ![-33, 0, 1, 0, -10, 8],
      ![55, -1, 0, 0, 9, -10],
      ![0, 0, 0, 0, 0, 0],
      ![18, 10, -9, 0, 0, 0],
      ![-10, -8, 10, 0, 0, 0]],
    ![![0, -21, -9, 18, 0, -1],
      ![21, 0, 8, 10, 0, 7],
      ![9, -8, 0, -9, 0, 10],
      ![-18, -10, 9, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0],
      ![1, -7, -10, 0, 0, 0]],
    ![![0, -10, 40, -10, 1, 0],
      ![10, 0, 6, -8, -7, 0],
      ![-40, -6, 0, 10, -10, 0],
      ![10, 8, -10, 0, 0, 0],
      ![-1, 7, 10, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0]]],
  ![![![0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 24, 35, -28],
      ![0, 0, 0, 10, -31, 7],
      ![0, -24, -10, 0, 21, 28],
      ![0, -35, 31, -21, 0, 11],
      ![0, 28, -7, -28, -11, 0]],
    ![![0, 0, 0, -24, -35, 28],
      ![0, 0, 0, 0, 0, 0],
      ![0, 0, 0, -3, -20, -18],
      ![24, 0, 3, 0, 17, -8],
      ![35, 0, 20, -17, 0, 6],
      ![-28, 0, 18, 8, -6, 0]],
    ![![0, 0, 0, -10, 31, -7],
      ![0, 0, 0, 3, 20, 18],
      ![0, 0, 0, 0, 0, 0],
      ![10, -3, 0, 0, -19, 16],
      ![-31, -20, 0, 19, 0, 27],
      ![7, -18, 0, -16, -27, 0]],
    ![![0, 24, 10, 0, -21, -28],
      ![-24, 0, -3, 0, -17, 8],
      ![-10, 3, 0, 0, 19, -16],
      ![0, 0, 0, 0, 0, 0],
      ![21, 17, -19, 0, 0, 0],
      ![28, -8, 16, 0, 0, 0]],
    ![![0, 35, -31, 21, 0, -11],
      ![-35, 0, -20, 17, 0, -6],
      ![31, 20, 0, -19, 0, -27],
      ![-21, -17, 19, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0],
      ![11, 6, 27, 0, 0, 0]],
    ![![0, -28, 7, 28, 11, 0],
      ![28, 0, -18, -8, 6, 0],
      ![-7, 18, 0, 16, 27, 0],
      ![-28, 8, -16, 0, 0, 0],
      ![-11, -6, -27, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0]]],
  ![![![0, 0, 0, 0, 0, 0],
      ![0, 0, 0, -14, -7, 13],
      ![0, 0, 0, 18, 41, -4],
      ![0, 14, -18, 0, -17, -9],
      ![0, 7, -41, 17, 0, -3],
      ![0, -13, 4, 9, 3, 0]],
    ![![0, 0, 0, 14, 7, -13],
      ![0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 28, 38, 21],
      ![-14, 0, -28, 0, -5, 2],
      ![-7, 0, -38, 5, 0, -18],
      ![13, 0, -21, -2, 18, 0]],
    ![![0, 0, 0, -18, -41, 4],
      ![0, 0, 0, -28, -38, -21],
      ![0, 0, 0, 0, 0, 0],
      ![18, 28, 0, 0, 5, -32],
      ![41, 38, 0, -5, 0, -36],
      ![-4, 21, 0, 32, 36, 0]],
    ![![0, -14, 18, 0, 17, 9],
      ![14, 0, 28, 0, 5, -2],
      ![-18, -28, 0, 0, -5, 32],
      ![0, 0, 0, 0, 0, 0],
      ![-17, -5, 5, 0, 0, 0],
      ![-9, 2, -32, 0, 0, 0]],
    ![![0, -7, 41, -17, 0, 3],
      ![7, 0, 38, -5, 0, 18],
      ![-41, -38, 0, 5, 0, 36],
      ![17, 5, -5, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0],
      ![-3, -18, -36, 0, 0, 0]],
    ![![0, 13, -4, -9, -3, 0],
      ![-13, 0, 21, 2, -18, 0],
      ![4, -21, 0, -32, -36, 0],
      ![9, -2, 32, 0, 0, 0],
      ![3, 18, 36, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0]]],
  ![![![0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 15, -32, 20],
      ![0, 0, 0, 28, 15, -37],
      ![0, -15, -28, 0, -7, -7],
      ![0, 32, -15, 7, 0, 8],
      ![0, -20, 37, 7, -8, 0]],
    ![![0, 0, 0, -15, 32, -20],
      ![0, 0, 0, 0, 0, 0],
      ![0, 0, 0, -5, -57, 23],
      ![15, 0, 5, 0, -15, 19],
      ![-32, 0, 57, 15, 0, 6],
      ![20, 0, -23, -19, -6, 0]],
    ![![0, 0, 0, -28, -15, 37],
      ![0, 0, 0, 5, 57, -23],
      ![0, 0, 0, 0, 0, 0],
      ![28, -5, 0, 0, 11, -9],
      ![15, -57, 0, -11, 0, -1],
      ![-37, 23, 0, 9, 1, 0]],
    ![![0, 15, 28, 0, 7, 7],
      ![-15, 0, -5, 0, 15, -19],
      ![-28, 5, 0, 0, -11, 9],
      ![0, 0, 0, 0, 0, 0],
      ![-7, -15, 11, 0, 0, 0],
      ![-7, 19, -9, 0, 0, 0]],
    ![![0, -32, 15, -7, 0, -8],
      ![32, 0, -57, -15, 0, -6],
      ![-15, 57, 0, 11, 0, 1],
      ![7, 15, -11, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0],
      ![8, 6, -1, 0, 0, 0]],
    ![![0, 20, -37, -7, 8, 0],
      ![-20, 0, 23, 19, 6, 0],
      ![37, -23, 0, -9, -1, 0],
      ![7, -19, 9, 0, 0, 0],
      ![-8, -6, 1, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0]]],
  ![![![0, 0, 0, 0, 0, 0],
      ![0, 0, 0, -74, 23, 20],
      ![0, 0, 0, 28, -10, -26],
      ![0, 74, -28, 0, -46, 25],
      ![0, -23, 10, 46, 0, -11],
      ![0, -20, 26, -25, 11, 0]],
    ![![0, 0, 0, 74, -23, -20],
      ![0, 0, 0, 0, 0, 0],
      ![0, 0, 0, -30, 18, -21],
      ![-74, 0, 30, 0, 21, 4],
      ![23, 0, -18, -21, 0, 32],
      ![20, 0, 21, -4, -32, 0]],
    ![![0, 0, 0, -28, 10, 26],
      ![0, 0, 0, 30, -18, 21],
      ![0, 0, 0, 0, 0, 0],
      ![28, -30, 0, 0, 15, -3],
      ![-10, 18, 0, -15, 0, 1],
      ![-26, -21, 0, 3, -1, 0]],
    ![![0, -74, 28, 0, 46, -25],
      ![74, 0, -30, 0, -21, -4],
      ![-28, 30, 0, 0, -15, 3],
      ![0, 0, 0, 0, 0, 0],
      ![-46, 21, 15, 0, 0, 0],
      ![25, 4, -3, 0, 0, 0]],
    ![![0, 23, -10, -46, 0, 11],
      ![-23, 0, 18, 21, 0, -32],
      ![10, -18, 0, 15, 0, -1],
      ![46, -21, -15, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0],
      ![-11, 32, 1, 0, 0, 0]],
    ![![0, 20, -26, 25, -11, 0],
      ![-20, 0, -21, 4, 32, 0],
      ![26, 21, 0, -3, 1, 0],
      ![-25, -4, 3, 0, 0, 0],
      ![11, -32, -1, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0]]]]

/-- Weight of `rel g r s t`, supported on `r < s < t`. -/
def wt (g : Fin 7) (r s t : Fin 6) : ℤ := if r < s ∧ s < t then alt g r t s else 0

/-- Unrolled sums for kernel evaluation. -/
def s6 (F : Fin 6 → ℤ) : ℤ := F 0 + F 1 + F 2 + F 3 + F 4 + F 5
def s7 (F : Fin 7 → ℤ) : ℤ := F 0 + F 1 + F 2 + F 3 + F 4 + F 5 + F 6

lemma s6_eq (F : Fin 6 → ℤ) : s6 F = ∑ i, F i := by simp [s6, Fin.sum_univ_six]
lemma s7_eq (F : Fin 7 → ℤ) : s7 F = ∑ i, F i := by simp [s7, Fin.sum_univ_seven]

/-- Cyclic extension of `wt`. -/
def cw (g : Fin 7) (p q z : Fin 6) : ℤ := wt g p z q + wt g z q p + wt g q p z

set_option maxRecDepth 100000 in
lemma cw_sub : ∀ g p q z, cw g p q z - cw g p z q = alt g p q z := by decide +kernel

/-- Contraction of a tensor with the coordinates. -/
def con (g : Fin 7) (W : Fin 6 → Fin 6 → Fin 6 → ℤ) (h : Bool) (o i j : Fin 6) : ℤ :=
  ∑ p, ∑ q, ∑ z, W p q z * (co g p (h, o) * (co g q (!h, i) * co g z (!h, j)))

/-- `con g (alt g)` in factored form. -/
def conF (g : Fin 7) (h : Bool) (o i j : Fin 6) : ℤ :=
  if h then s6 fun p => hi g p o * alt g p i j
  else s6 fun q => hi g q i * s6 fun z => alt g o q z * hi g z j

lemma sum_delta (o : Fin 6) (F : Fin 6 → Fin 6 → Fin 6 → ℤ) :
    ∑ p, ∑ q, ∑ z, (if o = p then (1 : ℤ) else 0) * F p q z = ∑ q, ∑ z, F o q z := by simp

lemma conF_eq (g : Fin 7) (h : Bool) (o i j : Fin 6) : conF g h o i j = con g (alt g) h o i j := by
  cases h
  · simp only [conF, con, s6_eq, Bool.false_eq_true, ite_false, Bool.not_false, co_false,
      co_true, mul_sum]
    rw [← sum_delta o fun p q z => hi g q i * (alt g p q z * hi g z j)]
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => sum_congr rfl fun z _ => by ring
  · simp [conF, con, s6_eq, mul_comm]

/-- Total coefficient of `sym C h o i j`. -/
def total (h : Bool) (o i j : Fin 6) : ℤ := s7 fun g => conF g h o i j

set_option maxRecDepth 100000 in
lemma total_false : ∀ o i j : Fin 6, i < j → total false o i j = 0 := by decide +kernel

set_option maxRecDepth 100000 in
lemma total_true : ∀ o i j : Fin 6, i < j → total true o i j = 0 := by decide +kernel

/-- Total charge. -/
def totalChi : ℤ :=
  s7 fun g => s6 fun r => s6 fun s => s6 fun t =>
    if wt g r s t = 0 then 0 else wt g r s t * chi (co g r) (co g s) (co g t)

set_option maxRecDepth 100000 in
lemma totalChi_odd : totalChi % 2 = 1 := by decide +kernel

/-! ### Reindexing -/

/-- `∑ a b c, F a b c = ∑ b c a, F a b c`. -/
lemma sum_rot (F : Fin 6 → Fin 6 → Fin 6 → ℤ) :
    ∑ a, ∑ b, ∑ c, F a b c = ∑ b, ∑ c, ∑ a, F a b c := by
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_comm

lemma sum_swap23 (F : Fin 6 → Fin 6 → Fin 6 → ℤ) :
    ∑ a, ∑ b, ∑ c, F a b c = ∑ a, ∑ c, ∑ b, F a b c := sum_congr rfl fun _ _ => sum_comm

lemma sum3_congr {F G : Fin 6 → Fin 6 → Fin 6 → ℤ} (h : ∀ a b c, F a b c = G a b c) :
    ∑ a, ∑ b, ∑ c, F a b c = ∑ a, ∑ b, ∑ c, G a b c := by simp only [h]

lemma con_cw (g : Fin 7) (h : Bool) (o i j : Fin 6) :
    ∑ r, ∑ s, ∑ t, wt g r s t * coef (co g r) (co g s) (co g t) h o i j =
      con g (cw g) h o i j := by
  simp only [coef, con, cw, mul_add, add_mul, sum_add_distrib]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · exact sum_swap23 _
  · exact (sum_swap23 _).trans ((sum_rot _).trans (sum3_congr fun _ _ _ => by ring))
  · exact (sum_rot _).trans ((sum_swap23 _).trans (sum3_congr fun _ _ _ => by ring))

lemma con_cw_sub (g : Fin 7) (h : Bool) (o i j : Fin 6) :
    con g (cw g) h o i j - con g (cw g) h o j i = conF g h o i j := by
  rw [conF_eq, con, con, con]
  conv_lhs => rhs; rw [sum_swap23]
  simp only [← sum_sub_distrib, ← cw_sub]
  exact sum3_congr fun _ _ _ => by ring

lemma sum_antisymm {Q : Type*} [AddCommGroup Q] (X : Fin 6 → Fin 6 → ℤ)
    (G : Fin 6 → Fin 6 → Q) (hG : ∀ i j, G j i = -G i j) (h0 : ∀ i, G i i = 0)
    (hX : ∀ i j, i < j → X i j - X j i = 0) : ∑ i, ∑ j, X i j • G i j = 0 := by
  have e : ∀ i j, X i j • G i j =
      (if i < j then X i j • G i j else 0) + (if j < i then X i j • G i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.not_gt]
    · simp [h0]
    · simp [h, h.not_gt]
  rw [sum_congr rfl fun i _ => sum_congr rfl fun j _ => e i j]
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun i j => if j < i then X i j • G i j else 0), ← sum_add_distrib]
  refine sum_eq_zero fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_eq_zero fun j _ => ?_
  split_ifs with h
  · rw [hG i j, smul_neg, ← sub_eq_add_neg, ← sub_smul, hX i j h, zero_smul]
  · simp

/-- Move a triple sum inside four others. -/
lemma sum_in {Q : Type*} [AddCommMonoid Q] (F : Fin 6 → Fin 6 → Fin 6 → Bool → Fin 6 → Fin 6 →
    Fin 6 → Q) :
    ∑ r, ∑ s, ∑ t, ∑ h, ∑ o, ∑ i, ∑ j, F r s t h o i j =
      ∑ h, ∑ o, ∑ i, ∑ j, ∑ r, ∑ s, ∑ t, F r s t h o i j := by
  have := sum_comm (s := (univ : Finset (Fin 6 × Fin 6 × Fin 6)))
    (t := (univ : Finset (Bool × Fin 6 × Fin 6 × Fin 6)))
    (f := fun a b => F a.1 a.2.1 a.2.2 b.1 b.2.1 b.2.2.1 b.2.2.2)
  simpa only [Fintype.sum_prod_type] using this

lemma sum_in' {Q : Type*} [AddCommMonoid Q] (F : Fin 7 → Bool → Fin 6 → Fin 6 → Fin 6 → Q) :
    ∑ g, ∑ h, ∑ o, ∑ i, ∑ j, F g h o i j = ∑ h, ∑ o, ∑ i, ∑ j, ∑ g, F g h o i j := by
  have := sum_comm (s := (univ : Finset (Fin 7)))
    (t := (univ : Finset (Bool × Fin 6 × Fin 6 × Fin 6)))
    (f := fun a b => F a b.1 b.2.1 b.2.2.1 b.2.2.2)
  simpa only [Fintype.sum_prod_type] using this

lemma eps_eq_zero (C : Cob) : C.eps = 0 := by
  have e : ∀ g r s t, wt g r s t • (∑ h, ∑ o, ∑ i, ∑ j,
      coef (co g r) (co g s) (co g t) h o i j • sym C h o i j +
      chg C (chi (co g r) (co g s) (co g t))) = 0 := by
    intro g r s t
    by_cases h : r < s ∧ s < t
    · rw [rel g h.2.ne, smul_zero]
    · rw [wt, ite_eq_right h, zero_smul]
  have e2 : ∑ g, ∑ r, ∑ s, ∑ t, wt g r s t • (∑ h, ∑ o, ∑ i, ∑ j,
      coef (co g r) (co g s) (co g t) h o i j • sym C h o i j +
      chg C (chi (co g r) (co g s) (co g t))) = 0 := by simp only [e, sum_const_zero]
  simp only [smul_add, sum_add_distrib, smul_sum, ← mul_smul, ← map_zsmul, ← map_sum,
    smul_eq_mul] at e2
  have e3 : ∀ g, ∑ r, ∑ s, ∑ t, ∑ h, ∑ o, ∑ i, ∑ j,
      (wt g r s t * coef (co g r) (co g s) (co g t) h o i j) • sym C h o i j =
      ∑ h, ∑ o, ∑ i, ∑ j, con g (cw g) h o i j • sym C h o i j := fun g => by
    rw [sum_in]; simp only [← sum_smul, con_cw]
  simp only [e3] at e2
  rw [sum_in'] at e2
  simp only [← sum_smul] at e2
  have e4 : ∀ h o, ∑ i, ∑ j, (∑ g, con g (cw g) h o i j) • sym C h o i j = 0 := fun h o => by
    refine sum_antisymm _ _ (sym_swap h o) (sym_self h o) fun i j hij => ?_
    rw [← sum_sub_distrib]
    simp only [con_cw_sub]
    rw [← s7_eq]
    cases h
    · exact total_false o i j hij
    · exact total_true o i j hij
  simp only [e4, sum_const_zero, zero_add] at e2
  have e5 : ∀ a b : ℤ, (if a = 0 then 0 else a * b) = a * b := fun a b => by
    split_ifs with h <;> simp [h]
  rw [← chg_of_odd C totalChi_odd, ← e2, totalChi]
  simp only [s6_eq, s7_eq, e5]

end GapLabelling.Arith.CobAlg

/-- The odd class vanishes in every cobordism group. -/
theorem GapLabelling.Arith.cobVanishes : GapLabelling.Shared.CobVanishes := GapLabelling.Arith.CobAlg.eps_eq_zero
end
end
