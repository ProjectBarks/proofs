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

-- Taken from an earlier Lean development on super-approximation from the same proof search.

public import ThinPart.LevelTheory.EC.Series

@[expose] public section

set_option linter.all false

/-!
# The Baker–Campbell–Hausdorff theorem

If `L` is a `ℚ`-subspace of an associative `ℚ`-algebra `A` closed under commutators, and
`x, y` are series of positive order with coefficients in `L`, then `log (exp x * exp y)` has
coefficients in `L`. The proof compares logarithmic derivatives for the Euler derivation.
-/

namespace LevelTheory.EC

open Finset

noncomputable section

section Deriv
variable {B : Type*} [Ring B] [Algebra ℚ B]

/-- Divided power `z^n / n!`. -/
def dpow (z : B) (n : ℕ) : B := (n.factorial : ℚ)⁻¹ • z ^ n

/-- `(-ad z)^j w`. -/
def rad (z : B) : ℕ → B → B
  | 0, w => w
  | j + 1, w => rad z j w * z - z * rad z j w

/-- `(-ad z)^j w / j!`. -/
def radp (z : B) (j : ℕ) (w : B) : B := (j.factorial : ℚ)⁻¹ • rad z j w

/-- `(-ad z)^j w / (j+1)!`. -/
def radq (z : B) (j : ℕ) (w : B) : B := ((j + 1).factorial : ℚ)⁻¹ • rad z j w

theorem mul_dpow (z : B) (n : ℕ) : z * dpow z n = ((n + 1 : ℕ) : ℚ) • dpow z (n + 1) := by
  rw [dpow, dpow, mul_smul_comm, smul_smul, ← pow_succ']
  congr 1
  rw [Nat.factorial_succ]
  push_cast
  field_simp

theorem dpow_mul (z : B) (n : ℕ) : dpow z n * z = ((n + 1 : ℕ) : ℚ) • dpow z (n + 1) := by
  rw [← mul_dpow, dpow, mul_smul_comm, smul_mul_assoc, ← pow_succ, ← pow_succ']

theorem radp_mul (z w : B) (j : ℕ) :
    radp z j w * z = z * radp z j w + ((j + 1 : ℕ) : ℚ) • radp z (j + 1) w := by
  have : ((j + 1 : ℕ) : ℚ) • radp z (j + 1) w = (j.factorial : ℚ)⁻¹ • rad z (j + 1) w := by
    rw [radp, smul_smul, Nat.factorial_succ]
    congr 1
    push_cast
    field_simp
  rw [this, radp, smul_mul_assoc, mul_smul_comm, ← smul_add, rad, add_sub_cancel]

theorem radq_succ (z w : B) (j : ℕ) : ((j + 1 : ℕ) : ℚ) • radq z j w = radp z j w := by
  rw [radq, radp, smul_smul, Nat.factorial_succ]
  congr 1
  push_cast
  field_simp

theorem cancel_succ {n : ℕ} {a b : B} (h : ((n + 1 : ℕ) : ℚ) • a = ((n + 1 : ℕ) : ℚ) • b) :
    a = b :=
  smul_right_injective B (Nat.cast_ne_zero.2 n.succ_ne_zero) h

/-- Convolution of divided powers with a sequence. -/
def conv (z : B) (c : ℕ → B) (n : ℕ) : B := ∑ j ∈ range (n + 1), dpow z (n - j) * c j

theorem conv_radp_mul (z w : B) (n : ℕ) :
    conv z (fun j => radp z j w) n * z = ((n + 1 : ℕ) : ℚ) • conv z (fun j => radp z j w) (n + 1) := by
  set c := fun j => radp z j w with hc
  have e : ∀ j ∈ range (n + 1), dpow z (n - j) * c j * z =
      ((n + 1 - j : ℕ) : ℚ) • (dpow z (n + 1 - j) * c j) +
        ((j + 1 : ℕ) : ℚ) • (dpow z (n + 1 - (j + 1)) * c (j + 1)) := by
    intro j hj
    have := mem_range.1 hj
    rw [mul_assoc, hc]
    simp only
    rw [radp_mul, mul_add, ← mul_assoc, dpow_mul, smul_mul_assoc, mul_smul_comm,
      Nat.add_sub_add_right, show n - j + 1 = n + 1 - j by omega]
  rw [conv, sum_mul, sum_congr rfl e, sum_add_distrib]
  have h1 := sum_range_succ (fun j => ((n + 1 - j : ℕ) : ℚ) • (dpow z (n + 1 - j) * c j)) (n + 1)
  have h2 := sum_range_succ' (fun j => ((j : ℕ) : ℚ) • (dpow z (n + 1 - j) * c j)) (n + 1)
  simp only [Nat.sub_self, Nat.cast_zero, zero_smul, add_zero] at h1 h2
  rw [← h1, ← h2, ← sum_add_distrib, conv, smul_sum]
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.1 hj
  rw [← add_smul, ← Nat.cast_add, Nat.sub_add_cancel (by omega)]

theorem mul_dpow_eq (z w : B) (n : ℕ) : w * dpow z n = conv z (fun j => radp z j w) n := by
  induction n with
  | zero => simp [conv, dpow, radp, rad]
  | succ n ih =>
    apply cancel_succ (n := n)
    rw [← mul_smul_comm, ← dpow_mul, ← mul_assoc, ih, conv_radp_mul]

/-- A derivation of a ring, as a predicate on additive maps. -/
structure IsDer (E : B →+ B) : Prop where
  mul : ∀ a b, E (a * b) = E a * b + a * E b

omit [Algebra ℚ B] in
theorem IsDer.one {E : B →+ B} (hE : IsDer E) : E 1 = 0 := by
  have := hE.mul 1 1
  simpa using this

theorem IsDer.dpow_succ {E : B →+ B} (hE : IsDer E) (z : B) (n : ℕ) :
    E (dpow z (n + 1)) = conv z (fun j => radq z j (E z)) n := by
  induction n with
  | zero => simp [conv, dpow, radq, rad]
  | succ n ih =>
    apply cancel_succ (n := n + 1)
    rw [← map_rat_smul, ← mul_dpow, hE.mul, ih, mul_dpow_eq, add_comm]
    have h1 : z * conv z (fun j => radq z j (E z)) n =
        ∑ j ∈ range (n + 2), ((n + 1 - j : ℕ) : ℚ) • (dpow z (n + 1 - j) * radq z j (E z)) := by
      rw [sum_range_succ _ (n + 1), Nat.sub_self, Nat.cast_zero, zero_smul, add_zero, conv,
        mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have := mem_range.1 hj
      rw [← mul_assoc, mul_dpow, smul_mul_assoc, show n - j + 1 = n + 1 - j by omega]
    rw [h1, conv, conv, ← sum_add_distrib, smul_sum]
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.1 hj
    rw [← radq_succ, mul_smul_comm, ← add_smul, ← Nat.cast_add,
      show n + 1 - j + (j + 1) = n + 1 + 1 by omega]

/-- Summing a convolution over all degrees. -/
theorem sum_conv {N : ℕ} (z : B) (c : ℕ → B) (hc : ∀ i j, N ≤ i + j → dpow z i * c j = 0) :
    ∑ n ∈ range N, conv z c n = (∑ i ∈ range N, dpow z i) * ∑ j ∈ range N, c j := by
  rw [sum_mul_sum]
  have h1 : ∀ i ∈ range N, ∑ j ∈ range N, dpow z i * c j =
      ∑ j ∈ range (N - i), dpow z i * c j := fun i hi => by
    refine (sum_subset (range_subset_range.2 (Nat.sub_le _ _)) fun j _ hj => ?_).symm
    rw [mem_range, not_lt] at hj
    exact hc i j (by omega)
  rw [sum_congr rfl h1, sum_comm' (t' := range N) (s' := fun j => range (N - j))]
  · simp only [conv]
    rw [sum_comm' (t' := range N) (s' := fun j => Ico j N)]
    · refine sum_congr rfl fun j _ => ?_
      rw [sum_Ico_eq_sum_range]
      simp
    · intro n j; simp only [mem_range, mem_Ico]; omega
  · intro i j; simp only [mem_range]; omega

end Deriv

namespace Ser
variable {A : Type*} [Ring A] [Algebra ℚ A] {K : ℕ}

/-- The Euler derivation `t d/dt`. -/
def eu : Ser K A →+ Ser K A := AddMonoidHom.mk' (fun u => ofCf fun n => (n : ℚ) • cf n u)
  fun u v => by ext n hn; simp [hn]

@[simp] theorem cf_eu (n : ℕ) (u : Ser K A) : cf n (eu u) = (n : ℚ) • cf n u := by
  change cf n (ofCf _ : Ser K A) = _
  rw [cf_ofCf]
  split_ifs with h
  · rfl
  · rw [cf_of_le (not_lt.1 h), smul_zero]

theorem isDer_eu : IsDer (eu : Ser K A →+ Ser K A) where
  mul a b := by
    ext n hn
    simp only [cf_eu, cf_add, cf_mul hn, smul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.1 hi
    rw [smul_mul_assoc, mul_smul_comm, ← add_smul, ← Nat.cast_add, Nat.add_sub_cancel' (by omega)]

theorem ord_eu (u : Ser K A) : Ord 1 (eu u) := ord_one_iff.2 (by simp)

theorem Ord.eu' {m : ℕ} {u : Ser K A} (h : Ord m u) : Ord m (eu u) := fun n hn => by
  rw [cf_eu, h n hn, smul_zero]

theorem ex_eq_dpow {z : Ser K A} (h : Ord 1 z) : ex z = ∑ i ∈ range (K + 1), dpow z i := ex_eq h

omit [Algebra ℚ A] in
theorem ord_rad {z w : Ser K A} {m d : ℕ} (hz : Ord m z) (hw : Ord d w) (j : ℕ) :
    Ord (d + m * j) (rad z j w) := by
  induction j with
  | zero => exact hw
  | succ j ih =>
    rw [rad, Nat.mul_succ, ← add_assoc]
    exact (ih.mul hz).sub ((hz.mul ih).mono' (by omega))

omit [Algebra ℚ A] in
theorem ord_rad_sub {z z' w w' : Ser K A} {m : ℕ} (hz : Ord 1 z) (hz' : Ord 1 z') (hw : Ord 1 w)
    (hw' : Ord 1 w') (h : Ord m (z - z')) (h' : Ord m (w - w')) (j : ℕ) :
    Ord (m + j) (rad z j w - rad z' j w') := by
  induction j with
  | zero => exact h'
  | succ j ih =>
    have o1 : Ord (j + 1) (rad z j w) := (ord_rad hz hw j).mono' (by omega)
    have o2 : Ord (j + 1) (rad z' j w') := (ord_rad hz' hw' j).mono' (by omega)
    have e1 : rad z j w * z - rad z' j w' * z' =
        (rad z j w - rad z' j w') * z + rad z' j w' * (z - z') := by noncomm_ring
    have e2 : z * rad z j w - z' * rad z' j w' =
        z * (rad z j w - rad z' j w') + (z - z') * rad z' j w' := by noncomm_ring
    have a1 : Ord (m + (j + 1)) (rad z j w * z - rad z' j w' * z') := by
      rw [e1]; exact (ih.mul hz).add ((o2.mul h).mono' (by omega))
    have a2 : Ord (m + (j + 1)) (z * rad z j w - z' * rad z' j w') := by
      rw [e2]; exact ((hz.mul ih).mono' (by omega)).add ((h.mul o2).mono' (by omega))
    rw [rad, rad]
    convert a1.sub a2 using 1
    abel

/-- Conjugation: `w exp z = exp z * conj z w`. -/
def conj (z w : Ser K A) : Ser K A := ∑ j ∈ range (K + 1), radp z j w

/-- The differential of the exponential. -/
def dexp (z w : Ser K A) : Ser K A := ∑ j ∈ range (K + 1), radq z j w

theorem mul_ex {z : Ser K A} (hz : Ord 1 z) (w : Ser K A) : w * ex z = ex z * conj z w := by
  rw [ex_eq_dpow hz, conj, ← sum_conv, mul_sum]
  · exact sum_congr rfl fun n _ => mul_dpow_eq z w n
  · intro i j hij
    exact (((hz.pow' i).smul _).mul (((ord_rad hz (Ord.of_zero w) j).smul _))).mono'
      (by omega) |>.eq_zero

theorem eu_ex {z : Ser K A} (hz : Ord 1 z) : eu (ex z) = ex z * dexp z (eu z) := by
  rw [dexp, ex_eq_dpow hz, ← sum_conv, map_sum, sum_range_succ']
  · have : dpow z 0 = 1 := by simp [dpow]
    rw [this, isDer_eu.one, add_zero]
    have h0 : conv z (fun j => radq z j (eu z)) K = 0 := by
      rw [← isDer_eu.dpow_succ, dpow, pow_eq_zero_of_le (Nat.le_succ K) hz.pow_eq_zero,
        smul_zero, map_zero]
    rw [sum_range_succ _ K, h0, add_zero]
    exact sum_congr rfl fun n _ => isDer_eu.dpow_succ z n
  · intro i j hij
    exact (((hz.pow' i).smul _).mul (((ord_rad hz (ord_eu z) j).smul _))).mono'
      (by omega) |>.eq_zero

/-- All coefficients lie in `L`. -/
def InL (L : Submodule ℚ A) (u : Ser K A) : Prop := ∀ n, cf n u ∈ L

variable {L : Submodule ℚ A}

namespace InL
variable {u v : Ser K A}
theorem zero : InL L (0 : Ser K A) := fun n => by simp
theorem add (h : InL L u) (h' : InL L v) : InL L (u + v) := fun n => by
  rw [cf_add]; exact L.add_mem (h n) (h' n)
theorem sub (h : InL L u) (h' : InL L v) : InL L (u - v) := fun n => by
  rw [cf_sub]; exact L.sub_mem (h n) (h' n)
theorem neg (h : InL L u) : InL L (-u) := fun n => by rw [cf_neg]; exact L.neg_mem (h n)
theorem smul (h : InL L u) (r : ℚ) : InL L (r • u) := fun n => by
  rw [cf_smul]; exact L.smul_mem r (h n)
theorem sum {ι : Type*} {s : Finset ι} {f : ι → Ser K A} (h : ∀ i ∈ s, InL L (f i)) :
    InL L (∑ i ∈ s, f i) := fun n => by rw [cf_sum]; exact L.sum_mem fun i hi => h i hi n
theorem eu' (h : InL L u) : InL L (eu u) := fun n => by rw [cf_eu]; exact L.smul_mem _ (h n)
theorem mono' (n : ℕ) {x : A} (h : x ∈ L) : InL L (mono n x : Ser K A) := fun m => by
  rw [cf_mono]; split_ifs
  · exact h
  · exact L.zero_mem
theorem comm (hL : ∀ x ∈ L, ∀ y ∈ L, x * y - y * x ∈ L) (h : InL L u) (h' : InL L v) :
    InL L (u * v - v * u) := fun n => by
  by_cases hn : n < K
  · rw [cf_sub, cf_mul hn, cf_mul hn, ← sum_range_reflect (fun i => cf i v * cf (n - i) u),
      ← sum_sub_distrib]
    refine L.sum_mem fun i hi => ?_
    have := mem_range.1 hi
    simp only [Nat.add_sub_cancel]
    rw [Nat.sub_sub_self (by omega)]
    exact hL _ (h i) _ (h' _)
  · rw [cf_of_le (not_lt.1 hn)]; exact L.zero_mem
end InL

variable (hL : ∀ x ∈ L, ∀ y ∈ L, x * y - y * x ∈ L)
include hL

theorem inL_rad {z w : Ser K A} (hz : InL L z) (hw : InL L w) (j : ℕ) : InL L (rad z j w) := by
  induction j with
  | zero => exact hw
  | succ j ih => exact ih.comm hL hz

theorem inL_conj {z w : Ser K A} (hz : InL L z) (hw : InL L w) : InL L (conj z w) :=
  InL.sum fun j _ => (inL_rad hL hz hw j).smul _

theorem inL_dexp {z w : Ser K A} (hz : InL L z) (hw : InL L w) : InL L (dexp z w) :=
  InL.sum fun j _ => (inL_rad hL hz hw j).smul _

omit hL in
theorem dexp_sub (z w : Ser K A) :
    dexp z w - w = ∑ j ∈ range K, radq z (j + 1) w := by
  rw [dexp, sum_range_succ']; simp [radq, rad]

/-- If the logarithmic derivative of `exp z` has coefficients in `L`, so does `z`. -/
theorem inL_of_dexp {z : Ser K A} (hz : Ord 1 z) (h : InL L (dexp z (eu z))) : InL L z := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [hz 0 one_pos]; exact L.zero_mem
    by_cases hK : n < K
    swap
    · rw [cf_of_le (not_lt.1 hK)]; exact L.zero_mem
    set z' : Ser K A := ofCf fun m => if m < n then cf m z else 0
    have hz'L : InL L z' := fun m => by
      rw [cf_ofCf]; split_ifs with h1 h2
      · exact ih m h2
      · exact L.zero_mem
      · exact L.zero_mem
    have hz' : Ord 1 z' := ord_one_iff.2 (by simp [z', hn, hz 0 one_pos])
    have hd : Ord n (z - z') := fun m hm => by
      simp [z', hm, show m < K by omega]
    have hd' : Ord n (eu z - eu z') := by rw [← map_sub]; exact hd.eu'
    have key : Ord (n + 1) ((dexp z (eu z) - eu z) - (dexp z' (eu z') - eu z')) := by
      rw [dexp_sub, dexp_sub, ← sum_sub_distrib]
      refine Ord.sum fun j _ => ?_
      rw [radq, radq, ← smul_sub]
      exact ((ord_rad_sub hz hz' (ord_eu z) (ord_eu z') hd hd' (j + 1)).mono' (by omega)).smul _
    have hmem : InL L (dexp z (eu z) - (dexp z' (eu z') - eu z')) :=
      h.sub ((inL_dexp hL hz'L hz'L.eu').sub hz'L.eu')
    have e : cf n (eu z) = cf n (dexp z (eu z) - (dexp z' (eu z') - eu z')) := by
      have := key n (Nat.lt_succ_self n)
      simp only [cf_sub] at this ⊢
      rw [← sub_eq_zero, ← neg_eq_zero, ← this]
      abel
    have := hmem n
    rw [← e, cf_eu] at this
    exact (L.smul_mem_iff (Nat.cast_ne_zero.2 hn.ne')).1 this

/-- **Baker–Campbell–Hausdorff.** -/
theorem inL_lg_ex_mul_ex {x y : Ser K A} (hx : Ord 1 x) (hy : Ord 1 y) (hxL : InL L x)
    (hyL : InL L y) : InL L (lg (ex x * ex y)) := by
  have hg := ord_mul_sub_one (ord_ex hx hx) (ord_ex hy hy)
  have hz := ord_lg hg hg
  refine inL_of_dexp hL hz ?_
  have e1 := eu_ex hz
  rw [ex_lg hg, isDer_eu.mul, eu_ex hx, eu_ex hy, mul_assoc, mul_ex hy, ← mul_assoc,
    ← mul_assoc, ← mul_add] at e1
  have e2 : dexp (lg (ex x * ex y)) (eu (lg (ex x * ex y))) =
      conj y (dexp x (eu x)) + dexp y (eu y) := by
    have hu : IsUnit (ex x * ex y) :=
      (IsNilpotent.isUnit_exp hx.nilp).mul (IsNilpotent.isUnit_exp hy.nilp)
    exact (hu.mul_left_cancel e1).symm
  rw [e2]
  exact (inL_conj hL hyL (inL_dexp hL hxL hxL.eu')).add (inL_dexp hL hyL hyL.eu')

end Ser

end

end LevelTheory.EC
