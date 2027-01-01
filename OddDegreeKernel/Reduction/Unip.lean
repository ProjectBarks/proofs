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

public import OddDegreeKernel.Reduction.Siegel
import all OddDegreeKernel.Reduction.Siegel

/-! Many unipotent isometries of the standard form adapted to given scales. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace Inputs.BB

open Matrix Finset

noncomputable section

variable {n : ℕ}

/-- The index paired with `i` by `A_ν`. -/
def pr (ν : ℕ) (i : Fin n) : Fin n := if Outer ν i then i.rev else i

/-- The sign of row `i` of `A_ν`. -/
def sg (ν : ℕ) (i : Fin n) : ℤ := if Outer ν i then 1 else (-1) ^ ν

lemma pr_pr (ν : ℕ) (i : Fin n) : pr ν (pr ν i) = i := by
  unfold pr; by_cases h : Outer ν i <;> simp [h, outer_rev]

lemma sg_pr (ν : ℕ) (i : Fin n) : sg ν (pr ν i) = sg ν i := by
  unfold sg pr; by_cases h : Outer ν i <;> simp [h, outer_rev]

lemma sg_mul_self (ν : ℕ) (i : Fin n) : sg ν i * sg ν i = 1 := by
  unfold sg; split_ifs <;> simp [← mul_pow]

lemma Anu_apply (ν : ℕ) (i j : Fin n) : Anu n ν i j = if pr ν i = j then sg ν i else 0 := by
  unfold Anu pr sg Outer
  simp only [of_apply]
  split_ifs <;> first | rfl | (exfalso; simp only [Fin.ext_iff, Fin.val_rev] at *; have := i.2; omega)

lemma Anu_mul (ν : ℕ) (M : Mat n ℤ) (i j : Fin n) : (Anu n ν * M) i j = sg ν i * M (pr ν i) j := by
  simp [Matrix.mul_apply, Anu_apply]

lemma Anu_sq (ν : ℕ) : Anu n ν * Anu n ν = 1 := by
  ext i j; rw [Anu_mul, Anu_apply, pr_pr, sg_pr, Matrix.one_apply]
  split_ifs <;> simp [sg_mul_self]

lemma Anu_symm (ν : ℕ) : (Anu n ν)ᵀ = Anu n ν :=
  castM_injective ℚ (by rw [castM_tr']; exact anu_symm ν)

/-- Free positions of the unipotent radical. -/
def Free (ν : ℕ) (i j : Fin n) : Prop := i.1 < ν ∧ i < j ∧ j < i.rev

instance (ν : ℕ) (i j : Fin n) : Decidable (Free ν i j) := by unfold Free; infer_instance

lemma pr_val (ν : ℕ) (i : Fin n) : (pr ν i).1 = if i.1 < ν ∨ n ≤ i.1 + ν then n - (i.1 + 1) else i.1 := by
  unfold pr Outer; split_ifs <;> simp_all [Fin.val_rev]

lemma free_asymm {ν : ℕ} (hν : 2 * ν ≤ n) {a b : Fin n} (h : Free ν (pr ν a) b) :
    ¬ Free ν (pr ν b) a := by
  intro h'
  have := pr_val ν a; have := pr_val ν b; have := a.2; have := b.2
  simp only [Free, Fin.lt_def, Fin.val_rev] at h h'
  split_ifs at * <;> omega

lemma free_upper {ν : ℕ} (hν : 2 * ν ≤ n) {i j : Fin n} (h : Free ν (pr ν j) (pr ν i)) : i < j := by
  have := pr_val ν i; have := pr_val ν j; have := i.2; have := j.2
  simp only [Free, Fin.lt_def, Fin.val_rev] at h ⊢
  split_ifs at * <;> omega

/-- The skew matrix with parameters `t`. -/
def skewW (ν : ℕ) (t : Fin n → Fin n → ℤ) : Mat n ℤ := Matrix.of fun a b =>
  if Free ν (pr ν a) b then t (pr ν a) b else if Free ν (pr ν b) a then -t (pr ν b) a else 0

lemma skewW_tr {ν : ℕ} (hν : 2 * ν ≤ n) (t : Fin n → Fin n → ℤ) : (skewW ν t)ᵀ = -skewW ν t := by
  ext a b
  simp only [transpose_apply, Matrix.neg_apply, skewW, of_apply]
  by_cases h : Free ν (pr ν a) b
  · simp [h, free_asymm hν h]
  · by_cases h' : Free ν (pr ν b) a <;> simp [h, h']

/-- Strictly upper triangular. -/
def Upper {R : Type} [Zero R] (N : Mat n R) : Prop := ∀ i j, j ≤ i → N i j = 0

lemma upper_lie {ν : ℕ} (hν : 2 * ν ≤ n) (t : Fin n → Fin n → ℤ) :
    Upper (Anu n ν * skewW ν t) := fun i j hij => by
  rw [Anu_mul]; simp only [skewW, of_apply, pr_pr]
  rw [if_neg fun h => absurd h.2.1 (not_lt.2 hij),
    if_neg fun h => absurd (free_upper hν h) (not_lt.2 hij), mul_zero]

lemma lie_skew {ν : ℕ} (hν : 2 * ν ≤ n) (t : Fin n → Fin n → ℤ) :
    (Anu n ν * skewW ν t)ᵀ * Anu n ν = -(Anu n ν * (Anu n ν * skewW ν t)) := by
  rw [transpose_mul, Anu_symm, Matrix.mul_assoc, Anu_sq, Matrix.mul_one, ← Matrix.mul_assoc,
    Anu_sq, Matrix.one_mul, skewW_tr hν]

lemma Upper.pow {N : Mat n ℤ} (h : Upper N) (k : ℕ) (i j : Fin n) (hij : j.1 < i.1 + k) :
    (N ^ k) i j = 0 := by
  induction k generalizing j with
  | zero => rw [pow_zero, one_apply_ne]; rintro rfl; omega
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    refine sum_eq_zero fun l _ => ?_
    by_cases hl : j ≤ l
    · rw [h l j hl, mul_zero]
    · have : l.1 < j.1 := not_le.1 hl
      rw [ih l (by omega), zero_mul]

lemma Upper.nil {N : Mat n ℤ} (h : Upper N) : N ^ n = 0 := by
  ext i j; exact h.pow n i j (by have := j.2; omega)

/-- `(1 - N)⁻¹`. -/
def geom (N : Mat n ℤ) : Mat n ℤ := ∑ k ∈ range n, N ^ k

lemma geom_mul {N : Mat n ℤ} (h : Upper N) : (1 - N) * geom N = 1 := by
  rw [geom, mul_neg_geom_sum, h.nil, sub_zero]

lemma geom_mul' {N : Mat n ℤ} (h : Upper N) : geom N * (1 - N) = 1 := by
  rw [geom, geom_sum_mul_neg, h.nil, sub_zero]

/-- The Cayley transform. -/
def cay (N : Mat n ℤ) : Mat n ℤ := 1 + (2 : ℤ) • (N * geom N)

lemma cay_mul {N : Mat n ℤ} (h : Upper N) : cay N * (1 - N) = 1 + N := by
  rw [cay, Matrix.add_mul, Matrix.one_mul, smul_mul_assoc, Matrix.mul_assoc, geom_mul' h,
    Matrix.mul_one, two_smul]; abel

lemma cay_iso {A N : Mat n ℤ} (h : Upper N) (hN : Nᵀ * A = -(A * N)) : pb (cay N) A = A := by
  have key : pb (1 - N) (pb (cay N) A) = pb (1 - N) A := by
    rw [pb_pb, cay_mul h]
    simp only [pb, transpose_add, transpose_sub, transpose_one, Matrix.add_mul, Matrix.mul_add,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hN, Matrix.neg_mul]
    abel
  have := congrArg (pb (geom N)) key
  simp only [pb_pb, Matrix.mul_assoc, geom_mul h, Matrix.mul_one, pb_one] at this
  exact this

lemma cay_sub {N : Mat n ℤ} (h : Upper N) : cay N - 1 = N * (cay N + 1) := by
  have e : cay N = (1 + N) * geom N := by
    rw [← cay_mul h, Matrix.mul_assoc, geom_mul h, Matrix.mul_one]
  have g := geom_mul h
  generalize geom N = G at e g
  have e1 : cay N - 1 = (N + N) * G := by
    calc cay N - 1 = (1 + N) * G - (1 - N) * G := by rw [e, g]
      _ = _ := by rw [← Matrix.sub_mul]; congr 1; abel
  have e2 : cay N + 1 = (1 + 1) * G := by
    calc cay N + 1 = (1 + N) * G + (1 - N) * G := by rw [e, g]
      _ = _ := by rw [← Matrix.add_mul]; congr 1; abel
  rw [e1, e2, ← Matrix.mul_assoc, Matrix.mul_add, Matrix.mul_one]

lemma cay_add_mul {N : Mat n ℤ} (h : Upper N) : (cay N + 1) * (1 - N) = 1 + 1 := by
  rw [Matrix.add_mul, cay_mul h, Matrix.one_mul]; abel

lemma cay_inj {N M : Mat n ℤ} (h : Upper N) (h' : Upper M) (e : cay N = cay M) : N = M := by
  have k : N * (cay N + 1) = M * (cay N + 1) := by rw [← cay_sub h, e, cay_sub h']
  have k' : N * ((cay N + 1) * (1 - N)) = M * ((cay N + 1) * (1 - N)) := by
    rw [← Matrix.mul_assoc, k, Matrix.mul_assoc]
  rw [cay_add_mul h, Matrix.mul_add, Matrix.mul_add, Matrix.mul_one, Matrix.mul_one] at k'
  ext i j
  have := congrFun (congrFun k' i) j
  simp only [Matrix.add_apply] at this
  omega

lemma cay_upper {N : Mat n ℤ} (h : Upper N) : Upper (cay N - 1) := fun i j hij => by
  rw [cay, add_sub_cancel_left, Matrix.smul_apply, Matrix.mul_apply, sum_eq_zero, smul_zero]
  intro l _
  by_cases hl : l ≤ i
  · rw [h i l hl, zero_mul]
  · rw [geom, Matrix.sum_apply, sum_eq_zero, mul_zero]
    intro k _
    have : i.1 < l.1 := not_le.1 hl
    have : j.1 ≤ i.1 := hij
    exact h.pow k l j (by omega)

lemma det_of_upper {N : Mat n ℤ} (h : Upper (N - 1)) : N.det = 1 := by
  rw [det_of_upperTriangular (M := N) fun i j hij => by
    have := h i j (le_of_lt hij); rwa [Matrix.sub_apply, one_apply_ne (show i ≠ j from ne_of_gt hij), sub_zero] at this]
  refine prod_eq_one fun i _ => ?_
  have := h i i le_rfl
  rwa [Matrix.sub_apply, one_apply_eq, sub_eq_zero] at this

end
end Inputs.BB
