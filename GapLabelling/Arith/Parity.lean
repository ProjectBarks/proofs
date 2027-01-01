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

public import GapLabelling.Arith.Cert

@[expose] public section

section
/-!
# Parity of corner values
-/

noncomputable section

namespace GapLabelling.Arith

open GapLabelling.Shared

/-- Parity of `lam (x y)`. -/
def pr (x y : Ord) : ZMod 2 := (lam (omul x y) : ZMod 2)

lemma lam_omul (x y : Ord) :
    lam (omul x y) = x 0 * y 3 + x 1 * y 5 + x 2 * y 4 + x 3 * y 0 + x 4 * y 2 + x 5 * y 1 := by
  simp [lam, omul, cmul]; ring

@[simp] lemma lam_add (x y : Ord) : lam (x + y) = lam x + lam y := rfl
@[simp] lemma lam_sub (x y : Ord) : lam (x - y) = lam x - lam y := rfl
@[simp] lemma lam_neg (x : Ord) : lam (-x) = -lam x := rfl
@[simp] lemma lam_zero : lam 0 = 0 := rfl
@[simp] lemma lam_smul (n : ℤ) (x : Ord) : lam (n • x) = n * lam x := rfl

lemma lam_sum {ι : Type*} (s : Finset ι) (f : ι → Ord) : lam (∑ i ∈ s, f i) = ∑ i ∈ s, lam (f i) := by
  simp [lam, Finset.sum_apply]

lemma pr_comm (x y : Ord) : pr x y = pr y x := by rw [pr, pr, omul_comm]

@[simp] lemma pr_add_left (x y z : Ord) : pr (x + y) z = pr x z + pr y z := by
  simp [pr, add_omul]
@[simp] lemma pr_add_right (x y z : Ord) : pr x (y + z) = pr x y + pr x z := by
  simp [pr, omul_add]
@[simp] lemma pr_sub_left (x y z : Ord) : pr (x - y) z = pr x z - pr y z := by
  simp [pr, sub_omul]
@[simp] lemma pr_sub_right (x y z : Ord) : pr x (y - z) = pr x y - pr x z := by
  simp [pr, omul_sub]

lemma pr_assoc (x y z : Ord) : pr (omul x y) z = pr x (omul y z) := by rw [pr, pr, omul_assoc]

lemma omul_oint (n : ℤ) (x : Ord) : omul (oint n) x = n • x :=
  emb_injective (by rw [emb_mul, emb_oint, emb_smul])

lemma omul_smul (n : ℤ) (x y : Ord) : omul x (n • y) = n • omul x y :=
  emb_injective (by rw [emb_mul, emb_smul, emb_smul, emb_mul]; ring)

lemma pr_oint (n : ℤ) (x : Ord) : pr (oint n) x = n * lam x := by
  rw [pr, omul_oint, lam_smul, Int.cast_mul]

lemma zmod2_two : (2 : ZMod 2) = 0 := rfl
lemma zmod2_four : (4 : ZMod 2) = 0 := rfl
lemma zmod2_sq (x : ZMod 2) : x ^ 2 = x := by revert x; decide
lemma zmod2_neg (x : ZMod 2) : -x = x := by revert x; decide
lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by revert x; decide
lemma zmod2_sub (x y : ZMod 2) : x - y = x + y := by revert x y; decide

lemma pr_sq (d e : Ord) : pr d (omul e e) = pr (rho d) e := by
  rw [pr, pr, lam_omul, lam_omul]
  simp only [rho, omul, cmul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
  push_cast
  ring_nf
  simp only [zmod2_two, zmod2_four, zmod2_sq, mul_zero, add_zero, zero_add]

lemma pr_of_even {x : Ord} (h : ∀ k, x k % 2 = 0) (y : Ord) : pr x y = 0 := by
  have : ∀ k, (x k : ZMod 2) = 0 := fun k =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (Int.dvd_of_emod_eq_zero (h k))
  rw [pr, lam_omul]; push_cast; simp [this]

lemma NN_cast : (NN : ZMod 2) = 1 := by decide

/-- `NN² · 2Φ` of the corner value `(A c² + 2 c d + B d²) / (2 Δ)`. -/
def corner (i j : Fin 9) (a b : Ord) : ℤ :=
  let e := omul (inv i j) a
  let g := omul (inv i j) b
  lam (omul (dl i j) (omul (ca i j) (omul e e) + (2 : ℤ) • omul e g + omul (ca j i) (omul g g)))
    + NN * (lam (omul (tau i) (omul (ca i j) e + g)) + lam (omul (tau j) (omul (ca j i) g + e)))

lemma pr_neg_left (x y : Ord) : pr (-x) y = pr x y := by simp [pr]
lemma pr_neg_right (x y : Ord) : pr x (-y) = pr x y := by simp [pr]

lemma pr_rho_neg (x y : Ord) : pr (rho (-x)) y = pr (rho x) y := by
  rw [← pr_sq, ← pr_sq, pr_neg_left]

lemma pr_side {i j : Fin 9} (h : i ≠ j) {d w : Ord} (hd : d = dl i j ∨ d = -dl i j)
    (hw : omul d w = oint NN) (a : Ord) :
    pr d (omul (ca i j) (omul (omul w a) (omul w a)))
      + pr (tau i) (omul (ca i j) (omul w a)) + pr (tau j) (omul w a)
      = pr (omg i) a := by
  have := pr_of_even (cert_resid i j h) (omul w a)
  simp only [resid, pr_add_left, pr_sub_left, sub_eq_zero] at this
  have e1 : pr (rho (omul d (ca i j))) (omul w a) = pr (rho (omul (dl i j) (ca i j))) (omul w a) := by
    rcases hd with rfl | rfl
    · rfl
    · rw [neg_omul, pr_rho_neg]
  have e2 : pr (omul (dl i j) (omg i)) (omul w a) = pr (omul d (omg i)) (omul w a) := by
    rcases hd with rfl | rfl
    · rfl
    · rw [neg_omul, pr_neg_left]
  rw [← pr_assoc d, pr_sq, ← pr_assoc (tau i), e1, this, e2, omul_comm d, pr_assoc, ← omul_assoc, hw,
    omul_oint, pr, omul_smul, lam_smul, Int.cast_mul, NN_cast, one_mul, pr]

lemma corner_parity {i j : Fin 9} (h : i ≠ j) (a b : Ord) :
    (corner i j a b : ZMod 2) = pr (omg i) a + pr (omg j) b := by
  rw [← pr_side h (Or.inl rfl) (cert_inv i j h) a,
    ← pr_side h.symm (Or.inr (emb_injective (by simp [dl]; ring))) (cert_inv i j h) b]
  simp only [corner, omul_add, lam_add, omul_smul, lam_smul]
  push_cast
  simp only [NN_cast, one_mul, zmod2_two, zero_mul, add_zero, pr]
  ring

end GapLabelling.Arith
end
end
