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

public import Mathlib

/-! The staggered schedule of twist rounds along the cover. -/

@[expose] public section


namespace Fried.Full.Homology

/-- The block of length `2m` containing `t`. -/
def blk (m t : ℤ) : ℤ := t / (2 * m)

variable {m : ℤ}

lemma blk_spec (hm : 0 < m) (t : ℤ) : blk m t * (2 * m) ≤ t ∧ t < blk m t * (2 * m) + 2 * m := by
  have h1 := Int.mul_ediv_add_emod t (2 * m)
  have h2 := Int.emod_nonneg t (show 2 * m ≠ 0 by omega)
  have h3 := Int.emod_lt_of_pos t (show 0 < 2 * m by omega)
  rw [mul_comm] at h1
  unfold blk; omega

lemma blk_eq (hm : 0 < m) {t c : ℤ} (h1 : c * (2 * m) ≤ t) (h2 : t < c * (2 * m) + 2 * m) :
    blk m t = c := by
  obtain ⟨a, b⟩ := blk_spec hm t
  rcases lt_trichotomy (blk m t) c with h | h | h
  · have := mul_le_mul_of_nonneg_right (show blk m t + 1 ≤ c by omega) (show 0 ≤ 2 * m by omega)
    rw [add_mul] at this; omega
  · exact h
  · have := mul_le_mul_of_nonneg_right (show c + 1 ≤ blk m t by omega) (show 0 ≤ 2 * m by omega)
    rw [add_mul] at this; omega

/-- Blocks of two points less than `2m` apart differ by at most one. -/
lemma blk_near (hm : 0 < m) {s t : ℤ} (h1 : s ≤ t) (h2 : t < s + 2 * m) :
    blk m t = blk m s ∨ blk m t = blk m s + 1 := by
  obtain ⟨a, b⟩ := blk_spec hm s
  by_cases h : t < blk m s * (2 * m) + 2 * m
  · exact Or.inl (blk_eq hm (by omega) h)
  · exact Or.inr (blk_eq hm (by rw [add_mul]; omega) (by rw [add_mul]; omega))

/-- Points in the block starting at a boundary share its block. -/
lemma blk_front (hm : 0 < m) {s t : ℤ} (hs : blk m s ≠ blk m (s - 1)) (h1 : s ≤ t)
    (h2 : t < s + 2 * m) : blk m t = blk m s := by
  obtain ⟨a, b⟩ := blk_spec hm s
  have : s = blk m s * (2 * m) := by
    by_contra h; exact hs (blk_eq hm (by omega) (by omega)).symm
  exact blk_eq hm (by omega) (by omega)

lemma blk_add (hm : 0 < m) (t : ℤ) : blk m (t + 4 * m) = blk m t + 2 := by
  obtain ⟨a, b⟩ := blk_spec hm t
  exact blk_eq hm (by rw [add_mul]; omega) (by rw [add_mul]; omega)

/-- Round counter of the row at deck `r`. -/
def ka (m r : ℤ) : ℤ := -blk m r
/-- Round counter of the column at deck `q`. -/
def kb (m q : ℤ) : ℤ := ka m (q - m + 1)

variable {l : ℤ}

lemma near (hm : 0 < m) (hl : -m < l ∧ l < m) (q : ℤ) :
    kb m q = ka m (q + l) ∨ kb m q = ka m (q + l) + 1 := by
  have := blk_near hm (s := q - m + 1) (t := q + l) (by omega) (by omega)
  unfold kb ka; omega

lemma near' (hm : 0 < m) (hl : -m < l ∧ l < m) (q : ℤ) :
    kb m (q - 1) = ka m (q + l) ∨ kb m (q - 1) = ka m (q + l) + 1 := by
  have := blk_near hm (s := q - 1 - m + 1) (t := q + l) (by omega) (by omega)
  unfold kb ka; omega

lemma near'' (hm : 0 < m) (hl : -m < l ∧ l < m) (q : ℤ) :
    kb m (q - 1) = ka m (q + l - 1) ∨ kb m (q - 1) = ka m (q + l - 1) + 1 := by
  have := blk_near hm (s := q - 1 - m + 1) (t := q + l - 1) (by omega) (by omega)
  unfold kb ka; omega

lemma ka_pred (hm : 0 < m) (r : ℤ) : ka m (r - 1) = ka m r ∨ ka m (r - 1) = ka m r + 1 := by
  have := blk_near hm (s := r - 1) (t := r) (by omega) (by omega)
  unfold ka; omega

lemma kb_pred (hm : 0 < m) (q : ℤ) : kb m (q - 1) = kb m q ∨ kb m (q - 1) = kb m q + 1 := by
  unfold kb; rw [show q - 1 - m + 1 = q - m + 1 - 1 by ring]; exact ka_pred hm _

lemma kb_front (hm : 0 < m) (hl : -m < l ∧ l < m) {q : ℤ} (h : kb m (q - 1) ≠ kb m q) :
    ka m (q + l) = kb m q := by
  unfold kb ka at *
  rw [blk_front hm (s := q - m + 1) (t := q + l) (fun e => h (by
    rw [e, show q - 1 - m + 1 = q - m + 1 - 1 by ring])) (by omega) (by omega)]

lemma ka_front (hm : 0 < m) (hl : -m < l ∧ l < m) {r : ℤ} (h : ka m (r - 1) ≠ ka m r) :
    kb m (r - l - 1) = ka m (r - 1) := by
  unfold kb ka at *
  obtain ⟨a, b⟩ := blk_spec hm r
  have hr : r = blk m r * (2 * m) := by
    by_contra h'; exact h (by rw [blk_eq hm (t := r - 1) (c := blk m r) (by omega) (by omega)])
  have e : ∀ t, r - 2 * m ≤ t → t < r → blk m t = blk m r - 1 := fun t h1 h2 =>
    blk_eq hm (by rw [sub_mul]; omega) (by rw [sub_mul]; omega)
  rw [e (r - l - 1 - m + 1) (by omega) (by omega), e (r - 1) (by omega) (by omega)]

lemma ka_add (hm : 0 < m) (r : ℤ) : ka m (r + 4 * m) = ka m r - 2 := by
  unfold ka; rw [blk_add hm]; ring

lemma kb_add (hm : 0 < m) (q : ℤ) : kb m (q + 4 * m) = kb m q - 2 := by
  unfold kb; rw [show q + 4 * m - m + 1 = q - m + 1 + 4 * m by ring, ka_add hm]

end Fried.Full.Homology
