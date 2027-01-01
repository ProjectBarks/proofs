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

public import OddDegreeKernel.Reduction.Unip
import all OddDegreeKernel.Reduction.Unip

/-! Counting unipotent isometries adapted to given scales. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace Inputs.BB

open Matrix Finset

noncomputable section

variable {n : ℕ}

/-- `|M i j| ≤ c σ j / σ i`. -/
def WB (c : ℝ) (σ : Fin n → ℝ) (M : Mat n ℝ) : Prop := ∀ i j, |M i j| ≤ c * (σ j / σ i)

variable {σ : Fin n → ℝ}

lemma WB.mono {c d : ℝ} {M : Mat n ℝ} (hσ : ∀ i, 0 < σ i) (h : WB c σ M) (hcd : c ≤ d) :
    WB d σ M := fun i j => (h i j).trans
  (mul_le_mul_of_nonneg_right hcd (div_pos (hσ j) (hσ i)).le)

lemma wb_one (hσ : ∀ i, 0 < σ i) : WB 1 σ 1 := fun i j => by
  rw [Matrix.one_apply]; split_ifs with h
  · subst h; simp [(hσ i).ne']
  · simpa using (div_pos (hσ j) (hσ i)).le

lemma wb_zero (hσ : ∀ i, 0 < σ i) {c : ℝ} (hc : 0 ≤ c) : WB c σ 0 := fun i j => by
  simpa using mul_nonneg hc (div_pos (hσ j) (hσ i)).le

lemma WB.mul {c d : ℝ} {M N : Mat n ℝ} (hσ : ∀ i, 0 < σ i) (h : WB c σ M) (h' : WB d σ N) :
    WB (n * (c * d)) σ (M * N) := fun i j => by
  rw [Matrix.mul_apply, mul_assoc]
  refine abs_sum_le_card fun k => (abs_mul_le (h i k) (h' k j)).trans (le_of_eq ?_)
  have := (hσ k).ne'
  field_simp

lemma WB.add {c d : ℝ} {M N : Mat n ℝ} (h : WB c σ M) (h' : WB d σ N) : WB (c + d) σ (M + N) :=
  fun i j => by rw [add_mul]; exact (abs_add_le _ _).trans (add_le_add (h i j) (h' i j))

lemma castM_pow (M : Mat n ℤ) (k : ℕ) : castM ℝ (M ^ k) = castM ℝ M ^ k :=
  map_pow (Int.castRingHom ℝ).mapMatrix M k

lemma castM_sum {ι : Type} (s : Finset ι) (f : ι → Mat n ℤ) :
    castM ℝ (∑ k ∈ s, f k) = ∑ k ∈ s, castM ℝ (f k) :=
  map_sum (Int.castRingHom ℝ).mapMatrix f s

/-- The constant in the bound for the Cayley transform. -/
def cayC (n : ℕ) : ℝ := 1 + 2 * (n * (n * (n + 1) ^ n))

lemma wb_cay (hσ : ∀ i, 0 < σ i) {N : Mat n ℤ} (h : WB 1 σ (castM ℝ N)) :
    WB (cayC n) σ (castM ℝ (cay N)) := by
  have hp : ∀ k, WB ((n + 1 : ℝ) ^ k) σ (castM ℝ N ^ k) := fun k => by
    induction k with
    | zero => simpa using wb_one hσ
    | succ k ih =>
      rw [pow_succ]
      refine (ih.mul hσ h).mono hσ ?_
      nlinarith [show (0 : ℝ) ≤ (n + 1) ^ k by positivity]
  have hg : WB (n * (n + 1) ^ n) σ (castM ℝ (geom N)) := fun i j => by
    rw [geom, castM_sum, Matrix.sum_apply, mul_assoc]
    have := abs_sum_le_sum_abs (fun k => castM ℝ (N ^ k) i j) (range n)
    refine this.trans ?_
    calc ∑ k ∈ range n, |castM ℝ (N ^ k) i j| ≤ ∑ _k ∈ range n, (n + 1 : ℝ) ^ n * (σ j / σ i) :=
          sum_le_sum fun k hk => by
            rw [castM_pow]
            exact (hp k).mono hσ (pow_le_pow_right₀ (by simp) (mem_range.1 hk).le) i j
      _ = _ := by simp
  have h2 := h.mul hσ hg
  rw [cay, castM_add, castM_one, castM_smul, castM_mul, cayC]
  refine (wb_one hσ).add fun i j => ?_
  have := abs_mul_le (a := ((2 : ℤ) : ℝ)) (c := 2) (by norm_num) (h2 i j)
  rw [mul_assoc]; simpa using this

lemma sc_pr {ν : ℕ} (hν : 2 * ν ≤ n) (k : ℕ → ℕ) (i : Fin n) :
    sc ν k (pr ν i) = 1 / sc ν k i := by
  unfold pr; split_ifs with h
  · exact sc_rev hν k i
  · rw [sc_mid k h, div_one]

lemma wb_lie {ν : ℕ} (hν : 2 * ν ≤ n) (k : ℕ → ℕ) {t : Fin n → Fin n → ℤ}
    (ht : ∀ i j, Free ν i j → |(t i j : ℝ)| ≤ sc ν k j / sc ν k i) :
    WB 1 (sc ν k) (castM ℝ (Anu n ν * skewW ν t)) := fun i j => by
  rw [castM_apply, Anu_mul, one_mul]
  have : |((sg ν i : ℤ) : ℝ)| = 1 := by unfold sg; split_ifs <;> simp
  rw [Int.cast_mul, abs_mul, this, one_mul]
  simp only [skewW, of_apply, pr_pr]
  split_ifs with h1 h2
  · exact ht _ _ h1
  · rw [Int.cast_neg, abs_neg]
    refine (ht _ _ h2).trans (le_of_eq ?_)
    rw [sc_pr hν, sc_pr hν]; field_simp
  · simpa using (div_pos (sc_pos ν k j) (sc_pos ν k i)).le

/-- The weight `∏ al_i^(n-2-2i)`. -/
def wt (n ν : ℕ) (k : ℕ → ℕ) : ℝ := ∏ i ∈ range ν, alOf k i ^ (n - 2 - 2 * i)

lemma wt_pos (ν : ℕ) (k : ℕ → ℕ) : 0 < wt n ν k := prod_pos fun i _ => pow_pos (alOf_pos k i) _

lemma card_free {ν : ℕ} (hν : 2 * ν ≤ n) {i : Fin n} (hi : i.1 < ν) :
    (univ.filter (Free ν i)).card = n - 2 - 2 * i := by
  have : univ.filter (Free ν i) = Ioo i i.rev := by ext j; simp [Free, hi]
  rw [this, Fin.card_Ioo, Fin.val_rev]; omega

lemma prod_free {ν : ℕ} (hν : 2 * ν ≤ n) (k : ℕ → ℕ) :
    ∏ i : Fin n, ∏ j ∈ univ.filter (Free ν i), sc ν k j / sc ν k i = wt n ν k := by
  have row : ∀ i : Fin n, i.1 < ν →
      ∏ j ∈ univ.filter (Free ν i), sc ν k j / sc ν k i = alOf k i ^ (n - 2 - 2 * i) := by
    intro i hi
    have h1 : ∏ j ∈ univ.filter (Free ν i), sc ν k j = 1 := by
      have hmem : ∀ j, Free ν i j → Free ν i j.rev := fun j hj => by
        simp only [Free, Fin.lt_def, Fin.val_rev] at hj ⊢; have := j.2; omega
      have e : ∏ j ∈ univ.filter (Free ν i), sc ν k j.rev =
          ∏ j ∈ univ.filter (Free ν i), sc ν k j :=
        prod_nbij' Fin.rev Fin.rev (by simpa using hmem) (by simpa using hmem) (by simp)
          (by simp) (by simp)
      have p : 0 < ∏ j ∈ univ.filter (Free ν i), sc ν k j := prod_pos fun j _ => sc_pos _ _ _
      simp only [sc_rev hν, one_div, prod_inv_distrib] at e
      have : (∏ j ∈ univ.filter (Free ν i), sc ν k j) ^ 2 = 1 := by
        rw [sq]; nth_rw 1 [← e]; exact inv_mul_cancel₀ p.ne'
      exact (pow_eq_one_iff_of_nonneg p.le two_ne_zero).1 this
    rw [prod_div_distrib, h1, prod_const, card_free hν hi, sc_lo k hi, one_div, one_div,
      inv_pow, inv_inv]
  rw [← prod_subset (subset_univ (univ.filter fun i : Fin n => i.1 < ν)) fun i _ hi => by
    simp only [mem_filter, mem_univ, true_and] at hi
    exact prod_eq_one fun j hj => absurd (mem_filter.1 hj).2.1 hi]
  refine prod_nbij (fun i => i.1) (by simp) (fun _ _ _ _ h => Fin.ext h) (fun i hi => ?_)
    fun i hi => row i (mem_filter.1 hi).2
  simp only [coe_range, Set.mem_Iio] at hi
  exact ⟨⟨i, by omega⟩, by simpa using hi, rfl⟩

/-- The free positions as a type. -/
abbrev FIdx (n ν : ℕ) : Type := {ij : Fin n × Fin n // Free ν ij.1 ij.2}

lemma prod_fidx {ν : ℕ} (f : Fin n → Fin n → ℝ) :
    ∏ p : FIdx n ν, f p.1.1 p.1.2 = ∏ i, ∏ j ∈ univ.filter (Free ν i), f i j := by
  rw [← prod_subtype (univ.filter fun p : Fin n × Fin n => Free ν p.1 p.2) (by simp)
    fun p => f p.1 p.2, prod_filter, Fintype.prod_prod_type]
  simp only [prod_filter]

/-- Many unipotent isometries `≡ 1 mod m` adapted to the scales `sc ν k`. -/
theorem exists_unip {ν : ℕ} (hν : 2 * ν ≤ n) {m : ℕ} (hm : m ≠ 0) (k : ℕ → ℕ) :
    ∃ U : Finset (Mat n ℤ), wt n ν k ≤ (m : ℝ) ^ (n * n) * U.card ∧
      ∀ u ∈ U, Iso (Anu n ν) u ∧ Upper (u - 1) ∧ WB (cayC n) (sc ν k) (castM ℝ u) ∧
        ∃ V : Mat n ℤ, u = 1 + (m : ℤ) • V := by
  classical
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hm0 : (0 : ℝ) < m := by linarith
  let r : FIdx n ν → ℝ := fun p => sc ν k p.1.2 / sc ν k p.1.1
  have hr : ∀ p, 0 < r p := fun p => div_pos (sc_pos _ _ _) (sc_pos _ _ _)
  let box : Finset (FIdx n ν → ℕ) := Fintype.piFinset fun p => range (⌊r p / m⌋₊ + 1)
  let t : (FIdx n ν → ℕ) → Fin n → Fin n → ℤ := fun c i j =>
    if h : Free ν i j then (c ⟨(i, j), h⟩ : ℤ) else 0
  let N₀ : (FIdx n ν → ℕ) → Mat n ℤ := fun c => Anu n ν * skewW ν (t c)
  let N : (FIdx n ν → ℕ) → Mat n ℤ := fun c => (m : ℤ) • N₀ c
  have hup : ∀ c, Upper (N c) := fun c i j h => by
    simp only [N, N₀, Matrix.smul_apply, upper_lie hν (t c) i j h, smul_zero]
  have hlie : ∀ c, (N c)ᵀ * Anu n ν = -(Anu n ν * N c) := fun c => by
    simp only [N, N₀, transpose_smul, smul_mul_assoc, mul_smul_comm, lie_skew hν, smul_neg]
  refine ⟨box.image fun c => cay (N c), ?_, fun u hu => ?_⟩
  · rw [card_image_of_injective _ fun c c' e => ?_]
    · have hcard : (Fintype.card (FIdx n ν)) ≤ n * n := by
        simpa using Fintype.card_subtype_le fun p : Fin n × Fin n => Free ν p.1 p.2
      rw [← prod_free hν k, ← prod_fidx fun i j => sc ν k j / sc ν k i]
      calc ∏ p, r p ≤ ∏ p : FIdx n ν, (m : ℝ) * ((⌊r p / m⌋₊ + 1 : ℕ) : ℝ) :=
            prod_le_prod₀ (fun p _ => (hr p).le) fun p _ => by
              push_cast
              rw [← div_le_iff₀' hm0]; exact (Nat.lt_floor_add_one _).le
        _ = (m : ℝ) ^ Fintype.card (FIdx n ν) * box.card := by
            rw [prod_mul_distrib, prod_const, card_univ]; simp [box]
        _ ≤ _ := by gcongr
    · have e' : N₀ c = N₀ c' := by
        have := cay_inj (hup c) (hup c') e
        ext i j
        have := congrFun (congrFun this i) j
        simp only [N, Matrix.smul_apply, smul_eq_mul] at this
        exact mul_left_cancel₀ (by exact_mod_cast hm) this
      have e'' : skewW ν (t c) = skewW ν (t c') := by
        have := congrArg (Anu n ν * ·) e'
        simpa only [N₀, ← Matrix.mul_assoc, Anu_sq, Matrix.one_mul] using this
      ext ⟨⟨i, j⟩, hf⟩
      have := congrFun (congrFun e'' (pr ν i)) j
      simpa [skewW, pr_pr, hf, t] using this
  · obtain ⟨c, hc, rfl⟩ := mem_image.1 hu
    refine ⟨⟨det_of_upper (cay_upper (hup c)), cay_iso (hup c) (hlie c)⟩, cay_upper (hup c),
      wb_cay (sc_pos ν k) ?_, (2 : ℤ) • (N₀ c * geom (N c)), ?_⟩
    · have : N c = Anu n ν * skewW ν fun i j => m * t c i j := by
        simp only [N, N₀, ← mul_smul_comm]; congr 1
        ext a b; simp only [skewW, of_apply, Matrix.smul_apply, smul_eq_mul]
        split_ifs <;> simp
      rw [this]
      refine wb_lie hν k fun i j hf => ?_
      have h1 := Nat.lt_succ_iff.1 (mem_range.1 (Fintype.mem_piFinset.1 hc ⟨(i, j), hf⟩))
      have h2 := (Nat.le_floor_iff (div_pos (hr _) hm0).le).1 h1
      rw [le_div_iff₀' hm0] at h2
      simp only [t, dif_pos hf]
      push_cast
      rwa [abs_of_nonneg (by positivity)]
    · rw [cay, smul_mul_assoc, smul_comm]

end
end Inputs.BB
