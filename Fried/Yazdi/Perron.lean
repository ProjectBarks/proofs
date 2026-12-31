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

public import Fried.Algebra

/-! Perron's theorem for positive matrices and positivity of the dominant eigenvector of a
primitive matrix. -/

@[expose] public section

namespace Fried.Yazdi

open Finset Matrix

variable {n : ℕ}

lemma mulVec_apply' (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (i : Fin n) :
    (Q *ᵥ x) i = ∑ j, Q i j * x j := rfl

/-- A positive matrix sends a nonzero nonnegative vector to a positive vector. -/
lemma mulVec_pos {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : ∀ i j, 0 < Q i j) {x : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) {j : Fin n} (hj : 0 < x j) (i : Fin n) : 0 < (Q *ᵥ x) i :=
  sum_pos' (fun k _ => mul_nonneg (hQ i k).le (hx k)) ⟨j, mem_univ _, mul_pos (hQ i j) hj⟩

/-- **Perron's theorem**: a positive matrix has a positive eigenvector. -/
lemma perron_pos (hn : 0 < n) {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : ∀ i j, 0 < Q i j) :
    ∃ (v : Fin n → ℝ) (l : ℝ), (∀ i, 0 < v i) ∧ 0 < l ∧ Q *ᵥ v = l • v := by
  let i0 : Fin n := ⟨0, hn⟩
  set R : ℝ := (∑ i, ∑ j, Q i j) + 1 with hR
  have hR1 : 1 ≤ R := by
    have : 0 ≤ ∑ i, ∑ j, Q i j := sum_nonneg fun i _ => sum_nonneg fun j _ => (hQ i j).le
    linarith
  -- admissible pairs
  let K : Set ((Fin n → ℝ) × ℝ) := (Set.Icc 0 1 ×ˢ Set.Icc 0 R) ∩
    ({z | ∑ i, z.1 i = 1} ∩ ⋂ i, {z | z.2 * z.1 i ≤ ∑ j, Q i j * z.1 j})
  have hK : IsCompact K := by
    refine (isCompact_Icc.prod isCompact_Icc).inter_right (IsClosed.inter ?_ ?_)
    · exact isClosed_eq (by fun_prop) continuous_const
    · exact isClosed_iInter fun i => isClosed_le (by fun_prop) (by fun_prop)
  have hmem : ∀ (x : Fin n → ℝ) (r : ℝ), (∀ i, 0 ≤ x i) → ∑ i, x i = 1 → 0 ≤ r → r ≤ R →
      (∀ i, r * x i ≤ (Q *ᵥ x) i) → (x, r) ∈ K := by
    intro x r hx hs hr hrR h
    refine ⟨⟨⟨hx, fun i => ?_⟩, hr, hrR⟩, hs, Set.mem_iInter.2 h⟩
    change x i ≤ 1; rw [← hs]; exact single_le_sum (fun i _ => hx i) (mem_univ i)
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hne : K.Nonempty := ⟨_, hmem (fun _ => (n : ℝ)⁻¹) 0
    (fun i => by positivity) (by simp [hn']) le_rfl (by linarith)
    (fun i => by
      rw [zero_mul, mulVec_apply']
      exact sum_nonneg fun j _ => mul_nonneg (hQ i j).le (by positivity))⟩
  obtain ⟨⟨x, r⟩, ⟨⟨⟨hx, hx1⟩, hr, hrR⟩, hs, hle⟩, hmax⟩ :=
    hK.exists_isMaxOn hne continuous_snd.continuousOn
  have hx : ∀ i, 0 ≤ x i := hx
  have hs : ∑ i, x i = 1 := hs
  have hr : 0 ≤ r := hr
  have hle : ∀ i, r * x i ≤ (Q *ᵥ x) i := Set.mem_iInter.1 hle
  obtain ⟨j0, -, hj0⟩ : ∃ j ∈ univ, 0 < x j := by
    by_contra h; push Not at h
    have := sum_nonpos h; linarith
  have hQx := mulVec_pos hQ hx hj0
  set s := ∑ i, (Q *ᵥ x) i with hsdef
  have hs0 : 0 < s := sum_pos (fun i _ => hQx i) ⟨i0, mem_univ _⟩
  have hrs : r ≤ s := by
    have := sum_le_sum fun i (_ : i ∈ univ) => hle i
    rwa [← mul_sum, hs, mul_one] at this
  have hsR : s + 1 ≤ R := by
    rw [hR, hsdef]
    gcongr with i
    rw [mulVec_apply']; exact sum_le_sum fun j _ => mul_le_of_le_one_right (hQ i j).le (hx1 j)
  have heq : Q *ᵥ x = r • x := by
    by_contra hcon
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hcon
    let d : Fin n → ℝ := Q *ᵥ x - r • x
    have hd : ∀ i, 0 ≤ d i := fun i => sub_nonneg.2 (hle i)
    have hdk : 0 < d k := sub_pos.2 (lt_of_le_of_ne (hle k) (Ne.symm hk))
    let y : Fin n → ℝ := s⁻¹ • (Q *ᵥ x)
    have hy : ∀ i, 0 ≤ y i := fun i => mul_nonneg (inv_nonneg.2 hs0.le) (hQx i).le
    have hys : ∑ i, y i = 1 := by
      simp only [y, Pi.smul_apply, smul_eq_mul, ← mul_sum, ← hsdef]
      exact inv_mul_cancel₀ hs0.ne'
    have hgap : ∀ i, 0 < (Q *ᵥ y) i - r * y i := by
      intro i
      have : (Q *ᵥ y) i - r * y i = s⁻¹ * (Q *ᵥ d) i := by
        simp only [y, d, mulVec_smul, mulVec_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        ring
      rw [this]; exact mul_pos (inv_pos.2 hs0) (mulVec_pos hQ hd hdk i)
    obtain ⟨k1, -, hk1⟩ := exists_min_image univ (fun i => (Q *ᵥ y) i - r * y i)
      ⟨i0, mem_univ _⟩
    set e := min 1 ((Q *ᵥ y) k1 - r * y k1)
    have he : 0 < e := lt_min one_pos (hgap k1)
    have hin := hmem y (r + e) hy hys (by linarith) (by linarith [min_le_left 1 ((Q *ᵥ y) k1 - r * y k1)])
      (fun i => by
        have h1 : y i ≤ 1 := hys ▸ single_le_sum (fun i _ => hy i) (mem_univ i)
        have h2 : e ≤ (Q *ᵥ y) i - r * y i := (min_le_right _ _).trans (hk1 i (mem_univ _))
        nlinarith)
    have : r + e ≤ r := hmax hin
    linarith
  have hr0 : 0 < r := by
    have := hQx i0
    rw [heq] at this
    exact pos_of_mul_pos_left this (hx i0)
  refine ⟨x, r, fun i => ?_, hr0, heq⟩
  have := hQx i
  rw [heq] at this
  exact pos_of_mul_pos_right this hr

/-- The eigenspace of a positive eigenvector of a positive matrix is a line. -/
lemma eig_unique {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : ∀ i j, 0 < Q i j) {v w : Fin n → ℝ}
    {l : ℝ} (hv : ∀ i, 0 < v i) (hQv : Q *ᵥ v = l • v) (hQw : Q *ᵥ w = l • w) (i0 : Fin n) :
    ∃ c : ℝ, w = c • v := by
  obtain ⟨i, -, hi⟩ := exists_min_image univ (fun i => w i / v i) ⟨i0, mem_univ _⟩
  set c := w i / v i
  refine ⟨c, ?_⟩
  let d := w - c • v
  have hd : ∀ k, 0 ≤ d k := fun k => sub_nonneg.2 ((le_div_iff₀ (hv k)).1 (hi k (mem_univ _)))
  have hdi : d i = 0 := by simp [d, c, (hv i).ne']
  have hQd : Q *ᵥ d = l • d := by simp only [d, mulVec_sub, mulVec_smul, hQv, hQw, smul_sub, smul_comm l c]
  by_contra hcon
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hcon
  have := mulVec_pos hQ hd (lt_of_le_of_ne (hd k) fun e => hk (sub_eq_zero.1 e.symm)) i
  rw [hQd] at this
  simp [hdi] at this

lemma pow_mulVec_eig {A : Matrix (Fin n) (Fin n) ℝ} {w : Fin n → ℝ} {a : ℝ}
    (h : A *ᵥ w = a • w) (k : ℕ) : (A ^ k) *ᵥ w = a ^ k • w := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ']

/-- A positive eigenvector of a power of `A` is an eigenvector of `A`. -/
lemma eig_of_pow {A : Matrix (Fin n) (Fin n) ℝ} {k : ℕ} (hQ : ∀ i j, 0 < (A ^ k) i j)
    {v : Fin n → ℝ} {l : ℝ} (hv : ∀ i, 0 < v i) (hQv : (A ^ k) *ᵥ v = l • v) (i0 : Fin n) :
    ∃ b : ℝ, A *ᵥ v = b • v :=
  eig_unique hQ hv hQv (by
    rw [mulVec_mulVec, ← pow_succ, pow_succ', ← mulVec_mulVec, hQv, mulVec_smul]) i0

lemma dot_pos {u v : Fin n → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 ≤ v i) {j : Fin n}
    (hj : 0 < v j) : 0 < u ⬝ᵥ v :=
  sum_pos' (fun k _ => mul_nonneg (hu k).le (hv k)) ⟨j, mem_univ _, mul_pos (hu j) hj⟩

/-- For a primitive nonnegative matrix with spectral radius `ρ > 0`, every real eigenvector
for `ρ` is a multiple of a positive one. -/
lemma exists_pos_eig (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {k : ℕ} (hQ : ∀ i j, 0 < (A ^ k) i j) {ρ : ℝ} (hρ : 0 < ρ) (hspec : IsSpectralRadius A ρ) :
    ∃ v : Fin n → ℝ, (∀ i, 0 < v i) ∧ ∀ w, A *ᵥ w = ρ • w → ∃ c : ℝ, w = c • v := by
  let i0 : Fin n := ⟨0, hn⟩
  obtain ⟨⟨w0, hw0, hAw0⟩, hbd⟩ := hspec
  obtain ⟨v, l, hv, -, hQv⟩ := perron_pos hn hQ
  have hQt : ∀ i j, 0 < (Aᵀ ^ k) i j := fun i j => by rw [← transpose_pow]; exact hQ j i
  obtain ⟨u, l', hu, -, hQu⟩ := perron_pos hn hQt
  obtain ⟨b, hb⟩ := eig_of_pow hQ hv hQv i0
  obtain ⟨b', hb'⟩ := eig_of_pow hQt hu hQu i0
  rw [mulVec_transpose] at hb'
  have hdot : ∀ w, u ⬝ᵥ (A *ᵥ w) = b' * (u ⬝ᵥ w) := fun w => by
    rw [dotProduct_mulVec, hb', smul_dotProduct, smul_eq_mul]
  have huv : 0 < u ⬝ᵥ v := dot_pos hu (fun i => (hv i).le) (hv i0)
  have hbb : b' = b := by
    have := hdot v
    rw [hb, dotProduct_smul, smul_eq_mul] at this
    exact (mul_right_cancel₀ huv.ne' this).symm
  subst hbb
  -- upper bound
  have hb1 : b' ≤ ρ := by
    have := hbd b' (fun i => (v i : ℂ)) (fun e => (hv i0).ne' (by simpa using congrFun e i0)) (by
      funext i
      have := congrFun hb i
      simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, map_apply] at this ⊢
      exact_mod_cast this)
    rw [Complex.norm_real, Real.norm_eq_abs] at this
    exact (le_abs_self _).trans this
  -- lower bound
  have hb2 : ρ ≤ b' := by
    let a : Fin n → ℝ := fun i => |w0 i|
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hw0
    have hua : 0 < u ⬝ᵥ a := dot_pos hu (fun i => abs_nonneg _) (abs_pos.2 hj)
    have hle : ∀ i, ρ * a i ≤ (A *ᵥ a) i := by
      intro i
      have e : ρ * w0 i = ∑ j, A i j * w0 j := (congrFun hAw0 i).symm
      change ρ * |w0 i| ≤ ∑ j, A i j * |w0 j|
      rw [← abs_of_pos hρ, ← abs_mul, e]
      refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun j _ => ?_))
      rw [abs_mul, abs_of_nonneg (hA i j)]
    have : ρ * (u ⬝ᵥ a) ≤ u ⬝ᵥ (A *ᵥ a) := by
      rw [← smul_eq_mul, ← dotProduct_smul]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hle i) (hu i).le
    rw [hdot] at this
    exact le_of_mul_le_mul_right this hua
  obtain rfl := le_antisymm hb1 hb2
  exact ⟨v, hv, fun w hw => eig_unique hQ hv (pow_mulVec_eig hb k) (pow_mulVec_eig hw k) i0⟩

end Fried.Yazdi
