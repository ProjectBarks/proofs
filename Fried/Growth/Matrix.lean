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

public import Fried.Contracts

/-! Penner matrices: primitivity (Fathi, Prop. 5.3), a positive eigenvector, and the
two-sided exponential growth of intersection vectors. -/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Fried.Growth

open Matrix Finset

/-- Two-sided exponential growth at rate `ρ`. -/
def GrowsAt (s : ℕ → ℝ) (ρ : ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n, c * ρ ^ n ≤ s n ∧ s n ≤ C * ρ ^ n

lemma GrowsAt.unique {s : ℕ → ℝ} {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ)
    (h1 : GrowsAt s ρ) (h2 : GrowsAt s σ) : ρ = σ := by
  have key : ∀ {ρ σ : ℝ}, 0 < ρ → 0 < σ → GrowsAt s ρ → GrowsAt s σ → ρ ≤ σ := by
    intro ρ σ hρ hσ h1 h2
    obtain ⟨c, _, hc, _, lo⟩ := h1
    obtain ⟨_, C, _, hC, hi⟩ := h2
    by_contra hlt
    push Not at hlt
    have : 1 < ρ / σ := (one_lt_div hσ).2 hlt
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C / c) this
    rw [div_pow, div_lt_div_iff₀ hc (by positivity)] at hn
    have := (lo n).1.trans (hi n).2
    nlinarith
  exact le_antisymm (key hρ hσ h1 h2) (key hσ hρ h2 h1)

lemma GrowsAt.of_bounds {s t : ℕ → ℝ} {ρ a b : ℝ} (h : GrowsAt s ρ) (ha : 0 < a) (hb : 0 < b)
    (ht : ∀ n, a * s n ≤ t n ∧ t n ≤ b * s n) : GrowsAt t ρ := by
  obtain ⟨c, C, hc, hC, h⟩ := h
  exact ⟨a * c, b * C, by positivity, by positivity, fun n =>
    ⟨by rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left (h n).1 ha.le).trans (ht n).1,
     by rw [mul_assoc]; exact (ht n).2.trans (mul_le_mul_of_nonneg_left (h n).2 hb.le)⟩⟩

lemma GrowsAt.tendsto {s : ℕ → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (h : GrowsAt s ρ) :
    Filter.Tendsto (fun n : ℕ => s n ^ (1 / (n : ℝ))) Filter.atTop (nhds ρ) := by
  obtain ⟨c, C, hc, hC, h⟩ := h
  have lim : ∀ {a : ℝ}, 0 < a →
      Filter.Tendsto (fun n : ℕ => a ^ (1 / (n : ℝ)) * ρ) Filter.atTop (nhds ρ) := by
    intro a ha
    have h0 : Filter.Tendsto (fun n : ℕ => 1 / (n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have := ((Real.continuous_const_rpow ha.ne').tendsto 0).comp h0
    simpa using this.mul_const ρ
  have eq : ∀ {a : ℝ} {n : ℕ}, 0 < a → n ≠ 0 → (a * ρ ^ n) ^ (1 / (n : ℝ)) = a ^ (1 / (n : ℝ)) * ρ := by
    intro a n ha hn
    rw [Real.mul_rpow ha.le (by positivity), one_div, Real.pow_rpow_inv_natCast hρ.le hn]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (lim hc) (lim hC) ?_ ?_
  · filter_upwards [Filter.eventually_ne_atTop 0] with n hn
    rw [← eq hc hn]
    exact Real.rpow_le_rpow (by positivity) (h n).1 (by positivity)
  · filter_upwards [Filter.eventually_ne_atTop 0] with n hn
    rw [← eq hC hn]
    exact Real.rpow_le_rpow (le_trans (by positivity) (h n).1) (h n).2 (by positivity)

section Perron
variable {V : Type} [Fintype V] [DecidableEq V]

lemma mulVec_mono {M : Matrix V V ℝ} (hM : ∀ i j, 0 ≤ M i j) {x y : V → ℝ}
    (h : ∀ i, x i ≤ y i) (i : V) : (M *ᵥ x) i ≤ (M *ᵥ y) i :=
  sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hM i j)

lemma mulVec_nonneg {M : Matrix V V ℝ} (hM : ∀ i j, 0 ≤ M i j) {x : V → ℝ}
    (h : ∀ i, 0 ≤ x i) (i : V) : 0 ≤ (M *ᵥ x) i :=
  sum_nonneg fun j _ => mul_nonneg (hM i j) (h j)

lemma mulVec_pos {M : Matrix V V ℝ} (hM : ∀ i j, 0 < M i j) {x : V → ℝ}
    (h : ∀ i, 0 ≤ x i) {j : V} (hj : 0 < x j) (i : V) : 0 < (M *ᵥ x) i :=
  sum_pos' (fun k _ => mul_nonneg (hM i k).le (h k)) ⟨j, mem_univ _, mul_pos (hM i j) hj⟩

lemma pow_nonneg' {M : Matrix V V ℝ} (hM : ∀ i j, 0 ≤ M i j) (n : ℕ) (i j : V) :
    0 ≤ (M ^ n) i j := by
  induction n generalizing i j with
  | zero => rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]; exact sum_nonneg fun k _ => mul_nonneg (ih _ _) (hM _ _)

lemma exists_pos_le {f : V → ℝ} (hf : ∀ i, 0 < f i) : ∃ ε > 0, ∀ i, ε ≤ f i := by
  rcases isEmpty_or_nonempty V with h | h
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  · obtain ⟨i, -, hi⟩ := exists_min_image univ f univ_nonempty
    exact ⟨f i, hf i, fun j => hi j (mem_univ _)⟩

/-- Collatz–Wielandt: a nonnegative primitive matrix has a positive eigenvector. -/
theorem exists_perron [Nonempty V] {M : Matrix V V ℝ} (hM : ∀ i j, 0 ≤ M i j) {k : ℕ}
    (hk0 : 0 < k) (hk : ∀ i j, 0 < (M ^ k) i j) :
    ∃ (ρ : ℝ) (p : V → ℝ), 0 < ρ ∧ (∀ i, 0 < p i) ∧ M *ᵥ p = ρ • p := by
  set T : ℝ := ∑ i, ∑ j, M i j + 1 with hT
  have hrow : ∀ i, ∑ j, M i j ≤ ∑ i, ∑ j, M i j := fun i =>
    single_le_sum (f := fun i => ∑ j, M i j) (fun i _ => sum_nonneg fun j _ => hM i j) (mem_univ i)
  have hT0 : 0 ≤ ∑ i, ∑ j, M i j := sum_nonneg fun i _ => sum_nonneg fun j _ => hM i j
  let K : Set (ℝ × (V → ℝ)) := {q | 0 ≤ q.1 ∧ q.1 ≤ T ∧ (∀ i, 0 ≤ q.2 i) ∧ ∑ i, q.2 i = 1 ∧
    ∀ i, q.1 * q.2 i ≤ (M *ᵥ q.2) i}
  have hKc : IsClosed K := by
    have c1 : IsClosed {q : ℝ × (V → ℝ) | 0 ≤ q.1} := isClosed_le continuous_const continuous_fst
    have c2 : IsClosed {q : ℝ × (V → ℝ) | q.1 ≤ T} := isClosed_le continuous_fst continuous_const
    have c3 : IsClosed {q : ℝ × (V → ℝ) | ∀ i, 0 ≤ q.2 i} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop)
    have c4 : IsClosed {q : ℝ × (V → ℝ) | ∑ i, q.2 i = 1} := isClosed_eq (by fun_prop) continuous_const
    have c5 : IsClosed {q : ℝ × (V → ℝ) | ∀ i, q.1 * q.2 i ≤ (M *ᵥ q.2) i} := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun i => isClosed_le (by fun_prop) ?_
      simp only [mulVec, dotProduct]; fun_prop
    exact c1.inter (c2.inter (c3.inter (c4.inter c5)))
  have hle1 : ∀ {x : V → ℝ}, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 → ∀ i, x i ≤ 1 := fun hx hs i =>
    hs ▸ single_le_sum (fun j _ => hx j) (mem_univ i)
  have hK : IsCompact K := by
    refine (isCompact_Icc (a := ((0 : ℝ), (0 : V → ℝ))) (b := (T, fun _ => 1))).of_isClosed_subset hKc ?_
    rintro ⟨t, x⟩ ⟨h1, h2, h3, h4, -⟩
    exact ⟨⟨h1, h3⟩, ⟨h2, hle1 h3 h4⟩⟩
  have hbd : ∀ {t : ℝ} {x : V → ℝ}, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 →
      (∀ i, t * x i ≤ (M *ᵥ x) i) → t ≤ T := by
    intro t x hx hs ht
    have : ∑ i, t * x i ≤ ∑ i, ∑ j, M i j := sum_le_sum fun i _ => (ht i).trans
      (sum_le_sum fun j _ => mul_le_of_le_one_right (hM i j) (hle1 hx hs j))
    rw [← mul_sum, hs, mul_one] at this
    linarith
  obtain ⟨v0⟩ := ‹Nonempty V›
  have h0 : ∀ i, 0 ≤ (Pi.single v0 1 : V → ℝ) i := fun i => by
    rw [Pi.single_apply]; split_ifs <;> norm_num
  have hne : K.Nonempty := ⟨(0, Pi.single v0 1), le_rfl, by show (0:ℝ) ≤ T; linarith, h0,
    by simp, fun i => by simpa using mulVec_nonneg hM h0 i⟩
  obtain ⟨⟨t, x⟩, ⟨ht0, -, hx, hs, htx⟩, hmax⟩ := hK.exists_isMaxOn hne continuous_fst.continuousOn
  simp only at ht0 hx hs htx
  obtain ⟨j0, hj0⟩ : ∃ j, 0 < x j := by
    by_contra h; push Not at h
    have : ∑ i, x i ≤ 0 := sum_nonpos fun i _ => h i
    linarith
  set y := (M ^ k) *ᵥ x with hy
  have hypos : ∀ i, 0 < y i := mulVec_pos hk hx hj0
  have hcomm : M *ᵥ y = (M ^ k) *ᵥ (M *ᵥ x) := by
    rw [hy, mulVec_mulVec, mulVec_mulVec, ← pow_succ, ← pow_succ']
  have hdiff : M *ᵥ y - t • y = (M ^ k) *ᵥ (M *ᵥ x - t • x) := by
    rw [hcomm, mulVec_sub, mulVec_smul]
  have hd0 : ∀ i, 0 ≤ (M *ᵥ x - t • x) i := fun i => by simpa using htx i
  have hY : 0 < ∑ i, y i := sum_pos (fun i _ => hypos i) ⟨v0, mem_univ _⟩
  have improve : ∀ ε, 0 < ε → (∀ i, (t + ε) * y i ≤ (M *ᵥ y) i) → False := by
    intro ε hε hle
    set z := (∑ i, y i)⁻¹ • y
    have hz : ∀ i, 0 ≤ z i := fun i => by
      simp only [z, Pi.smul_apply, smul_eq_mul]; exact mul_nonneg (inv_nonneg.2 hY.le) (hypos i).le
    have hzs : ∑ i, z i = 1 := by
      simp only [z, Pi.smul_apply, smul_eq_mul, ← mul_sum]; exact inv_mul_cancel₀ hY.ne'
    have hzt : ∀ i, (t + ε) * z i ≤ (M *ᵥ z) i := fun i => by
      simp only [z, mulVec_smul, Pi.smul_apply, smul_eq_mul]
      rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (hle i) (inv_nonneg.2 hY.le)
    have : t + ε ≤ t := hmax (show (t + ε, z) ∈ K from ⟨by positivity, hbd hz hzs hzt, hz, hzs, hzt⟩)
    linarith
  have heq : M *ᵥ x = t • x := by
    by_contra hne
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
    have hj' : 0 < (M *ᵥ x - t • x) j :=
      lt_of_le_of_ne (hd0 j) (fun h => hj (sub_eq_zero.1 h.symm))
    have hpos : ∀ i, 0 < ((M *ᵥ y) i - t * y i) / y i := fun i => by
      have := mulVec_pos hk hd0 hj' i
      rw [← hdiff] at this
      exact div_pos this (hypos i)
    obtain ⟨ε, hε, hεle⟩ := exists_pos_le hpos
    refine improve ε hε fun i => ?_
    have := (le_div_iff₀ (hypos i)).1 (hεle i)
    linarith
  have hMy : M *ᵥ y = t • y := by rw [hcomm, heq, mulVec_smul]
  have htpos : 0 < t := by
    refine lt_of_le_of_ne ht0 fun h => ?_
    subst h
    have h0 : M *ᵥ y = 0 := by simpa using hMy
    have := mulVec_pos hk (fun i => (hypos i).le) (hypos v0) v0
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0.ne'
    rw [pow_succ, ← mulVec_mulVec, h0, mulVec_zero] at this
    exact lt_irrefl _ this
  exact ⟨t, y, htpos, hypos, hMy⟩

lemma isSpectralRadius_of_pos {M : Matrix V V ℝ} (hM : ∀ u t, 0 ≤ M u t) {ρ : ℝ}
    {w : V → ℝ} (hw : ∀ u, 0 < w u) (hMw : M *ᵥ w = ρ • w) [Nonempty V] :
    IsSpectralRadius M ρ := by
  refine ⟨⟨w, fun h => (hw (Classical.arbitrary V)).ne' (congrFun h _), hMw⟩, ?_⟩
  intro z y hy hMy
  obtain ⟨u0, hu0⟩ := Function.ne_iff.1 hy
  obtain ⟨u, -, hu⟩ := exists_max_image univ (fun u => ‖y u‖ / w u) ⟨u0, mem_univ _⟩
  set r := ‖y u‖ / w u with hr
  have hr0 : 0 < r := lt_of_lt_of_le (div_pos (norm_pos_iff.2 hu0) (hw u0)) (hu u0 (mem_univ _))
  have h1 : ‖z‖ * ‖y u‖ ≤ r * (ρ * w u) := by
    have e1 : z * y u = ∑ t, (M u t : ℂ) * y t := (congrFun hMy u).symm
    have e2 : ρ * w u = ∑ t, M u t * w t := (congrFun hMw u).symm
    rw [← norm_mul, e1, e2, mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun t _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hM u t), mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (hw t)).1 (hu t (mem_univ _))) (hM u t)
  have : r * (ρ * w u) = ρ * ‖y u‖ := by rw [hr]; field_simp [(hw u).ne']
  rw [this] at h1
  exact le_of_mul_le_mul_right h1 ((div_pos_iff_of_pos_right (hw u)).1 hr0)

lemma pow_mulVec_eig {M : Matrix V V ℝ} {ρ : ℝ} {p : V → ℝ} (h : M *ᵥ p = ρ • p) (n : ℕ) :
    (M ^ n) *ᵥ p = ρ ^ n • p := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ']

/-- A positive functional of the orbit of a nonzero nonnegative vector grows at rate `ρ`. -/
theorem growsAt_orbit {M : Matrix V V ℝ} (hM : ∀ i j, 0 ≤ M i j) {k : ℕ}
    (hk : ∀ i j, 0 < (M ^ k) i j) {ρ : ℝ} (hρ : 0 < ρ) {p : V → ℝ} (hp : ∀ i, 0 < p i)
    (hMp : M *ᵥ p = ρ • p) {l : V → ℝ} (hl : ∀ i, 0 < l i) {x : V → ℝ} (hx : ∀ i, 0 ≤ x i)
    {j : V} (hj : 0 < x j) : GrowsAt (fun n => l ⬝ᵥ ((M ^ n) *ᵥ x)) ρ := by
  have hdot : ∀ {a b : V → ℝ}, (∀ i, a i ≤ b i) → l ⬝ᵥ a ≤ l ⬝ᵥ b := fun h =>
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hl i).le
  have hlp : 0 < l ⬝ᵥ p := sum_pos (fun i _ => mul_pos (hl i) (hp i)) ⟨j, mem_univ _⟩
  have horb : ∀ n i, 0 ≤ ((M ^ n) *ᵥ x) i := fun n => mulVec_nonneg (pow_nonneg' hM n) hx
  have hshift : ∀ n m, (M ^ (n + m)) *ᵥ x = (M ^ n) *ᵥ ((M ^ m) *ᵥ x) := fun n m => by
    rw [pow_add, mulVec_mulVec]
  -- every value is positive
  have hval : ∀ n, 0 < l ⬝ᵥ ((M ^ n) *ᵥ x) := fun n => by
    by_contra hneg
    push Not at hneg
    have hz : (M ^ n) *ᵥ x = 0 := by
      ext i
      by_contra hi
      have : 0 < (M ^ n *ᵥ x) i := lt_of_le_of_ne (horb n i) (Ne.symm hi)
      exact absurd (sum_pos' (fun i _ => mul_nonneg (hl i).le (horb n i))
        ⟨i, mem_univ _, mul_pos (hl i) this⟩) (not_lt.2 hneg)
    have h2 : 0 < ((M ^ n) *ᵥ ((M ^ k) *ᵥ x)) j := by
      obtain ⟨ε, hε, hle⟩ := exists_pos_le (f := fun i => ((M ^ k) *ᵥ x) i / p i)
        fun i => div_pos (mulVec_pos hk hx hj i) (hp i)
      have := mulVec_mono (pow_nonneg' hM n) (x := ε • p) (y := (M ^ k) *ᵥ x)
        (fun i => (le_div_iff₀ (hp i)).1 (hle i)) j
      rw [mulVec_smul, pow_mulVec_eig hMp] at this
      exact lt_of_lt_of_le (mul_pos hε (mul_pos (pow_pos hρ n) (hp j))) this
    rw [← hshift, add_comm, hshift, hz, mulVec_zero] at h2
    exact lt_irrefl _ h2
  set C0 : ℝ := ∑ i, x i / p i + 1
  have hC0 : 0 < C0 := by
    have : 0 ≤ ∑ i, x i / p i := sum_nonneg fun i _ => div_nonneg (hx i) (hp i).le
    simp only [C0]; linarith
  have hxC : ∀ i, x i ≤ (C0 • p) i := fun i => by
    have : x i / p i ≤ ∑ i, x i / p i :=
      single_le_sum (f := fun i => x i / p i) (fun i _ => div_nonneg (hx i) (hp i).le) (mem_univ i)
    exact (div_le_iff₀ (hp i)).1 (by simp only [C0]; linarith)
  obtain ⟨ε, hε, hle⟩ := exists_pos_le (f := fun i => ((M ^ k) *ᵥ x) i / p i)
    fun i => div_pos (mulVec_pos hk hx hj i) (hp i)
  have hlow : ∀ n, ε * (l ⬝ᵥ p) / ρ ^ k * ρ ^ (n + k) ≤ l ⬝ᵥ ((M ^ (n + k)) *ᵥ x) := fun n => by
    have := hdot (mulVec_mono (pow_nonneg' hM n) (x := ε • p) (y := (M ^ k) *ᵥ x)
        (fun i => (le_div_iff₀ (hp i)).1 (hle i)))
    rw [mulVec_smul, pow_mulVec_eig hMp, dotProduct_smul, dotProduct_smul, ← hshift] at this
    simp only [smul_eq_mul] at this
    have e : ε * (l ⬝ᵥ p) / ρ ^ k * ρ ^ (n + k) = ε * (ρ ^ n * (l ⬝ᵥ p)) := by
      rw [pow_add]; field_simp
    rwa [e]
  obtain ⟨c, hc, hcle⟩ := exists_pos_le (V := Fin (k + 1))
    (f := fun m => if m.1 = k then ε * (l ⬝ᵥ p) / ρ ^ k else (l ⬝ᵥ ((M ^ m.1) *ᵥ x)) / ρ ^ m.1)
    fun m => by split_ifs; exacts [by positivity, div_pos (hval _) (by positivity)]
  refine ⟨c, C0 * (l ⬝ᵥ p), hc, by positivity, fun n => ⟨?_, ?_⟩⟩
  · rcases lt_or_ge n k with hn | hn
    · have := hcle ⟨n, by omega⟩
      simp only [hn.ne, ite_false] at this
      exact (le_div_iff₀ (by positivity)).1 this
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      have := hcle ⟨k, by omega⟩
      simp only [ite_true] at this
      exact (mul_le_mul_of_nonneg_right this (by positivity)).trans (hlow m)
  · have := hdot (mulVec_mono (pow_nonneg' hM n) hxC)
    rw [mulVec_smul, pow_mulVec_eig hMp, dotProduct_smul, dotProduct_smul] at this
    simp only [smul_eq_mul] at this
    linarith

end Perron
section Penner
variable {V : Type} [Fintype V] [DecidableEq V]

/-- One factor `I + D_v Ω` of `penner`. -/
def gen1 (Ω : Matrix V V ℕ) (v : V) : Matrix V V ℕ :=
  (1 : Matrix V V ℕ) + Matrix.of fun u t => if u = v then Ω v t else 0

/-- The real matrix underlying a natural matrix. -/
def toR (M : Matrix V V ℕ) : Matrix V V ℝ := M.map fun k : ℕ => (k : ℝ)

lemma toR_apply (M : Matrix V V ℕ) (i j : V) : toR M i j = M i j := rfl

lemma toR_mul (M N : Matrix V V ℕ) : toR (M * N) = toR M * toR N :=
  Matrix.map_mul (f := Nat.castRingHom ℝ)

lemma toR_pow (M : Matrix V V ℕ) (n : ℕ) : toR (M ^ n) = toR M ^ n :=
  Matrix.map_pow M (Nat.castRingHom ℝ) n

lemma penner_nil (Ω : Matrix V V ℕ) : penner Ω [] = 1 := rfl

lemma penner_cons (Ω : Matrix V V ℕ) (v : V) (w : List V) :
    penner Ω (v :: w) = penner Ω w * gen1 Ω v := by
  simp [penner, gen1]

lemma penner_append (Ω : Matrix V V ℕ) (w w' : List V) :
    penner Ω (w ++ w') = penner Ω w' * penner Ω w := by
  simp [penner]

lemma gen1_apply (Ω : Matrix V V ℕ) (v u t : V) :
    gen1 Ω v u t = (if u = t then 1 else 0) + if u = v then Ω v t else 0 := rfl

lemma gen1_mulVec (Ω : Matrix V V ℕ) (v : V) (x : V → ℕ) :
    gen1 Ω v *ᵥ x = x + Pi.single v ((Ω *ᵥ x) v) := by
  ext u
  simp only [mulVec, dotProduct, gen1_apply, add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul,
    sum_ite_eq, mem_univ, ite_true, Pi.add_apply, Pi.single_apply]
  split_ifs <;> simp

/-- Fathi's Lemma 5.1 in matrix form: twisting about `v` adds `I v * Ω v u` to `I u`. -/
lemma vecMul_gen1 (Ω : Matrix V V ℕ) (v : V) (I : V → ℕ) :
    I ᵥ* gen1 Ω v = fun u => I u + I v * Ω v u := by
  ext u
  simp only [vecMul, dotProduct, gen1_apply, mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero,
    sum_ite_eq', mem_univ, ite_true]

lemma mul_gen1_ge (Ω M : Matrix V V ℕ) (v u t : V) :
    M u t ≤ (M * gen1 Ω v) u t ∧ (M * gen1 Ω v) u t = M u t + M u v * Ω v t := by
  have : (M * gen1 Ω v) u t = M u t + M u v * Ω v t := congrFun (vecMul_gen1 Ω v (M u)) t
  exact ⟨this ▸ Nat.le_add_right _ _, this⟩

lemma gen1_mul_apply (Ω M : Matrix V V ℕ) (v u t : V) :
    (gen1 Ω v * M) u t = M u t + if u = v then (Ω * M) v t else 0 := by
  have := congrFun (gen1_mulVec Ω v fun s => M s t) u
  simp only [Pi.add_apply, Pi.single_apply] at this
  exact this

lemma one_le_penner (Ω : Matrix V V ℕ) (w : List V) (u : V) : 1 ≤ penner Ω w u u := by
  induction w with
  | nil => simp [penner_nil]
  | cons v w ih => rw [penner_cons]; exact ih.trans (mul_gen1_ge Ω _ v u u).1

/-- Fathi, Prop. 5.3: `penner Ω w ≥ 1 + Ω` when every letter occurs. -/
lemma penner_ge (Ω : Matrix V V ℕ) (w : List V) (u t : V) (hu : u ∈ w) :
    (1 + Ω) u t ≤ penner Ω w u t := by
  induction w with
  | nil => simp at hu
  | cons v w ih =>
    rw [penner_cons, (mul_gen1_ge Ω _ v u t).2]
    by_cases h : u ∈ w
    · exact (ih h).trans (Nat.le_add_right _ _)
    · obtain rfl : u = v := by simpa [h] using hu
      have h1 := one_le_penner Ω w u
      rw [Matrix.add_apply, Matrix.one_apply]
      refine Nat.add_le_add ?_ (Nat.le_mul_of_pos_left _ h1)
      split_ifs with e
      · exact e ▸ h1
      · exact Nat.zero_le _

lemma pow_mono' {A B : Matrix V V ℕ} (h : ∀ i j, A i j ≤ B i j) (n : ℕ) (i j : V) :
    (A ^ n) i j ≤ (B ^ n) i j := by
  induction n generalizing i j with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    exact sum_le_sum fun k _ => Nat.mul_le_mul (ih _ _) (h _ _)

/-- Fathi's matrix `∏ (I + Ω D_v)` acting on intersection vectors, first letter acting first.
It is the transpose of `penner Ω w.reverse`. -/
def fathi (Ω : Matrix V V ℕ) (w : List V) : Matrix V V ℕ := (penner Ω w.reverse)ᵀ

lemma fathi_cons (Ω : Matrix V V ℕ) (v : V) (w : List V) :
    fathi Ω (v :: w) = fathi Ω w * (gen1 Ω v)ᵀ := by
  have : penner Ω [v] = gen1 Ω v := by simp [penner_cons, penner_nil]
  rw [fathi, List.reverse_cons, penner_append, this, transpose_mul, fathi]

lemma gen1T_mulVec (Ω : Matrix V V ℕ) (v : V) (I : V → ℕ) :
    (gen1 Ω v)ᵀ *ᵥ I = fun u => I u + I v * Ω v u := by
  rw [mulVec_transpose, vecMul_gen1]

/-- `Ω` carries the action on weights to Fathi's action on intersection vectors. -/
lemma intertwine {Ω : Matrix V V ℕ} (hs : ∀ i j, Ω i j = Ω j i) (w : List V) :
    Ω * penner Ω w = fathi Ω w * Ω := by
  induction w with
  | nil => simp [penner_nil, fathi]
  | cons v w ih =>
    have h1 : Ω * gen1 Ω v = (gen1 Ω v)ᵀ * Ω := by
      ext u t
      rw [(mul_gen1_ge Ω Ω v u t).2]
      have := congrFun (gen1T_mulVec Ω v fun s => Ω s t) u
      rw [show ((gen1 Ω v)ᵀ * Ω) u t = Ω u t + Ω v t * Ω v u from this, hs u v]; ring
    rw [penner_cons, fathi_cons, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, h1, Matrix.mul_assoc]

lemma intertwine_pow {Ω : Matrix V V ℕ} (hs : ∀ i j, Ω i j = Ω j i) (w : List V) (n : ℕ)
    (x : V → ℕ) : (fathi Ω w ^ n) *ᵥ (Ω *ᵥ x) = Ω *ᵥ ((penner Ω w ^ n) *ᵥ x) := by
  rw [mulVec_mulVec, mulVec_mulVec]
  congr 1
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, Matrix.mul_assoc, ← intertwine hs, ← Matrix.mul_assoc, ih,
      Matrix.mul_assoc]

lemma bipartiteAdj_symm {A B : Type} (Ω : Matrix A B ℕ) (i j : A ⊕ B) :
    bipartiteAdj Ω i j = bipartiteAdj Ω j i := by
  cases i <;> cases j <;> rfl

/-- The matrix side of Fathi's theorem: for a good word on a connected symmetric intersection
matrix, `penner` is primitive, has spectral radius `ρ > 1`, and the total intersection of the
iterates of any nonzero weight vector grows at rate `ρ`. -/
theorem penner_growth [Nonempty V] {Ω : Matrix V V ℕ} (hs : ∀ i j, Ω i j = Ω j i)
    {w : List V} (hw : ∀ v, v ∈ w)
    (hconn : ∃ k : ℕ, ∀ i j, 0 < ((1 + Ω) ^ k) i j) (hnb : ∀ v, ∃ t, 0 < Ω v t) :
    ∃ ρ : ℝ, 1 < ρ ∧ IsSpectralRadius (toR (penner Ω w)) ρ ∧
      (∃ p : V → ℝ, (∀ i, 0 < p i) ∧ toR (penner Ω w) *ᵥ p = ρ • p) ∧
      ∀ x : V → ℕ, x ≠ 0 →
        GrowsAt (fun n => ((∑ i, (Ω *ᵥ ((penner Ω w ^ n) *ᵥ x)) i : ℕ) : ℝ)) ρ ∧
        GrowsAt (fun n => ((∑ i, ((penner Ω w ^ n) *ᵥ x) i : ℕ) : ℝ)) ρ := by
  obtain ⟨k, hk⟩ := hconn
  set M := penner Ω w with hMdef
  have hge : ∀ i j, (1 + Ω) i j ≤ M i j := fun i j => penner_ge Ω w i j (hw i)
  have hM : ∀ i j, 0 ≤ toR M i j := fun i j => Nat.cast_nonneg _
  have hprim : ∀ i j, 0 < (toR M ^ (k + 1)) i j := fun i j => by
    rw [← toR_pow, toR_apply, Nat.cast_pos, pow_succ, Matrix.mul_apply]
    exact lt_of_lt_of_le (Nat.mul_pos ((hk i j).trans_le (pow_mono' hge k i j))
      (one_le_penner Ω w j)) (single_le_sum (f := fun s => (M ^ k) i s * M s j)
        (fun _ _ => Nat.zero_le _) (mem_univ j))
  obtain ⟨ρ, p, hρ, hp, hMp⟩ := exists_perron hM k.succ_pos hprim
  have hrow : ∀ v, 0 < (toR Ω *ᵥ p) v := fun v => by
    obtain ⟨t, ht⟩ := hnb v
    exact sum_pos' (fun s _ => mul_nonneg (Nat.cast_nonneg _) (hp s).le)
      ⟨t, mem_univ _, mul_pos (Nat.cast_pos.2 ht) (hp t)⟩
  have hρ1 : 1 < ρ := by
    obtain v := Classical.arbitrary V
    have h1 : p v + (toR Ω *ᵥ p) v ≤ (toR M *ᵥ p) v := by
      have : p v = ((1 : Matrix V V ℝ) *ᵥ p) v := by rw [one_mulVec]
      rw [this]
      simp only [mulVec, dotProduct, ← sum_add_distrib, ← add_mul]
      refine sum_le_sum fun t _ => mul_le_mul_of_nonneg_right ?_ (hp t).le
      have := (Nat.cast_le (α := ℝ)).2 (hge v t)
      rw [Matrix.add_apply, Matrix.one_apply] at this
      rw [Matrix.one_apply, toR_apply, toR_apply]
      split_ifs at this ⊢ <;> simpa using this
    rw [hMp] at h1
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    nlinarith [hrow v, hp v]
  refine ⟨ρ, hρ1, isSpectralRadius_of_pos hM hp hMp, ⟨p, hp, hMp⟩, fun x hx => ?_⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
  let xr : V → ℝ := fun i => x i
  have hxr : ∀ n i, ((toR M ^ n) *ᵥ xr) i = ((M ^ n) *ᵥ x) i := fun n i => by
    rw [← toR_pow]; simp [mulVec, dotProduct, toR_apply, xr]
  have key := fun l hl => growsAt_orbit hM hprim hρ hp hMp (l := l) hl (x := xr)
    (fun i => Nat.cast_nonneg _) (j := j) (Nat.cast_pos.2 (Nat.pos_of_ne_zero hj))
  constructor
  · convert key (fun t => ∑ i, toR Ω i t) fun t => ?_ using 2 with n
    · simp only [dotProduct, hxr, sum_mul]
      rw [sum_comm]
      simp [mulVec, dotProduct, toR_apply]
    · obtain ⟨s, h⟩ := hnb t
      rw [hs] at h
      exact sum_pos' (fun _ _ => Nat.cast_nonneg _) ⟨s, mem_univ _, Nat.cast_pos.2 h⟩
  · convert key (fun _ => 1) (fun _ => one_pos) using 2 with n
    simp [dotProduct, hxr]

/-- Upper bound for the orbit of any nonnegative vector. -/
lemma orbit_le {M : Matrix V V ℝ} (hM : ∀ i j, 0 ≤ M i j) {ρ : ℝ} {p : V → ℝ}
    (hp : ∀ i, 0 < p i) (hMp : M *ᵥ p = ρ • p) {x : V → ℝ} (hx : ∀ i, 0 ≤ x i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n i, ((M ^ n) *ᵥ x) i ≤ C * ρ ^ n := by
  set c : ℝ := ∑ i, x i / p i
  have hc : 0 ≤ c := sum_nonneg fun i _ => div_nonneg (hx i) (hp i).le
  have hP : 0 ≤ ∑ i, p i := sum_nonneg fun i _ => (hp i).le
  refine ⟨c * ∑ i, p i, by positivity, fun n i => ?_⟩
  have hxc : ∀ i, x i ≤ (c • p) i := fun i => (div_le_iff₀ (hp i)).1
    (single_le_sum (f := fun i => x i / p i) (fun i _ => div_nonneg (hx i) (hp i).le) (mem_univ i))
  have h1 := mulVec_mono (pow_nonneg' hM n) hxc i
  rw [mulVec_smul, pow_mulVec_eig hMp] at h1
  simp only [Pi.smul_apply, smul_eq_mul] at h1
  have hpi : p i ≤ ∑ i, p i := single_le_sum (fun i _ => (hp i).le) (mem_univ i)
  rcases le_or_gt 0 (ρ ^ n) with h | h
  · calc _ ≤ c * (ρ ^ n * p i) := h1
      _ ≤ c * (ρ ^ n * ∑ i, p i) := by gcongr
      _ = _ := by ring
  · have h2 := mulVec_nonneg (pow_nonneg' hM n) (fun i => (hp i).le) i
    rw [pow_mulVec_eig hMp] at h2
    simp only [Pi.smul_apply, smul_eq_mul] at h2
    nlinarith [hp i]

lemma toR_mulVec (M : Matrix V V ℕ) (x : V → ℕ) (i : V) :
    (toR M *ᵥ fun j => (x j : ℝ)) i = ((M *ᵥ x) i : ℕ) := by
  simp [mulVec, dotProduct, toR_apply]

/-- In a connected bipartite intersection matrix with both sides nonempty, every curve crosses
another. -/
lemma exists_nb {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {Ω : Matrix (Fin a) (Fin b) ℕ}
    (hconn : ∃ k : ℕ, ∀ i j, 0 < ((1 + bipartiteAdj Ω) ^ k) i j) (v : Fin a ⊕ Fin b) :
    ∃ t, 0 < bipartiteAdj Ω v t := by
  by_contra h
  push Not at h
  obtain ⟨k, hk⟩ := hconn
  have hz : ∀ (k : ℕ) t, t ≠ v → ((1 + bipartiteAdj Ω) ^ k) v t = 0 := by
    intro k
    induction k with
    | zero => intro t ht; simp [Matrix.one_apply, Ne.symm ht]
    | succ k ih =>
      intro t ht
      rw [pow_succ', Matrix.mul_apply]
      refine sum_eq_zero fun s _ => ?_
      by_cases hs : s = v
      · rw [hs, ih t ht, mul_zero]
      · simp [Matrix.one_apply, Ne.symm hs, Nat.le_zero.1 (h s)]
  obtain ⟨t, ht⟩ : ∃ t, t ≠ v := by
    cases v with
    | inl => exact ⟨.inr ⟨0, hb⟩, by simp⟩
    | inr => exact ⟨.inl ⟨0, ha⟩, by simp⟩
  exact (hk v t).ne' (hz k t ht)

/-- `penner_growth` in the form taken by `Contract.Converse`. The test vector may be the
weight vector `Pi.single v 1` of any single curve `v`. -/
theorem penner_growth_bipartite {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {Ω : Matrix (Fin a) (Fin b) ℕ} {w : List (Fin a ⊕ Fin b)} (hw : ∀ v, v ∈ w)
    (hconn : ∃ k : ℕ, ∀ i j, 0 < ((1 + bipartiteAdj Ω) ^ k) i j) :
    ∃ ρ : ℝ, 1 < ρ ∧
      IsSpectralRadius ((penner (bipartiteAdj Ω) w).map (fun k : ℕ => (k : ℝ))) ρ ∧
      (∃ p, (∀ i, 0 < p i) ∧ toR (penner (bipartiteAdj Ω) w) *ᵥ p = ρ • p) ∧
      ∀ x : Fin a ⊕ Fin b → ℕ, x ≠ 0 →
        GrowsAt (fun n => ((∑ i, (bipartiteAdj Ω *ᵥ ((penner (bipartiteAdj Ω) w ^ n) *ᵥ x)) i :
          ℕ) : ℝ)) ρ ∧
        GrowsAt (fun n => ((∑ i, ((penner (bipartiteAdj Ω) w ^ n) *ᵥ x) i : ℕ) : ℝ)) ρ :=
  have : Nonempty (Fin a ⊕ Fin b) := ⟨.inl ⟨0, ha⟩⟩
  penner_growth (bipartiteAdj_symm Ω) hw hconn (exists_nb ha hb hconn)

/-- Fathi's matrix has the positive eigenvector `Ω p` with the same eigenvalue. -/
lemma fathi_eig {Ω : Matrix V V ℕ} (hs : ∀ i j, Ω i j = Ω j i) (hnb : ∀ v, ∃ t, 0 < Ω v t)
    {w : List V} {ρ : ℝ} {p : V → ℝ} (hp : ∀ i, 0 < p i) (hMp : toR (penner Ω w) *ᵥ p = ρ • p) :
    (∀ i, 0 < (toR Ω *ᵥ p) i) ∧ toR (fathi Ω w) *ᵥ (toR Ω *ᵥ p) = ρ • (toR Ω *ᵥ p) := by
  refine ⟨fun v => ?_, ?_⟩
  · obtain ⟨t, ht⟩ := hnb v
    exact sum_pos' (fun s _ => mul_nonneg (Nat.cast_nonneg _) (hp s).le)
      ⟨t, mem_univ _, mul_pos (Nat.cast_pos.2 ht) (hp t)⟩
  · rw [mulVec_mulVec, ← toR_mul, ← intertwine hs, toR_mul, ← mulVec_mulVec, hMp, mulVec_smul]

end Penner
end Fried.Growth
