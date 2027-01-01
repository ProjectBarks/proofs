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

public import DegreeSixKernel.Imports
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-!
# Upper bounds for the number of points in an arc

A substitute for the Erdős–Turán inequality, used for the good cubes in the proof of
Proposition 18. The indicator of an arc of length about `1/K` is majorized by the Fejér
kernel of order `K`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CountCover.Disc

noncomputable section
open Finset Real

/-- The additive character `e(t) = exp(2πit)`. -/
def ex (t : ℝ) : ℂ := Complex.exp ((2 * π * t : ℝ) * Complex.I)

/-- Distance to the nearest integer. -/
def dist (t : ℝ) : ℝ := |t - round t|

theorem dist_nonneg (t : ℝ) : 0 ≤ dist t := abs_nonneg _

theorem dist_le (t : ℝ) (n : ℤ) : dist t ≤ |t - n| := round_le t n

theorem dist_neg (t : ℝ) : dist (-t) = dist t := by
  apply le_antisymm
  · refine (dist_le _ (-round t)).trans_eq ?_
    rw [dist, ← abs_neg]; congr 1; push_cast; ring
  · refine (dist_le _ (-round (-t))).trans_eq ?_
    rw [dist, ← abs_neg]; congr 1; push_cast; ring

theorem ex_add (s t : ℝ) : ex (s + t) = ex s * ex t := by
  unfold ex; rw [← Complex.exp_add]; congr 1; push_cast; ring

@[simp] theorem ex_zero : ex 0 = 1 := by simp [ex]

theorem ex_neg (t : ℝ) : ex (-t) = (starRingEnd ℂ) (ex t) := by
  unfold ex; rw [← Complex.exp_conj]; congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring

@[simp] theorem norm_ex (t : ℝ) : ‖ex t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem re_ex (t : ℝ) : (ex t).re = cos (2 * π * t) := Complex.exp_ofReal_mul_I_re _

theorem ex_int (n : ℤ) : ex n = 1 := by
  unfold ex; rw [← Complex.exp_int_mul_two_pi_mul_I n]; congr 1; push_cast; ring

theorem ex_sub_int (t : ℝ) (n : ℤ) : ex (t - n) = ex t := by
  have := ex_add (t - n) n
  rw [sub_add_cancel, ex_int, mul_one] at this; exact this.symm

theorem ex_nat_mul (n : ℕ) (t : ℝ) : ex (n * t) = ex t ^ n := by
  unfold ex; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

theorem ex_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) : ex (∑ i ∈ s, f i) = ∏ i ∈ s, ex (f i) := by
  unfold ex; rw [← Complex.exp_sum]; congr 1; push_cast; rw [mul_sum, sum_mul]

/-- The Dirichlet sum `∑_{j<K} e(j t)`. -/
def dir (K : ℕ) (t : ℝ) : ℂ := ∑ j ∈ range K, ex (j * t)

theorem norm_dir_le (K : ℕ) (t : ℝ) : ‖dir K t‖ ≤ K := by
  refine (norm_sum_le _ _).trans ?_; simp

theorem norm_ex_sub_one (t : ℝ) : 4 * dist t ≤ ‖ex t - 1‖ := by
  rw [← ex_sub_int t (round t)]
  have h : ex (t - round t) = Complex.exp (Complex.I * (2 * π * (t - round t) : ℝ)) := by
    unfold ex; rw [mul_comm]
  rw [h, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two]
  have h1 : |t - round t| ≤ 1 / 2 := abs_sub_round t
  have h2 : |sin (2 * π * (t - round t) / 2)| = sin (π * dist t) := by
    rw [show 2 * π * (t - round t) / 2 = π * (t - round t) by ring, dist]
    rcases le_total 0 (t - round t) with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg]
      exact sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [pi_pos, abs_le.1 h1])
    · rw [abs_of_nonpos h, mul_neg, sin_neg, abs_of_nonpos]
      rw [← neg_nonneg, ← sin_neg]
      exact sin_nonneg_of_nonneg_of_le_pi (by nlinarith [pi_pos]) (by nlinarith [pi_pos, abs_le.1 h1])
  rw [h2]
  have h3 := mul_le_sin (x := π * dist t) (mul_nonneg pi_pos.le (dist_nonneg t))
    (by unfold dist; nlinarith [pi_pos])
  have h4 : 2 / π * (π * dist t) = 2 * dist t := by field_simp
  linarith

/-- `dist t * ‖∑_{j<N} e(j t)‖ ≤ 1`. -/
theorem dist_mul_norm_dir_le (N : ℕ) (t : ℝ) : dist t * ‖dir N t‖ ≤ 1 := by
  have h : dir N t * (ex t - 1) = ex t ^ N - 1 := by
    unfold dir; simp_rw [ex_nat_mul]; exact geom_sum_mul _ _
  have h2 : ‖dir N t‖ * ‖ex t - 1‖ ≤ 2 := by
    rw [← norm_mul, h]
    refine (norm_sub_le _ _).trans ?_
    simp; norm_num
  have h3 := mul_le_mul_of_nonneg_left (norm_ex_sub_one t) (norm_nonneg (dir N t))
  nlinarith

/-- Near an integer the Dirichlet sum is large. -/
theorem le_norm_dir {K : ℕ} {t : ℝ} (h : 4 * K * dist t ≤ 1) : (K : ℝ) / 2 ≤ ‖dir K t‖ := by
  set s := t - round t with hs
  have hd : dir K t = dir K s := by
    unfold dir; refine sum_congr rfl fun j _ ↦ ?_
    rw [← ex_sub_int (j * t) (j * round t)]; congr 1; rw [hs]; push_cast; ring
  rw [hd]
  set m : ℝ := (K - 1) / 2
  have key : (K : ℝ) / 2 ≤ (ex (-(m * s)) * dir K s).re := by
    unfold dir; rw [mul_sum, Complex.re_sum]
    have : (K : ℝ) / 2 = ∑ _j ∈ range K, (1 / 2 : ℝ) := by simp; ring
    rw [this]
    refine sum_le_sum fun j hj ↦ ?_
    rw [← ex_add, re_ex]
    refine le_trans ?_ one_sub_sq_div_two_le_cos
    have hj' : (j : ℝ) + 1 ≤ K := by exact_mod_cast mem_range.1 hj
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hjm : |(j : ℝ) - m| ≤ K / 2 := abs_le.2 ⟨by simp only [m]; linarith, by simp only [m]; linarith⟩
    have habs : |2 * π * (-(m * s) + j * s)| ≤ 1 := by
      rw [show 2 * π * (-(m * s) + j * s) = (2 * π) * ((j - m) * s) by ring,
        abs_mul (2 * π), abs_mul ((j : ℝ) - m), abs_of_pos (by positivity : (0:ℝ) < 2 * π)]
      have : |(j : ℝ) - m| * |s| ≤ K / 2 * dist t :=
        mul_le_mul_of_nonneg_right hjm (abs_nonneg _)
      have h5 : 0 ≤ |(j : ℝ) - m| * |s| := by positivity
      nlinarith [pi_lt_four, pi_pos]
    have := sq_abs (2 * π * (-(m * s) + j * s))
    nlinarith [abs_nonneg (2 * π * (-(m * s) + j * s))]
  refine key.trans ((Complex.re_le_norm _).trans_eq ?_)
  rw [norm_mul, norm_ex, one_mul]

/-- The exponential sum of a finite family at frequency `ν`. -/
def esum {α : Type*} (U : Finset α) (t : α → ℝ) (ν : ℤ) : ℂ := ∑ u ∈ U, ex (ν * t u)

theorem norm_esum_neg {α : Type*} (U : Finset α) (t : α → ℝ) (ν : ℤ) :
    ‖esum U t (-ν)‖ = ‖esum U t ν‖ := by
  rw [← Complex.norm_conj (esum U t ν)]
  unfold esum; rw [map_sum]; congr 1
  refine sum_congr rfl fun u _ ↦ ?_
  rw [← ex_neg]; congr 1; push_cast; ring

/-- Upper bound for the number of members of a family in an arc of radius `1/(4K)`. -/
theorem card_le_of_esum {α : Type*} (U V : Finset α) (hV : V ⊆ U) (t : α → ℝ) (c : ℝ)
    {K : ℕ} (hK : 0 < K) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ ν : ℕ, 1 ≤ ν → ν < K → ‖esum U t ν‖ ≤ M)
    (harc : ∀ u ∈ V, 4 * K * dist (t u - c) ≤ 1) :
    (V.card : ℝ) ≤ 4 / K * U.card + 4 * M := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  -- lower bound
  have low : (V.card : ℝ) * (K / 2) ^ 2 ≤ ∑ u ∈ U, ‖dir K (t u - c)‖ ^ 2 := by
    calc (V.card : ℝ) * (K / 2) ^ 2 = ∑ _u ∈ V, ((K : ℝ) / 2) ^ 2 := by simp
      _ ≤ ∑ u ∈ V, ‖dir K (t u - c)‖ ^ 2 := sum_le_sum fun u hu ↦
          pow_le_pow_left₀ (by positivity) (le_norm_dir (harc u hu)) 2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hV fun _ _ _ ↦ by positivity
  -- expansion
  have exp1 : ∀ x : ℝ, ((‖dir K x‖ ^ 2 : ℝ) : ℂ) =
      ∑ j ∈ range K, ∑ k ∈ range K, ex ((((j : ℤ) - k : ℤ) : ℝ) * x) := by
    intro x
    have : ((‖dir K x‖ ^ 2 : ℝ) : ℂ) = dir K x * (starRingEnd ℂ) (dir K x) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [this]; unfold dir; rw [map_sum, sum_mul_sum]
    refine sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ ?_
    rw [← ex_neg, ← ex_add]; congr 1; push_cast; ring
  let term : ℕ → ℕ → ℂ := fun j k ↦
    ex (-((((j : ℤ) - k : ℤ) : ℝ) * c)) * esum U t ((j : ℤ) - k)
  have exp2 : ((∑ u ∈ U, ‖dir K (t u - c)‖ ^ 2 : ℝ) : ℂ) =
      ∑ j ∈ range K, ∑ k ∈ range K, term j k := by
    rw [Complex.ofReal_sum]; simp_rw [exp1]
    rw [sum_comm]; refine sum_congr rfl fun j _ ↦ ?_
    rw [sum_comm]; refine sum_congr rfl fun k _ ↦ ?_
    simp only [term, esum, mul_sum]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [← ex_add]; congr 1; ring
  have hterm : ∀ j ∈ range K, ∀ k ∈ range K, ‖term j k‖ ≤ (if j = k then (U.card : ℝ) else 0) + M := by
    intro j hj k hk
    simp only [term, norm_mul, norm_ex, one_mul]
    rw [mem_range] at hj hk
    rcases lt_trichotomy j k with h | rfl | h
    · rw [ite_eq_right h.ne, zero_add, ← norm_esum_neg,
        show -((j : ℤ) - k) = ((k - j : ℕ) : ℤ) by omega]
      exact hM _ (by omega) (by omega)
    · simp only [ite_true, sub_self]
      have : ‖esum U t 0‖ ≤ U.card := by simp [esum]
      linarith
    · rw [ite_eq_right h.ne', zero_add, show ((j : ℤ) - k) = ((j - k : ℕ) : ℤ) by omega]
      exact hM _ (by omega) (by omega)
  have up : ∑ u ∈ U, ‖dir K (t u - c)‖ ^ 2 ≤ K * U.card + K ^ 2 * M := by
    have h0 : 0 ≤ ∑ u ∈ U, ‖dir K (t u - c)‖ ^ 2 := sum_nonneg fun _ _ ↦ by positivity
    calc _ = ‖((∑ u ∈ U, ‖dir K (t u - c)‖ ^ 2 : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg h0]
      _ ≤ ∑ j ∈ range K, ∑ k ∈ range K, ((if j = k then (U.card : ℝ) else 0) + M) := by
          rw [exp2]
          exact (norm_sum_le _ _).trans (sum_le_sum fun j hj ↦
            (norm_sum_le _ _).trans (sum_le_sum (hterm j hj)))
      _ = _ := by
          simp only [sum_add_distrib, sum_ite_eq, sum_const, card_range, nsmul_eq_mul]
          rw [sum_congr rfl (g := fun _ ↦ (U.card : ℝ)) (fun j hj ↦ ite_eq_left hj)]
          simp; ring
  have hfin : (V.card : ℝ) * K ^ 2 ≤ (4 / K * U.card + 4 * M) * K ^ 2 := by
    have : (4 / K * U.card + 4 * M) * (K : ℝ) ^ 2 = 4 * (K * U.card + K ^ 2 * M) := by
      field_simp
    rw [this]; nlinarith
  exact le_of_mul_le_mul_right hfin (by positivity)

section Cube

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The box `{0,…,N-1}^ι`. -/
def box (ι : Type*) [Fintype ι] [DecidableEq ι] (N : ℕ) : Finset (ι → ℕ) :=
  Fintype.piFinset fun _ ↦ range N

theorem card_box (N : ℕ) : (box ι N).card = N ^ Fintype.card ι := by simp [box]

/-- The linear form `g · u`. -/
def lin (g : ι → ℝ) (u : ι → ℕ) : ℝ := ∑ i, g i * u i

/-- The linear form `g · x` on integer vectors. -/
def linZ (g : ι → ℝ) (x : ι → ℤ) : ℝ := ∑ i, g i * x i

/-- `g` is spread out: for each `1 ≤ ν < K` some `ν gᵢ` is at distance at least `ρ` from `ℤ`. -/
def Spread (g : ι → ℝ) (K : ℕ) (ρ : ℝ) : Prop :=
  ∀ ν : ℕ, 1 ≤ ν → ν < K → ∃ i, ρ ≤ dist (ν * g i)

theorem esum_box (N : ℕ) (g : ι → ℝ) (ν : ℤ) :
    esum (box ι N) (lin g) ν = ∏ i, dir N (ν * g i) := by
  unfold esum box dir
  rw [prod_univ_sum]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [lin, mul_sum, ex_sum]
  exact prod_congr rfl fun i _ ↦ by congr 1; ring

theorem norm_esum_box_le {N K : ℕ} {g : ι → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (hg : Spread g K ρ)
    {ν : ℕ} (h1 : 1 ≤ ν) (h2 : ν < K) :
    ‖esum (box ι N) (lin g) ν‖ ≤ (N : ℝ) ^ Fintype.card ι / (N * ρ) := by
  obtain ⟨i, hi⟩ := hg ν h1 h2
  rw [esum_box, norm_prod, ← mul_prod_erase _ _ (mem_univ i)]
  push_cast
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [dir]
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hrest : ∏ j ∈ univ.erase i, ‖dir N (ν * g j)‖ ≤ (N : ℝ) ^ (Fintype.card ι - 1) := by
    calc _ ≤ ∏ _j ∈ univ.erase i, (N : ℝ) :=
          prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun _ _ ↦ norm_dir_le _ _
      _ = _ := by simp
  have hone : ‖dir N (ν * g i)‖ ≤ 1 / ρ := by
    rw [le_div_iff₀ hρ]
    have := dist_mul_norm_dir_le N (ν * g i)
    nlinarith [norm_nonneg (dir N (ν * g i))]
  have hpow : (N : ℝ) ^ Fintype.card ι = N * N ^ (Fintype.card ι - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (Fintype.card_pos_iff.2 ⟨i⟩)]
  calc _ ≤ 1 / ρ * (N : ℝ) ^ (Fintype.card ι - 1) :=
        mul_le_mul hone hrest (prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
    _ = _ := by rw [hpow]; field_simp

/-- In a box with spread-out slope, few points have `g · u` near `c` modulo `1`. -/
theorem card_box_le {N K : ℕ} (hK : 0 < K) {g : ι → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hg : Spread g K ρ) (c : ℝ) (V : Finset (ι → ℕ)) (hV : V ⊆ box ι N)
    (harc : ∀ u ∈ V, 4 * K * dist (lin g u - c) ≤ 1) :
    (V.card : ℝ) ≤ 4 * (N : ℝ) ^ Fintype.card ι * (1 / K + 1 / (N * ρ)) := by
  refine (card_le_of_esum _ V hV (lin g) c hK (by positivity)
    (fun ν h1 h2 ↦ norm_esum_box_le hρ hg h1 h2) harc).trans_eq ?_
  rw [card_box]; push_cast; ring

/-- Reduction of an integer vector modulo `P`. -/
def redZ (P : ℕ) (x : ι → ℤ) : ι → ZMod P := fun i ↦ x i

/-- **Good cubes.** Let `S` be a set of points `x` of a cube of side `P N` in `ℤ^ι` for which
some integer `k` has `|a + g·x - k - c| ≤ w` and `x - k s` modulo `P` in `B`. If the slope `g`
is spread out, then `S` has at most `4 |B| P N^d (1/K + 1/(Nρ))` points. With `K ≈ P/(4w)`
this is a constant times `|B| N^d`. -/
theorem card_good_cube_le {P N K : ℕ} [NeZero P] (hK : 0 < K) {g : ι → ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) (hg : Spread g K ρ) (o s : ι → ℤ) (a c w : ℝ) (hw : 4 * K * w ≤ P)
    (B : Finset (ι → ZMod P)) (S : Finset (ι → ℤ))
    (hbox : ∀ x ∈ S, ∀ i, o i ≤ x i ∧ x i < o i + P * N)
    (hS : ∀ x ∈ S, ∃ k : ℤ, |a + linZ g x - k - c| ≤ w ∧ redZ P (x - k • s) ∈ B) :
    (S.card : ℝ) ≤ 4 * B.card * P * (N : ℝ) ^ Fintype.card ι * (1 / K + 1 / (N * ρ)) := by
  classical
  have hP : (0 : ℤ) < P := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne P)
  choose! kf hkf using hS
  -- offset and quotient
  let r : (ι → ℤ) → ι → ℕ := fun x i ↦ ((x i - o i) % P).toNat
  let q : (ι → ℤ) → ι → ℕ := fun x i ↦ ((x i - o i) / P).toNat
  have hdec : ∀ x ∈ S, ∀ i, x i = o i + r x i + P * q x i := by
    intro x hx i
    have h0 : 0 ≤ x i - o i := sub_nonneg.2 (hbox x hx i).1
    simp only [r, q]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hP.ne'), Int.toNat_of_nonneg (Int.ediv_nonneg h0 hP.le)]
    linarith [Int.emod_add_mul_ediv (x i - o i) P]
  have hq : ∀ x ∈ S, q x ∈ box ι N := by
    intro x hx
    simp only [box, Fintype.mem_piFinset, mem_range]
    intro i
    have h0 : 0 ≤ x i - o i := sub_nonneg.2 (hbox x hx i).1
    have h1 : x i - o i < N * P := by linarith [(hbox x hx i).2]
    have h2 : (x i - o i) / P < N := Int.ediv_lt_of_lt_mul hP h1
    have h3 := Int.ediv_nonneg h0 hP.le
    simp only [q]
    generalize (x i - o i) / P = d at h2 h3
    omega
  have hred : ∀ x ∈ S, redZ P x = redZ P (fun i ↦ o i + r x i) := by
    intro x hx; funext i
    conv_lhs => rw [show redZ P x i = (x i : ZMod P) from rfl, hdec x hx i]
    simp [redZ]
  -- classes: residue of `x - k s` and residue of `k`
  let cl : (ι → ℤ) → (ι → ZMod P) × ZMod P := fun x ↦ (redZ P (x - kf x • s), kf x)
  let C : Finset ((ι → ZMod P) × ZMod P) := B ×ˢ univ
  have hC : ∀ x ∈ S, cl x ∈ C := fun x hx ↦ mem_product.2 ⟨(hkf x hx).2, mem_univ _⟩
  let E : ℝ := 4 * (N : ℝ) ^ Fintype.card ι * (1 / K + 1 / (N * ρ))
  have hE : 0 ≤ E := by positivity
  have hfib : ∀ b ∈ C, ((S.filter fun x ↦ cl x = b).card : ℝ) ≤ E := by
    intro b _
    set T := S.filter fun x ↦ cl x = b with hT
    rcases T.eq_empty_or_nonempty with h | ⟨x₀, hx₀⟩
    · rw [h]; simpa using hE
    have hTS : ∀ x ∈ T, x ∈ S := fun x hx ↦ (mem_filter.1 hx).1
    have hcl : ∀ x ∈ T, cl x = cl x₀ := fun x hx ↦
      (mem_filter.1 hx).2.trans (mem_filter.1 hx₀).2.symm
    have hk : ∀ x ∈ T, (kf x : ZMod P) = kf x₀ := fun x hx ↦ congrArg Prod.snd (hcl x hx)
    have hrx : ∀ x ∈ T, r x = r x₀ := by
      intro x hx; funext i
      have h1 : ((x i - kf x * s i : ℤ) : ZMod P) = ((x₀ i - kf x₀ * s i : ℤ) : ZMod P) :=
        congrFun (congrArg Prod.fst (hcl x hx)) i
      push_cast at h1; rw [hk x hx] at h1
      have h2 : ((x i - o i : ℤ) : ZMod P) = ((x₀ i - o i : ℤ) : ZMod P) := by
        push_cast; rw [sub_left_inj.1 h1]
      simp only [r, (ZMod.intCast_eq_intCast_iff' _ _ _).1 h2]
    have hinj : Set.InjOn q T := by
      intro x hx y hy hxy; funext i
      rw [hdec x (hTS x hx) i, hdec y (hTS y hy) i, hrx x hx, hrx y hy, hxy]
    rw [← card_image_of_injOn hinj]
    let base : ℝ := a + linZ g (fun i ↦ o i + r x₀ i)
    refine card_box_le hK hρ hg ((kf x₀ + c - base) / P) _
      (image_subset_iff.2 fun x hx ↦ hq x (hTS x hx)) ?_
    intro u hu
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hu
    have hPr : (0 : ℝ) < P := by exact_mod_cast hP
    have hl : a + linZ g x = base + P * lin g (q x) := by
      simp only [base, linZ, lin, mul_sum, add_assoc, ← sum_add_distrib]
      congr 1; refine sum_congr rfl fun i _ ↦ ?_
      rw [← hrx x hx]
      conv_lhs => rw [hdec x (hTS x hx) i]
      push_cast; ring
    obtain ⟨n, hn⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (hk x hx).symm
    have hn' : (kf x : ℝ) = kf x₀ + P * n := by
      have : kf x = kf x₀ + P * n := by linarith
      exact_mod_cast this
    have hd : dist (lin g (q x) - (kf x₀ + c - base) / P) ≤ w / P := by
      refine (dist_le _ n).trans ?_
      have : lin g (q x) - (kf x₀ + c - base) / P - n = (a + linZ g x - kf x - c) / P := by
        rw [hl, hn']; field_simp; ring
      rw [this, abs_div, abs_of_pos hPr]
      exact div_le_div_of_nonneg_right (hkf x (hTS x hx)).1 hPr.le
    refine (mul_le_mul_of_nonneg_left hd (by positivity)).trans ?_
    rwa [mul_div_assoc', div_le_one hPr]
  calc (S.card : ℝ) = ∑ b ∈ C, ((S.filter fun x ↦ cl x = b).card : ℝ) := by
        exact_mod_cast card_eq_sum_card_fiberwise hC
    _ ≤ ∑ _b ∈ C, E := sum_le_sum hfib
    _ = _ := by simp [C, E]; ring

end Cube

end

end CountCover.Disc
end
