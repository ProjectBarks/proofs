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

@[expose] public section

set_option linter.all false

/-!
# Contraction of a negative moment of the norm under symmetric pairs of matrices

Let `S i`, `T i` be finitely many pairs of matrices with `⟨S i u, T i u⟩ = ⟨u, u⟩` (for instance
a symmetric invertible matrix and its inverse).  If no nonzero vector of a subspace `U` has
`S i u` parallel to `T i u` for every `i`, then for a small exponent `σ > 0` the average of
`(‖S i u‖² / ‖u‖²) ^ (-σ)` and `(‖T i u‖² / ‖u‖²) ^ (-σ)` is bounded by some `l < 1`, uniformly
in `u ∈ U`.  This is the elementary form of Furstenberg's positivity of the top Lyapunov
exponent.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace GapTheory

open Matrix Real Finset Set

variable {n : Type*} [Fintype n]

/-- The squared Euclidean norm. -/
def nsq (u : n → ℝ) : ℝ := u ⬝ᵥ u

theorem nsq_nonneg (u : n → ℝ) : 0 ≤ nsq u := sum_nonneg fun i _ => mul_self_nonneg (u i)

theorem nsq_eq_zero {u : n → ℝ} : nsq u = 0 ↔ u = 0 := dotProduct_self_eq_zero

theorem nsq_pos {u : n → ℝ} (hu : u ≠ 0) : 0 < nsq u :=
  (nsq_nonneg u).lt_of_ne fun h => hu (nsq_eq_zero.1 h.symm)

theorem nsq_smul (c : ℝ) (u : n → ℝ) : nsq (c • u) = c ^ 2 * nsq u := by
  simp only [nsq, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring

theorem nsq_comb (a b : ℝ) (u v : n → ℝ) :
    nsq (a • u - b • v) = a ^ 2 * nsq u - 2 * a * b * (u ⬝ᵥ v) + b ^ 2 * nsq v := by
  simp only [nsq, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm v u]; ring

theorem continuous_nsq : Continuous (nsq : (n → ℝ) → ℝ) :=
  continuous_id.dotProduct continuous_id

theorem abs_le_one_add_nsq (u : n → ℝ) (i : n) : |u i| ≤ 1 + nsq u := by
  have : u i * u i ≤ nsq u :=
    single_le_sum (f := fun j => u j * u j) (fun j _ => mul_self_nonneg _) (mem_univ i)
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg (u i - 1), sq_nonneg (u i + 1)]

/-- The unit sphere of a subspace. -/
def usph (U : Submodule ℝ (n → ℝ)) : Set (n → ℝ) := {u | u ∈ U ∧ nsq u = 1}

theorem isCompact_usph (U : Submodule ℝ (n → ℝ)) : IsCompact (usph U) := by
  refine Metric.isCompact_of_isClosed_isBounded
    (U.isClosed_of_finiteDimensional.inter (isClosed_eq continuous_nsq continuous_const)) ?_
  refine (Metric.isBounded_closedBall (x := (0 : n → ℝ)) (r := 2)).subset fun u hu => ?_
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  have := abs_le_one_add_nsq u i
  rw [hu.2] at this; rw [Real.norm_eq_abs]; linarith

theorem exists_smul_mem_usph {U : Submodule ℝ (n → ℝ)} {u : n → ℝ} (hU : u ∈ U) (hu : u ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ c • u ∈ usph U := by
  have h := nsq_pos hu
  have hs : 0 < sqrt (nsq u) := sqrt_pos.2 h
  refine ⟨(sqrt (nsq u))⁻¹, inv_pos.2 hs, U.smul_mem _ hU, ?_⟩
  rw [nsq_smul, inv_pow, sq_sqrt h.le, inv_mul_cancel₀ h.ne']

/-- `a` is a multiple of `b`. -/
def Par (a b : n → ℝ) : Prop := ∃ c : ℝ, a = c • b

theorem one_le_nsq_mul {a b : n → ℝ} (h : a ⬝ᵥ b = 1) : 1 ≤ nsq a * nsq b := by
  have := sum_mul_sq_le_sq_mul_sq univ a b
  simp only [sq] at this
  change (a ⬝ᵥ b) * (a ⬝ᵥ b) ≤ nsq a * nsq b at this
  rwa [h, one_mul] at this

theorem par_of_nsq_mul {a b : n → ℝ} (h : a ⬝ᵥ b = 1) (h1 : nsq a * nsq b ≤ 1) : Par a b := by
  have hb : 0 < nsq b := (nsq_nonneg b).lt_of_ne fun e => by
    rw [nsq_eq_zero.1 e.symm] at h; simp at h
  have e := le_antisymm h1 (one_le_nsq_mul h)
  have h2 : nsq (nsq b • a - (1 : ℝ) • b) = 0 := by
    rw [nsq_comb, h]; linear_combination nsq b * e
  rw [nsq_eq_zero, one_smul, sub_eq_zero] at h2
  exact ⟨(nsq b)⁻¹, (eq_inv_smul_iff₀ hb.ne').2 h2⟩

theorem nsq_mul_le_of_par {a b : n → ℝ} (h : a ⬝ᵥ b = 1) (hp : Par a b) : nsq a * nsq b ≤ 1 := by
  obtain ⟨c, rfl⟩ := hp
  rw [smul_dotProduct, smul_eq_mul] at h
  change c * nsq b = 1 at h
  rw [nsq_smul]
  nlinarith

/-- The weight `(r) ^ (-σ)`. -/
noncomputable def nwt (σ r : ℝ) : ℝ := exp (-σ * log r)

theorem nwt_pos (σ r : ℝ) : 0 < nwt σ r := exp_pos _

theorem exp_neg_le {z : ℝ} (hz : |z| ≤ 1) : exp (-z) ≤ 1 - z + z ^ 2 := by
  have := (abs_le.1 (abs_exp_sub_one_sub_id_le (x := -z) (by rwa [abs_neg]))).2
  nlinarith

/-- Choice of a small exponent. -/
theorem exists_small_exp {m c R : ℝ} (hm : 0 ≤ m) (hc : 0 < c) (hR : 0 ≤ R) :
    ∃ σ : ℝ, 0 < σ ∧ σ * R ≤ 1 ∧ 2 * m * (σ * R) ^ 2 ≤ σ * c / 2 := by
  set K := 4 * m * R ^ 2 + R + 1 with hK
  have hK0 : 0 < K := by positivity
  refine ⟨min 1 c / K, by positivity, ?_, ?_⟩
  · have : min 1 c / K * K = min 1 c := div_mul_cancel₀ _ hK0.ne'
    have h0 : 0 ≤ min 1 c / K := by positivity
    have : min 1 c ≤ 1 := min_le_left _ _
    have : R ≤ K := by rw [hK]; nlinarith [sq_nonneg R, mul_nonneg hm (sq_nonneg R)]
    nlinarith
  · set σ := min 1 c / K
    have hσ : 0 < σ := by positivity
    have e : σ * K = min 1 c := div_mul_cancel₀ _ hK0.ne'
    have h1 : σ * (4 * m * R ^ 2) ≤ c := by
      have : min 1 c ≤ c := min_le_right _ _
      nlinarith
    nlinarith

variable {ι : Type*} [Fintype ι]

/-- **Uniform contraction of a negative moment.** -/
theorem exists_contraction (S T : ι → Matrix n n ℝ)
    (hST : ∀ i u, (S i *ᵥ u) ⬝ᵥ (T i *ᵥ u) = nsq u) (U : Submodule ℝ (n → ℝ))
    (hU : ∀ u ∈ U, u ≠ 0 → ∃ i, ¬ Par (S i *ᵥ u) (T i *ᵥ u)) :
    ∃ σ l : ℝ, 0 < σ ∧ 0 ≤ l ∧ l < 1 ∧ ∀ u ∈ U, u ≠ 0 →
      ∑ i, (nwt σ (nsq (S i *ᵥ u) / nsq u) + nwt σ (nsq (T i *ᵥ u) / nsq u)) ≤
        2 * Fintype.card ι * l := by
  rcases (usph U).eq_empty_or_nonempty with hE | hne
  · refine ⟨1, 0, one_pos, le_rfl, one_pos, fun u hu hu0 => ?_⟩
    obtain ⟨c, -, hc⟩ := exists_smul_mem_usph hu hu0
    rw [hE] at hc; exact hc.elim
  have hdot : ∀ i, ∀ u ∈ usph U, (S i *ᵥ u) ⬝ᵥ (T i *ᵥ u) = 1 := fun i u hu => by
    rw [hST, hu.2]
  have hpos : ∀ a b : n → ℝ, a ⬝ᵥ b = 1 → 0 < nsq a ∧ 0 < nsq b := fun a b h => by
    have := one_le_nsq_mul h
    constructor
    · exact (nsq_nonneg a).lt_of_ne fun e => by rw [← e] at this; linarith
    · exact (nsq_nonneg b).lt_of_ne fun e => by rw [← e] at this; linarith
  set x : ι → (n → ℝ) → ℝ := fun i u => log (nsq (S i *ᵥ u)) with hx
  set y : ι → (n → ℝ) → ℝ := fun i u => log (nsq (T i *ᵥ u)) with hy
  have hcx : ∀ i, ContinuousOn (x i) (usph U) := fun i =>
    (continuous_nsq.comp (continuous_const.matrix_mulVec continuous_id)).continuousOn.log
      fun u hu => (hpos _ _ (hdot i u hu)).1.ne'
  have hcy : ∀ i, ContinuousOn (y i) (usph U) := fun i =>
    (continuous_nsq.comp (continuous_const.matrix_mulVec continuous_id)).continuousOn.log
      fun u hu => (hpos _ _ (hdot i u hu)).2.ne'
  have hxy : ∀ i, ∀ u ∈ usph U, x i u + y i u = log (nsq (S i *ᵥ u) * nsq (T i *ᵥ u)) :=
    fun i u hu => (log_mul (hpos _ _ (hdot i u hu)).1.ne' (hpos _ _ (hdot i u hu)).2.ne').symm
  have hnn : ∀ i, ∀ u ∈ usph U, 0 ≤ x i u + y i u := fun i u hu => by
    rw [hxy i u hu]; exact log_nonneg (one_le_nsq_mul (hdot i u hu))
  set L : (n → ℝ) → ℝ := fun u => ∑ i, (x i u + y i u) with hL
  have hcL : ContinuousOn L (usph U) :=
    continuousOn_finsetSum _ fun i _ => (hcx i).add (hcy i)
  obtain ⟨u₀, hu₀, hmin⟩ := (isCompact_usph U).exists_isMinOn hne hcL
  have hc : 0 < L u₀ := by
    have h0 : u₀ ≠ 0 := fun e => by have := hu₀.2; rw [e] at this; simp [nsq] at this
    obtain ⟨i, hi⟩ := hU u₀ hu₀.1 h0
    refine sum_pos' (fun j _ => hnn j u₀ hu₀) ⟨i, mem_univ _, ?_⟩
    rw [hxy i u₀ hu₀]
    exact log_pos (lt_of_not_ge fun h => hi (par_of_nsq_mul (hdot i u₀ hu₀) h))
  set B : (n → ℝ) → ℝ := fun u => ∑ i, (|x i u| + |y i u|) with hB
  have hcB : ContinuousOn B (usph U) :=
    continuousOn_finsetSum _ fun i _ => (hcx i).abs.add (hcy i).abs
  obtain ⟨R, hR⟩ := (isCompact_usph U).exists_bound_of_continuousOn hcB
  have hB0 : ∀ u, 0 ≤ B u := fun u => sum_nonneg fun i _ => by positivity
  have hR0 : 0 ≤ R := (hB0 u₀).trans ((le_abs_self _).trans (hR u₀ hu₀))
  have hBi : ∀ i, ∀ u ∈ usph U, |x i u| + |y i u| ≤ R := fun i u hu =>
    (single_le_sum (f := fun i => |x i u| + |y i u|) (fun i _ => by positivity)
      (mem_univ i)).trans ((le_abs_self _).trans (hR u hu))
  obtain ⟨i₀, -⟩ := hU u₀ hu₀.1 fun e => by have := hu₀.2; rw [e] at this; simp [nsq] at this
  set m : ℝ := (Fintype.card ι : ℝ) with hm
  have hm0 : 0 < m := by rw [hm]; exact_mod_cast Fintype.card_pos_iff.2 ⟨i₀⟩
  obtain ⟨σ, hσ, hσR, hσc⟩ := exists_small_exp hm0.le hc hR0
  have hbd : ∀ z, |z| ≤ R → exp (-σ * z) ≤ 1 - σ * z + (σ * R) ^ 2 := fun z hz => by
    have h1 : |σ * z| ≤ σ * R := by rw [abs_mul, abs_of_pos hσ]; gcongr
    have h2 := exp_neg_le (h1.trans hσR)
    rw [neg_mul]
    have h3 : (σ * z) ^ 2 ≤ (σ * R) ^ 2 := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
    linarith
  set l := max 0 (1 - σ * L u₀ / (4 * m)) with hl
  refine ⟨σ, l, hσ, le_max_left _ _, max_lt one_pos ?_, fun u hu hu0 => ?_⟩
  · have : 0 < σ * L u₀ / (4 * m) := by positivity
    linarith
  obtain ⟨c, hc0, hcu⟩ := exists_smul_mem_usph hu hu0
  have hsc : ∀ M : Matrix n n ℝ, nsq (M *ᵥ u) / nsq u = nsq (M *ᵥ (c • u)) := fun M => by
    have := hcu.2
    rw [nsq_smul] at this
    rw [mulVec_smul, nsq_smul, div_eq_iff (nsq_pos hu0).ne']
    linear_combination (-nsq (M *ᵥ u)) * this
  simp only [hsc]
  set v := c • u
  calc ∑ i, (nwt σ (nsq (S i *ᵥ v)) + nwt σ (nsq (T i *ᵥ v)))
      ≤ ∑ i, (2 + 2 * (σ * R) ^ 2 - σ * (x i v + y i v)) := by
        refine sum_le_sum fun i _ => ?_
        have h1 := hBi i v hcu
        have h2 := hbd (x i v) (by linarith [abs_nonneg (y i v)])
        have h3 := hbd (y i v) (by linarith [abs_nonneg (x i v)])
        change exp (-σ * x i v) + exp (-σ * y i v) ≤ _
        linarith
    _ = 2 * m + 2 * m * (σ * R) ^ 2 - σ * L v := by
        rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]; ring
    _ ≤ 2 * m * (1 - σ * L u₀ / (4 * m)) := by
        have : L u₀ ≤ L v := hmin hcu
        have e : 2 * m * (1 - σ * L u₀ / (4 * m)) = 2 * m - σ * L u₀ / 2 := by
          field_simp; ring
        rw [e]; nlinarith
    _ ≤ 2 * m * l := by gcongr; exact le_max_right _ _

end GapTheory
