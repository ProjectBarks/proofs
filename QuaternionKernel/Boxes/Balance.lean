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

public import QuaternionKernel.Boxes.Defs

/-!
# Balanced representatives

By Dirichlet's unit theorem every family of positive numbers indexed by the infinite places can
be balanced by a unit. Together with the finiteness of the class group this gives balanced
generators attached to ideals.
-/

@[expose] public section

namespace QuaternionKernel.Boxes

open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Module Finset Real
open NumberField.Units NumberField.Units.dirichletUnitTheorem
open scoped nonZeroDivisors

set_option linter.style.openClassical false
open scoped Classical

variable (K : Type*) [Field K] [NumberField K]

/-- The `d`-th root, `d = [K : ℚ]`. -/
noncomputable def root (N : ℝ) : ℝ := N ^ ((finrank ℚ K : ℝ)⁻¹)

/-- The absolute value of the norm of `x`. -/
noncomputable def anorm (x : K) : ℝ := |(_root_.Algebra.norm ℚ x : ℝ)|

/-- `x` is balanced with constant `C`: all its absolute values are comparable to the `d`-th root
of its norm. -/
def Balanced {K : Type*} [Field K] [NumberField K] (C : ℝ) (x : K) : Prop :=
  ∀ w : InfinitePlace K, w x ≤ C * root K (anorm K x) ∧ root K (anorm K x) ≤ C * w x

variable {K}

theorem finrank_pos' : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.mpr finrank_pos

theorem root_pos {N : ℝ} (hN : 0 < N) : 0 < root K N := rpow_pos_of_pos hN _

theorem root_nonneg {N : ℝ} (hN : 0 ≤ N) : 0 ≤ root K N := rpow_nonneg hN _

theorem root_pow {N : ℝ} (hN : 0 ≤ N) : root K N ^ finrank ℚ K = N :=
  rpow_inv_natCast_pow hN finrank_pos.ne'

theorem root_of_pow {N : ℝ} (hN : 0 ≤ N) : root K (N ^ finrank ℚ K) = N :=
  pow_rpow_inv_natCast hN finrank_pos.ne'

theorem root_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : root K (a * b) = root K a * root K b :=
  mul_rpow ha hb

theorem root_le_root {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) : root K a ≤ root K b :=
  rpow_le_rpow ha h (by positivity)

theorem prod_pow_mult_const (c : ℝ) : ∏ w : InfinitePlace K, c ^ mult w = c ^ finrank ℚ K := by
  rw [prod_pow_eq_pow_sum, sum_mult_eq]

theorem anorm_eq_prod (x : K) : anorm K x = ∏ w : InfinitePlace K, w x ^ mult w := by
  rw [prod_eq_abs_norm, anorm, Rat.cast_abs]

theorem anorm_nonneg (x : K) : 0 ≤ anorm K x := abs_nonneg _

theorem anorm_pos {x : K} (hx : x ≠ 0) : 0 < anorm K x := by
  rw [anorm, abs_pos]; exact_mod_cast _root_.Algebra.norm_ne_zero_iff.mpr hx

theorem anorm_mul (x y : K) : anorm K (x * y) = anorm K x * anorm K y := by
  simp [anorm, abs_mul]

theorem anorm_unit (u : (𝓞 K)ˣ) : anorm K u = 1 := by
  rw [anorm, ← Rat.cast_abs, Units.norm, Rat.cast_one]

/-- The norm of an algebraic integer is the norm of the ideal it generates. -/
theorem anorm_coe (x : 𝓞 K) : anorm K x = Ideal.absNorm (Ideal.span {x}) := by
  rw [anorm, Ideal.absNorm_span_singleton, ← _root_.Algebra.coe_norm_int, Nat.cast_natAbs]
  push_cast; rfl

theorem Balanced.mono {C C' : ℝ} {x : K} (h : Balanced C x) (hC : C ≤ C') : Balanced C' x :=
  fun w => ⟨(h w).1.trans (mul_le_mul_of_nonneg_right hC (root_nonneg (anorm_nonneg x))),
    (h w).2.trans (mul_le_mul_of_nonneg_right hC (apply_nonneg w x))⟩

/-- The absolute values of a balanced element of norm at most `N` are at most `C N^(1/d)`. -/
theorem Balanced.le_of_anorm_le {C N : ℝ} {x : K} (h : Balanced C x) (hC : 0 ≤ C)
    (hx : anorm K x ≤ N) (w : InfinitePlace K) : w x ≤ C * root K N :=
  (h w).1.trans (mul_le_mul_of_nonneg_left (root_le_root (anorm_nonneg x) hx) hC)

/-- The weighted logarithmic deviations of a family `f` from its geometric mean. -/
noncomputable def logDev (f : InfinitePlace K → ℝ) (w : InfinitePlace K) : ℝ :=
  mult w * (log (f w) - log (∏ v, f v ^ mult v) * (finrank ℚ K : ℝ)⁻¹)

theorem prod_pow_mult_pos {f : InfinitePlace K → ℝ} (hf : ∀ w, 0 < f w) :
    0 < ∏ w, f w ^ mult w := prod_pos fun w _ => pow_pos (hf w) _

theorem sum_logDev (f : InfinitePlace K → ℝ) (hf : ∀ w, 0 < f w) : ∑ w, logDev f w = 0 := by
  unfold logDev
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, ← Nat.cast_sum, sum_mult_eq]
  rw [log_prod fun w _ => (pow_pos (hf w) _).ne']
  simp only [log_pow]
  have := (finrank_pos' (K := K)).ne'
  field_simp
  ring

theorem abs_logDev_le {f : InfinitePlace K → ℝ} (hf : ∀ w, 0 < f w) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ w, w ≠ w₀ → |logDev f w| ≤ R) (w : InfinitePlace K) :
    |logDev f w| ≤ Fintype.card (InfinitePlace K) * R := by
  by_cases hw : w = w₀
  · subst hw
    have hs := sum_logDev f hf
    rw [← add_sum_erase _ _ (mem_univ w₀), add_eq_zero_iff_eq_neg] at hs
    rw [hs, abs_neg]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ R fun v hv =>
      h v (ne_of_mem_erase hv)).trans ?_)
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) hR
  · exact (h w hw).trans (le_mul_of_one_le_left hR (Nat.one_le_cast.mpr Fintype.card_pos))

theorem le_of_abs_logDev_le {f : InfinitePlace K → ℝ} (hf : ∀ w, 0 < f w) {R : ℝ}
    (w : InfinitePlace K) (h : |logDev f w| ≤ R) :
    f w ≤ exp R * root K (∏ v, f v ^ mult v) ∧ root K (∏ v, f v ^ mult v) ≤ exp R * f w := by
  have hN := prod_pow_mult_pos hf
  have hr := root_pos (K := K) hN
  set t := log (f w) - log (∏ v, f v ^ mult v) * (finrank ℚ K : ℝ)⁻¹
  have ht : |t| ≤ R := by
    refine le_trans ?_ h
    change |t| ≤ |(mult w : ℝ) * t|
    rw [abs_mul, Nat.abs_cast]
    exact le_mul_of_one_le_left (abs_nonneg _) one_le_mult
  have he : exp t * root K (∏ v, f v ^ mult v) = f w := by
    rw [root, rpow_def_of_pos hN, ← exp_add, sub_add_cancel, exp_log (hf w)]
  rw [abs_le] at ht
  constructor
  · rw [← he]; exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr ht.2) hr.le
  · rw [← he, ← mul_assoc, ← exp_add]
    exact le_mul_of_one_le_left hr.le (one_le_exp (by linarith [ht.1]))

variable (K)

/-- Every family of positive numbers indexed by the infinite places becomes balanced after
multiplication by a unit. -/
theorem exists_unit_balance_family :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ f : InfinitePlace K → ℝ, (∀ w, 0 < f w) → ∃ u : (𝓞 K)ˣ,
      ∀ w, w u * f w ≤ C * root K (∏ v, f v ^ mult v) ∧
        root K (∏ v, f v ^ mult v) ≤ C * (w u * f w) := by
  set b := (basisUnitLattice K).ofZLatticeBasis ℝ
  set R : ℝ := ∑ i, ‖b i‖
  have hR : 0 ≤ R := sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨exp (Fintype.card (InfinitePlace K) * R), one_le_exp (by positivity), fun f hf => ?_⟩
  let l : logSpace K := fun w => logDev f w
  have hmem : (ZSpan.floor b l : logSpace K) ∈ unitLattice K := by
    rw [← Module.Basis.ofZLatticeBasis_span ℝ (unitLattice K) (basisUnitLattice K)]
    exact (ZSpan.floor b l).2
  obtain ⟨u, _, hu⟩ := hmem
  set v : (𝓞 K)ˣ := (Additive.toMul u)⁻¹
  have hv : logEmbedding K (Additive.ofMul v) = -(ZSpan.floor b l : logSpace K) := by
    rw [← hu]; simp [v]
  refine ⟨v, fun w => ?_⟩
  have hg : ∀ w : InfinitePlace K, 0 < w v * f w := fun w => mul_pos (Units.pos_at_place v w) (hf w)
  have hprod : ∏ w : InfinitePlace K, (w v * f w) ^ mult w = ∏ w, f w ^ mult w := by
    simp only [mul_pow, prod_mul_distrib, ← anorm_eq_prod, anorm_unit, one_mul]
  have hdev : ∀ w : {w : InfinitePlace K // w ≠ w₀},
      logDev (fun w : InfinitePlace K => w v * f w) w = ZSpan.fract b l w := by
    intro w
    have := congrFun hv w
    rw [logEmbedding_component, Pi.neg_apply] at this
    rw [ZSpan.fract_apply, Pi.sub_apply, sub_eq_add_neg, ← this]
    simp only [logDev, hprod, l]
    rw [log_mul (Units.pos_at_place v w).ne' (hf w).ne']
    ring
  rw [← hprod]
  refine le_of_abs_logDev_le hg w (abs_logDev_le hg hR (fun w hw => ?_) w)
  rw [hdev ⟨w, hw⟩]
  exact (norm_le_pi_norm (ZSpan.fract b l) ⟨w, hw⟩).trans (ZSpan.norm_fract_le b l)

/-- Every nonzero element of `K` has a balanced unit multiple. -/
theorem exists_unit_balanced :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : K, x ≠ 0 → ∃ u : (𝓞 K)ˣ, Balanced C ((u : K) * x) := by
  obtain ⟨C, hC, h⟩ := exists_unit_balance_family K
  refine ⟨C, hC, fun x hx => ?_⟩
  obtain ⟨u, hu⟩ := h (fun w => w x) fun w => pos_iff.mpr hx
  refine ⟨u, fun w => ?_⟩
  rw [anorm_mul, anorm_unit, one_mul, anorm_eq_prod, map_mul]
  exact hu w

/-- A fixed representative of each ideal class. -/
noncomputable def classRep (c : ClassGroup (𝓞 K)) : (Ideal (𝓞 K))⁰ :=
  (ClassGroup.mk0_surjective c).choose

variable {K}

theorem mk0_classRep (c : ClassGroup (𝓞 K)) : ClassGroup.mk0 (classRep K c) = c :=
  (ClassGroup.mk0_surjective c).choose_spec

variable (K)

/-- There is a fixed finite set `R` of nonzero ideals such that every nonzero ideal `n` has
`r ∈ R` and a balanced generator `β` of `n * r`. -/
theorem exists_balanced_reps :
    ∃ (C : ℝ) (R : Finset (Ideal (𝓞 K))), 1 ≤ C ∧ (∀ r ∈ R, r ≠ ⊥) ∧
      ∀ n : Ideal (𝓞 K), n ≠ ⊥ → ∃ r ∈ R, ∃ β : 𝓞 K,
        β ≠ 0 ∧ n * r = Ideal.span {β} ∧ Balanced C (β : K) := by
  obtain ⟨C, hC, h⟩ := exists_unit_balanced K
  refine ⟨C, univ.image fun c => (classRep K c : Ideal (𝓞 K)), hC, ?_, fun n hn => ?_⟩
  · intro r hr
    obtain ⟨c, _, rfl⟩ := mem_image.mp hr
    exact nonZeroDivisors.coe_ne_zero _
  · let n' : (Ideal (𝓞 K))⁰ := ⟨n, mem_nonZeroDivisors_of_ne_zero hn⟩
    set r := classRep K (ClassGroup.mk0 n')⁻¹
    obtain ⟨x, hx, hxr⟩ := (ClassGroup.mk0_eq_mk0_inv_iff (I := n') (J := r)).mp
      (by rw [mk0_classRep, inv_inv])
    obtain ⟨u, hu⟩ := h x (RingOfIntegers.coe_ne_zero_iff.mpr hx)
    refine ⟨r, mem_image_of_mem _ (mem_univ _), u * x, mul_ne_zero u.ne_zero hx, ?_, ?_⟩
    · rw [Ideal.span_singleton_mul_left_unit u.isUnit]; exact hxr
    · simpa using hu

end QuaternionKernel.Boxes
