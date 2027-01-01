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

import all FunctionFieldKernel.ClassField.Exposed

public import FunctionFieldKernel.ClassField.Zeta

/-! The upper bound `1/|Q|` for the density of the primes in the kernel of a map onto a finite
abelian group `Q` whose fibres on divisors of large degree are equidistributed. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ClassField

open Filter Real
open scoped Topology

noncomputable section

theorem exists_pos_le_norm_one_sub {ζ : ℂ} (h1 : ‖ζ‖ = 1) (h2 : ζ ≠ 1) :
    ∃ ε > 0, ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ε ≤ ‖1 - ζ * r‖ := by
  obtain ⟨r₀, hr₀, hmin⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMinOn
    (Set.nonempty_Icc.2 zero_le_one) (f := fun r : ℝ => ‖1 - ζ * r‖) (by fun_prop)
  refine ⟨_, ?_, fun r h0 h1 => hmin ⟨h0, h1⟩⟩
  refine norm_pos_iff.2 fun h => h2 ?_
  have h3 : ζ * r₀ = 1 := (sub_eq_zero.1 h).symm
  have h4 := congrArg norm h3
  rw [norm_mul, h1, one_mul, norm_one, Complex.norm_real, Real.norm_of_nonneg hr₀.1] at h4
  simpa [h4] using h3

theorem norm_char {Q : Type} [CommGroup Q] [Finite Q] (χ : Q →* ℂˣ) (g : Q) :
    ‖(χ g : ℂ)‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one (n := Nat.card Q)
    (by rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one', map_one, Units.val_one])
    Nat.card_pos.ne'

namespace ZSys

variable {ι : Type} (Z : ZSys ι)

theorem base_le_inv {s : ℝ} (hs : 1 ≤ s) : base Z.q s ≤ (Z.q : ℝ)⁻¹ := by
  conv_rhs => rw [← exp_log Z.q_pos, ← exp_neg]
  exact exp_le_exp.2 (by nlinarith [Z.log_q_pos])

/-- A series whose coefficients eventually grow like `(ζ q^δ)^{m/δ}`, `ζ ≠ 1`, is bounded. -/
theorem exists_norm_lser_le {f : ι → ℂ} (hf : ∀ i, ‖f i‖ ≤ 1) {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    (hζ1 : ζ ≠ 1) {m₀ δ : ℕ} (hδ : 0 < δ) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ m, m₀ ≤ m → ‖Z.coeff f (m + δ) - ζ * (Z.q : ℂ) ^ δ * Z.coeff f m‖ ≤ K) :
    ∃ B : ℝ, ∀ s, 1 < s → ‖Z.lser f s‖ ≤ B := by
  obtain ⟨ε, hε, hεr⟩ := exists_pos_le_norm_one_sub hζ hζ1
  have hq : (Z.q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ Z.one_lt_q
  have hq0 : 0 ≤ (Z.q : ℝ)⁻¹ := inv_nonneg.2 Z.q_pos.le
  have hC := Z.C_nonneg
  let bd : ℕ → ℝ := fun m => (if m < m₀ then 2 * Z.C else 0) + K * (Z.q : ℝ)⁻¹ ^ m
  have hbd : Summable bd := Summable.add (summable_of_ne_finset_zero (s := Finset.range m₀)
    fun m hm => if_neg (by simpa using hm)) ((summable_geometric_of_lt_one hq0 hq).mul_left K)
  refine ⟨(δ * Z.C + ∑' m, bd m) / ε, fun s hs => ?_⟩
  rw [le_div_iff₀ hε]
  let c : ℕ → ℂ := fun m => Z.coeff f m * (base Z.q s ^ m : ℝ)
  have hc : HasSum c (Z.lser f s) := Z.hasSum_coeff hf hs
  have hcn : ∀ m, ‖c m‖ ≤ Z.C := fun m => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_pos (Z.base_pos s) _).le]
    calc _ ≤ Z.C * (Z.q : ℝ) ^ m * base Z.q s ^ m :=
          mul_le_mul_of_nonneg_right (Z.norm_coeff_le hf m) (pow_pos (Z.base_pos s) _).le
      _ = Z.C * rho Z.q s ^ m := by rw [mul_assoc, q_pow_mul_base]
      _ ≤ Z.C := mul_le_of_le_one_right hC (pow_le_one₀ (Z.rho_pos s).le (Z.rho_lt_one hs).le)
  set r := rho Z.q s ^ δ with hr
  have hr0 : 0 ≤ r := (pow_pos (Z.rho_pos s) _).le
  have hr1 : r ≤ 1 := pow_le_one₀ (Z.rho_pos s).le (Z.rho_lt_one hs).le
  have hθ : ‖ζ * r‖ ≤ 1 := by
    rwa [norm_mul, hζ, one_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
  have htail := (hasSum_nat_add_iff' δ).2 hc
  have hdiff := htail.sub (hc.mul_left (ζ * r))
  have hd : ‖Z.lser f s - ∑ i ∈ Finset.range δ, c i - ζ * r * Z.lser f s‖ ≤ ∑' m, bd m := by
    refine hdiff.norm_le_of_bounded hbd.hasSum fun m => ?_
    simp only [bd]
    split_ifs with hm
    · refine (norm_sub_le _ _).trans ?_
      have : ‖ζ * r * c m‖ ≤ Z.C := by
        rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hθ).trans (hcn m)
      have : 0 ≤ K * (Z.q : ℝ)⁻¹ ^ m := by positivity
      linarith [hcn (m + δ)]
    · have e : c (m + δ) - ζ * r * c m =
          (Z.coeff f (m + δ) - ζ * (Z.q : ℂ) ^ δ * Z.coeff f m) * (base Z.q s ^ (m + δ) : ℝ) := by
        simp only [c, hr, ← q_pow_mul_base, pow_add]
        push_cast; ring
      rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_pos (Z.base_pos s) _).le,
        zero_add]
      refine mul_le_mul (h m (not_lt.1 hm)) ?_ (pow_pos (Z.base_pos s) _).le hK
      exact (pow_le_pow_of_le_one (Z.base_pos s).le ((Z.base_le_inv hs.le).trans hq.le)
        (Nat.le_add_right m δ)).trans (pow_le_pow_left₀ (Z.base_pos s).le (Z.base_le_inv hs.le) _)
  have hh : ‖∑ i ∈ Finset.range δ, c i‖ ≤ δ * Z.C :=
    (norm_sum_le _ _).trans (by simpa using Finset.sum_le_card_nsmul (Finset.range δ) (fun m => ‖c m‖) _ fun m _ => hcn m)
  calc ‖Z.lser f s‖ * ε ≤ ‖Z.lser f s‖ * ‖1 - ζ * r‖ :=
        mul_le_mul_of_nonneg_left (hεr r hr0 hr1) (norm_nonneg _)
    _ = ‖∑ i ∈ Finset.range δ, c i + (Z.lser f s - ∑ i ∈ Finset.range δ, c i - ζ * r * Z.lser f s)‖ := by
        rw [← norm_mul]; congr 1; ring
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hh hd)

variable {Q : Type} [CommGroup Q] [Finite Q]

/-- The class of a divisor. -/
def dcls (cl : ι → Q) (D : ι →₀ ℕ) : Q := D.prod fun i n => cl i ^ n

/-- The weight of a character on the primes in `A`. -/
def chw (A : Set ι) (cl : ι → Q) (χ : Q →* ℂˣ) : ι → ℂ := A.indicator fun i => (χ (cl i) : ℂ)

theorem norm_chw_le (A : Set ι) (cl : ι → Q) (χ : Q →* ℂˣ) (i : ι) : ‖chw A cl χ i‖ ≤ 1 := by
  unfold chw
  by_cases h : i ∈ A
  · rw [Set.indicator_of_mem h, norm_char]
  · simp [Set.indicator_of_notMem h]

open Classical in
theorem expMonomial_chw (A : Set ι) (cl : ι → Q) (χ : Q →* ℂˣ) (D : ι →₀ ℕ) :
    expMonomial (chw A cl χ) D = if ∀ i ∈ D.support, i ∈ A then (χ (dcls cl D) : ℂ) else 0 := by
  unfold expMonomial dcls Finsupp.prod
  split_ifs with h
  · rw [map_prod, Units.coe_prod]
    exact Finset.prod_congr rfl fun i hi => by
      dsimp only; rw [chw, Set.indicator_of_mem (h i hi), map_pow, Units.val_pow_eq_pow_val]
  · push Not at h
    obtain ⟨i, hi, hiA⟩ := h
    exact Finset.prod_eq_zero hi (by
      dsimp only; rw [chw, Set.indicator_of_notMem hiA, zero_pow (Finsupp.mem_support_iff.1 hi)])

open Classical in
/-- The effective divisors of degree `m` supported in `A`. -/
def layerIn (A : Set ι) (m : ℕ) : Finset (ι →₀ ℕ) := (Z.layer m).filter fun D => ∀ i ∈ D.support, i ∈ A

theorem coeff_chw (A : Set ι) (cl : ι → Q) (χ : Q →* ℂˣ) (m : ℕ) :
    Z.coeff (chw A cl χ) m = ∑ D ∈ Z.layerIn A m, (χ (dcls cl D) : ℂ) := by
  rw [coeff, layerIn, Finset.sum_filter]
  exact Finset.sum_congr rfl fun D _ => by rw [expMonomial_chw]

/-- **Upper density bound.** If for large `m` the divisors of degree `m` supported in `A` are
spread evenly over the coset `γ^(m/δ) H₀`, with `N m` in each class, then the primes of `A` in
the kernel have upper density at most `1/|Q|`. -/
theorem exists_card_mul_zs_le {M₀ : ℝ}
    (hM₀ : ∀ᶠ s in 𝓝[>] (1 : ℝ), |Z.zs Set.univ s - lam s| ≤ M₀)
    (A : Set ι) (cl : ι → Q) (H₀ : Subgroup Q) [Fintype H₀] (γ : Q)
    (hgen : ∀ χ : Q →* ℂˣ, (∀ h ∈ H₀, χ h = 1) → χ γ = 1 → χ = 1)
    {m₀ δ : ℕ} (hδ : 0 < δ) (N : ℕ → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hN : ∀ m, m₀ ≤ m → |N (m + δ) - (Z.q : ℝ) ^ δ * N m| ≤ K)
    (hsum : ∀ m, m₀ ≤ m → ∀ χ : Q →* ℂˣ,
      ∑ D ∈ Z.layerIn A m, (χ (dcls cl D) : ℂ) = N m * ∑ h : H₀, (χ (γ ^ (m / δ) * h) : ℂ)) :
    ∃ M : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ),
      Nat.card Q * Z.zs {i | i ∈ A ∧ cl i = 1} s ≤ lam s + M := by
  classical
  have : NeZero (Monoid.exponent Q : ℂ) := ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  let P : (Q →* ℂˣ) → ℝ → ℝ := fun χ s => ∑' i, (chw A cl χ i).re * Z.wt s i
  have hP : ∀ χ {s}, 1 < s → HasSum (fun i => (chw A cl χ i).re * Z.wt s i) (P χ s) :=
    fun χ s hs => ((Z.summable_wt hs).of_norm_bounded fun i => by
      rw [norm_mul, Real.norm_of_nonneg (Z.wt_nonneg s i), Real.norm_eq_abs]
      exact mul_le_of_le_one_left (Z.wt_nonneg s i)
        ((Complex.abs_re_le_norm _).trans (norm_chw_le A cl χ i))).hasSum
  have hB : ∀ χ : Q →* ℂˣ, ∃ B : ℝ, χ ≠ 1 → ∀ s, 1 < s → P χ s ≤ B := by
    intro χ
    by_cases hχ : χ = 1
    · exact ⟨0, fun h => absurd hχ h⟩
    suffices ∃ B : ℝ, ∀ s, 1 < s → ‖Z.lser (chw A cl χ) s‖ ≤ B by
      obtain ⟨B, hB⟩ := this
      refine ⟨B + ∑' i, Z.wt 2 i, fun _ s hs => ?_⟩
      have h1 := (abs_le.1 (Z.abs_log_lser_sub_le (norm_chw_le A cl χ) hs)).1
      have h2 := log_le_self (norm_nonneg (Z.lser (chw A cl χ) s))
      simp only [P]; linarith [hB s hs]
    by_cases h0 : ∀ h ∈ H₀, χ h = 1
    · have hγ : (χ γ : ℂ) ≠ 1 := fun h => hχ (hgen χ h0 (Units.ext h))
      refine Z.exists_norm_lser_le (norm_chw_le A cl χ) (norm_char χ γ) hγ (m₀ := m₀) hδ
        (K := K * Fintype.card H₀) (by positivity) fun m hm => ?_
      have e : ∀ m, m₀ ≤ m → Z.coeff (chw A cl χ) m =
          N m * ((χ γ : ℂ) ^ (m / δ) * Fintype.card H₀) := fun m hm => by
        rw [coeff_chw, hsum m hm, Finset.sum_congr rfl (g := fun _ => (χ γ : ℂ) ^ (m / δ))
          fun (h : H₀) _ => by rw [map_mul, h0 h h.2, mul_one, map_pow, Units.val_pow_eq_pow_val]]
        simp [mul_comm]
      rw [e m hm, e _ (hm.trans (Nat.le_add_right _ _)), Nat.add_div_right _ hδ]
      have : (N (m + δ) : ℂ) * ((χ γ : ℂ) ^ (m / δ + 1) * Fintype.card H₀) - (χ γ : ℂ) *
          (Z.q : ℂ) ^ δ * (N m * ((χ γ : ℂ) ^ (m / δ) * Fintype.card H₀)) =
          ((N (m + δ) - (Z.q : ℝ) ^ δ * N m : ℝ) : ℂ) * (χ γ : ℂ) ^ (m / δ + 1) *
            Fintype.card H₀ := by push_cast; ring
      rw [this, norm_mul, norm_mul, norm_pow, norm_char, one_pow, mul_one, Complex.norm_real,
        Complex.norm_natCast, Real.norm_eq_abs]
      gcongr; exact hN m hm
    · push Not at h0
      obtain ⟨g, hg, hg1⟩ := h0
      have hz : ∑ h : H₀, (χ h : ℂ) = 0 :=
        sum_hom_units_eq_zero ((Units.coeHom ℂ).comp (χ.comp H₀.subtype)) fun h =>
          hg1 (Units.ext (DFunLike.congr_fun h (⟨g, hg⟩ : H₀) :))
      refine Z.exists_norm_lser_le (norm_chw_le A cl χ) (ζ := -1) (by simp) (by norm_num)
        (m₀ := m₀) hδ le_rfl fun m hm => ?_
      have e : ∀ m, m₀ ≤ m → Z.coeff (chw A cl χ) m = 0 := fun m hm => by
        rw [coeff_chw, hsum m hm]
        simp only [map_mul, Units.val_mul, ← Finset.mul_sum, hz]; simp
      rw [e m hm, e _ (hm.trans (Nat.le_add_right _ _))]; simp
  choose B hB using hB
  refine ⟨M₀ + ∑ χ ∈ Finset.univ.erase (1 : Q →* ℂˣ), B χ, ?_⟩
  filter_upwards [hM₀, self_mem_nhdsWithin] with s hM (hs : 1 < s)
  have h1 : Nat.card Q * Z.zs {i | i ∈ A ∧ cl i = 1} s ≤ ∑ χ, P χ s := by
    refine hasSum_le (fun i => ?_) ((Z.hasSum_zs _ hs).mul_left _) (hasSum_sum fun χ _ => hP χ hs)
    rw [← Finset.sum_mul, ← Complex.re_sum]
    by_cases hi : i ∈ A
    · simp only [chw, Set.indicator_of_mem hi, CommGroup.sum_monoidHom_apply_eq_ite]
      split_ifs with h
      · rw [Set.indicator_of_mem (show i ∈ {i | i ∈ A ∧ cl i = 1} from ⟨hi, h⟩)]; simp
      · rw [Set.indicator_of_notMem (show i ∉ {i | i ∈ A ∧ cl i = 1} from fun h' => h h'.2)]; simp
    · simp [chw, Set.indicator_of_notMem hi,
        Set.indicator_of_notMem (show i ∉ {i | i ∈ A ∧ cl i = 1} from fun h' => hi h'.1)]
  have h2 : P 1 s ≤ Z.zs Set.univ s := hasSum_le (fun i => by
      rw [Set.indicator_univ]
      exact mul_le_of_le_one_left (Z.wt_nonneg s i)
        ((Complex.re_le_norm _).trans (norm_chw_le A cl 1 i))) (hP 1 hs) (Z.hasSum_zs _ hs)
  have h3 : ∑ χ ∈ Finset.univ.erase (1 : Q →* ℂˣ), P χ s ≤ ∑ χ ∈ Finset.univ.erase 1, B χ :=
    Finset.sum_le_sum fun χ hχ => hB χ (Finset.ne_of_mem_erase hχ) s hs
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Q →* ℂˣ))] at h1
  linarith [(abs_le.1 hM).2]

end ZSys

end

end ClassField
