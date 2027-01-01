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

public import FunctionFieldKernel.ClassField.Euler
public import TauCeti.GroupTheory.FiniteAbelian.CharacterOrthogonality

/-! Abstract zeta functions of weighted free commutative monoids `ι →₀ ℕ`: the prime sum
`∑ q^{-s w(i)}` is `log (1/(s-1)) + O(1)`, and the primes in the kernel of a map to a finite
abelian group `Q` with equidistributed fibres have upper density at most `1/|Q|`. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ClassField

open Filter Real
open scoped Topology

noncomputable section

/-- `log (1 / (s - 1))`. -/
def lam (s : ℝ) : ℝ := log (1 / (s - 1))

theorem tendsto_lam : Tendsto lam (𝓝[>] 1) atTop := by
  have h : Tendsto (fun s : ℝ => s - 1) (𝓝[>] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun s : ℝ => s - 1) (𝓝 1) (𝓝 (1 - 1)) :=
        (continuous_id.sub continuous_const).tendsto 1
      simpa using this.mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun s hs => sub_pos.2 (Set.mem_Ioi.1 hs)
  unfold lam
  simp only [one_div]
  exact tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp h)

/-- A comparison of multiples of `lam` near `1` compares the coefficients. -/
theorem le_of_mul_lam_le {a b M : ℝ} (h : ∀ᶠ s in 𝓝[>] (1 : ℝ), a * lam s ≤ b * lam s + M) :
    a ≤ b := by
  by_contra hab
  have hd : 0 < a - b := sub_pos.2 (not_le.1 hab)
  obtain ⟨s, hs, hl⟩ := (h.and (tendsto_lam.eventually_gt_atTop (M / (a - b)))).exists
  rw [div_lt_iff₀ hd] at hl
  linarith

theorem eventually_Ioc : ∀ᶠ s in 𝓝[>] (1 : ℝ), s ∈ Set.Ioc (1 : ℝ) 2 :=
  Ioc_mem_nhdsGT one_lt_two

/-- `q^{-s}`. -/
def base (q : ℕ) (s : ℝ) : ℝ := exp (-(log q * s))

/-- `q^{1-s}`. -/
def rho (q : ℕ) (s : ℝ) : ℝ := exp (-(log q * (s - 1)))

/-- The degree of an effective divisor. -/
def mdeg {ι : Type} (w : ι → ℕ) (D : ι →₀ ℕ) : ℕ := D.sum fun i n => n * w i

theorem mdeg_add {ι : Type} (w : ι → ℕ) (D E : ι →₀ ℕ) : mdeg w (D + E) = mdeg w D + mdeg w E :=
  Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

theorem mdeg_single {ι : Type} (w : ι → ℕ) (i : ι) (n : ℕ) :
    mdeg w (Finsupp.single i n) = n * w i :=
  Finsupp.sum_single_index (zero_mul _)

/-- A system of primes with weights whose effective divisors of degree `m` number at most
`C q^m`. -/
structure ZSys (ι : Type) where
  q : ℕ
  w : ι → ℕ
  hq : 2 ≤ q
  hw : ∀ i, 0 < w i
  fin : ∀ m, {D : ι →₀ ℕ | mdeg w D = m}.Finite
  C : ℝ
  hC : ∀ m, (Nat.card {D : ι →₀ ℕ | mdeg w D = m} : ℝ) ≤ C * (q : ℝ) ^ m

namespace ZSys

variable {ι : Type} (Z : ZSys ι)

theorem one_lt_q : (1 : ℝ) < Z.q := by exact_mod_cast Z.hq
theorem q_pos : (0 : ℝ) < Z.q := one_pos.trans Z.one_lt_q
theorem log_q_pos : 0 < log Z.q := log_pos Z.one_lt_q

/-- The effective divisors of degree `m`. -/
def layer (m : ℕ) : Finset (ι →₀ ℕ) := (Z.fin m).toFinset

theorem mem_layer {m : ℕ} {D : ι →₀ ℕ} : D ∈ Z.layer m ↔ mdeg Z.w D = m := by
  simp [layer]

theorem card_layer_le (m : ℕ) : ((Z.layer m).card : ℝ) ≤ Z.C * (Z.q : ℝ) ^ m := by
  have := Z.hC m
  rwa [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ (Z.fin m)] at this

theorem C_nonneg : 0 ≤ Z.C := by
  have := Z.card_layer_le 0
  rw [pow_zero, mul_one] at this
  exact (Nat.cast_nonneg _).trans this

/-- `q^{-s w(i)}`. -/
def wt (s : ℝ) (i : ι) : ℝ := base Z.q s ^ Z.w i

/-- `∑_{i ∈ A} q^{-s w(i)}`. -/
def zs (A : Set ι) (s : ℝ) : ℝ := ∑' i, A.indicator (Z.wt s) i

theorem base_pos (s : ℝ) : 0 < base Z.q s := exp_pos _

theorem wt_nonneg (s : ℝ) (i : ι) : 0 ≤ Z.wt s i := (pow_pos (Z.base_pos s) _).le

theorem base_le_half {s : ℝ} (hs : 1 ≤ s) : base Z.q s ≤ 1 / 2 := by
  have h1 : base Z.q s ≤ exp (-log Z.q) :=
    exp_le_exp.2 (by nlinarith [Z.log_q_pos])
  rw [exp_neg, exp_log Z.q_pos] at h1
  refine h1.trans ?_
  rw [one_div]
  exact inv_anti₀ two_pos (by exact_mod_cast Z.hq)

theorem wt_le_half {s : ℝ} (hs : 1 ≤ s) (i : ι) : Z.wt s i ≤ 1 / 2 :=
  (pow_le_of_le_one (Z.base_pos s).le (by linarith [Z.base_le_half hs]) (Z.hw i).ne').trans
    (Z.base_le_half hs)

theorem q_pow_mul_base (s : ℝ) (m : ℕ) : (Z.q : ℝ) ^ m * base Z.q s ^ m = rho Z.q s ^ m := by
  rw [← mul_pow]
  congr 1
  conv_lhs => rw [← exp_log Z.q_pos]
  rw [base, rho, ← exp_add]
  congr 1; ring

theorem rho_pos (s : ℝ) : 0 < rho Z.q s := exp_pos _

theorem rho_lt_one {s : ℝ} (hs : 1 < s) : rho Z.q s < 1 :=
  exp_lt_one_iff.2 (by nlinarith [Z.log_q_pos])

theorem summable_rho {s : ℝ} (hs : 1 < s) : Summable fun m : ℕ => rho Z.q s ^ m :=
  summable_geometric_of_lt_one (Z.rho_pos s).le (Z.rho_lt_one hs)

def sigmaEquiv : (Σ m : ℕ, Z.layer m) ≃ (ι →₀ ℕ) where
  toFun x := x.2.1
  invFun D := ⟨mdeg Z.w D, D, Z.mem_layer.2 rfl⟩
  left_inv := by
    rintro ⟨m, D, hD⟩
    obtain rfl := Z.mem_layer.1 hD
    rfl
  right_inv _ := rfl

theorem layer_sum_le (s : ℝ) (m : ℕ) :
    ((Z.layer m).card : ℝ) * base Z.q s ^ m ≤ Z.C * rho Z.q s ^ m := by
  rw [← q_pow_mul_base, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (Z.card_layer_le m) (pow_pos (Z.base_pos s) _).le

theorem tsum_layer {E : Type} [NormedAddCommGroup E] (f : (ι →₀ ℕ) → E) (m : ℕ) :
    ∑' D : Z.layer m, f D = ∑ D ∈ Z.layer m, f D :=
  Finset.tsum_subtype (Z.layer m) f

theorem summable_div {s : ℝ} (hs : 1 < s) :
    Summable fun D : ι →₀ ℕ => base Z.q s ^ mdeg Z.w D := by
  rw [← Z.sigmaEquiv.summable_iff]
  refine (summable_sigma_of_nonneg fun _ => (pow_pos (Z.base_pos s) _).le).2
    ⟨fun m => (hasSum_fintype _).summable, ?_⟩
  refine ((Z.summable_rho hs).mul_left Z.C).of_nonneg_of_le
    (fun m => tsum_nonneg fun _ => (pow_pos (Z.base_pos s) _).le) fun m => ?_
  change ∑' D : Z.layer m, base Z.q s ^ mdeg Z.w D ≤ _
  rw [Z.tsum_layer (fun D => base Z.q s ^ mdeg Z.w D) m,
    Finset.sum_congr rfl fun D hD => by rw [Z.mem_layer.1 hD], Finset.sum_const, nsmul_eq_mul]
  exact Z.layer_sum_le s m

theorem hasSum_layers {E : Type} [NormedAddCommGroup E] (f : (ι →₀ ℕ) → E) {a : E}
    (h : HasSum f a) : HasSum (fun m => ∑ D ∈ Z.layer m, f D) a := by
  rw [← Z.sigmaEquiv.hasSum_iff] at h
  exact h.sigma fun m => by
    rw [← Z.tsum_layer f m]
    exact (hasSum_fintype _).summable.hasSum

theorem summable_wt {s : ℝ} (hs : 1 < s) : Summable (Z.wt s) :=
  ((Z.summable_div hs).comp_injective (Finsupp.single_left_injective (b := 1) one_ne_zero)).congr
    fun i => by simp [wt, mdeg_single]

/-! ### Calculus of prime sums -/

theorem ind_nonneg (A : Set ι) (s : ℝ) (i : ι) : 0 ≤ A.indicator (Z.wt s) i :=
  Set.indicator_nonneg (fun i _ => Z.wt_nonneg s i) i

theorem zs_nonneg (A : Set ι) (s : ℝ) : 0 ≤ Z.zs A s := tsum_nonneg (Z.ind_nonneg A s)

theorem hasSum_zs (A : Set ι) {s : ℝ} (hs : 1 < s) :
    HasSum (A.indicator (Z.wt s)) (Z.zs A s) := ((Z.summable_wt hs).indicator A).hasSum

theorem zs_mono {A B : Set ι} (h : A ⊆ B) {s : ℝ} (hs : 1 < s) : Z.zs A s ≤ Z.zs B s :=
  hasSum_le (Set.indicator_le_indicator_of_subset h (Z.wt_nonneg s)) (Z.hasSum_zs A hs)
    (Z.hasSum_zs B hs)

theorem zs_union_le (A B : Set ι) {s : ℝ} (hs : 1 < s) : Z.zs (A ∪ B) s ≤ Z.zs A s + Z.zs B s := by
  refine hasSum_le (fun i => ?_) (Z.hasSum_zs _ hs) ((Z.hasSum_zs A hs).add (Z.hasSum_zs B hs))
  by_cases hA : i ∈ A
  · rw [Set.indicator_of_mem (Set.mem_union_left B hA), Set.indicator_of_mem hA]
    exact le_add_of_nonneg_right (Z.ind_nonneg B s i)
  · rw [Set.indicator_of_notMem hA, zero_add]
    by_cases hB : i ∈ B
    · rw [Set.indicator_of_mem (Set.mem_union_right A hB), Set.indicator_of_mem hB]
    · rw [Set.indicator_of_notMem (by simp [hA, hB]), Set.indicator_of_notMem hB]

theorem zs_add_compl (A : Set ι) {s : ℝ} (hs : 1 < s) :
    Z.zs A s + Z.zs Aᶜ s = Z.zs Set.univ s := by
  refine ((Z.hasSum_zs A hs).add (Z.hasSum_zs Aᶜ hs)).unique ?_
  have := Z.hasSum_zs Set.univ hs
  rw [Set.indicator_univ] at this
  simpa only [Set.indicator_self_add_compl_apply] using this

theorem zs_finite_le {A : Set ι} (hA : A.Finite) {s : ℝ} (hs : 1 < s) :
    Z.zs A s ≤ hA.toFinset.card := by
  rw [zs, tsum_eq_sum (s := hA.toFinset) fun i hi => Set.indicator_of_notMem (by simpa using hi) _]
  simpa using Finset.sum_le_card_nsmul hA.toFinset (A.indicator (Z.wt s)) 1 fun i _ =>
    (Set.indicator_le_self' (fun i _ => Z.wt_nonneg s i) i).trans
      ((Z.wt_le_half hs.le i).trans (by norm_num))

/-- A set whose prime sum tends to infinity is infinite. -/
theorem infinite_of_zs {A : Set ι} (h : ∀ M : ℝ, ∃ s, 1 < s ∧ M < Z.zs A s) : A.Infinite := by
  intro hA
  obtain ⟨s, hs, hlt⟩ := h hA.toFinset.card
  exact hlt.not_ge (Z.zs_finite_le hA hs)

theorem infinite_of_lam_le {A : Set ι} {c M : ℝ} (hc : 0 < c)
    (h : ∀ᶠ s in 𝓝[>] (1 : ℝ), c * lam s ≤ Z.zs A s + M) : A.Infinite := by
  intro hA
  have := le_of_mul_lam_le (a := c) (b := 0) (M := hA.toFinset.card + M) (by
    filter_upwards [h, self_mem_nhdsWithin] with s h1 (hs : 1 < s)
    linarith [Z.zs_finite_le hA hs])
  linarith

/-! ### Euler products -/

theorem expMonomial_eq (f : ι → ℂ) (s : ℝ) (D : ι →₀ ℕ) :
    expMonomial (fun i => f i * Z.wt s i) D = expMonomial f D * (base Z.q s ^ mdeg Z.w D : ℝ) := by
  induction D using Finsupp.induction with
  | zero => simp [expMonomial, mdeg]
  | single_add i n D _ _ ih =>
    rw [expMonomial_add, expMonomial_add, ih, mdeg_add, mdeg_single, expMonomial_single,
      expMonomial_single, wt, mul_pow, pow_add, pow_mul']
    push_cast; ring

theorem norm_expMonomial_le {f : ι → ℂ} (hf : ∀ i, ‖f i‖ ≤ 1) (D : ι →₀ ℕ) :
    ‖expMonomial f D‖ ≤ 1 := by
  rw [expMonomial, Finsupp.prod, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hf i)

/-- The series `∑_D f(D) q^{-s deg D}`. -/
def lser (f : ι → ℂ) (s : ℝ) : ℂ := ∑' D, expMonomial (fun i => f i * Z.wt s i) D

/-- The coefficient of degree `m`. -/
def coeff (f : ι → ℂ) (m : ℕ) : ℂ := ∑ D ∈ Z.layer m, expMonomial f D

theorem norm_coeff_le {f : ι → ℂ} (hf : ∀ i, ‖f i‖ ≤ 1) (m : ℕ) :
    ‖Z.coeff f m‖ ≤ Z.C * (Z.q : ℝ) ^ m :=
  (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun D _ =>
    norm_expMonomial_le hf D).trans (by simpa using Z.card_layer_le m))

theorem norm_term_le {f : ι → ℂ} (hf : ∀ i, ‖f i‖ ≤ 1) (s : ℝ) (D : ι →₀ ℕ) :
    ‖expMonomial (fun i => f i * Z.wt s i) D‖ ≤ base Z.q s ^ mdeg Z.w D := by
  rw [expMonomial_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_pos (Z.base_pos s) _).le]
  exact mul_le_of_le_one_left (pow_pos (Z.base_pos s) _).le (norm_expMonomial_le hf D)

theorem summable_term {f : ι → ℂ} (hf : ∀ i, ‖f i‖ ≤ 1) {s : ℝ} (hs : 1 < s) :
    Summable fun D => ‖expMonomial (fun i => f i * Z.wt s i) D‖ :=
  (Z.summable_div hs).of_nonneg_of_le (fun _ => norm_nonneg _) (Z.norm_term_le hf s)

theorem hasSum_coeff {f : ι → ℂ} (hf : ∀ i, ‖f i‖ ≤ 1) {s : ℝ} (hs : 1 < s) :
    HasSum (fun m => Z.coeff f m * (base Z.q s ^ m : ℝ)) (Z.lser f s) := by
  refine (Z.hasSum_layers _ (Z.summable_term hf hs).of_norm.hasSum).congr_fun fun m => ?_
  rw [coeff, Finset.sum_mul]
  exact Finset.sum_congr rfl fun D hD => by rw [expMonomial_eq, Z.mem_layer.1 hD]

theorem summable_wt_sq {s : ℝ} (hs : 1 ≤ s) :
    Summable (fun i => Z.wt s i ^ 2) ∧ ∑' i, Z.wt s i ^ 2 ≤ ∑' i, Z.wt 2 i := by
  have h2 := Z.summable_wt (s := 2) one_lt_two
  have hle : ∀ i, Z.wt s i ^ 2 ≤ Z.wt 2 i := fun i => by
    rw [wt, wt, ← pow_mul, mul_comm, pow_mul]
    refine pow_le_pow_left₀ (sq_nonneg _) ?_ _
    rw [base, base, ← exp_nat_mul]
    exact exp_le_exp.2 (by push_cast; nlinarith [Z.log_q_pos])
  have h1 := h2.of_nonneg_of_le (fun _ => sq_nonneg _) hle
  exact ⟨h1, h1.tsum_le_tsum hle h2⟩

theorem abs_log_lser_sub_le {f : ι → ℂ} (hf : ∀ i, ‖f i‖ ≤ 1) {s : ℝ} (hs : 1 < s) :
    |log ‖Z.lser f s‖ - ∑' i, (f i).re * Z.wt s i| ≤ ∑' i, Z.wt 2 i := by
  have hn : ∀ i, ‖f i * Z.wt s i‖ ≤ Z.wt s i := fun i => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Z.wt_nonneg s i)]
    exact mul_le_of_le_one_left (Z.wt_nonneg s i) (hf i)
  have h := abs_log_norm_tsum_sub_le _ (Z.summable_term hf hs) fun i =>
    (hn i).trans (Z.wt_le_half hs.le i)
  simp only [Complex.re_mul_ofReal] at h
  obtain ⟨h1, h2⟩ := Z.summable_wt_sq hs.le
  refine h.trans (le_trans ?_ h2)
  have hle : ∀ i, ‖f i * Z.wt s i‖ ^ 2 ≤ Z.wt s i ^ 2 := fun i =>
    pow_le_pow_left₀ (norm_nonneg _) (hn i) 2
  exact (h1.of_nonneg_of_le (fun _ => sq_nonneg _) hle).tsum_le_tsum hle h1

/-! ### The pole -/

theorem hasSum_zeta {s : ℝ} (hs : 1 < s) :
    HasSum (fun m => ((Z.layer m).card : ℝ) * base Z.q s ^ m) ‖Z.lser (fun _ => 1) s‖ := by
  have h := Z.hasSum_coeff (f := fun _ => 1) (fun _ => by simp) hs
  have e : ∀ m, Z.coeff (fun _ => 1) m = ((Z.layer m).card : ℂ) := fun m => by
    simp [coeff, expMonomial]
  simp only [e] at h
  have h' := Complex.hasSum_re h
  simp only [Complex.re_mul_ofReal, Complex.natCast_re] at h'
  have him : (Z.lser (fun _ => 1) s).im = 0 := by
    refine (Complex.hasSum_im h).unique ?_
    convert (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℝ)) 0) using 2 with m
    rw [Complex.im_mul_ofReal, Complex.natCast_im, zero_mul]
  have hnn : 0 ≤ (Z.lser (fun _ => 1) s).re :=
    h'.nonneg fun m => mul_nonneg (Nat.cast_nonneg _) (pow_pos (Z.base_pos s) _).le
  have : Z.lser (fun _ => 1) s = ((Z.lser (fun _ => 1) s).re : ℂ) := Complex.ext (by simp) (by simp [him])
  rw [this, Complex.norm_real, Real.norm_of_nonneg hnn]
  exact h'

/-- `1 - q^{1-s}` is comparable to `s - 1`. -/
theorem one_sub_rho {s : ℝ} (hs : s ∈ Set.Ioc (1 : ℝ) 2) :
    log Z.q / (1 + log Z.q) * (s - 1) ≤ 1 - rho Z.q s ∧ 1 - rho Z.q s ≤ log Z.q * (s - 1) := by
  have hL := Z.log_q_pos
  set x := log Z.q * (s - 1) with hx
  have hx0 : 0 < x := mul_pos hL (sub_pos.2 hs.1)
  have hxL : x ≤ log Z.q := mul_le_of_le_one_right hL.le (by linarith [hs.2])
  constructor
  · have h1 : rho Z.q s * (1 + x) ≤ 1 := by
      rw [rho, ← hx, exp_neg, inv_mul_le_iff₀ (exp_pos _), mul_one]
      linarith [add_one_le_exp x]
    have h2 : x / (1 + log Z.q) ≤ 1 - rho Z.q s := by
      rw [div_le_iff₀ (by linarith)]
      have := Z.rho_lt_one hs.1
      nlinarith
    calc _ = x / (1 + log Z.q) := by rw [hx]; ring
      _ ≤ _ := h2
  · rw [rho, ← hx]; linarith [add_one_le_exp (-x)]

/-- The prime sum is `lam + O(1)` once the counts grow like `q^m` along an arithmetic
progression. -/
theorem abs_zs_univ_sub_lam {c : ℝ} (hc : 0 < c) {m₀ δ : ℕ} (hδ : 0 < δ)
    (hlow : ∀ j : ℕ, c * (Z.q : ℝ) ^ (m₀ + δ * j) ≤ (Z.layer (m₀ + δ * j)).card) :
    ∃ M : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ), |Z.zs Set.univ s - lam s| ≤ M := by
  have hL := Z.log_q_pos
  set a := log Z.q / (1 + log Z.q) with ha
  have ha0 : 0 < a := by positivity
  set r := rho Z.q 2 ^ m₀ with hr
  have hr0 : 0 < r := pow_pos (Z.rho_pos 2) _
  set U := (Z.C + 1) / a
  set V := c * r / (δ * log Z.q)
  have hC := Z.C_nonneg
  have hδ' : (0 : ℝ) < δ := by exact_mod_cast hδ
  have hU : 0 < U := by positivity
  have hV : 0 < V := by positivity
  refine ⟨|log U| + |log V| + ∑' i, Z.wt 2 i, ?_⟩
  filter_upwards [eventually_Ioc] with s hs
  obtain ⟨h1, h2⟩ := Z.one_sub_rho hs
  have hs1 : 0 < s - 1 := sub_pos.2 hs.1
  have hρ := Z.rho_lt_one hs.1
  have hρ0 := Z.rho_pos s
  have hz := Z.hasSum_zeta hs.1
  set z := ‖Z.lser (fun _ => 1) s‖
  have hup : z ≤ U * (1 / (s - 1)) := by
    have := hasSum_le (Z.layer_sum_le s) hz ((hasSum_geometric_of_lt_one hρ0.le hρ).mul_left Z.C)
    refine this.trans ?_
    have hpos : 0 < 1 - rho Z.q s := sub_pos.2 hρ
    calc Z.C * (1 - rho Z.q s)⁻¹ ≤ (Z.C + 1) * (a * (s - 1))⁻¹ := by
          gcongr; linarith
      _ = _ := by simp only [U]; field_simp
  have hlo : V * (1 / (s - 1)) ≤ z := by
    have hinj : Function.Injective fun j : ℕ => m₀ + δ * j := fun i j h =>
      Nat.eq_of_mul_eq_mul_left hδ (Nat.add_left_cancel h)
    have hρδ : rho Z.q s ^ δ < 1 := pow_lt_one₀ hρ0.le hρ hδ.ne'
    have h3 := tsum_comp_le_tsum_of_inj hz.summable
      (fun m => mul_nonneg (Nat.cast_nonneg _) (pow_pos (Z.base_pos s) _).le) hinj
    rw [hz.tsum_eq] at h3
    have h4 : c * r * (1 - rho Z.q s ^ δ)⁻¹ ≤ z := by
      refine le_trans (hasSum_le (fun j => ?_)
        ((hasSum_geometric_of_lt_one (pow_pos hρ0 _).le hρδ).mul_left (c * r))
        (hz.summable.comp_injective hinj).hasSum) h3
      have h5 : r ≤ rho Z.q s ^ m₀ := pow_le_pow_left₀ (Z.rho_pos 2).le (exp_le_exp.2 (by nlinarith [hs.2])) _
      calc c * r * (rho Z.q s ^ δ) ^ j ≤ c * rho Z.q s ^ (m₀ + δ * j) := by
            rw [pow_add, pow_mul, ← mul_assoc]; gcongr
        _ = c * (Z.q : ℝ) ^ (m₀ + δ * j) * base Z.q s ^ (m₀ + δ * j) := by
            rw [mul_assoc, q_pow_mul_base]
        _ ≤ _ := mul_le_mul_of_nonneg_right (hlow j) (pow_pos (Z.base_pos s) _).le
    refine le_trans ?_ h4
    have h6 : 1 - rho Z.q s ^ δ ≤ δ * log Z.q * (s - 1) := by
      have := one_add_mul_le_pow (a := rho Z.q s - 1) (by linarith) δ
      rw [add_sub_cancel] at this
      nlinarith
    have h7 : 0 < 1 - rho Z.q s ^ δ := sub_pos.2 hρδ
    calc V * (1 / (s - 1)) = c * r * (δ * log Z.q * (s - 1))⁻¹ := by simp only [V]; field_simp
      _ ≤ _ := by gcongr
  have hz0 : 0 < z := lt_of_lt_of_le (by positivity) hlo
  have l1 := log_le_log hz0 hup
  have l2 := log_le_log (by positivity) hlo
  rw [log_mul hU.ne' (by positivity)] at l1
  rw [log_mul hV.ne' (by positivity)] at l2
  have l3 := Z.abs_log_lser_sub_le (f := fun _ => 1) (fun _ => by simp) hs.1
  simp only [Complex.one_re, one_mul] at l3
  rw [abs_le] at l3 ⊢
  rw [zs, Set.indicator_univ, lam]
  constructor <;> linarith [le_abs_self (log U), neg_abs_le (log V), abs_nonneg (log U),
    abs_nonneg (log V)]

end ZSys

end

end ClassField
