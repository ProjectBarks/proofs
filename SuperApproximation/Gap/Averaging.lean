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

public import SuperApproximation.Expansion.Hilbert
public import SuperApproximation.Expansion.Shrink

/-!
# The averaging operator on `L²` of a group with finite quotients

Let `C` be a measurable group with a left invariant probability measure `μ`, and `s : ι → C`
a finite symmetric family. `avgOp μ s` is `(T f)(g) = |ι|⁻¹ ∑ i, f ((s i)⁻¹ g)`. If `C` carries
an increasing sequence of finite quotients generating its σ-algebra, on each of which the
walk has gap `c`, then `T` satisfies `GapData` (`gapData_of_quotients`).
-/

@[expose] public section

set_option linter.all false

namespace Expansion.ProfiniteGap

open MeasureTheory Finset Filter Topology Set
open scoped InnerProductSpace symmDiff ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

/-! ### Density -/

section Density

variable {C : Type*} [m : MeasurableSpace C] (μ : Measure C) [IsFiniteMeasure μ]

/-- The indicator of a measurable set in `L²`. -/
def ind {S : Set C} (hS : MeasurableSet S) (a : ℂ) : Lp ℂ 2 μ :=
  indicatorConstLp 2 hS (measure_ne_top μ S) a

theorem coeFn_ind {S : Set C} (hS : MeasurableSet S) (a : ℂ) :
    (ind μ hS a : C → ℂ) =ᵐ[μ] S.indicator fun _ => a := indicatorConstLp_coeFn

variable {μ}

/-- A closed subspace of `L²` containing the indicators of a generating π-system is
everything. -/
theorem eq_top_of_ind (W : Submodule ℂ (Lp ℂ 2 μ)) (hW : IsClosed (W : Set (Lp ℂ 2 μ)))
    {B : Set (Set C)} (hgen : m = MeasurableSpace.generateFrom B) (hB : IsPiSystem B)
    (huniv : ind μ MeasurableSet.univ 1 ∈ W)
    (hmem : ∀ S ∈ B, ∀ hS : MeasurableSet S, ind μ hS 1 ∈ W) : W = ⊤ := by
  have hall : ∀ S (hS : MeasurableSet S), ind μ hS 1 ∈ W := by
    refine MeasurableSpace.induction_on_inter (C := fun S hS => ind μ hS 1 ∈ W) hgen hB ?_ (fun S h => hmem S h _)
      ?_ ?_
    · simp [ind]
    · intro S hS h
      have : ind μ hS.compl 1 = ind μ MeasurableSet.univ 1 - ind μ hS 1 := by
        refine Lp.ext ?_
        filter_upwards [coeFn_ind μ hS.compl 1, coeFn_ind μ MeasurableSet.univ 1,
          coeFn_ind μ hS 1, Lp.coeFn_sub (ind μ MeasurableSet.univ 1) (ind μ hS 1)]
          with x h1 h2 h3 h4
        rw [h1, h4, Pi.sub_apply, h2, h3]
        by_cases hx : x ∈ S <;> simp [hx]
      rw [this]; exact W.sub_mem huniv h
    · intro f hd hf h
      have hacc : ∀ n, MeasurableSet (accumulate f n) := fun n =>
        MeasurableSet.biUnion (to_countable _) fun i _ => hf i
      have hin : ∀ n, ind μ (hacc n) 1 ∈ W := fun n => by
        induction n with
        | zero => simpa using h 0
        | succ n ih =>
          have hdis : Disjoint (accumulate f n) (f (n + 1)) :=
            disjoint_accumulate hd (Nat.lt_succ_self n)
          have : ind μ (hacc (n + 1)) 1 = ind μ (hacc n) 1 + ind μ (hf (n + 1)) 1 := by
            unfold ind
            rw [← indicatorConstLp_disjoint_union _ _ _ _ hdis]
            congr 1
            exact accumulate_succ f n
          rw [this]; exact W.add_mem ih (h _)
      refine hW.mem_of_tendsto (tendsto_indicatorConstLp_set (ht := hacc)
        (hμt := fun n => measure_ne_top μ _) (l := atTop) (by simp) ?_) (Eventually.of_forall hin)
      have e : ∀ n, μ (accumulate f n ∆ ⋃ i, f i) = μ (⋃ i, f i) - μ (accumulate f n) :=
        fun n => by
          rw [symmDiff_of_le (accumulate_subset_iUnion n),
            measure_sdiff (accumulate_subset_iUnion n) (hacc n).nullMeasurableSet
              (measure_ne_top _ _)]
      simp only [e]
      have := ENNReal.Tendsto.sub (tendsto_const_nhds (x := μ (⋃ i, f i)))
        (tendsto_measure_iUnion_accumulate (μ := μ) (s := f)) (Or.inl (measure_ne_top _ _))
      simpa using this
  have hsmul : ∀ S (hS : MeasurableSet S) (a : ℂ), ind μ hS a ∈ W := fun S hS a => by
    have : ind μ hS a = a • ind μ hS 1 := by
      refine Lp.ext ?_
      filter_upwards [coeFn_ind μ hS a, coeFn_ind μ hS 1, Lp.coeFn_smul a (ind μ hS 1)]
        with x h1 h2 h3
      rw [h1, h3, Pi.smul_apply, h2]
      by_cases hx : x ∈ S <;> simp [hx]
    rw [this]; exact W.smul_mem a (hall S hS)
  rw [eq_top_iff]
  rintro f -
  have : (Lp.simpleFunc ℂ 2 μ : Set (Lp ℂ 2 μ)) ⊆ W := by
    intro g hg
    refine Lp.simpleFunc.induction (P := fun g => (g : Lp ℂ 2 μ) ∈ W) (by simp) (by simp)
      (fun a S hS _ => hsmul S hS a) (fun _ _ _ _ _ h1 h2 => W.add_mem h1 h2) ⟨g, hg⟩
  exact (hW.closure_subset_iff.2 this) (Lp.simpleFunc.dense (by simp) f)

end Density

/-! ### Translations -/

variable {C : Type*} [Group C] [MeasurableSpace C] [MeasurableMul C]
  (μ : Measure C) [μ.IsMulLeftInvariant]

/-- Left translation `(tr g f)(x) = f (g⁻¹ x)`. -/
def tr (g : C) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (Lp.compMeasurePreservingₗᵢ ℂ (fun x => g⁻¹ * x)
    (measurePreserving_mul_left μ g⁻¹)).toContinuousLinearMap

variable {μ}

theorem coeFn_tr (g : C) (f : Lp ℂ 2 μ) : (tr μ g f : C → ℂ) =ᵐ[μ] fun x => f (g⁻¹ * x) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_mul_left μ g⁻¹)

theorem norm_tr (g : C) (f : Lp ℂ 2 μ) : ‖tr μ g f‖ = ‖f‖ :=
  Lp.norm_compMeasurePreserving f _

theorem tr_tr (g h : C) (f : Lp ℂ 2 μ) : tr μ g (tr μ h f) = tr μ (g * h) f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_tr g (tr μ h f), coeFn_tr (g * h) f,
    (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae_eq_comp (coeFn_tr h f)]
    with x h1 h2 h3
  rw [h1, h2]
  simpa [mul_assoc] using h3

theorem tr_one (f : Lp ℂ 2 μ) : tr μ 1 f = f :=
  Lp.ext (by simpa using coeFn_tr 1 f)

theorem inner_tr (g : C) (f k : Lp ℂ 2 μ) : ⟪tr μ g f, k⟫_ℂ = ⟪f, tr μ g⁻¹ k⟫_ℂ := by
  have := (Lp.compMeasurePreservingₗᵢ ℂ (E := ℂ) (p := 2) (fun x => g⁻¹ * x)
    (measurePreserving_mul_left μ g⁻¹)).inner_map_map f (tr μ g⁻¹ k)
  change ⟪tr μ g f, tr μ g (tr μ g⁻¹ k)⟫_ℂ = _ at this
  rwa [tr_tr, mul_inv_cancel, tr_one] at this

variable {ι : Type*} [Fintype ι]

variable (μ) in
/-- The averaging operator of the family `s`. -/
def avgOp (s : ι → C) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (Fintype.card ι : ℂ)⁻¹ • ∑ i, tr μ (s i)

theorem avgOp_apply (s : ι → C) (f : Lp ℂ 2 μ) :
    avgOp μ s f = (Fintype.card ι : ℂ)⁻¹ • ∑ i, tr μ (s i) f := by
  simp [avgOp]

theorem coeFn_avgOp (s : ι → C) (f : Lp ℂ 2 μ) :
    (avgOp μ s f : C → ℂ) =ᵐ[μ] fun x => (Fintype.card ι : ℂ)⁻¹ * ∑ i, f ((s i)⁻¹ * x) := by
  rw [avgOp_apply]
  filter_upwards [Lp.coeFn_smul (Fintype.card ι : ℂ)⁻¹ (∑ i, tr μ (s i) f),
    Lp.coeFn_fun_finsetSum univ fun i => tr μ (s i) f,
    eventually_all.2 fun i => coeFn_tr (s i) f] with x h1 h2 h3
  rw [h1, Pi.smul_apply, h2, smul_eq_mul]
  simp only [h3]

variable [Nonempty ι]

theorem norm_avgOp_le (s : ι → C) (f : Lp ℂ 2 μ) : ‖avgOp μ s f‖ ≤ ‖f‖ := by
  rw [avgOp_apply, norm_smul, norm_inv, Complex.norm_natCast,
    inv_mul_le_iff₀ (Nat.cast_pos.2 Fintype.card_pos)]
  exact (norm_sum_le _ _).trans (by simp [norm_tr])

theorem inner_avgOp (s : ι → C) (inv : ι ≃ ι) (hinv : ∀ i, s (inv i) = (s i)⁻¹)
    (f k : Lp ℂ 2 μ) : ⟪avgOp μ s f, k⟫_ℂ = ⟪f, avgOp μ s k⟫_ℂ := by
  rw [avgOp_apply, avgOp_apply, inner_smul_left, inner_smul_right, sum_inner, inner_sum]
  simp only [map_inv₀, Complex.conj_natCast, inner_tr]
  congr 1
  exact Fintype.sum_equiv inv _ _ fun i => by rw [hinv]

/-! ### Pullbacks from a finite quotient -/

variable [IsProbabilityMeasure μ]

variable (μ) in
/-- The constant function `1`. -/
def one' : Lp ℂ 2 μ := ind μ MeasurableSet.univ 1

theorem coeFn_one' : (one' μ : C → ℂ) =ᵐ[μ] fun _ => 1 := by
  filter_upwards [coeFn_ind μ MeasurableSet.univ 1] with x h
  exact h.trans (by simp)

theorem norm_one' : ‖one' μ‖ = 1 := by
  rw [one', ind, norm_indicatorConstLp (by simp) (by simp)]; simp

theorem tr_one' (g : C) : tr μ g (one' μ) = one' μ := by
  refine Lp.ext ?_
  filter_upwards [coeFn_tr g (one' μ), coeFn_one' (μ := μ),
    (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae_eq_comp (coeFn_one' (μ := μ))]
    with x h1 h2 h3
  rw [h1, h2]; exact h3

theorem avgOp_one' (s : ι → C) : avgOp μ s (one' μ) = one' μ := by
  rw [avgOp_apply]
  simp only [tr_one', sum_const, card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_smul]

/-- A finite quotient of `C` with measurable fibres. -/
structure FinQuot (C : Type*) [Group C] [MeasurableSpace C] where
  G : Type
  [grp : Group G]
  [fin : Fintype G]
  [dec : DecidableEq G]
  π : C →* G
  surj : Function.Surjective π
  meas : ∀ a, MeasurableSet (π ⁻¹' {a})

attribute [instance] FinQuot.grp FinQuot.fin FinQuot.dec

namespace FinQuot

variable (F : FinQuot C)

theorem measure_fibre (a : F.G) : μ.real (F.π ⁻¹' {a}) = 1 / Fintype.card F.G := by
  have heq : ∀ b, μ.real (F.π ⁻¹' {b}) = μ.real (F.π ⁻¹' {a}) := fun b => by
    obtain ⟨g, hg⟩ := F.surj (a * b⁻¹)
    have : F.π ⁻¹' {b} = (fun x => g * x) ⁻¹' (F.π ⁻¹' {a}) := by
      ext x; simp [hg, mul_assoc, inv_mul_eq_one, eq_comm (a := b)]
    rw [this, measureReal_def, measureReal_def, measure_preimage_mul]
  have hsum : ∑ b, μ.real (F.π ⁻¹' {b}) = 1 := by
    rw [← measureReal_biUnion_finset (fun b _ b' _ h => (Set.disjoint_singleton.2 h).preimage _)
      fun b _ => F.meas b]
    have : ⋃ b ∈ (univ : Finset F.G), F.π ⁻¹' {b} = Set.univ := by ext; simp
    rw [this]; simp
  simp only [heq, sum_const, card_univ, nsmul_eq_mul] at hsum
  rw [eq_div_iff (Nat.cast_ne_zero.2 Fintype.card_ne_zero), mul_comm, hsum]

variable (μ) in
/-- Pullback of a function on the quotient. -/
def pull (φ : F.G → ℂ) : Lp ℂ 2 μ := ∑ a, ind μ (F.meas a) (φ a)

theorem coeFn_pull (φ : F.G → ℂ) : (F.pull μ φ : C → ℂ) =ᵐ[μ] fun x => φ (F.π x) := by
  filter_upwards [Lp.coeFn_fun_finsetSum univ fun a => ind μ (F.meas a) (φ a),
    eventually_all.2 fun a => coeFn_ind μ (F.meas a) (φ a)] with x h1 h2
  rw [pull, h1]
  simp only [h2]
  rw [sum_eq_single (F.π x) (fun b _ hb => indicator_of_notMem (fun h => hb (Eq.symm h)) _)
    (by simp)]
  simp

theorem pull_add (φ ψ : F.G → ℂ) : F.pull μ (φ + ψ) = F.pull μ φ + F.pull μ ψ := by
  refine Lp.ext ?_
  filter_upwards [F.coeFn_pull (μ := μ) (φ + ψ), F.coeFn_pull (μ := μ) φ,
    F.coeFn_pull (μ := μ) ψ, Lp.coeFn_add (F.pull μ φ) (F.pull μ ψ)] with x h1 h2 h3 h4
  rw [h1, h4]; simp only [Pi.add_apply, h2, h3]

theorem pull_sub (φ ψ : F.G → ℂ) : F.pull μ (φ - ψ) = F.pull μ φ - F.pull μ ψ := by
  refine Lp.ext ?_
  filter_upwards [F.coeFn_pull (μ := μ) (φ - ψ), F.coeFn_pull (μ := μ) φ,
    F.coeFn_pull (μ := μ) ψ, Lp.coeFn_sub (F.pull μ φ) (F.pull μ ψ)] with x h1 h2 h3 h4
  rw [h1, h4]; simp only [Pi.sub_apply, h2, h3]

theorem pull_smul (a : ℂ) (φ : F.G → ℂ) : F.pull μ (a • φ) = a • F.pull μ φ := by
  refine Lp.ext ?_
  filter_upwards [F.coeFn_pull (μ := μ) (a • φ), F.coeFn_pull (μ := μ) φ,
    Lp.coeFn_smul a (F.pull μ φ)] with x h1 h2 h3
  rw [h1, h3]; simp only [Pi.smul_apply, h2]

theorem pull_const (a : ℂ) : F.pull μ (fun _ => a) = a • one' μ := by
  refine Lp.ext ?_
  filter_upwards [F.coeFn_pull (μ := μ) fun _ => a, coeFn_one' (μ := μ),
    Lp.coeFn_smul a (one' μ)] with x h1 h2 h3
  rw [h1, h3, Pi.smul_apply, h2]; simp

theorem pull_sum (φ : ι → F.G → ℂ) : F.pull μ (∑ i, φ i) = ∑ i, F.pull μ (φ i) := by
  let L : (F.G → ℂ) →+ Lp ℂ 2 μ := AddMonoidHom.mk' (F.pull μ) F.pull_add
  exact map_sum L φ univ

theorem tr_pull (g : C) (φ : F.G → ℂ) :
    tr μ g (F.pull μ φ) = F.pull μ fun a => φ ((F.π g)⁻¹ * a) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_tr g (F.pull μ φ), F.coeFn_pull (μ := μ) fun a => φ ((F.π g)⁻¹ * a),
    (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae_eq_comp
      (F.coeFn_pull (μ := μ) φ)] with x h1 h2 h3
  rw [h1, h2]
  simpa using h3

theorem avgOp_pull (s : ι → C) (φ : F.G → ℂ) :
    avgOp μ s (F.pull μ φ) =
      F.pull μ fun a => (Fintype.card ι : ℂ)⁻¹ * ∑ i, φ ((F.π (s i))⁻¹ * a) := by
  rw [avgOp_apply]
  simp only [tr_pull]
  rw [← pull_sum, ← pull_smul]
  congr 1
  funext a; simp

theorem integral_comp (φ : F.G → ℂ) :
    ∫ x, φ (F.π x) ∂μ = (∑ a, φ a) / Fintype.card F.G := by
  have e : (fun x => φ (F.π x)) = fun x => ∑ a, (F.π ⁻¹' {a}).indicator (fun _ => φ a) x := by
    funext x
    rw [sum_eq_single (F.π x) (fun b _ hb => indicator_of_notMem (fun h => hb (Eq.symm h)) _)
      (by simp)]
    simp
  rw [e, integral_finsetSum _ fun a _ => (integrable_const _).indicator (F.meas a), sum_div]
  refine sum_congr rfl fun a _ => ?_
  rw [integral_indicator_const _ (F.meas a), measure_fibre, Complex.real_smul]
  push_cast; ring

theorem inner_pull (φ ψ : F.G → ℂ) :
    ⟪F.pull μ φ, F.pull μ ψ⟫_ℂ = (∑ a, (starRingEnd ℂ) (φ a) * ψ a) / Fintype.card F.G := by
  rw [L2.inner_def, ← F.integral_comp (μ := μ) fun a => (starRingEnd ℂ) (φ a) * ψ a]
  refine integral_congr_ae ?_
  filter_upwards [F.coeFn_pull (μ := μ) φ, F.coeFn_pull (μ := μ) ψ] with x h1 h2
  rw [h1, h2, RCLike.inner_apply']

/-- The gap on a finite quotient transfers to pulled back functions. -/
theorem gap_pull (s : ι → C) {c : ℝ} (H : Gap (push univ fun i => F.π (s i)) c)
    (φ : F.G → ℂ) :
    (⟪avgOp μ s (perp (one' μ) (F.pull μ φ)), perp (one' μ) (F.pull μ φ)⟫_ℂ).re ≤
      (1 - c) * ‖perp (one' μ) (F.pull μ φ)‖ ^ 2 := by
  have hN : (0 : ℝ) < Fintype.card F.G := Nat.cast_pos.2 Fintype.card_pos
  have hN' : (Fintype.card F.G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  set ψ : F.G → ℂ := φ - fun _ => (∑ a, φ a) / Fintype.card F.G with hψ
  have hperp : perp (one' μ) (F.pull μ φ) = F.pull μ ψ := by
    have : ⟪one' μ, F.pull μ φ⟫_ℂ = (∑ a, φ a) / Fintype.card F.G := by
      have := F.inner_pull (μ := μ) (fun _ => 1) φ
      simpa [pull_const] using this
    rw [perp, this, hψ, pull_sub, pull_const]
  have hψ0 : ∑ a, ψ a = 0 := by
    simp only [hψ, Pi.sub_apply, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    field_simp; ring
  set w := push univ fun i => F.π (s i) with hw
  have hW : ∑ a, w a = 1 := (isProb_push univ_nonempty _).sum_eq
  have hre := H (fun a => (ψ a).re) (by rw [← Complex.re_sum, hψ0]; rfl)
  have him := H (fun a => (ψ a).im) (by rw [← Complex.im_sum, hψ0]; rfl)
  rw [hW] at hre him
  have havg : ∀ a, (Fintype.card ι : ℂ)⁻¹ * ∑ i, ψ ((F.π (s i))⁻¹ * a) =
      ⟨avg w (fun b => (ψ b).re) a, avg w (fun b => (ψ b).im) a⟩ := fun a => by
    rw [hw, avg_push, avg_push, card_univ]
    apply Complex.ext <;> simp [div_eq_inv_mul]
  rw [hperp, ← re_inner_self, avgOp_pull, inner_pull, inner_pull]
  simp only [havg]
  simp only [← Complex.ofReal_natCast, Complex.div_ofReal_re, Complex.re_sum,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hN.le
  simp only [neg_mul, sub_neg_eq_add, sum_add_distrib]
  simp only [ip, nsq, sq] at hre him
  linarith

end FinQuot

/-- A uniform gap on an increasing sequence of finite quotients generating the σ-algebra
gives a gap on `L²`. -/
theorem gapData_of_quotients (s : ι → C) (inv : ι ≃ ι) (hinv : ∀ i, s (inv i) = (s i)⁻¹)
    (F : ℕ → FinQuot C)
    (hmono : ∀ m n, m ≤ n → ∀ x y, (F n).π x = (F n).π y → (F m).π x = (F m).π y)
    (hgen : ‹MeasurableSpace C› ≤ MeasurableSpace.generateFrom
      {S | ∃ n, ∃ A : Set (F n).G, S = (F n).π ⁻¹' A})
    {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (H : ∀ n, Gap (push univ fun i => (F n).π (s i)) c) :
    GapData (avgOp μ s) (one' μ) c := by
  have hmeas : ∀ n (A : Set (F n).G), MeasurableSet ((F n).π ⁻¹' A) := fun n A => by
    rw [← biUnion_preimage_singleton]
    exact .biUnion A.to_countable fun a _ => (F n).meas a
  -- a function of `π m` is a function of `π n`
  have hup : ∀ m n, m ≤ n → ∀ φ : (F m).G → ℂ, ∃ ψ : (F n).G → ℂ,
      ∀ x, ψ ((F n).π x) = φ ((F m).π x) := fun m n hmn φ =>
    ⟨fun a => φ ((F m).π (Function.surjInv (F n).surj a)), fun x => by
      simp only
      rw [hmono m n hmn _ _ (Function.surjInv_eq (F n).surj ((F n).π x))]⟩
  have hext : ∀ m n (φ : (F m).G → ℂ) (ψ : (F n).G → ℂ),
      (∀ x, ψ ((F n).π x) = φ ((F m).π x)) → (F n).pull μ ψ = (F m).pull μ φ :=
    fun m n φ ψ h => Lp.ext (by
      filter_upwards [(F n).coeFn_pull (μ := μ) ψ, (F m).coeFn_pull (μ := μ) φ] with x h1 h2
      rw [h1, h2, h])
  let D : Submodule ℂ (Lp ℂ 2 μ) :=
    { carrier := {f | ∃ n, ∃ φ, (F n).pull μ φ = f}
      zero_mem' := ⟨0, fun _ => 0, by rw [FinQuot.pull_const, zero_smul]⟩
      smul_mem' := by
        rintro a _ ⟨n, φ, rfl⟩
        exact ⟨n, a • φ, FinQuot.pull_smul _ _ _⟩
      add_mem' := by
        rintro _ _ ⟨m, φ, rfl⟩ ⟨n, ψ, rfl⟩
        obtain ⟨φ', h1⟩ := hup m (max m n) (le_max_left _ _) φ
        obtain ⟨ψ', h2⟩ := hup n (max m n) (le_max_right _ _) ψ
        exact ⟨_, φ' + ψ', by rw [FinQuot.pull_add, hext _ _ _ _ h1, hext _ _ _ _ h2]⟩ }
  have hfac : ∀ m n, m ≤ n → ∀ A : Set (F m).G, ∃ A' : Set (F n).G,
      (F m).π ⁻¹' A = (F n).π ⁻¹' A' := fun m n hmn A =>
    ⟨(F n).π '' ((F m).π ⁻¹' A), by
      ext x
      exact ⟨fun h => ⟨x, h, rfl⟩, fun ⟨y, hy, e⟩ => by
        change (F m).π x ∈ A; rwa [← hmono m n hmn y x e]⟩⟩
  have htop : D.topologicalClosure = ⊤ := by
    refine eq_top_of_ind _ D.isClosed_topologicalClosure
      (B := {S | ∃ n, ∃ A : Set (F n).G, S = (F n).π ⁻¹' A}) (le_antisymm hgen ?_) ?_ ?_ ?_
    · exact MeasurableSpace.generateFrom_le (by rintro _ ⟨n, A, rfl⟩; exact hmeas n A)
    · rintro _ ⟨m, A, rfl⟩ _ ⟨n, A', rfl⟩ _
      obtain ⟨B, hB⟩ := hfac m (max m n) (le_max_left _ _) A
      obtain ⟨B', hB'⟩ := hfac n (max m n) (le_max_right _ _) A'
      exact ⟨_, B ∩ B', by rw [hB, hB', preimage_inter]⟩
    · exact D.le_topologicalClosure ⟨0, fun _ => 1, by rw [FinQuot.pull_const, one_smul]; rfl⟩
    · rintro _ ⟨n, A, rfl⟩ hS
      classical
      refine D.le_topologicalClosure ⟨n, fun a => if a ∈ A then 1 else 0, Lp.ext ?_⟩
      filter_upwards [(F n).coeFn_pull (μ := μ) fun a => if a ∈ A then 1 else 0,
        coeFn_ind μ hS 1] with x h1 h2
      rw [h1, h2]
      by_cases hx : (F n).π x ∈ A <;> simp [hx]
  have hD : Dense (D : Set (Lp ℂ 2 μ)) := Submodule.dense_iff_topologicalClosure_eq_top.2 htop
  exact ⟨norm_one', inner_avgOp s inv hinv, norm_avgOp_le s, avgOp_one' s, hc, hc1,
    fun x hx => gap_of_dense hD norm_one' (by rintro _ ⟨n, φ, rfl⟩; exact (F n).gap_pull s (H n) φ)
      hx⟩

end

end Expansion.ProfiniteGap
