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

public import GapLabelling.Oper.Mult

@[expose] public section

section
/-!
# Hilbert–Schmidt and trace class operators over a frame

`Φ.L2 S`: `S` lies in `Loc` and is Hilbert–Schmidt.
`Φ.TC`: the trace class ideal, the span of products of two elements of `L2`. It is a
two-sided ideal in `Mult`. `Φ.ctr` is the complex trace; `Φ.tr` is its real part.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace GapLabelling.Oper

open MeasureTheory Filter Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal ComplexConjugate

noncomputable section

namespace Frame

variable {n : ℕ} {X : Type} [MeasurableSpace X] {μ : Measure X} {ι E : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {Φ : Frame n μ ι E}
  [TopologicalSpace X] [AddAction (Lattice n) X]

/-! ### Hilbert–Schmidt operators in `Loc` -/

variable [IsFiniteMeasure μ] [OpensMeasurableSpace X] [CompactSpace X] [Invariant n μ]
  [ContinuousVAdd (Lattice n) X]

variable (Φ) in
/-- Hilbert–Schmidt operators in `Loc`. -/
def L2 (S : E →L[ℂ] E) : Prop := S ∈ Φ.Loc ∧ Φ.HS S

theorem Corner.l2 {F : Finset ι} {T : E →L[ℂ] E} (h : Φ.Corner F T) : Φ.L2 T := ⟨h.loc, h.hs⟩

theorem L2.zero : Φ.L2 0 := (Corner.zero ∅).l2

theorem L2.add {S T : E →L[ℂ] E} (hS : Φ.L2 S) (hT : Φ.L2 T) : Φ.L2 (S + T) :=
  ⟨add_mem_loc hS.1 hT.1, hS.2.add hT.2⟩

theorem L2.sub {S T : E →L[ℂ] E} (hS : Φ.L2 S) (hT : Φ.L2 T) : Φ.L2 (S - T) :=
  ⟨loc_sub hS.1 hT.1, hS.2.sub hT.2⟩

theorem L2.neg {S : E →L[ℂ] E} (hS : Φ.L2 S) : Φ.L2 (-S) := by simpa using L2.zero.sub hS

theorem L2.smul {S : E →L[ℂ] E} (c : ℂ) (hS : Φ.L2 S) : Φ.L2 (c • S) :=
  ⟨smul_mem_loc c hS.1, (Summable.mul_left (‖c‖ ^ 2) hS.2).congr fun b => by simp [norm_smul, mul_pow]⟩

theorem L2.adj {S : E →L[ℂ] E} (hS : Φ.L2 S) : Φ.L2 (star S) :=
  ⟨loc_star hS.1, hS.2.star hS.1⟩

theorem L2.lmul {M S : E →L[ℂ] E} (hM : M ∈ Φ.Mult) (hS : Φ.L2 S) : Φ.L2 (M * S) :=
  ⟨mult_mul_loc hM hS.1, HS.lmul hS.2 M⟩

theorem L2.rmul {M S : E →L[ℂ] E} (hS : Φ.L2 S) (hM : M ∈ Φ.Mult) : Φ.L2 (S * M) := by
  simpa using (hS.adj.lmul (star_mem hM)).adj

theorem L2.mul {S T : E →L[ℂ] E} (hS : Φ.L2 S) (hT : Φ.L2 T) : Φ.L2 (S * T) :=
  hT.lmul (mult_of_loc hS.1)

theorem L2.sum {κ : Type*} (s : Finset κ) {T : κ → E →L[ℂ] E} (h : ∀ i ∈ s, Φ.L2 (T i)) :
    Φ.L2 (∑ i ∈ s, T i) :=
  Finset.sum_induction T Φ.L2 (fun _ _ => L2.add) L2.zero h

theorem L2.hs_rmul_le {M S : E →L[ℂ] E} (hS : Φ.L2 S) (hM : M ∈ Φ.Mult) :
    Φ.hs (S * M) ≤ ‖M‖ ^ 2 * Φ.hs S := by
  rw [← hs_star (hS.rmul hM).2 (hS.rmul hM).1, star_mul, ← hs_star hS.2 hS.1,
    ← norm_star (x := M)]
  exact hs_mul_le hS.adj.2 _

/-! ### The complex trace -/

variable (Φ) in
/-- The diagonal coefficient `⟨e_b, A e_b⟩`. -/
def dg (A : E →L[ℂ] E) (b : ι) : ℂ := ⟪Φ.ev b, A (Φ.ev b)⟫_ℂ

variable (Φ) in
/-- The complex trace. -/
def ctr (A : E →L[ℂ] E) : ℂ := ∑' b, Φ.dg A b

theorem dg_add (S T : E →L[ℂ] E) (b : ι) : Φ.dg (S + T) b = Φ.dg S b + Φ.dg T b := by
  simp [dg]
theorem dg_sub (S T : E →L[ℂ] E) (b : ι) : Φ.dg (S - T) b = Φ.dg S b - Φ.dg T b := by
  simp [dg]
theorem dg_neg (T : E →L[ℂ] E) (b : ι) : Φ.dg (-T) b = -Φ.dg T b := by simp [dg]
theorem dg_smul (c : ℂ) (T : E →L[ℂ] E) (b : ι) : Φ.dg (c • T) b = c * Φ.dg T b := by
  simp [dg]
theorem dg_zero (b : ι) : Φ.dg 0 b = 0 := by simp [dg]
theorem dg_star (T : E →L[ℂ] E) (b : ι) : Φ.dg (star T) b = conj (Φ.dg T b) := by
  rw [dg, dg, inner_star_right, inner_conj_symm]

theorem dg_eq_ctrace (T : E →L[ℂ] E) (b : ι) : Φ.dg T b = ctrace (Φ.blk b b T) := by
  change _ = ⟪_, adjoint (Φ.V b) (T (Φ.V b _))⟫_ℂ
  rw [adjoint_inner_right]; rfl

theorem summable_dg_pair {S T : E →L[ℂ] E} (hS : Φ.HS S) (hT : Φ.HS T) :
    Summable (Φ.dg (star S * T)) := by
  refine Summable.of_norm_bounded ((Summable.add hS hT).div_const 2) fun b => ?_
  rw [dg, inner_star_mul]
  refine (norm_inner_le_norm _ _).trans ?_
  nlinarith [sq_nonneg (‖S (Φ.ev b)‖ - ‖T (Φ.ev b)‖)]

theorem re_ctr {A : E →L[ℂ] E} (h : Summable (Φ.dg A)) : (Φ.ctr A).re = Φ.tr A :=
  (Complex.hasSum_re h.hasSum).tsum_eq.symm

theorem ctr_comm_pair {S T : E →L[ℂ] E} (hS : Φ.L2 S) (hT : Φ.L2 T) :
    Φ.ctr (star S * T) = Φ.ctr (T * star S) := by
  have s1 := summable_dg_pair hS.2 hT.2
  have s2 := summable_dg_pair hT.adj.2 hS.adj.2
  rw [star_star] at s2
  apply Complex.ext
  · rw [re_ctr s1, re_ctr s2, tr_comm hS.2 hT.2 hS.1 hT.1]
  · have hT' := hT.smul (-Complex.I)
    have := tr_comm hS.2 hT'.2 hS.1 hT'.1
    have s3 := summable_dg_pair hS.2 hT'.2
    have s4 := summable_dg_pair hT'.adj.2 hS.adj.2
    rw [star_star] at s4
    rw [← re_ctr s3, ← re_ctr s4, mul_smul_comm, smul_mul_assoc] at this
    have key : ∀ A : E →L[ℂ] E, (Φ.ctr ((-Complex.I) • A)).re = (Φ.ctr A).im := fun A => by
      simp only [ctr, dg_smul, tsum_mul_left]; simp
    rwa [key, key] at this

/-! ### Trace class operators -/

variable (Φ) in
/-- Finite sums of products of two Hilbert–Schmidt operators in `Loc`. -/
def TC : Submodule ℂ (E →L[ℂ] E) :=
  Submodule.span ℂ {A | ∃ S T, Φ.L2 S ∧ Φ.L2 T ∧ A = S * T}

theorem L2.tc_mul {S T : E →L[ℂ] E} (hS : Φ.L2 S) (hT : Φ.L2 T) : S * T ∈ Φ.TC :=
  Submodule.subset_span ⟨S, T, hS, hT, rfl⟩

theorem tc_induction {P : (E →L[ℂ] E) → Prop} {A : E →L[ℂ] E} (hA : A ∈ Φ.TC)
    (pair : ∀ S T, Φ.L2 S → Φ.L2 T → P (S * T)) (zero : P 0)
    (add : ∀ A B, A ∈ Φ.TC → B ∈ Φ.TC → P A → P B → P (A + B))
    (smul : ∀ (c : ℂ) A, A ∈ Φ.TC → P A → P (c • A)) : P A :=
  Submodule.span_induction (p := fun A _ => P A) (by rintro _ ⟨S, T, hS, hT, rfl⟩; exact pair S T hS hT)
    zero add smul hA

theorem Corner.tc {F : Finset ι} {T : E →L[ℂ] E} (h : Φ.Corner F T) : T ∈ Φ.TC := by
  rw [← h.1]; exact (corner_cut F).l2.tc_mul h.l2

theorem TC.l2 {A : E →L[ℂ] E} (hA : A ∈ Φ.TC) : Φ.L2 A :=
  tc_induction hA (fun _ _ hS hT => hS.mul hT) L2.zero (fun _ _ _ _ => L2.add)
    fun c _ _ => L2.smul c

theorem TC.loc {A : E →L[ℂ] E} (hA : A ∈ Φ.TC) : A ∈ Φ.Loc := (TC.l2 hA).1

theorem TC.mult {A : E →L[ℂ] E} (hA : A ∈ Φ.TC) : A ∈ Φ.Mult := mult_of_loc (TC.loc hA)

theorem TC.lmul {M A : E →L[ℂ] E} (hM : M ∈ Φ.Mult) (hA : A ∈ Φ.TC) : M * A ∈ Φ.TC :=
  tc_induction (P := fun A => M * A ∈ Φ.TC) hA (fun S T hS hT => by rw [← mul_assoc]; exact (hS.lmul hM).tc_mul hT)
    (by rw [mul_zero]; exact zero_mem _)
    (fun _ _ _ _ h h' => by rw [mul_add]; exact add_mem h h')
    fun c _ _ h => by rw [mul_smul_comm]; exact Submodule.smul_mem _ c h

theorem TC.rmul {M A : E →L[ℂ] E} (hA : A ∈ Φ.TC) (hM : M ∈ Φ.Mult) : A * M ∈ Φ.TC :=
  tc_induction (P := fun A => A * M ∈ Φ.TC) hA (fun S T hS hT => by rw [mul_assoc]; exact hS.tc_mul (hT.rmul hM))
    (by rw [zero_mul]; exact zero_mem _)
    (fun _ _ _ _ h h' => by rw [add_mul]; exact add_mem h h')
    fun c _ _ h => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h

theorem TC.adj {A : E →L[ℂ] E} (hA : A ∈ Φ.TC) : star A ∈ Φ.TC :=
  tc_induction (P := fun A => star A ∈ Φ.TC) hA (fun S T hS hT => by rw [star_mul]; exact hT.adj.tc_mul hS.adj)
    (by rw [star_zero]; exact zero_mem _)
    (fun _ _ _ _ h h' => by rw [star_add]; exact add_mem h h')
    fun c _ _ h => by rw [star_smul]; exact Submodule.smul_mem _ _ h

theorem TC.pow {A : E →L[ℂ] E} (hA : A ∈ Φ.TC) {j : ℕ} (hj : 0 < j) : A ^ j ∈ Φ.TC := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hj
  rw [zero_add, pow_succ']
  exact TC.rmul hA (pow_mem (mult_of_loc (TC.loc hA)) j)

theorem TC.summable {A : E →L[ℂ] E} (hA : A ∈ Φ.TC) : Summable (Φ.dg A) := by
  refine tc_induction (P := fun A => Summable (Φ.dg A)) hA (fun S T hS hT => ?_) ?_
    (fun A B _ _ h h' => ?_) fun c A _ h => ?_
  · simpa using summable_dg_pair hS.adj.2 hT.2
  · exact summable_zero.congr fun b => (dg_zero b).symm
  · exact (h.add h').congr fun b => (dg_add A B b).symm
  · exact (h.mul_left c).congr fun b => (dg_smul c A b).symm

theorem TC.hasSum {A : E →L[ℂ] E} (hA : A ∈ Φ.TC) : HasSum (Φ.dg A) (Φ.ctr A) :=
  (TC.summable hA).hasSum

theorem TC.hasSum_tr {A : E →L[ℂ] E} (hA : A ∈ Φ.TC) :
    HasSum (fun b => (Φ.dg A b).re) (Φ.tr A) := by
  rw [← re_ctr (TC.summable hA)]; exact Complex.hasSum_re (TC.hasSum hA)

theorem TC.re_ctr {A : E →L[ℂ] E} (hA : A ∈ Φ.TC) : (Φ.ctr A).re = Φ.tr A :=
  Frame.re_ctr (TC.summable hA)

theorem ctr_zero : Φ.ctr 0 = 0 := by simp [ctr, dg_zero]

theorem ctr_star (A : E →L[ℂ] E) : Φ.ctr (star A) = conj (Φ.ctr A) := by
  simp only [ctr, Complex.conj_tsum, dg_star]

theorem ctr_smul (c : ℂ) (A : E →L[ℂ] E) : Φ.ctr (c • A) = c * Φ.ctr A := by
  simp only [ctr, dg_smul, tsum_mul_left]

theorem ctr_neg (A : E →L[ℂ] E) : Φ.ctr (-A) = -Φ.ctr A := by
  simp only [ctr, dg_neg, tsum_neg]

theorem TC.ctr_add {A B : E →L[ℂ] E} (hA : A ∈ Φ.TC) (hB : B ∈ Φ.TC) :
    Φ.ctr (A + B) = Φ.ctr A + Φ.ctr B := by
  simp only [ctr, dg_add]; exact (TC.summable hA).tsum_add (TC.summable hB)

theorem TC.ctr_sub {A B : E →L[ℂ] E} (hA : A ∈ Φ.TC) (hB : B ∈ Φ.TC) :
    Φ.ctr (A - B) = Φ.ctr A - Φ.ctr B := by
  simp only [ctr, dg_sub]; exact (TC.summable hA).tsum_sub (TC.summable hB)

theorem TC.ctr_sum {κ : Type*} (s : Finset κ) {A : κ → E →L[ℂ] E}
    (h : ∀ i ∈ s, A i ∈ Φ.TC) : Φ.ctr (∑ i ∈ s, A i) = ∑ i ∈ s, Φ.ctr (A i) := by
  have e : Φ.dg (∑ i ∈ s, A i) = fun b => ∑ i ∈ s, Φ.dg (A i) b := by
    funext b; simp [dg, sum_inner]
  rw [ctr, e]
  exact (hasSum_sum fun i hi => TC.hasSum (h i hi)).tsum_eq

theorem TC.tr_add {A B : E →L[ℂ] E} (hA : A ∈ Φ.TC) (hB : B ∈ Φ.TC) :
    Φ.tr (A + B) = Φ.tr A + Φ.tr B := by
  rw [← TC.re_ctr (add_mem hA hB), TC.ctr_add hA hB, Complex.add_re, TC.re_ctr hA,
    TC.re_ctr hB]

theorem TC.tr_sub {A B : E →L[ℂ] E} (hA : A ∈ Φ.TC) (hB : B ∈ Φ.TC) :
    Φ.tr (A - B) = Φ.tr A - Φ.tr B := by
  rw [← TC.re_ctr (sub_mem hA hB), TC.ctr_sub hA hB, Complex.sub_re, TC.re_ctr hA,
    TC.re_ctr hB]

theorem TC.tr_sum {κ : Type*} (s : Finset κ) {A : κ → E →L[ℂ] E}
    (h : ∀ i ∈ s, A i ∈ Φ.TC) : Φ.tr (∑ i ∈ s, A i) = ∑ i ∈ s, Φ.tr (A i) := by
  rw [← TC.re_ctr (sum_mem h), TC.ctr_sum s h, Complex.re_sum]
  exact Finset.sum_congr rfl fun i hi => TC.re_ctr (h i hi)

theorem tr_zero : Φ.tr 0 = 0 := by simp [tr]

theorem tr_neg (A : E →L[ℂ] E) : Φ.tr (-A) = -Φ.tr A := by simp [tr, tsum_neg]

theorem tr_star (A : E →L[ℂ] E) : Φ.tr (star A) = Φ.tr A :=
  tsum_congr fun b => by
    change (Φ.dg (star A) b).re = (Φ.dg A b).re
    rw [dg_star, Complex.conj_re]

theorem TC.tr_smul {A : E →L[ℂ] E} (r : ℝ) (hA : A ∈ Φ.TC) : Φ.tr ((r : ℂ) • A) = r * Φ.tr A := by
  rw [← TC.re_ctr (Submodule.smul_mem _ _ hA), ctr_smul, Complex.re_ofReal_mul, TC.re_ctr hA]

theorem L2.ctr_comm {S T : E →L[ℂ] E} (hS : Φ.L2 S) (hT : Φ.L2 T) :
    Φ.ctr (S * T) = Φ.ctr (T * S) := by
  simpa using ctr_comm_pair hS.adj hT

theorem L2.tr_comm {S T : E →L[ℂ] E} (hS : Φ.L2 S) (hT : Φ.L2 T) :
    Φ.tr (S * T) = Φ.tr (T * S) := by
  simpa using Frame.tr_comm hS.adj.2 hT.2 hS.adj.1 hT.1

/-- Traciality for a trace class operator and a multiplier. -/
theorem TC.ctr_comm {M A : E →L[ℂ] E} (hA : A ∈ Φ.TC) (hM : M ∈ Φ.Mult) :
    Φ.ctr (M * A) = Φ.ctr (A * M) := by
  refine tc_induction (P := fun A => Φ.ctr (M * A) = Φ.ctr (A * M)) hA
    (fun S T hS hT => ?_) (by simp)
    (fun A B hA hB h h' => ?_) fun c A _ h => ?_
  · rw [← mul_assoc, (hS.lmul hM).ctr_comm hT, ← mul_assoc, (hT.rmul hM).ctr_comm hS,
      mul_assoc]
  · rw [mul_add, add_mul, TC.ctr_add (TC.lmul hM hA) (TC.lmul hM hB),
      TC.ctr_add (TC.rmul hA hM) (TC.rmul hB hM), h, h']
  · rw [mul_smul_comm, smul_mul_assoc, ctr_smul, ctr_smul, h]

theorem TC.tr_comm {M A : E →L[ℂ] E} (hA : A ∈ Φ.TC) (hM : M ∈ Φ.Mult) :
    Φ.tr (M * A) = Φ.tr (A * M) := by
  rw [← TC.re_ctr (TC.lmul hM hA), ← TC.re_ctr (TC.rmul hA hM), TC.ctr_comm hA hM]

/-- `A` is trace class and `|tr (M * A)| ≤ c ‖M‖` for every multiplier `M`. -/
def TCLe (Φ : Frame n μ ι E) (A : E →L[ℂ] E) (c : ℝ) : Prop :=
  A ∈ Φ.TC ∧ ∀ M ∈ Φ.Mult, |Φ.tr (M * A)| ≤ c * ‖M‖

theorem norm_pair_le (x y : E) (M : E →L[ℂ] E) {t : ℝ} (ht : 0 < t) :
    |(⟪x, M y⟫_ℂ).re| ≤ (t * ‖x‖ ^ 2 + ‖y‖ ^ 2 / t) / 2 * ‖M‖ := by
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  have h1 : ‖x‖ * ‖y‖ ≤ (t * ‖x‖ ^ 2 + ‖y‖ ^ 2 / t) / 2 := by
    rw [le_div_iff₀ two_pos]
    have : (t * ‖x‖ ^ 2 + ‖y‖ ^ 2 / t) - 2 * (‖x‖ * ‖y‖) = (t * ‖x‖ - ‖y‖) ^ 2 / t := by
      field_simp; ring
    have h0 : 0 ≤ (t * ‖x‖ - ‖y‖) ^ 2 / t := by positivity
    linarith
  calc ‖x‖ * ‖M y‖ ≤ ‖x‖ * (‖M‖ * ‖y‖) :=
        mul_le_mul_of_nonneg_left (M.le_opNorm y) (norm_nonneg _)
    _ = ‖x‖ * ‖y‖ * ‖M‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

theorem L2.tcLe {S T : E →L[ℂ] E} (hS : Φ.L2 S) (hT : Φ.L2 T) {t : ℝ} (ht : 0 < t) :
    Φ.TCLe (S * T) ((t * Φ.hs S + Φ.hs T / t) / 2) := by
  refine ⟨hS.tc_mul hT, fun M hM => ?_⟩
  rw [← mul_assoc, (hS.lmul hM).tr_comm hT, ← mul_assoc, tr, ← Real.norm_eq_abs]
  have hs1 : HasSum (fun b => ‖(Star.star T) (Φ.ev b)‖ ^ 2) (Φ.hs T) := by
    rw [← hs_star hT.2 hT.1]; exact Summable.hasSum hT.adj.2
  refine tsum_of_norm_bounded
    ((((Summable.hasSum hS.2).mul_left t).add (hs1.div_const t)).div_const 2 |>.mul_right ‖M‖)
    fun b => ?_
  have := norm_pair_le (S (Φ.ev b)) ((Star.star T) (Φ.ev b)) (Star.star M) ht
  rw [norm_star, inner_star_right] at this
  have e : ⟪Φ.ev b, (T * M * S) (Φ.ev b)⟫_ℂ = ⟪(star T) (Φ.ev b), M (S (Φ.ev b))⟫_ℂ := by
    rw [inner_star_left]; rfl
  rw [Real.norm_eq_abs, e]
  rwa [show (⟪(Star.star T) (Φ.ev b), M (S (Φ.ev b))⟫_ℂ).re =
    (⟪M (S (Φ.ev b)), (Star.star T) (Φ.ev b)⟫_ℂ).re from inner_re_symm (𝕜 := ℂ) _ _]

theorem L2.tcLe' {S T : E →L[ℂ] E} (hS : Φ.L2 S) (hT : Φ.L2 T) :
    Φ.TCLe (S * T) ((Φ.hs S + Φ.hs T) / 2) := by simpa using hS.tcLe hT one_pos

theorem TCLe.zero : Φ.TCLe 0 0 := ⟨zero_mem _, fun M _ => by simp [tr_zero]⟩

theorem TCLe.add {A B : E →L[ℂ] E} {c d : ℝ} (hA : Φ.TCLe A c) (hB : Φ.TCLe B d) :
    Φ.TCLe (A + B) (c + d) := ⟨add_mem hA.1 hB.1, fun M hM => by
  rw [mul_add, TC.tr_add (TC.lmul hM hA.1) (TC.lmul hM hB.1), add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hA.2 M hM) (hB.2 M hM))⟩

theorem TCLe.smul {A : E →L[ℂ] E} {c : ℝ} (hA : Φ.TCLe A c) (z : ℂ) :
    Φ.TCLe (z • A) (‖z‖ * c) := ⟨Submodule.smul_mem _ z hA.1, fun M hM => by
  have := hA.2 (z • M) (SMulMemClass.smul_mem z hM)
  rw [smul_mul_assoc, norm_smul] at this
  rw [mul_smul_comm]; linarith⟩

theorem TCLe.sub {A B : E →L[ℂ] E} {c d : ℝ} (hA : Φ.TCLe A c) (hB : Φ.TCLe B d) :
    Φ.TCLe (A - B) (c + d) := by simpa [sub_eq_add_neg] using hA.add (hB.smul (-1))

theorem TCLe.sum {κ : Type*} (s : Finset κ) {A : κ → E →L[ℂ] E} {c : κ → ℝ}
    (h : ∀ i ∈ s, Φ.TCLe (A i) (c i)) : Φ.TCLe (∑ i ∈ s, A i) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using TCLe.zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem TCLe.lmul {A N : E →L[ℂ] E} {c : ℝ} (hA : Φ.TCLe A c) (hc : 0 ≤ c)
    (hN : N ∈ Φ.Mult) : Φ.TCLe (N * A) (c * ‖N‖) := ⟨TC.lmul hN hA.1, fun M hM => by
  rw [← mul_assoc, mul_assoc c, mul_comm ‖N‖]
  exact (hA.2 _ (mul_mem hM hN)).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) hc)⟩

theorem TCLe.rmul {A N : E →L[ℂ] E} {c : ℝ} (hA : Φ.TCLe A c) (hc : 0 ≤ c)
    (hN : N ∈ Φ.Mult) : Φ.TCLe (A * N) (c * ‖N‖) := ⟨TC.rmul hA.1 hN, fun M hM => by
  rw [← mul_assoc, ← TC.tr_comm (TC.lmul hM hA.1) hN, ← mul_assoc, mul_assoc c]
  exact (hA.2 _ (mul_mem hN hM)).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) hc)⟩

theorem TCLe.abs_tr_le {A : E →L[ℂ] E} {c : ℝ} (hA : Φ.TCLe A c) (hc : 0 ≤ c) :
    |Φ.tr A| ≤ c := by
  have := hA.2 1 (one_mem _)
  rw [one_mul] at this
  exact this.trans (mul_le_of_le_one_right hc norm_id_le)

theorem TC.exists_tcLe {A : E →L[ℂ] E} (hA : A ∈ Φ.TC) : ∃ c, 0 ≤ c ∧ Φ.TCLe A c := by
  refine tc_induction (P := fun A => ∃ c, 0 ≤ c ∧ Φ.TCLe A c) hA
    (fun S T hS hT => ⟨_, ?_, hS.tcLe' hT⟩) ⟨0, le_rfl, TCLe.zero⟩
    (fun _ _ _ _ ⟨c, hc, h⟩ ⟨d, hd, h'⟩ => ⟨_, add_nonneg hc hd, h.add h'⟩)
    fun z _ _ ⟨c, hc, h⟩ => ⟨_, mul_nonneg (norm_nonneg _) hc, h.smul z⟩
  have : 0 ≤ Φ.hs S := tsum_nonneg fun _ => sq_nonneg _
  have : 0 ≤ Φ.hs T := tsum_nonneg fun _ => sq_nonneg _
  positivity

/-! ### Idempotents and projections -/

theorem tc_of_idem {P : E →L[ℂ] E} (hP : P * P = P) (h : Φ.L2 P) : P ∈ Φ.TC := by
  rw [← hP]; exact h.tc_mul h

/-- A Hilbert–Schmidt projection in `Loc` is trace class. -/
theorem tc_of_proj {P : E →L[ℂ] E} (hP : IsStarProjection P) (h : Φ.L2 P) : P ∈ Φ.TC :=
  tc_of_idem hP.isIdempotentElem.eq h

theorem tr_of_proj {P : E →L[ℂ] E} (hP : IsStarProjection P) : Φ.tr P = Φ.hs P := by
  rw [← tr_self, hP.isSelfAdjoint.star_eq, hP.isIdempotentElem.eq]

theorem tr_mem_traceRange {P : E →L[ℂ] E} (hP : IsStarProjection P) (h : Φ.L2 P) :
    Φ.tr P ∈ traceRange n μ := by
  rw [tr_of_proj hP]; exact hs_mem_traceRange hP h.1 h.2

end Frame

end

end GapLabelling.Oper
end
