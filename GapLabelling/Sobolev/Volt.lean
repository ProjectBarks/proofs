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

public import GapLabelling.Sobolev.Sq

@[expose] public section

section
/-!
# Integral operators acting in the first variable
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace GapLabelling.Sobolev

open GapLabelling.Oper MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal ComplexConjugate

noncomputable section

/-- A measurable kernel bounded by one. -/
structure Ker1 where
  k : ℝ → ℝ → ℝ
  meas : Measurable fun z : ℝ × ℝ => k z.1 z.2
  bdd : ∀ x t, |k x t| ≤ 1

/-- Action of a kernel in the first variable. -/
def Ker1.app (K : Ker1) (f : ℝ × ℝ → ℂ) (z : ℝ × ℝ) : ℂ := ∫ t, (K.k z.1 t : ℂ) * f (t, z.2) ∂mu1

theorem integrable_kmul {α : Type} [MeasurableSpace α] {μ : Measure α} {k : α → ℝ}
    (hk : Measurable k) {C : ℝ} (hC : ∀ t, |k t| ≤ C)
    {g : α → ℂ} (hg : Integrable g μ) : Integrable (fun t => (k t : ℂ) * g t) μ :=
  hg.bdd_mul (c := C) (Complex.measurable_ofReal.comp hk).aestronglyMeasurable
    (.of_forall fun t => by simpa using hC t)

theorem Ker1.meas_right (K : Ker1) (x : ℝ) : Measurable (K.k x) :=
  K.meas.comp (measurable_const.prodMk measurable_id)

theorem Ker1.sm_app (K : Ker1) {f : ℝ × ℝ → ℂ} (hf : StronglyMeasurable f) :
    StronglyMeasurable (K.app f) := by
  have h1 : Measurable fun w : (ℝ × ℝ) × ℝ => (K.k w.1.1 w.2 : ℂ) :=
    Complex.measurable_ofReal.comp (K.meas.comp (measurable_fst.fst.prodMk measurable_snd :
      Measurable fun w : (ℝ × ℝ) × ℝ => (w.1.1, w.2)))
  have h2 : Measurable fun w : (ℝ × ℝ) × ℝ => f (w.2, w.1.2) :=
    hf.measurable.comp (measurable_snd.prodMk measurable_fst.snd)
  exact StronglyMeasurable.integral_prod_right (ν := mu1)
    (f := fun (z : ℝ × ℝ) t => (K.k z.1 t : ℂ) * f (t, z.2)) (h1.mul h2).stronglyMeasurable

/-- The second moment along the first variable. -/
def nrm1 (f : ℝ × ℝ → ℂ) (y : ℝ) : ℝ := ∫ t, ‖f (t, y)‖ ^ 2 ∂mu1

theorem Ker1.norm_app_sq_le (K : Ker1) (f : ℝ × ℝ → ℂ) (z : ℝ × ℝ)
    (h : Integrable (fun t => ‖f (t, z.2)‖ ^ 2) mu1) : ‖K.app f z‖ ^ 2 ≤ nrm1 f z.2 := by
  set m := ‖K.app f z‖ with hm
  -- 2 m ‖F t‖ ≤ m^2 + ‖f t‖^2
  have h1 : 2 * m * m ≤ m ^ 2 + nrm1 f z.2 := by
    have e : 2 * m * m = ‖∫ t, ((2 * m : ℝ) : ℂ) * ((K.k z.1 t : ℂ) * f (t, z.2)) ∂mu1‖ := by
      rw [integral_const_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rfl
    rw [e]
    have e2 : m ^ 2 + nrm1 f z.2 = ∫ t, m ^ 2 + ‖f (t, z.2)‖ ^ 2 ∂mu1 := by
      rw [integral_add (integrable_const _) h]; simp [nrm1]
    rw [e2]
    refine norm_integral_le_of_norm_le ((integrable_const _).add h) (.of_forall fun t => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
    have h2 : |K.k z.1 t| * ‖f (t, z.2)‖ ≤ ‖f (t, z.2)‖ :=
      mul_le_of_le_one_left (norm_nonneg _) (K.bdd _ _)
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * m by positivity)
    nlinarith [sq_nonneg (m - ‖f (t, z.2)‖)]
  nlinarith

theorem integrable_nrm1 (u : L2s) : Integrable (fun z : ℝ × ℝ => nrm1 u z.2) mu2 :=
  (Integrable.integral_prod_right (f := fun z => ‖u z‖ ^ 2) (vintegrable_sq u)).comp_snd mu1

theorem ae_sq_slice (u : L2s) : ∀ᵐ z ∂mu2, Integrable (fun t => ‖u (t, z.2)‖ ^ 2) mu1 :=
  Measure.quasiMeasurePreserving_snd.ae
    (Integrable.prod_left_ae (f := fun z => ‖u z‖ ^ 2) (vintegrable_sq u))

theorem Ker1.memLp_app (K : Ker1) (u : L2s) : MemLp (K.app u) 2 mu2 := by
  have hs := (K.sm_app (Lp.stronglyMeasurable u)).aestronglyMeasurable (μ := mu2)
  refine (memLp_two_iff_integrable_sq_norm hs).2 ((integrable_nrm1 u).mono' (hs.norm.pow 2) ?_)
  filter_upwards [ae_sq_slice u] with z hz
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact K.norm_app_sq_le u z hz

/-- The operator attached to a kernel, pointwise. -/
def Ker1.op₀ (K : Ker1) (u : L2s) : L2s := (K.memLp_app u).toLp _

theorem Ker1.norm_op₀_le (K : Ker1) (u : L2s) : ‖K.op₀ u‖ ≤ ‖u‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), vnorm_sq, vnorm_sq]
  have e : ∫ z, ‖u z‖ ^ 2 ∂mu2 = ∫ z : ℝ × ℝ, nrm1 u z.2 ∂mu2 := by
    rw [integral_prod_symm _ (vintegrable_sq u),
      integral_prod_symm _ (integrable_nrm1 u)]
    simp [nrm1]
  rw [e]
  refine integral_mono_ae (vintegrable_sq _) (integrable_nrm1 u) ?_
  filter_upwards [ae_sq_slice u, (K.memLp_app u).coeFn_toLp] with z hz h
  change ‖(K.memLp_app u).toLp _ z‖ ^ 2 ≤ _
  rw [h]; exact K.norm_app_sq_le u z hz

/-- Adjointness on pairings. -/
theorem Ker1.pr_op₀ (K : Ker1) (a a' b : Bf)
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, ∫ x, a x * K.k x t ∂mu1 = a' t) (u : L2s) :
    pr a b (K.op₀ u) = pr a' b u := by
  obtain ⟨A, hA0, hA⟩ := a.ex_bound
  obtain ⟨B, hB0, hB⟩ := b.ex_bound
  have e : pr a b (K.op₀ u) = ∫ z, ((a z.1 * b z.2 : ℝ) : ℂ) * K.app u z ∂mu2 := by
    rw [pr_eq]
    exact integral_congr_ae ((K.memLp_app u).coeFn_toLp.mono fun z hz => by
      simp only [Ker1.op₀, hz])
  have hi : Integrable (fun z : ℝ × ℝ => ((a z.1 * b z.2 : ℝ) : ℂ) * K.app u z) mu2 :=
    (integrable_pr a b (K.op₀ u)).congr ((K.memLp_app u).coeFn_toLp.mono fun z hz => by
      simp only [Ker1.op₀, hz])
  rw [e, pr_eq, integral_prod_symm _ hi,
    integral_prod_symm _ (integrable_pr a' b u)]
  refine integral_congr_ae ?_
  filter_upwards [Integrable.prod_left_ae (integrable_L2s u)] with y hy
  have hF : Integrable (Function.uncurry fun x t =>
      ((a x * b y * K.k x t : ℝ) : ℂ) * u (t, y)) (mu1.prod mu1) := by
    refine integrable_kmul (C := A * B) ?_ (fun z => ?_) (hy.comp_snd mu1)
    · exact ((a.meas.comp measurable_fst).mul measurable_const).mul K.meas
    · rw [abs_mul, abs_mul]
      exact (mul_le_of_le_one_right (by positivity) (K.bdd _ _)).trans
        (mul_le_mul (hA _) (hB _) (abs_nonneg _) hA0)
  calc ∫ x, ((a x * b y : ℝ) : ℂ) * K.app u (x, y) ∂mu1
      = ∫ x, ∫ t, ((a x * b y * K.k x t : ℝ) : ℂ) * u (t, y) ∂mu1 ∂mu1 := by
        congr 1; funext x
        rw [Ker1.app, ← integral_const_mul]; congr 1; funext t; push_cast; ring
    _ = ∫ t, ∫ x, ((a x * b y * K.k x t : ℝ) : ℂ) * u (t, y) ∂mu1 ∂mu1 :=
        integral_integral_swap hF
    _ = _ := by
        refine integral_congr_ae (ae_mu1.mono fun t ht => ?_)
        simp only
        rw [integral_mul_const, integral_complex_ofReal, ← ha t ht, ← integral_mul_const]
        congr 3; funext x; ring

/-- The operator attached to a kernel with a transpose action on test functions. -/
def Ker1.op (K : Ker1) (T : Bf → Bf)
    (hT : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, ∫ x, a x * K.k x t ∂mu1 = T a t) : L2s →L[ℂ] L2s :=
  LinearMap.mkContinuous
    { toFun := K.op₀
      map_add' := fun u v => L2s_ext fun a b => by simp only [map_add, K.pr_op₀ a _ b (hT a)]
      map_smul' := fun r u => L2s_ext fun a b => by
        simp only [map_smul, K.pr_op₀ a _ b (hT a), RingHom.id_apply] } 1 fun u => by rw [one_mul]; exact K.norm_op₀_le u

/-- The constant `1`. -/
abbrev o1 : Bf := Bf.const 1

def kAvg : Ker1 := ⟨fun _ _ => 1, measurable_const, fun _ _ => by simp⟩

/-- Averaging in the first variable. -/
def Ex : L2s →L[ℂ] L2s := kAvg.op (fun a => Bf.const a.I) fun a t _ => by simp [kAvg, Bf.I]

theorem pr_Ex (a b : Bf) (u : L2s) : pr a b (Ex u) = a.I * pr o1 b u := by
  change pr a b (kAvg.op₀ u) = _
  rw [kAvg.pr_op₀ a (Bf.const a.I) b (fun t _ => by simp [kAvg, Bf.I]), pr_const_left]

theorem norm_Ex_le (u : L2s) : ‖Ex u‖ ≤ ‖u‖ := kAvg.norm_op₀_le u

theorem cum_o1_mem (t : ℝ) : 0 ≤ cum o1 t ∧ cum o1 t ≤ 1 := by
  constructor
  · exact integral_nonneg fun x => by dsimp only; split_ifs <;> simp
  · have := Bf.abs_cum_le o1 t
    simp only [Bf.const_apply, abs_one] at this
    simpa using (le_abs_self _).trans this

def kPrim : Ker1 where
  k x t := cum o1 t - if x < t then 1 else 0
  meas := (o1.prim.meas.comp measurable_snd).sub (Measurable.ite
      (measurableSet_lt measurable_fst measurable_snd) measurable_const measurable_const)
  bdd x t := by
    obtain ⟨h0, h1⟩ := cum_o1_mem t
    rw [abs_le]; split_ifs <;> constructor <;> linarith

theorem cum_anti (a : Bf) (t : ℝ) : (Prof.anti a).v t = cum a t - a.I * cum o1 t := by
  rw [Prof.anti, Prof.mk'_v, zero_add, ← Bf.I_cut, ← Bf.I_cut, ← Bf.I_cut, ← Bf.I_smul,
    ← Bf.I_sub]
  exact Bf.I_congr fun x _ => by simp only [Bf.sub_apply, Bf.smul_apply]; simp only [Bf.cut_apply]; split_ifs <;> simp

theorem kPrim_T (a : Bf) : ∀ t ∈ Icc (0 : ℝ) 1,
    ∫ x, a x * kPrim.k x t ∂mu1 = (-(Prof.anti a).v) t := by
  intro t _
  rw [Bf.neg_apply, cum_anti, neg_sub, ← Bf.I_cut t a, mul_comm, ← Bf.I_smul, ← Bf.I_sub]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [kPrim, Bf.cut_apply, Bf.sub_apply, Bf.smul_apply]; split_ifs <;> ring

/-- The primitive of mean zero in the first variable. -/
def Vx : L2s →L[ℂ] L2s := kPrim.op (fun a => -(Prof.anti a).v) kPrim_T

theorem pr_Vx (a b : Bf) (u : L2s) : pr a b (Vx u) = -pr (Prof.anti a).v b u := by
  change pr a b (kPrim.op₀ u) = _
  rw [kPrim.pr_op₀ a _ b (kPrim_T a), show -(Prof.anti a).v = (Prof.anti a).v.smul (-1) by
    ext; simp, pr_smul_left]
  simp

theorem norm_Vx_le (u : L2s) : ‖Vx u‖ ≤ ‖u‖ := kPrim.norm_op₀_le u

end
end GapLabelling.Sobolev
end
