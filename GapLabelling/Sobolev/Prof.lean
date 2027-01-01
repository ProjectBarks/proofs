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

public import GapLabelling.Oper.Tensor

@[expose] public section

section
/-!
# Bounded functions and profiles on the unit interval

`Bf` is the type of bounded measurable real functions, read on `[0,1]`. A profile `Prof`
is a function `c + ∫_{(0,x)} d` with `d : Bf`.
-/


set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace GapLabelling.Sobolev

open GapLabelling.Oper MeasureTheory Set Filter Topology
open scoped InnerProductSpace ENNReal ComplexConjugate

noncomputable section

/-- Lebesgue measure on the unit interval. -/
def mu1 : Measure ℝ := volume.restrict (Icc 0 1)

instance : IsProbabilityMeasure mu1 := ⟨by simp [mu1]⟩

instance : NullSingletonClass mu1 := by unfold mu1; infer_instance

theorem ae_mu1 : ∀ᵐ x ∂mu1, x ∈ Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc

/-- Bounded measurable real functions. -/
structure Bf where
  f : ℝ → ℝ
  meas : Measurable f
  bdd : ∃ C, ∀ x, |f x| ≤ C

namespace Bf

instance : CoeFun Bf fun _ => ℝ → ℝ := ⟨f⟩

@[ext] theorem ext {a b : Bf} (h : ∀ x, a x = b x) : a = b := by
  cases a; cases b; congr; funext x; exact h x

theorem ex_bound (a : Bf) : ∃ C, 0 ≤ C ∧ ∀ x, |a x| ≤ C := by
  obtain ⟨C, hC⟩ := a.bdd
  exact ⟨max C 0, le_max_right _ _, fun x => (hC x).trans (le_max_left _ _)⟩

theorem integrable (a : Bf) : Integrable a mu1 := by
  obtain ⟨C, hC⟩ := a.bdd
  exact Integrable.of_bound a.meas.aestronglyMeasurable C (.of_forall hC)

def const (c : ℝ) : Bf := ⟨fun _ => c, measurable_const, ⟨|c|, fun _ => le_rfl⟩⟩

instance : Add Bf := ⟨fun a b => ⟨fun x => a x + b x, a.meas.add b.meas, by
  obtain ⟨C, hC⟩ := a.bdd; obtain ⟨D, hD⟩ := b.bdd
  exact ⟨C + D, fun x => (abs_add_le _ _).trans (add_le_add (hC x) (hD x))⟩⟩⟩

instance : Mul Bf := ⟨fun a b => ⟨fun x => a x * b x, a.meas.mul b.meas, by
  obtain ⟨C, h0, hC⟩ := a.ex_bound; obtain ⟨D, hD⟩ := b.bdd
  exact ⟨C * D, fun x => by rw [abs_mul]; exact mul_le_mul (hC x) (hD x) (abs_nonneg _) h0⟩⟩⟩

def smul (r : ℝ) (a : Bf) : Bf := ⟨fun x => r * a x, a.meas.const_mul r, by
  obtain ⟨C, hC⟩ := a.bdd
  exact ⟨|r| * C, fun x => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg _)⟩⟩

instance : Neg Bf := ⟨fun a => ⟨fun x => -a x, a.meas.neg, by
  obtain ⟨C, hC⟩ := a.bdd; exact ⟨C, fun x => by rw [abs_neg]; exact hC x⟩⟩⟩

instance : Sub Bf := ⟨fun a b => a + -b⟩

@[simp] theorem const_apply (c x : ℝ) : const c x = c := rfl
@[simp] theorem add_apply (a b : Bf) (x : ℝ) : (a + b) x = a x + b x := rfl
@[simp] theorem mul_apply (a b : Bf) (x : ℝ) : (a * b) x = a x * b x := rfl
@[simp] theorem smul_apply (r : ℝ) (a : Bf) (x : ℝ) : smul r a x = r * a x := rfl
@[simp] theorem neg_apply (a : Bf) (x : ℝ) : (-a) x = -a x := rfl
@[simp] theorem sub_apply (a b : Bf) (x : ℝ) : (a - b) x = a x - b x := (sub_eq_add_neg _ _).symm

/-- Indicator of a measurable set. -/
def ind (s : Set ℝ) (hs : MeasurableSet s) : Bf :=
  ⟨s.indicator fun _ => 1, measurable_const.indicator hs, ⟨1, fun x => by
    by_cases h : x ∈ s <;> simp [h]⟩⟩

theorem ind_apply (s : Set ℝ) (hs : MeasurableSet s) (x : ℝ) :
    ind s hs x = s.indicator (fun _ => (1 : ℝ)) x := rfl

/-- Reflection `x ↦ 1 - x`. -/
def rev (a : Bf) : Bf := ⟨fun x => a (1 - x), a.meas.comp (measurable_const.sub measurable_id),
  a.bdd.imp fun _ h _ => h _⟩

@[simp] theorem rev_apply (a : Bf) (x : ℝ) : a.rev x = a (1 - x) := rfl

/-- The integral over `[0,1]`. -/
def I (a : Bf) : ℝ := ∫ x, a x ∂mu1

@[simp] theorem I_const (c : ℝ) : (const c).I = c := by simp [I]

theorem I_add (a b : Bf) : (a + b).I = a.I + b.I := integral_add a.integrable b.integrable
theorem I_sub (a b : Bf) : (a - b).I = a.I - b.I := by
  simp only [I, sub_apply]; exact integral_sub a.integrable b.integrable
theorem I_smul (r : ℝ) (a : Bf) : (smul r a).I = r * a.I := integral_const_mul r _

theorem I_congr {a b : Bf} (h : ∀ x ∈ Icc (0 : ℝ) 1, a x = b x) : a.I = b.I :=
  integral_congr_ae (ae_mu1.mono h)


end Bf

/-- `∫_{(0,x)} g`. -/
def cum {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ → E) (x : ℝ) : E :=
  ∫ t, (if t < x then g t else 0) ∂mu1

section cum
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem measurableSet_lt2 : MeasurableSet {z : ℝ × ℝ | z.2 < z.1} :=
  measurableSet_lt measurable_snd measurable_fst

theorem integrable_tri {F : ℝ × ℝ → E} (hF : Integrable F (mu1.prod mu1)) :
    Integrable (fun z : ℝ × ℝ => if z.2 < z.1 then F z else 0) (mu1.prod mu1) :=
  (hF.indicator measurableSet_lt2).congr (.of_forall fun z => by
    by_cases h : z.2 < z.1 <;> simp [Set.indicator, h])

theorem cum_of_le {g : ℝ → E} {x : ℝ} (hx : x ≤ 0) : cum g x = 0 := by
  refine (integral_congr_ae (g := fun _ => (0 : E)) ?_).trans (integral_zero _ _)
  filter_upwards [ae_mu1] with t ht
  rw [ite_eq_right (not_lt.2 (hx.trans ht.1))]

theorem ae_ne_mu1 (c : ℝ) : ∀ᵐ x ∂mu1, x ≠ c := by
  rw [ae_iff]; simp

theorem cum_one (g : ℝ → E) : cum g 1 = ∫ t, g t ∂mu1 := by
  refine integral_congr_ae ?_
  filter_upwards [ae_mu1, ae_ne_mu1 1] with t ht h1
  rw [ite_eq_left (lt_of_le_of_ne ht.2 h1)]

theorem stronglyMeasurable_cum {g : ℝ → E} (hg : StronglyMeasurable g) :
    StronglyMeasurable (cum g) :=
  StronglyMeasurable.integral_prod_right (f := fun x t => if t < x then g t else 0)
    (StronglyMeasurable.ite measurableSet_lt2 (hg.comp_measurable measurable_snd)
      stronglyMeasurable_const)

end cum

/-- Splitting a double integral along the diagonal. -/
theorem integral_split {F : ℝ → ℝ → ℝ} (hF : Integrable (Function.uncurry F) (mu1.prod mu1)) :
    ∫ x, ∫ t, F x t ∂mu1 ∂mu1 =
      ∫ x, ∫ t, (if t < x then F x t else 0) ∂mu1 ∂mu1 +
        ∫ x, ∫ t, (if t < x then F t x else 0) ∂mu1 ∂mu1 := by
  have h1 := integrable_tri hF
  have h2 := integrable_tri (F := fun z => F z.2 z.1) hF.swap
  have h3 : Integrable (fun z : ℝ × ℝ => if z.1 < z.2 then F z.1 z.2 else 0) (mu1.prod mu1) :=
    h2.swap
  simp only [Function.uncurry] at h1
  rw [integral_integral_swap (f := fun x t => if t < x then F t x else 0) h2,
    ← integral_integral_add h1 h3]
  refine integral_congr_ae (.of_forall fun x => integral_congr_ae ?_)
  filter_upwards [ae_ne_mu1 x] with t ht
  rcases lt_or_gt_of_ne ht with h | h
  · simp [h, not_lt.2 h.le]
  · simp [h, not_lt.2 h.le]

theorem ite_mul_zero (P : Prop) [Decidable P] (a b : ℝ) :
    a * (if P then b else 0) = if P then a * b else 0 := by split_ifs <;> simp

namespace Bf

theorem integrable_mul2 (a b : Bf) :
    Integrable (Function.uncurry fun x t => a x * b t) (mu1.prod mu1) :=
  a.integrable.mul_prod b.integrable

/-- Integration by parts for primitives. -/
theorem I_cum_parts (a b : Bf) :
    ∫ x, a x * cum b x ∂mu1 + ∫ x, b x * cum a x ∂mu1 = a.I * b.I := by
  have := integral_split (integrable_mul2 a b)
  rw [I, I, ← integral_prod_mul (μ := mu1) (ν := mu1) a.f b.f,
    integral_prod _ (a.integrable.mul_prod b.integrable)]
  simp only [cum, ite_mul_zero, ← integral_const_mul]
  rw [this]
  simp only [mul_comm]

theorem abs_cum_le (a : Bf) (x : ℝ) : |cum a x| ≤ ∫ t, |a t| ∂mu1 := by
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
    (.of_forall fun _ => abs_nonneg _) a.integrable.abs (.of_forall fun t => ?_))
  dsimp only; split_ifs <;> simp

/-- The primitive as a bounded function. -/
def prim (a : Bf) : Bf :=
  ⟨cum a, (stronglyMeasurable_cum a.meas.stronglyMeasurable).measurable, _, a.abs_cum_le⟩

@[simp] theorem prim_apply (a : Bf) (x : ℝ) : a.prim x = cum a x := rfl

end Bf

theorem cum_add {g h : ℝ → ℝ} (hg : Integrable g mu1) (hh : Integrable h mu1) (x : ℝ) :
    cum (fun t => g t + h t) x = cum g x + cum h x := by
  have hi : ∀ {g : ℝ → ℝ}, Integrable g mu1 → Integrable (fun t => if t < x then g t else 0) mu1 :=
    fun {g} hg => (hg.indicator (measurableSet_Iio (a := x))).congr
      (.of_forall fun t => by by_cases h : t < x <;> simp [Set.indicator, h])
  rw [cum, cum, cum, ← integral_add (hi hg) (hi hh)]
  congr 1; funext t; split_ifs <;> simp

theorem cum_smul (r : ℝ) (g : ℝ → ℝ) (x : ℝ) : cum (fun t => r * g t) x = r * cum g x := by
  rw [cum, cum, ← integral_const_mul]; simp only [ite_mul_zero]

/-- A Lipschitz profile on `[0,1]`: a value `v` and a bounded derivative `d`. -/
structure Prof where
  v : Bf
  d : Bf
  spec : ∀ x, v x = v 0 + cum d x

namespace Prof

/-- The profile with initial value `c` and derivative `d`. -/
def mk' (c : ℝ) (d : Bf) : Prof :=
  ⟨Bf.const c + d.prim, d, fun x => by simp [cum_of_le le_rfl]⟩

theorem v_one (a : Prof) : a.v 1 = a.v 0 + a.d.I := by rw [a.spec 1, cum_one]; rfl

def const (c : ℝ) : Prof := ⟨Bf.const c, Bf.const 0, fun x => by simp [cum]⟩

instance : Add Prof := ⟨fun a b => ⟨a.v + b.v, a.d + b.d, fun x => by
  simp only [Bf.add_apply]
  erw [cum_add a.d.integrable b.d.integrable]; rw [a.spec x, b.spec x]; ring⟩⟩

def smul (r : ℝ) (a : Prof) : Prof := ⟨a.v.smul r, a.d.smul r, fun x => by
  simp only [Bf.smul_apply]; erw [cum_smul]; rw [a.spec x]; ring⟩

instance : Sub Prof := ⟨fun a b => a + b.smul (-1)⟩

@[simp] theorem const_v (c x : ℝ) : (const c).v x = c := rfl
@[simp] theorem const_d (c x : ℝ) : (const c).d x = 0 := rfl
@[simp] theorem add_v (a b : Prof) : (a + b).v = a.v + b.v := rfl
@[simp] theorem add_d (a b : Prof) : (a + b).d = a.d + b.d := rfl
@[simp] theorem smul_v (r : ℝ) (a : Prof) : (a.smul r).v = a.v.smul r := rfl
@[simp] theorem smul_d (r : ℝ) (a : Prof) : (a.smul r).d = a.d.smul r := rfl
@[simp] theorem mk'_d (c : ℝ) (d : Bf) : (mk' c d).d = d := rfl
theorem mk'_v (c : ℝ) (d : Bf) (x : ℝ) : (mk' c d).v x = c + cum d x := rfl

/-- Integration by parts. -/
theorem parts (a b : Prof) : (a.d * b.v).I + (a.v * b.d).I = a.v 1 * b.v 1 - a.v 0 * b.v 0 := by
  have e1 : a.d * b.v = a.d.smul (b.v 0) + a.d * b.d.prim := by
    ext x; simp only [Bf.mul_apply, Bf.add_apply, Bf.smul_apply, Bf.prim_apply]
    rw [b.spec x]; ring
  have e2 : a.v * b.d = b.d.smul (a.v 0) + b.d * a.d.prim := by
    ext x; simp only [Bf.mul_apply, Bf.add_apply, Bf.smul_apply, Bf.prim_apply]
    rw [a.spec x]; ring
  have := Bf.I_cum_parts a.d b.d
  rw [e1, e2, Bf.I_add, Bf.I_add, Bf.I_smul, Bf.I_smul, a.v_one, b.v_one]
  have e3 : (a.d * b.d.prim).I + (b.d * a.d.prim).I = a.d.I * b.d.I := this
  linear_combination e3


end Prof

theorem Bf.mul_comm' (a b : Bf) : a * b = b * a := Bf.ext fun _ => mul_comm _ _

/-- Cut off after `x`. -/
def Bf.cut (x : ℝ) (a : Bf) : Bf := Bf.ind (Iio x) measurableSet_Iio * a

theorem Bf.cut_apply (x : ℝ) (a : Bf) (t : ℝ) : a.cut x t = if t < x then a t else 0 := by
  by_cases h : t < x <;> simp [Bf.cut, Bf.ind_apply, h]

theorem Bf.I_cut (x : ℝ) (a : Bf) : (a.cut x).I = cum a x := by
  simp only [Bf.I, cum, Bf.cut_apply]

theorem Bf.cum_cut (x : ℝ) (a : Bf) {y : ℝ} (hy : y ≤ x) : cum (a.cut x) y = cum a y := by
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [Bf.cut_apply]
  by_cases h : t < y
  · simp [h, h.trans_le hy]
  · simp [h]

namespace Prof

/-- The profile frozen after `x`. -/
def cut (x : ℝ) (a : Prof) : Prof := mk' (a.v 0) (a.d.cut x)

theorem cut_v_of_le (x : ℝ) (a : Prof) {y : ℝ} (hy : y ≤ x) : (a.cut x).v y = a.v y := by
  rw [cut, mk'_v]; erw [Bf.cum_cut x _ hy]; rw [← a.spec]

theorem cut_v_zero (x : ℝ) (a : Prof) : (a.cut x).v 0 = a.v 0 := by
  rw [cut, mk'_v, cum_of_le le_rfl, add_zero]

theorem cut_v_one (x : ℝ) (a : Prof) : (a.cut x).v 1 = a.v x := by
  rw [v_one, cut_v_zero, a.spec x, ← Bf.I_cut]; rfl

theorem I_cut_mul (x : ℝ) (a b : Prof) : ((a.cut x).d * (b.cut x).v).I = cum (a.d * b.v) x := by
  refine integral_congr_ae (.of_forall fun t => ?_)
  change a.d.cut x t * (b.cut x).v t = if t < x then a.d t * b.v t else 0
  rw [Bf.cut_apply]
  split_ifs with h
  · rw [cut_v_of_le x b h.le]
  · simp

instance : Mul Prof := ⟨fun a b => ⟨a.v * b.v, a.d * b.v + b.d * a.v, fun x => by
  have := parts (a.cut x) (b.cut x)
  rw [Bf.mul_comm' (a.cut x).v, I_cut_mul, I_cut_mul, cut_v_one, cut_v_one, cut_v_zero,
    cut_v_zero] at this
  erw [cum_add (a.d * b.v).integrable (b.d * a.v).integrable]
  rw [this]; simp only [Bf.mul_apply]; ring⟩⟩

@[simp] theorem mul_v (a b : Prof) : (a * b).v = a.v * b.v := rfl
@[simp] theorem mul_d (a b : Prof) : (a * b).d = a.d * b.v + b.d * a.v := rfl

/-- The identity profile. -/
def lin : Prof := mk' 0 (Bf.const 1)

/-- `1 - x`. -/
def rlin : Prof := mk' 1 (Bf.const (-1))

/-- The primitive of `a - mean a`, vanishing at both ends. -/
def anti (a : Bf) : Prof := mk' 0 (a - Bf.const a.I)

theorem anti_zero (a : Bf) : (anti a).v 0 = 0 := by simp [anti, mk'_v, cum_of_le le_rfl]
theorem anti_one (a : Bf) : (anti a).v 1 = 0 := by
  rw [v_one, anti_zero]; simp [anti, Bf.I_sub]

/-- Vanishing at both ends. -/
def Z (a : Prof) : Prop := a.v 0 = 0 ∧ a.v 1 = 0

theorem anti_Z (a : Bf) : (anti a).Z := ⟨anti_zero a, anti_one a⟩

@[simp] theorem lin_zero : lin.v 0 = 0 := by simp [lin, mk'_v, cum_of_le le_rfl]
@[simp] theorem rlin_zero : rlin.v 0 = 1 := by simp [rlin, mk'_v, cum_of_le le_rfl]
@[simp] theorem lin_one : lin.v 1 = 1 := by rw [v_one, lin_zero]; simp [lin]
@[simp] theorem rlin_one : rlin.v 1 = 0 := by rw [v_one, rlin_zero]; simp [rlin]

end Prof

end
end GapLabelling.Sobolev
end
