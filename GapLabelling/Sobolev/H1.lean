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

public import GapLabelling.Sobolev.Weak
public import GapLabelling.Sobolev.Good

@[expose] public section

section
/-!
# The Sobolev space of the unit square

`H1` consists of triples `(u, p, q)` with `p`, `q` the weak derivatives of `u`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace GapLabelling.Sobolev

open GapLabelling.Oper GapLabelling.Shared MeasureTheory Set Filter Topology ContinuousLinearMap Prof
open scoped InnerProductSpace ENNReal ComplexConjugate

noncomputable section

/-! ### Auxiliary facts -/

theorem o1_mul (a : Bf) : o1 * a = a := by ext; simp
theorem mul_o1 (a : Bf) : a * o1 = a := by ext; simp

theorem Bf.I_mul_comm (a b : Bf) : (a * b).I = (b * a).I := by rw [Bf.mul_comm']

theorem pr_mul_comm_left (a c b : Bf) (u : L2s) : pr (a * c) b u = pr (c * a) b u := by
  rw [Bf.mul_comm']

theorem norm_pr_one_le (u : L2s) : ‖pr o1 o1 u‖ ≤ ‖u‖ := by
  simpa [norm_tp_one] using norm_pr_le o1 o1 u

theorem norm_tp_le_one {a b : Bf} (ha : ∀ x ∈ Icc (0 : ℝ) 1, |a x| ≤ 1)
    (hb : ∀ x ∈ Icc (0 : ℝ) 1, |b x| ≤ 1) : ‖tp a b‖ ≤ 1 := by
  have key : ∀ a : Bf, (∀ x ∈ Icc (0 : ℝ) 1, |a x| ≤ 1) → 0 ≤ (a * a).I ∧ (a * a).I ≤ 1 := by
    intro a ha
    refine ⟨integral_nonneg fun x => mul_self_nonneg _, ?_⟩
    rw [← Bf.I_const 1]
    refine integral_mono_ae (a * a).integrable o1.integrable (ae_mu1.mono fun x hx => ?_)
    have := abs_le.1 (ha x hx)
    simp only [Bf.mul_apply, Bf.const_apply]
    nlinarith
  obtain ⟨a0, a1⟩ := key a ha
  obtain ⟨b0, b1⟩ := key b hb
  have := norm_tp_sq a b
  have : ‖tp a b‖ ^ 2 ≤ 1 := by rw [this]; nlinarith
  nlinarith [norm_nonneg (tp a b)]

theorem cum_o1 (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : cum o1 x = x := by
  have : cum o1 x = ∫ t, (Iio x).indicator (fun _ => (1 : ℝ)) t ∂mu1 :=
    integral_congr_ae (.of_forall fun t => by by_cases h : t < x <;> simp [h])
  rw [this, integral_indicator measurableSet_Iio, mu1, Measure.restrict_restrict measurableSet_Iio,
    show Iio x ∩ Icc 0 1 = Ico 0 x by
      ext t; simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.le.trans hx.2⟩⟩]
  simp [hx.1]

theorem abs_lin_le {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : |lin.v x| ≤ 1 := by
  change |0 + cum o1 x| ≤ 1
  rw [cum_o1 x hx, zero_add, abs_of_nonneg hx.1]; exact hx.2

theorem rlin_v (x : ℝ) : rlin.v x = 1 - lin.v x := by
  change 1 + cum (fun _ => (-1 : ℝ)) x = 1 - (0 + cum (fun _ => (1 : ℝ)) x)
  have := cum_smul (-1) (fun _ => (1 : ℝ)) x
  simp only [mul_one] at this
  rw [this]; ring

theorem abs_rlin_le {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : |rlin.v x| ≤ 1 := by
  rw [rlin_v]
  change |1 - (0 + cum o1 x)| ≤ 1
  rw [cum_o1 x hx, zero_add, abs_le]; constructor <;> linarith [hx.1, hx.2]

/-! ### Traces in the first variable -/

/-- Trace at the end `e` of the first variable. -/
def tx (e : Bool) (u p : L2s) (b : Bf) : ℂ := if e then t1 u p b else t0 u p b

/-- The value of a profile at the end `e`. -/
def ev (e : Bool) (a : Prof) : ℝ := if e then a.v 1 else a.v 0

theorem Dx.parts' {u p : L2s} (h : Dx u p) (a : Prof) (b : Bf) :
    pr a.d b u + pr a.v b p = ev true a * tx true u p b - ev false a * tx false u p b :=
  h.parts a b

/-- The trace as a function constant in the first variable. -/
def txv (e : Bool) (u p : L2s) : L2s :=
  if e then Ex (u + mulT lin.v o1 p) else Ex (u - mulT rlin.v o1 p)

theorem pr_txv (e : Bool) (u p : L2s) (a b : Bf) : pr a b (txv e u p) = a.I * tx e u p b := by
  cases e <;> simp [txv, tx, pr_Ex, pr_mulT, o1_mul, mul_o1, t0, t1] <;> ring

theorem tx_add_left (e : Bool) (u p : L2s) (b b' : Bf) :
    tx e u p (b + b') = tx e u p b + tx e u p b' := by
  cases e <;> simp [tx, t0, t1, pr_add_right] <;> ring

theorem tx_smul_left (e : Bool) (u p : L2s) (r : ℝ) (b : Bf) :
    tx e u p (b.smul r) = r * tx e u p b := by
  cases e <;> simp [tx, t0, t1, pr_smul_right] <;> ring

theorem tx_sub_left (e : Bool) (u p : L2s) (b b' : Bf) :
    tx e u p (b - b') = tx e u p b - tx e u p b' := by
  cases e <;> simp [tx, t0, t1, pr_sub_right] <;> ring

theorem tx_const (e : Bool) (u p : L2s) (c : ℝ) :
    tx e u p (Bf.const c) = c * tx e u p o1 := by
  rw [Bf.const_eq_smul c, tx_smul_left]

theorem tx_congr (e : Bool) (u p : L2s) {b b' : Bf} (h : ∀ x ∈ Icc (0 : ℝ) 1, b x = b' x) :
    tx e u p b = tx e u p b' := by
  cases e <;> simp only [tx, t0, t1, pr_congr_right _ h]

theorem norm_tx_sub_le (e : Bool) (u p : L2s) : ‖tx e u p o1 - pr o1 o1 u‖ ≤ ‖p‖ := by
  cases e
  · simp only [tx, t0, Bool.false_eq_true, ite_false, sub_sub_cancel_left, norm_neg]
    exact (norm_pr_le _ _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
      (norm_tp_le_one (fun _ => abs_rlin_le) fun _ _ => by simp))
  · simp only [tx, t1, ite_true, add_sub_cancel_left]
    exact (norm_pr_le _ _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
      (norm_tp_le_one (fun _ => abs_lin_le) fun _ _ => by simp))

/-! ### Products -/

theorem Z_mul {a : Prof} (ha : a.Z) (φ : Prof) : (a * φ).Z := ⟨by simp [ha.1], by simp [ha.2]⟩

theorem parts_mul (a φ : Prof) (ψ b : Bf) (u p : L2s) :
    pr a.d b (mulT φ.v ψ u) + pr a.v b (mulT φ.v ψ p + mulT φ.d ψ u) =
      pr (a * φ).d (b * ψ) u + pr (a * φ).v (b * ψ) p := by
  rw [map_add, pr_mulT, pr_mulT, pr_mulT, mul_d, mul_v, pr_add_left,
    pr_mul_comm_left a.v φ.d]
  ring

theorem Dx.mul {u p : L2s} (h : Dx u p) (φ : Prof) (ψ : Bf) :
    Dx (mulT φ.v ψ u) (mulT φ.v ψ p + mulT φ.d ψ u) := fun a ha b => by
  rw [parts_mul]; exact h _ (Z_mul ha φ) _

theorem tx_mul {u p : L2s} (h : Dx u p) (e : Bool) (φ : Prof) (ψ b : Bf) :
    tx e (mulT φ.v ψ u) (mulT φ.v ψ p + mulT φ.d ψ u) b = ev e φ * tx e u p (b * ψ) := by
  cases e
  · have := h.parts (rlin * φ) (b * ψ)
    rw [← parts_mul] at this
    simp only [mul_v, Bf.mul_apply, rlin_one, rlin_zero] at this
    rw [pr_congr_left (a := rlin.d) (a' := o1.smul (-1)) b (fun x _ => by simp),
      pr_smul_left] at this
    simp only [tx, ev, t0, Bool.false_eq_true, ite_false] at this ⊢
    push_cast at this
    linear_combination -this
  · have := h.parts (lin * φ) (b * ψ)
    rw [← parts_mul] at this
    simp only [mul_v, Bf.mul_apply, lin_one, lin_zero] at this
    rw [pr_congr_left (a := lin.d) (a' := o1) b (fun x _ => rfl)] at this
    simp only [tx, ev, t1, ite_true] at this ⊢
    push_cast at this
    linear_combination this

theorem swp_mulT (a b : Bf) (u : L2s) : swp (mulT a b u) = mulT b a (swp u) :=
  L2s_ext fun c d => by rw [pr_swp, pr_mulT, pr_mulT, pr_swp]

theorem dx_tp (a : Prof) (b : Bf) : Dx (tp a.v b) (tp a.d b) := fun c hc d => by
  rw [pr_tp, pr_tp, ← Complex.ofReal_add, ← add_mul, parts, hc.1, hc.2]; simp

theorem tx_tp (e : Bool) (a : Prof) (b d : Bf) :
    tx e (tp a.v b) (tp a.d b) d = ((ev e a * (d * b).I : ℝ) : ℂ) := by
  cases e
  · have := parts rlin a
    rw [rlin_one, rlin_zero, show rlin.d * a.v = a.v.smul (-1) by ext; simp, Bf.I_smul] at this
    simp only [tx, ev, t0, Bool.false_eq_true, ite_false, pr_tp, o1_mul]
    rw [← Complex.ofReal_sub]; congr 1
    linear_combination (-(d * b).I) * this
  · have := parts lin a
    rw [lin_one, lin_zero, show lin.d * a.v = a.v by ext; simp] at this
    simp only [tx, ev, t1, ite_true, pr_tp, o1_mul]
    rw [← Complex.ofReal_add]; congr 1
    linear_combination ((d * b).I) * this

/-! ### The space -/

/-- Triples of functions. -/
abbrev L3 : Type := HSum (Fin 3) L2s

/-- The Sobolev space inside `L3`. -/
def H1s : Submodule ℂ L3 where
  carrier := {x | Dx (x 0) (x 1) ∧ Dy (x 0) (x 2)}
  add_mem' := fun {x y} hx hy => ⟨hx.1.add hy.1, fun b hb a => by
    simp only [lp.coeFn_add, Pi.add_apply, map_add]
    linear_combination hx.2 b hb a + hy.2 b hb a⟩
  zero_mem' := ⟨fun _ _ _ => by simp, fun _ _ _ => by simp⟩
  smul_mem' := fun r x hx => ⟨fun a ha b => by
    simp only [lp.coeFn_smul, Pi.smul_apply, map_smul, smul_eq_mul]
    linear_combination r * hx.1 a ha b, fun b hb a => by
    simp only [lp.coeFn_smul, Pi.smul_apply, map_smul, smul_eq_mul]
    linear_combination r * hx.2 b hb a⟩

theorem isClosed_H1s : IsClosed (H1s : Set L3) := by
  have c : ∀ (i : Fin 3) (a b : Bf), Continuous fun x : L3 => pr a b (x i) := fun i a b =>
    ((pr a b).comp (evl i)).continuous
  change IsClosed ({x : L3 | Dx (x 0) (x 1)} ∩ {x : L3 | Dy (x 0) (x 2)})
  simp only [Dx, Dy, ofPred_forall]
  exact (isClosed_iInter fun a => isClosed_iInter fun _ => isClosed_iInter fun b =>
    isClosed_eq ((c 0 _ _).add (c 1 _ _)) continuous_const).inter
    (isClosed_iInter fun b => isClosed_iInter fun _ => isClosed_iInter fun a =>
    isClosed_eq ((c 0 _ _).add (c 2 _ _)) continuous_const)

instance : CompleteSpace H1s := isClosed_H1s.completeSpace_coe

/-- `H¹` of the unit square. -/
abbrev H1 : Type := H1s

/-- Assembling a triple. -/
def mk3 (u p q : L2s) : L3 := incl 0 u + incl 1 p + incl 2 q

@[simp] theorem mk3_0 (u p q : L2s) : mk3 u p q 0 = u := by
  simp [mk3, incl_apply_ne]
@[simp] theorem mk3_1 (u p q : L2s) : mk3 u p q 1 = p := by
  simp [mk3, incl_apply_ne]
@[simp] theorem mk3_2 (u p q : L2s) : mk3 u p q 2 = q := by
  simp [mk3, incl_apply_ne]

theorem L3_ext {x y : L3} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y :=
  hsum_ext fun i => by fin_cases i <;> assumption

namespace H1

/-- The value. -/
def u : H1 →L[ℂ] L2s := evl 0 ∘L H1s.subtypeL
/-- The derivative in the first variable. -/
def p : H1 →L[ℂ] L2s := evl 1 ∘L H1s.subtypeL
/-- The derivative in the second variable. -/
def q : H1 →L[ℂ] L2s := evl 2 ∘L H1s.subtypeL

theorem dx (f : H1) : Dx f.u f.p := f.2.1
theorem dy (f : H1) : Dy f.u f.q := f.2.2

def mk (u p q : L2s) (hp : Dx u p) (hq : Dy u q) : H1 :=
  ⟨mk3 u p q, by change Dx _ _ ∧ Dy _ _; simpa using And.intro hp hq⟩

@[simp] theorem u_mk (u p q hp hq) : (mk u p q hp hq).u = u := mk3_0 _ _ _
@[simp] theorem p_mk (u p q hp hq) : (mk u p q hp hq).p = p := mk3_1 _ _ _
@[simp] theorem q_mk (u p q hp hq) : (mk u p q hp hq).q = q := mk3_2 _ _ _

theorem ext {f g : H1} (h0 : f.u = g.u) (h1 : f.p = g.p) (h2 : f.q = g.q) : f = g :=
  Subtype.ext (L3_ext h0 h1 h2)

theorem norm_sq (f : H1) : ‖f‖ ^ 2 = ‖f.u‖ ^ 2 + ‖f.p‖ ^ 2 + ‖f.q‖ ^ 2 := by
  have := (hasSum_sq f.1).unique (hasSum_fintype _)
  rw [Fin.sum_univ_three] at this; exact this

/-- The tensor product of two profiles. -/
def ten (a b : Prof) : H1 :=
  mk (tp a.v b.v) (tp a.d b.v) (tp a.v b.d) (dx_tp a b.v)
    ((dy_iff _ _).2 (by rw [swp_tp, swp_tp]; exact dx_tp b a.v))

@[simp] theorem u_ten (a b : Prof) : (ten a b).u = tp a.v b.v := mk3_0 _ _ _
@[simp] theorem p_ten (a b : Prof) : (ten a b).p = tp a.d b.v := mk3_1 _ _ _
@[simp] theorem q_ten (a b : Prof) : (ten a b).q = tp a.v b.d := mk3_2 _ _ _

/-- The constant function `1`. -/
def one : H1 := ten (const 1) (const 1)

theorem tp_zero_left (b : Bf) : tp (Bf.const 0) b = 0 := by
  rw [Bf.const_eq_smul, tp_smul_left]; simp
theorem tp_zero_right (a : Bf) : tp a (Bf.const 0) = 0 := by
  rw [Bf.const_eq_smul, tp_smul_right]; simp

@[simp] theorem u_one : one.u = tp o1 o1 := u_ten _ _
@[simp] theorem p_one : one.p = 0 := (p_ten _ _).trans (tp_zero_left _)
@[simp] theorem q_one : one.q = 0 := (q_ten _ _).trans (tp_zero_right _)

/-! ### Sides -/

end H1

/-- Sides `1` and `3` are vertical. -/
def vert (s : Fin 4) : Bool := s = 1 ∨ s = 3
/-- Sides `1` and `2` lie at the upper end. -/
def high (s : Fin 4) : Bool := s = 1 ∨ s = 2

/-- The profile along side `s`. -/
def along {α : Type} (s : Fin 4) (a b : α) : α := if vert s then b else a
/-- The profile across side `s`. -/
def across {α : Type} (s : Fin 4) (a b : α) : α := if vert s then a else b

/-- The weight of side `s` for the tensor `a ⊗ b`. -/
def wt (s : Fin 4) (a b : Prof) : ℝ := ev (high s) (across s a b)

theorem fin4 (s : Fin 4) : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by fin_cases s <;> simp

namespace H1

/-- The value in the frame of side `s`. -/
def su (s : Fin 4) : H1 →L[ℂ] L2s := if vert s then u else swp ∘L u
/-- The normal derivative in the frame of side `s`. -/
def sp (s : Fin 4) : H1 →L[ℂ] L2s := if vert s then p else swp ∘L q

theorem sdx (s : Fin 4) (f : H1) : Dx (su s f) (sp s f) := by
  unfold su sp; split_ifs
  · exact f.dx
  · exact (dy_iff _ _).1 f.dy

/-- The trace on side `s` paired with `b`. -/
def tr (s : Fin 4) (f : H1) (b : Bf) : ℂ := tx (high s) (su s f) (sp s f) b

theorem tr_add (s : Fin 4) (f g : H1) (b : Bf) : tr s (f + g) b = tr s f b + tr s g b := by
  simp only [tr, map_add, tx, t0, t1]; split_ifs <;> ring
theorem tr_sub (s : Fin 4) (f g : H1) (b : Bf) : tr s (f - g) b = tr s f b - tr s g b := by
  simp only [tr, map_sub, tx, t0, t1]; split_ifs <;> ring
theorem tr_smul (s : Fin 4) (r : ℂ) (f : H1) (b : Bf) : tr s (r • f) b = r * tr s f b := by
  simp only [tr, map_smul, tx, t0, t1, smul_eq_mul]; split_ifs <;> ring
theorem tr_zero (s : Fin 4) (b : Bf) : tr s 0 b = 0 := by
  simp [tr, tx, t0, t1]

/-- The trace as a continuous linear functional. -/
def trL (s : Fin 4) (b : Bf) : H1 →L[ℂ] ℂ :=
  if high s then pr o1 b ∘L su s + pr lin.v b ∘L sp s else pr o1 b ∘L su s - pr rlin.v b ∘L sp s

@[simp] theorem trL_apply (s : Fin 4) (b : Bf) (f : H1) : trL s b f = tr s f b := by
  unfold trL tr tx; split_ifs <;> rfl

theorem tr_sum {ι : Type} (S : Finset ι) (s : Fin 4) (f : ι → H1) (b : Bf) :
    tr s (∑ i ∈ S, f i) b = ∑ i ∈ S, tr s (f i) b := by
  simp only [← trL_apply, map_sum]

theorem tr_ten (s : Fin 4) (a b : Prof) (d : Bf) :
    tr s (ten a b) d = ((wt s a b * (d * (along s a b).v).I : ℝ) : ℂ) := by
  unfold tr wt su sp along across
  split_ifs
  · simp only [u_ten, p_ten, tx_tp]
  · simp only [comp_apply, u_ten, q_ten, swp_tp, tx_tp]

theorem tr_one (s : Fin 4) (d : Bf) : tr s one d = d.I := by
  rw [one, tr_ten]
  have h1 : (along s (const 1) (const 1)) = const 1 := by unfold along; split_ifs <;> rfl
  have h2 : wt s (const 1) (const 1) = 1 := by
    unfold wt across ev; split_ifs <;> rfl
  rw [h1, h2, one_mul, show (const 1).v = o1 from rfl, mul_o1]

theorem mean_su (s : Fin 4) (f : H1) : pr o1 o1 (su s f) = mean f.u := by
  unfold su; split_ifs
  · rfl
  · exact pr_swp _ _ _

theorem norm_tr_sub_le (s : Fin 4) (f : H1) : ‖tr s f o1 - mean f.u‖ ≤ ‖f.p‖ + ‖f.q‖ := by
  rw [← mean_su s]
  refine (norm_tx_sub_le _ _ _).trans ?_
  unfold sp; split_ifs
  · exact le_add_of_nonneg_right (norm_nonneg _)
  · rw [comp_apply, norm_swp]; exact le_add_of_nonneg_left (norm_nonneg _)

theorem eq_of_grad_zero {f : H1} (hp : f.p = 0) (hq : f.q = 0) : f = mean f.u • one := by
  have := wirtinger f.dx f.dy
  rw [hp, hq, norm_zero, add_zero, norm_le_zero_iff, sub_eq_zero] at this
  exact ext (by simpa using this) (by simp [hp]) (by simp [hq])

end H1

/-! ### Stokes -/

/-- The form `∫ w ∧ dg`. -/
def wdg (p q : L2s) (g : H1) : ℂ := ⟪g.q, p⟫_ℂ - ⟪g.p, q⟫_ℂ

theorem wdg_ten (p q : L2s) (a b : Prof) :
    wdg p q (H1.ten a b) = pr a.v b.d p - pr a.d b.v q := by
  simp only [wdg, H1.p_ten, H1.q_ten, pr_def]

theorem wdg_add_right (p q : L2s) (g g' : H1) : wdg p q (g + g') = wdg p q g + wdg p q g' := by
  simp only [wdg, map_add, inner_add_left]; ring
theorem wdg_smul_right (p q : L2s) (r : ℂ) (g : H1) : wdg p q (r • g) = conj r * wdg p q g := by
  simp only [wdg, map_smul, inner_smul_left]; ring
theorem wdg_sum_right {ι : Type} (S : Finset ι) (p q : L2s) (g : ι → H1) :
    wdg p q (∑ i ∈ S, g i) = ∑ i ∈ S, wdg p q (g i) := by
  simp only [wdg, map_sum, sum_inner, Finset.sum_sub_distrib]

/-- Stokes' formula for a tensor test function. -/
theorem stokes (f : H1) (a b : Prof) :
    wdg f.p f.q (H1.ten a b) = ∑ s, sgn s * wt s a b * f.tr s (along s a b).d := by
  rw [wdg_ten, Fin.sum_univ_four]
  have h1 := f.dx.parts a b.d
  have h2 := f.dy.parts b a.d
  simp [H1.tr, H1.su, H1.sp, sgn, wt, along, across, vert, high, ev, tx]
  linear_combination h1 - h2

/-! ### Multiplication -/

namespace H1

/-- Multiplication by `φ ⊗ ψ`. -/
def mul₀ (φ ψ : Prof) (f : H1) : H1 :=
  mk (mulT φ.v ψ.v f.u) (mulT φ.v ψ.v f.p + mulT φ.d ψ.v f.u)
    (mulT φ.v ψ.v f.q + mulT φ.v ψ.d f.u) (f.dx.mul φ ψ.v)
    ((dy_iff _ _).2 (by
      rw [map_add, swp_mulT, swp_mulT, swp_mulT]; exact ((dy_iff _ _).1 f.dy).mul ψ φ.v))

@[simp] theorem u_mul₀ (φ ψ : Prof) (f : H1) : (mul₀ φ ψ f).u = mulT φ.v ψ.v f.u := mk3_0 _ _ _
@[simp] theorem p_mul₀ (φ ψ : Prof) (f : H1) :
    (mul₀ φ ψ f).p = mulT φ.v ψ.v f.p + mulT φ.d ψ.v f.u := mk3_1 _ _ _
@[simp] theorem q_mul₀ (φ ψ : Prof) (f : H1) :
    (mul₀ φ ψ f).q = mulT φ.v ψ.v f.q + mulT φ.v ψ.d f.u := mk3_2 _ _ _

theorem tr_mul₀ (φ ψ : Prof) (f : H1) (s : Fin 4) (d : Bf) :
    tr s (mul₀ φ ψ f) d = wt s φ ψ * tr s f (d * (along s φ ψ).v) := by
  have := tx_mul (sdx s f) (high s) (across s φ ψ) (along s φ ψ).v d
  unfold tr wt
  rw [← this]
  unfold su sp along across
  split_ifs
  · simp
  · simp only [comp_apply, u_mul₀, q_mul₀, map_add, swp_mulT]

end H1

end
end GapLabelling.Sobolev
end
