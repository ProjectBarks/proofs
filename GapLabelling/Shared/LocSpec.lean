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

public import GapLabelling.Shared.Ginv

@[expose] public section

section
/-!
# Pointwise characterization of the canonical local operators
-/

noncomputable section

namespace GapLabelling.Shared

open GapLabelling.Oper
open scoped InnerProductSpace ComplexConjugate

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace LS

variable {C : Type}

/-- Inner product of families over `P`. -/
def ip (P : Finset C) (f g : C → Fib) : ℂ := ∑ c ∈ P, ⟪f c, g c⟫_ℂ

/-- Equality of families on `P`. -/
def On (P : Finset C) (f g : C → Fib) : Prop := ∀ c ∈ P, f c = g c

/-- Componentwise action. -/
def dg (T : FOp) (f : C → Fib) : C → Fib := fun c => T (f c)

/-- Least squares solution. -/
def Sol (P : Finset C) (K : (C → Fib) → Prop) (T : (C → Fib) → C → Fib) (w v : C → Fib) :
    Prop := K v ∧ ∀ x, K x → ip P (w - T v) (T x) = 0

section ip
variable {P : Finset C}

theorem ip_congr {f f' g g' : C → Fib} (hf : On P f f') (hg : On P g g') :
    ip P f g = ip P f' g' := Finset.sum_congr rfl fun c hc => by rw [hf c hc, hg c hc]

theorem ip_add_l (f f' g : C → Fib) : ip P (f + f') g = ip P f g + ip P f' g := by
  simp [ip, inner_add_left, Finset.sum_add_distrib]
theorem ip_sub_l (f f' g : C → Fib) : ip P (f - f') g = ip P f g - ip P f' g := by
  simp [ip, inner_sub_left, Finset.sum_sub_distrib]
theorem ip_add_r (f g g' : C → Fib) : ip P f (g + g') = ip P f g + ip P f g' := by
  simp [ip, inner_add_right, Finset.sum_add_distrib]
theorem ip_sub_r (f g g' : C → Fib) : ip P f (g - g') = ip P f g - ip P f g' := by
  simp [ip, inner_sub_right, Finset.sum_sub_distrib]
theorem ip_smul_r (f g : C → Fib) (z : ℂ) : ip P f (z • g) = z * ip P f g := by
  simp [ip, inner_smul_right, Finset.mul_sum]
theorem ip_symm {f g : C → Fib} (h : ip P f g = 0) : ip P g f = 0 := by
  have : ip P g f = conj (ip P f g) := by simp [ip, map_sum]
  rw [this, h, map_zero]
theorem ip_self_re (f : C → Fib) : (ip P f f).re = ∑ c ∈ P, ‖f c‖ ^ 2 := by
  rw [ip, Complex.re_sum]; exact Finset.sum_congr rfl fun c _ => re_inner_self _
theorem ip_self {f : C → Fib} (h : ip P f f = 0) : On P f 0 := fun c hc => by
  have h1 := ip_self_re (P := P) f
  rw [h, Complex.zero_re] at h1
  have := (Finset.sum_eq_zero_iff_of_nonneg fun c _ => sq_nonneg ‖f c‖).1 h1.symm c hc
  simpa using this
theorem ip_zero_r (f : C → Fib) : ip P f 0 = 0 := by simp [ip]
theorem ip_zero_l (f : C → Fib) : ip P 0 f = 0 := by simp [ip]

theorem ip_star (T : FOp) (f g : C → Fib) : ip P (dg (star T) f) g = ip P f (dg T g) := by
  simp [ip, dg, inner_star_left]

theorem dg_sub (T : FOp) (f g : C → Fib) : dg T (f - g) = dg T f - dg T g := by
  funext c; simp [dg]
theorem dg_add (T : FOp) (f g : C → Fib) : dg T (f + g) = dg T f + dg T g := by
  funext c; simp [dg]
theorem dg_smul (T : FOp) (z : ℂ) (f : C → Fib) : dg T (z • f) = z • dg T f := by
  funext c; simp [dg]
theorem dg_congr (T : FOp) {f g : C → Fib} (h : On P f g) : On P (dg T f) (dg T g) :=
  fun c hc => by simp [dg, h c hc]

theorem ap_congr (B : Blk C) {f g : C → Fib} (h : On P f g) : B.ap P f = B.ap P g :=
  funext fun x => Finset.sum_congr rfl fun c hc => by rw [h c hc]

/-- Uniqueness of least squares solutions. -/
theorem Sol.unique {K : (C → Fib) → Prop} {T : FOp} {w v v' : C → Fib}
    (hsub : ∀ x y, K x → K y → K (x - y)) (hinj : ∀ x, K x → On P (dg T x) 0 → On P x 0)
    (h : Sol P K (dg T) w v) (h' : Sol P K (dg T) w v') : On P v v' := by
  have hd := hsub _ _ h.1 h'.1
  have h1 := h.2 _ hd
  have h2 := h'.2 _ hd
  have h3 : ip P (dg T (v - v')) (dg T (v - v')) = 0 := by
    have : dg T (v - v') = (w - dg T v') - (w - dg T v) := by rw [dg_sub]; abel
    rw [this, ip_sub_l, ← this, h1, h2, sub_zero]
  intro c hc
  exact sub_eq_zero.1 (hinj _ hd (ip_self h3) c hc)

end ip

variable (M : Sq) (nb : Nbr C) (P : Finset C)

/-- The constant family `1`. -/
def one : C → Fib := fun _ => M.one

/-- Conforming families orthogonal to constants. -/
def K0 (f : C → Fib) : Prop := M.Conf nb P f ∧ ip P (one M) f = 0

/-- `J* ∇`. -/
def Bm : FOp := star M.J * M.grad

/-- Characterization of `h1 g`. -/
def Sol1 (g u : C → Fib) : Prop :=
  (∃ v, M.Conf0 nb P v ∧ On P u (dg (Bm M) v)) ∧
    ∀ x, M.Conf0 nb P x → ip P (dg (Bm M) x) u = ip P x g

/-- The averaging functional. -/
def av (y : C) : Fib →L[ℂ] ℂ :=
  open Classical in
  if y ∈ P then ((P.card : ℂ) * ⟪M.one, M.one⟫_ℂ)⁻¹ • innerSL ℂ M.one else 0

/-- Specification of canonical local operators. -/
structure Spec (L : LocOps C) : Prop where
  supp : ∀ x y, x ∉ P ∨ y ∉ P → L.p x y = 0 ∧ L.r x y = 0 ∧ L.h0 x y = 0 ∧ L.h1 x y = 0
  avg : L.avg = av M P
  p : ∀ f, Sol P (M.Conf nb P) (dg 1) f (L.p.ap P f)
  r : ∀ f, Sol P (M.Conf0 nb P) (dg 1) f (L.r.ap P f)
  h0 : ∀ w, Sol P (K0 M nb P) (dg M.grad) w (L.h0.ap P w)
  h1 : ∀ g, Sol1 M nb P g (L.h1.ap P g)

variable {M nb P}

theorem dg_one (f : C → Fib) : dg 1 f = f := rfl

section conf
theorem conf_congr {f g : C → Fib} (h : On P f g) (hf : M.Conf nb P f) : M.Conf nb P g :=
  fun c hc s hs => by rw [← h c hc, ← h _ hs]; exact hf c hc s hs
theorem conf0_congr {f g : C → Fib} (h : On P f g) (hf : M.Conf0 nb P f) : M.Conf0 nb P g :=
  ⟨conf_congr h hf.1, fun c hc s hs => by rw [← h c hc]; exact hf.2 c hc s hs⟩
theorem conf_sub {f g : C → Fib} (hf : M.Conf nb P f) (hg : M.Conf nb P g) :
    M.Conf nb P (f - g) := fun c hc s hs => by simp [hf c hc s hs, hg c hc s hs]
theorem conf_smul {f : C → Fib} (z : ℂ) (hf : M.Conf nb P f) : M.Conf nb P (z • f) :=
  fun c hc s hs => by simp [hf c hc s hs]
theorem conf0_sub {f g : C → Fib} (hf : M.Conf0 nb P f) (hg : M.Conf0 nb P g) :
    M.Conf0 nb P (f - g) :=
  ⟨conf_sub hf.1 hg.1, fun c hc s hs => by simp [hf.2 c hc s hs, hg.2 c hc s hs]⟩
theorem conf_one (hM : M.Valid) : M.Conf nb P (one M) := fun _ _ s _ => hM.tr_one _ _
end conf

theorem ip_one (hM : M.Valid) (hP : P.Nonempty) : ip P (one M) (one M) ≠ 0 := by
  simp [ip, one, hP.card_pos.ne', hM.one_ne]

theorem sum_av (f : C → Fib) :
    ∑ y ∈ P, av M P y (f y) = ip P (one M) f / ip P (one M) (one M) := by
  have : ip P (one M) (one M) = (P.card : ℂ) * ⟪M.one, M.one⟫_ℂ := by simp [ip, one]
  rw [this, ip, div_eq_inv_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y hy => by simp [av, hy, one]

theorem dg_grad_one (hM : M.Valid) : dg M.grad (one (C := C) M) = 0 := by
  funext c; simp [dg, one, hM.grad_one]

theorem K0_sub {f g : C → Fib} (hf : K0 M nb P f) (hg : K0 M nb P g) : K0 M nb P (f - g) :=
  ⟨conf_sub hf.1 hg.1, by rw [ip_sub_r, hf.2, hg.2, sub_zero]⟩

theorem K0_inj (hM : M.Valid) (hP : P.Nonempty) (hE : M.Exact nb P) {f : C → Fib}
    (hf : K0 M nb P f) (h0 : On P (dg M.grad f) 0) : On P f 0 := by
  obtain ⟨z, hz⟩ := hE.const f hf.1 h0
  have h1 : On P f (z • one M) := hz
  have h2 := hf.2
  rw [ip_congr (fun _ _ => rfl) h1, ip_smul_r] at h2
  obtain rfl := (mul_eq_zero.1 h2).resolve_right (ip_one hM hP)
  intro c hc; simpa using hz c hc

theorem ip_B (g w : C → Fib) : ip P (dg (Bm M) g) w = M.wedge P w g := by
  simp [ip, dg, Bm, Sq.wedge, inner_star_left]

theorem B_inj (hM : M.Valid) (hE : M.Exact nb P) {g : C → Fib} (hg : M.Conf0 nb P g)
    (h0 : On P (dg (Bm M) g) 0) : On P g 0 := by
  obtain ⟨K, hK⟩ := hE.dirich
  have h1 : ∀ c ∈ P, M.grad (g c) = 0 := fun c hc => by
    have := congrArg M.J (h0 c hc)
    simp only [dg, Bm, mul_ap, hM.J_star, Pi.zero_apply, map_zero] at this
    have h2 : M.J (M.J (M.grad (g c))) = -M.grad (g c) := by
      rw [← mul_ap, hM.J_sq]; rfl
    simpa [h2] using this
  have h3 := hK g hg
  rw [Finset.sum_eq_zero (s := P) (f := fun c => ‖M.grad (g c)‖ ^ 2) fun c hc => by
    simp [h1 c hc], mul_zero] at h3
  intro c hc
  have := (Finset.sum_eq_zero_iff_of_nonneg fun c _ => sq_nonneg ‖g c‖).1
    (le_antisymm h3 (Finset.sum_nonneg fun _ _ => sq_nonneg _)) c hc
  simpa using this

section valid
variable (hM : M.Valid) (hP : P.Nonempty) (hE : M.Exact nb P) {L : LocOps C}
  (hL : Spec M nb P L)
include hM hP hE

theorem sol_p_unique {f v v' : C → Fib} (h : Sol P (M.Conf nb P) (dg 1) f v)
    (h' : Sol P (M.Conf nb P) (dg 1) f v') : On P v v' :=
  Sol.unique (T := 1) (fun _ _ => conf_sub) (fun _ _ h => h) h h'

theorem sol_r_unique {f v v' : C → Fib} (h : Sol P (M.Conf0 nb P) (dg 1) f v)
    (h' : Sol P (M.Conf0 nb P) (dg 1) f v') : On P v v' :=
  Sol.unique (T := 1) (fun _ _ => conf0_sub) (fun _ _ h => h) h h'

theorem sol_h0_unique {f v v' : C → Fib} (h : Sol P (K0 M nb P) (dg M.grad) f v)
    (h' : Sol P (K0 M nb P) (dg M.grad) f v') : On P v v' :=
  Sol.unique (fun _ _ => K0_sub) (fun _ => K0_inj hM hP hE) h h'

theorem sol1_unique {g u u' : C → Fib} (h : Sol1 M nb P g u) (h' : Sol1 M nb P g u') :
    On P u u' := by
  obtain ⟨⟨v, hv, hu⟩, h2⟩ := h
  obtain ⟨⟨v', hv', hu'⟩, h2'⟩ := h'
  have hd := conf0_sub hv hv'
  have h3 : ip P (dg (Bm M) (v - v')) (dg (Bm M) (v - v')) = 0 := by
    rw [dg_sub, ip_sub_r, ← dg_sub, ← ip_congr (fun _ _ => rfl) hu,
      ← ip_congr (fun _ _ => rfl) hu', h2 _ hd, h2' _ hd, sub_self]
  intro c hc
  rw [hu c hc, hu' c hc]
  exact sub_eq_zero.1 (by simpa [dg_sub] using ip_self h3 c hc)

end valid

theorem sol_fix {K : (C → Fib) → Prop} {f : C → Fib} (hf : K f) : Sol P K (dg 1) f f :=
  ⟨hf, fun x _ => by rw [dg_one, sub_self, ip_zero_l]⟩

/-- Symmetry of an orthogonal projection. -/
theorem sol_symm {K : (C → Fib) → Prop} {f g v w : C → Fib} (h : Sol P K (dg 1) f v)
    (h' : Sol P K (dg 1) g w) : ip P v g = ip P f w := by
  have h1 := h.2 w h'.1
  have h2 := ip_symm (h'.2 v h.1)
  simp only [dg_one, ip_sub_l, ip_sub_r, sub_eq_zero] at h1 h2
  rw [h1, h2]

open Classical in
/-- A family supported at one point. -/
def sgl (y : C) (a : Fib) : C → Fib := Pi.single y a

theorem ap_sgl (B : Blk C) {y : C} (hy : y ∈ P) (a : Fib) (x : C) :
    B.ap P (sgl y a) x = B x y a := by
  classical
  rw [Blk.ap, Finset.sum_eq_single_of_mem y hy fun c _ hc => by simp [sgl, hc]]
  simp [sgl]

theorem ip_sgl_l {y : C} (hy : y ∈ P) (a : Fib) (f : C → Fib) :
    ip P (sgl y a) f = ⟪a, f y⟫_ℂ := by
  classical
  rw [ip, Finset.sum_eq_single_of_mem y hy fun c _ hc => by simp [sgl, hc]]
  simp [sgl]

theorem ip_sgl_r {y : C} (hy : y ∈ P) (a : Fib) (f : C → Fib) :
    ip P f (sgl y a) = ⟪f y, a⟫_ℂ := by
  classical
  rw [ip, Finset.sum_eq_single_of_mem y hy fun c _ hc => by simp [sgl, hc]]
  simp [sgl]

theorem star_of_sol {K : (C → Fib) → Prop} {B : Blk C}
    (hs : ∀ x y, x ∉ P ∨ y ∉ P → B x y = 0) (hB : ∀ f, Sol P K (dg 1) f (B.ap P f))
    (x y : C) : star (B x y) = B y x := by
  by_cases h : x ∈ P ∧ y ∈ P
  · refine star_eq_of_inner fun a b => ?_
    have := sol_symm (hB (sgl x a)) (hB (sgl y b))
    rwa [ip_sgl_r h.2, ip_sgl_l h.1, ap_sgl B h.1, ap_sgl B h.2] at this
  · rw [hs x y (not_and_or.1 h), hs y x (not_and_or.1 h).symm, star_zero FOp]

/-- Componentwise conjugation. -/
def cjf (f : C → Fib) : C → Fib := fun c => (kConj ℕ).toFun (f c)

theorem re_ap {T : FOp} (hT : IsRe T) (a : Fib) :
    T ((kConj ℕ).toFun a) = (kConj ℕ).toFun (T a) := by
  conv_lhs => rw [← hT]
  rw [AntiInv.op_apply, (kConj ℕ).invol]

theorem conf_cj (hM : M.Valid) {f : C → Fib} (hf : M.Conf nb P f) : M.Conf nb P (cjf f) :=
  fun c hc s hs => by simp only [cjf, re_ap (hM.real.2.2.1 _), hf c hc s hs]

theorem cjf_cjf (f : C → Fib) : cjf (cjf f) = f := funext fun c => (kConj ℕ).invol _

theorem ip_cj (f g : C → Fib) : ip P (cjf f) (cjf g) = conj (ip P f g) := by
  simp [ip, cjf, (kConj ℕ).inner_map]

theorem real_of_sol (hM : M.Valid) {B : Blk C}
    (hs : ∀ x y, x ∉ P ∨ y ∉ P → B x y = 0)
    (hB : ∀ f, Sol P (M.Conf nb P) (dg 1) f (B.ap P f)) (x y : C) : IsRe (B x y) := by
  by_cases h : x ∈ P ∧ y ∈ P
  · ext1 a
    have e : sgl y ((kConj ℕ).toFun a) = cjf (sgl y a) := by
      classical
      funext c
      by_cases hc : c = y
      · subst hc; simp [sgl, cjf]
      · simp [sgl, cjf, hc]
    have h1 : Sol P (M.Conf nb P) (dg 1) (cjf (sgl y a)) (cjf (B.ap P (sgl y a))) := by
      refine ⟨conf_cj hM (hB _).1, fun z hz => ?_⟩
      have e2 : cjf (sgl y a) - cjf (B.ap P (sgl y a)) = cjf (sgl y a - B.ap P (sgl y a)) := by
        funext c; simp [cjf]
      rw [dg_one, dg_one, e2, ← cjf_cjf z, ip_cj]
      have := (hB (sgl y a)).2 _ (conf_cj hM hz)
      rw [dg_one, dg_one] at this
      rw [this, map_zero]
    have h2 := Sol.unique (T := 1) (fun _ _ => conf_sub) (fun _ _ h => h) (hB _) h1 x h.1
    rw [← e, ap_sgl B h.2] at h2
    rw [AntiInv.op_apply, h2, cjf, (kConj ℕ).invol, ap_sgl B h.2]
  · rw [hs x y (not_and_or.1 h)]; exact (kConj ℕ).op_zero

theorem center_mem (hM : M.Valid) (hP : P.Nonempty) {f : C → Fib} (hf : M.Conf nb P f) :
    K0 M nb P (f - (ip P (one M) f / ip P (one M) (one M)) • one M) :=
  ⟨conf_sub hf (conf_smul _ (conf_one hM)), by
    rw [ip_sub_r, ip_smul_r, div_mul_cancel₀ _ (ip_one hM hP), sub_self]⟩

theorem grad_center (hM : M.Valid) (f : C → Fib) (z : ℂ) :
    dg M.grad (f - z • one M) = dg M.grad f := by
  rw [dg_sub, dg_smul, dg_grad_one hM, smul_zero, sub_zero]

theorem ip_adj (g w : C → Fib) :
    ip P g (fun c => ContinuousLinearMap.adjoint M.grad (M.J (w c))) = M.wedge P w g := by
  simp [ip, Sq.wedge, ContinuousLinearMap.adjoint_inner_right]

theorem Spec.d1_eq {L : LocOps C} (hL : Spec M nb P L) (w : C → Fib) {x : C → Fib}
    (hx : M.Conf0 nb P x) : ip P x (L.d1 M P w) = ip P (dg (Bm M) x) w := by
  rw [ip_B, ← ip_adj, LocOps.d1]
  have := sol_symm (sol_fix hx) (hL.r fun c => ContinuousLinearMap.adjoint M.grad (M.J (w c)))
  exact this.symm

theorem Spec.valid (hM : M.Valid) (hP : P.Nonempty) (hE : M.Exact nb P) {L : LocOps C}
    (hL : Spec M nb P L) : L.Valid M nb P where
  supp := hL.supp
  avg_supp y hy := by rw [hL.avg]; simp [av, hy]
  p_star := star_of_sol (fun x y h => (hL.supp x y h).1) hL.p
  r_star := star_of_sol (fun x y h => (hL.supp x y h).2.1) hL.r
  p_real := real_of_sol hM (fun x y h => (hL.supp x y h).1) hL.p
  p_mem f := (hL.p f).1
  p_fix f hf := sol_p_unique hM hP hE (hL.p f) (sol_fix hf)
  r_mem f := (hL.r f).1
  r_fix f hf := sol_r_unique hM hP hE (hL.r f) (sol_fix hf)
  avg_one := by
    rw [hL.avg]
    exact (sum_av (one M)).trans (div_self (ip_one hM hP))
  avg_p f := by
    rw [hL.avg, sum_av, sum_av, sol_symm (sol_fix (conf_one hM)) (hL.p f)]
  h0_mem w := (hL.h0 w).1.1
  h1_r g := sol1_unique hM hP hE (hL.h1 _) ⟨(hL.h1 g).1, fun x hx => by
    rw [(hL.h1 g).2 x hx, sol_symm (sol_fix hx) (hL.r g)]⟩
  col0 f hf x hx := by
    rw [hL.avg, sum_av]
    have h := sol_h0_unique hM hP hE (hL.h0 fun c => M.grad (f c))
      ⟨center_mem hM hP hf, fun y _ => by
        rw [grad_center hM]; exact (congrArg (ip P · _) (sub_self _)).trans (ip_zero_l _)⟩ x hx
    rw [h]; simp [one]
  col1 w x hx := by
    set v := L.h0.ap P w
    set u := w - dg M.grad v with hu
    have hperp : ∀ y, M.Conf nb P y → ip P u (dg M.grad y) = 0 := fun y hy => by
      rw [← grad_center hM y]; exact (hL.h0 w).2 _ (center_mem hM hP hy)
    -- `u` lies in the range of `B`
    obtain ⟨⟨v1, hv1, h1⟩, h2⟩ := hL.h1 (L.d1 M P w)
    have hB : ∀ y, M.Conf0 nb P y → ip P (dg (Bm M) y) (L.h1.ap P (L.d1 M P w)) =
        ip P (dg (Bm M) y) u := fun y hy => by
      rw [h2 y hy, hL.d1_eq w hy, hu, ip_sub_r, ip_B (M := M) y (dg M.grad v)]
      have : M.wedge P (dg M.grad v) y = 0 := hE.green v y (hL.h0 w).1.1 hy
      rw [this, sub_zero]
    obtain ⟨f, hf, hfu⟩ := hE.poinc (u - L.h1.ap P (L.d1 M P w)) fun y hy => by
      rw [← ip_B, ip_sub_r, hB y hy, sub_self]
    have hfu' : On P (dg M.grad f) (u - L.h1.ap P (L.d1 M P w)) := hfu
    have h3 : ip P (dg M.grad f) (dg M.grad f) = 0 := by
      nth_rw 1 [ip_congr hfu' fun _ _ => rfl]
      rw [ip_sub_l, hperp f hf, ip_congr h1 fun _ _ => rfl, ip_B]
      have : M.wedge P (dg M.grad f) v1 = 0 := hE.green f v1 hf hv1
      rw [this, sub_zero]
    have h4 := hfu' x hx
    rw [ip_self h3 x hx] at h4
    have h5 : w x - M.grad (v x) - L.h1.ap P (L.d1 M P w) x = 0 := h4.symm
    rw [← sub_eq_zero, ← neg_eq_zero, ← h5]; abel
  col2 g hg := by
    refine sol_r_unique hM hP hE (hL.r _) ⟨hg, fun y hy => ?_⟩
    rw [dg_one, dg_one, ip_sub_l, sub_eq_zero]
    apply sub_eq_zero.1
    rw [← ip_sub_l]
    apply ip_symm
    rw [ip_sub_r, ip_adj, ← ip_B, (hL.h1 g).2 y hy, sub_self]

end LS
end GapLabelling.Shared
end
end
