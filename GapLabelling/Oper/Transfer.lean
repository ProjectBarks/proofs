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

public import GapLabelling.Oper.Kernel
public import GapLabelling.Oper.Fold
public import GapLabelling.Oper.IndexTrace

@[expose] public section

section
/-!
# Transfer of equivariant kernels to a frame over `X o`

`Big o τ κ` is `ℓ²(τ × Idx, L²(X × ℤ¹⁰, ℓ²(κ)))` with the frame `bigFrame`.
For `P ∈ dom o`, `slc ξ P` is the family over the sites `(t, l)` read off `ξ`: the site
`(t, l)` sits in the copy `(t, cell (P - proj l))` at `(pt (P - proj l), -gpart l)`.
`Acts F T` says that `T` acts on almost every slice by `F`. `K.op` realizes a kernel `K`
as an element of `(bigFrame o τ κ).Mult`, compatibly with the algebraic operations, the
adjoint and complex conjugation. `K.tr_op` computes its trace.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace GapLabelling.Oper

open MeasureTheory GapLabelling.Shared GapLabelling.Arith Filter Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal ComplexConjugate

noncomputable section

/-! ### Elementary operators -/

variable {o : Off} {κ : Type}

/-- `L²(X × ℤ¹⁰, ℓ²(κ))`. -/
abbrev VX (o : Off) (κ : Type) : Type := Lp (HSum κ ℂ) 2 (productMeasure 10 (mu o))

/-- A locally constant field of operators on `X`. -/
abbrev Fld (o : Off) (κ : Type) : Type := LocallyConstant (X o) (HSum κ ℂ →L[ℂ] HSum κ ℂ)

theorem bddFld (F : Fld o κ) :
    BddFld (productMeasure 10 (mu o)) fun q : X o × G => F q.1 := by
  obtain ⟨C, hC⟩ := (F.range_finite.image norm).bddAbove
  exact ⟨(F.continuous.aestronglyMeasurable (μ := mu o)).comp_quasiMeasurePreserving
    Measure.quasiMeasurePreserving_fst, max C 0, le_max_right _ _,
    fun q => (hC ⟨_, ⟨q.1, rfl⟩, rfl⟩).trans (le_max_left _ _)⟩

/-- `(elem k F ξ)(q) = F q.1 (ξ (back k q))`. -/
def elem (k : G) (F : Fld o κ) : VX o κ →L[ℂ] VX o κ :=
  fldOp (bddFld F) * vcomp (measurePreserving_back k)

theorem coeFn_elem (k : G) (F : Fld o κ) (ξ : VX o κ) :
    (elem k F ξ : X o × G → HSum κ ℂ) =ᵐ[productMeasure 10 (mu o)]
      fun q => F q.1 (ξ (back k q)) := by
  filter_upwards [coeFn_fldOp (bddFld F) (vcomp (measurePreserving_back k) ξ),
    coeFn_vcomp (measurePreserving_back k) ξ] with q h1 h2
  rw [elem, mul_ap, h1, h2]

/-- The adjoint field. -/
def adjFld (k : G) (F : Fld o κ) : Fld o κ :=
  ⟨fun x => star (F (k +ᵥ x)), (F.isLocallyConstant.comp star).comp_continuous
    (continuous_const_vadd k)⟩

theorem star_elem (k : G) (F : Fld o κ) : star (elem k F) = elem (-k) (adjFld k F) := by
  refine star_eq_of_inner fun x y => ?_
  rw [vinner_congr_left (coeFn_elem _ _ x), vinner_congr_right x (coeFn_elem _ _ y),
    ← (measurePreserving_back (μ := mu o) k).integral_comp' (f := backEquiv (mu o) k)]
  congr 1; funext q
  change ⟪star (F (k +ᵥ ((-k) +ᵥ q.1))) (x (back (-k) (back k q))), y (back k q)⟫_ℂ = _
  rw [vadd_vadd, add_neg_cancel, zero_vadd, back_back, add_neg_cancel, back_zero,
    inner_star_left]

open Classical in
/-- The indicator of a fibre of `F`. -/
def fibInd (F : Fld o κ) (B : HSum κ ℂ →L[ℂ] HSum κ ℂ) : C(X o, ℂ) :=
  ⟨fun x => if F x = B then 1 else 0, (F.isLocallyConstant.comp fun C =>
    if C = B then (1 : ℂ) else 0).continuous⟩

theorem fibInd_apply [DecidableEq (HSum κ ℂ →L[ℂ] HSum κ ℂ)] (F : Fld o κ) (B) (x : X o) :
    fibInd F B x = if F x = B then 1 else 0 := by
  simp only [fibInd, ContinuousMap.coe_mk]; congr

theorem elem_tens (k : G) (F : Fld o κ) (j : κ) :
    elem k F ∘L tens _ (incl j (1 : ℂ)) = ∑ B ∈ F.range_finite.toFinset,
      tens _ (B (incl j 1)) ∘L mono (mu o) k (fibInd F B) := by
  classical
  ext1 x
  apply Lp.ext
  simp only [comp_apply, sum_apply]
  have h1 := (eventually_all_finset F.range_finite.toFinset).2 fun B _ =>
    (coeFn_tens (B (incl j 1)) (mono (mu o) k (fibInd F B) x)).and
      (coeFn_mono k (fibInd F B) x)
  filter_upwards [coeFn_elem k F (tens _ (incl j (1 : ℂ)) x),
    ae_back k (coeFn_tens (incl j (1 : ℂ)) x), Lp.coeFn_fun_finsetSum
      F.range_finite.toFinset fun B => tens _ (B (incl j 1)) (mono (mu o) k (fibInd F B) x),
    h1] with q e1 e2 e3 e4
  rw [e1, e2, e3, map_smul, Finset.sum_eq_single_of_mem (F q.1)
    (F.range_finite.mem_toFinset.2 ⟨q.1, rfl⟩)]
  · rw [(e4 _ (F.range_finite.mem_toFinset.2 ⟨q.1, rfl⟩)).1,
      (e4 _ (F.range_finite.mem_toFinset.2 ⟨q.1, rfl⟩)).2, fibInd_apply, ite_eq_left rfl,
      one_mul]
  · intro B hB hne
    rw [(e4 B hB).1, (e4 B hB).2, fibInd_apply, ite_eq_right (Ne.symm hne), zero_mul,
      zero_smul]

/-! ### Coordinates -/

variable (o) in
/-- The site stored in cell `m` at `(r, g)`. -/
def siteOf (m : Idx) (r : Pl) (g : G) : Lam :=
  lift (-m - cell o (r - proj (gLam g))) - gLam g

@[simp] theorem gpart_siteOf (m : Idx) (r : Pl) (g : G) : gpart (siteOf o m r g) = -g := by
  simp [siteOf]

theorem fib_siteOf (m : Idx) (r : Pl) (g : G) :
    r + vec m + proj (siteOf o m r g) = red o (r - proj (gLam g)) := by
  rw [siteOf, proj_sub, red]
  change _ + (vec _ - _) = _
  rw [vec_sub, vec_neg]; abel

theorem siteOf_sub (m : Idx) (r : Pl) (g : G) :
    red o (r - proj (gLam g)) - proj (siteOf o m r g) = r + vec m := by
  rw [← fib_siteOf m, add_sub_cancel_right]

theorem siteOf_eq {P : Pl} (hP : P ∈ dom o) (l : Lam) :
    siteOf o (cell o (P - proj l)) (red o (P - proj l)) (-gpart l) = l := by
  refine lam_ext ?_ (by simp)
  have e : red o (P - proj l) - proj (gLam (-gpart l)) =
      P + vec (-cell o (P - proj l) - ipart l) := by
    have : proj l = vec (ipart l) + proj (gLam (gpart l)) := by
      conv_lhs => rw [← lift_add_gLam l]
      rw [proj_add]; rfl
    rw [red, vec_sub, vec_neg, gLam_neg, proj_neg]
    nth_rewrite 1 [this]
    abel
  have h0 : cell o P = 0 := hP
  simp only [siteOf, e, ipart_sub, ipart_lift, ipart_gLam, sub_zero, cell_add_vec, h0]
  abel

/-- The source of a step by `h`. -/
theorem step_cell (P : Pl) (l h : Lam) :
    cell o (P - proj (l + h)) =
      cell o (red o (P - proj l) + proj (-h)) + cell o (P - proj l) := by
  rw [← cell_add_vec, add_right_comm, red_add_vec_cell, proj_add, proj_neg]
  congr 1; abel

theorem step_red (P : Pl) (l h : Lam) :
    red o (P - proj (l + h)) = red o (red o (P - proj l) + proj (-h)) := by
  rw [red_red_add, proj_add, proj_neg]; congr 1; abel

theorem back_step (P : Pl) (h : Lam) (g : G) :
    back (gpart h) (pt o P, g) = (pt o (red o (P + proj (-h))), g - gpart h) := by
  rw [back]
  congr 1
  rw [← gpart_neg, ← move_eq_vadd, move_pt, pt_red]

/-! ### Slices -/

/-- The big space. -/
abbrev Big (o : Off) (τ κ : Type) : Type := NestH 10 (mu o) (τ × Idx) κ

/-- The frame on the big space. -/
abbrev bigFrame (o : Off) (τ κ : Type) [Countable κ] :
    Frame 10 (mu o) ((τ × Idx) × κ) (Big o τ κ) := nestFrame 10 (mu o) (τ × Idx) κ

variable {τ : Type}

/-- The slice of `ξ` over `P`. -/
def slc (ξ : Big o τ κ) (P : Pl) (a : τ × Lam) : HSum κ ℂ :=
  ξ (a.1, cell o (P - proj a.2)) (pt o (red o (P - proj a.2)), -gpart a.2)

theorem slc_siteOf (ξ : Big o τ κ) {r : Pl} (hr : r ∈ dom o) (t : τ) (m : Idx) (g : G) :
    slc ξ (red o (r - proj (gLam g))) (t, siteOf o m r g) = ξ (t, m) (pt o r, g) := by
  simp only [slc, siteOf_sub, add_vec_mem_dom hr, red_add_vec_of_mem m hr, gpart_siteOf, neg_neg]

/-- A property holding almost everywhere on `X × ℤ¹⁰` holds at every site of almost every
slice. -/
theorem ae_slc {Q : X o × G → Prop} (h : ∀ᵐ q ∂productMeasure 10 (mu o), Q q) :
    ∀ᵐ P ∂volume.restrict (dom o), ∀ l : Lam,
      Q (pt o (red o (P - proj l)), -gpart l) := by
  refine ae_all_iff.2 fun l => ?_
  have := (measurePreserving_red_add o (-proj l)).quasiMeasurePreserving.ae
    (ae_sliceX h (-gpart l))
  simpa only [sub_eq_add_neg] using this

theorem ae_slc_all {ι : Type*} [Countable ι] {Q : ι → X o × G → Prop}
    (h : ∀ i, ∀ᵐ q ∂productMeasure 10 (mu o), Q i q) :
    ∀ᵐ P ∂volume.restrict (dom o), ∀ i (l : Lam),
      Q i (pt o (red o (P - proj l)), -gpart l) :=
  ae_all_iff.2 fun i => ae_slc (h i)

theorem ae_of_slc {Q : Idx → X o × G → Prop}
    (h : ∀ᵐ P ∂volume.restrict (dom o), ∀ l : Lam,
      Q (cell o (P - proj l)) (pt o (red o (P - proj l)), -gpart l)) (m : Idx) (g : G) :
    ∀ᵐ r ∂volume.restrict (dom o), Q m (pt o r, g) := by
  filter_upwards [(measurePreserving_red_add o (-proj (gLam g))).quasiMeasurePreserving.ae h,
    ae_restrict_mem (measurableSet_dom o)] with r hr hmem
  rw [← sub_eq_add_neg] at hr
  have := hr (siteOf o m r g)
  simpa only [siteOf_sub, add_vec_mem_dom hmem, red_add_vec_of_mem m hmem, gpart_siteOf,
    neg_neg]
    using this

theorem big_ext {ξ η : Big o τ κ}
    (h : ∀ᵐ P ∂volume.restrict (dom o), slc ξ P = slc η P) : ξ = η := by
  refine hsum_ext fun ⟨t, m⟩ => Lp.ext (ae_of_sliceX fun g => ?_)
  exact ae_of_slc (Q := fun m q => ξ (t, m) q = η (t, m) q)
    (h.mono fun P hP l => congrFun hP (t, l)) m g

variable [Countable τ]

theorem slc_add (ξ η : Big o τ κ) :
    ∀ᵐ P ∂volume.restrict (dom o), slc (ξ + η) P = slc ξ P + slc η P := by
  filter_upwards [ae_slc_all (ι := τ × Idx) fun a => Lp.coeFn_add (ξ a) (η a)] with P hP
  funext a; exact hP (a.1, _) a.2

theorem slc_sub (ξ η : Big o τ κ) :
    ∀ᵐ P ∂volume.restrict (dom o), slc (ξ - η) P = slc ξ P - slc η P := by
  filter_upwards [ae_slc_all (ι := τ × Idx) fun a => Lp.coeFn_sub (ξ a) (η a)] with P hP
  funext a; exact hP (a.1, _) a.2

theorem slc_neg (ξ : Big o τ κ) :
    ∀ᵐ P ∂volume.restrict (dom o), slc (-ξ) P = -slc ξ P := by
  filter_upwards [ae_slc_all (ι := τ × Idx) fun a => Lp.coeFn_neg (ξ a)] with P hP
  funext a; exact hP (a.1, _) a.2

theorem slc_smul (c : ℂ) (ξ : Big o τ κ) :
    ∀ᵐ P ∂volume.restrict (dom o), slc (c • ξ) P = c • slc ξ P := by
  filter_upwards [ae_slc_all (ι := τ × Idx) fun a => Lp.coeFn_smul c (ξ a)] with P hP
  funext a; exact hP (a.1, _) a.2

theorem slc_zero : ∀ᵐ P ∂volume.restrict (dom o), slc (0 : Big o τ κ) P = 0 := by
  filter_upwards [ae_slc (Lp.coeFn_zero (HSum κ ℂ) 2 (productMeasure 10 (mu o)))] with P hP
  funext a; exact hP a.2

theorem slc_sum {ι : Type*} (s : Finset ι) (ξ : ι → Big o τ κ) :
    ∀ᵐ P ∂volume.restrict (dom o), slc (∑ i ∈ s, ξ i) P = ∑ i ∈ s, slc (ξ i) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using slc_zero
  | insert i s hi ih =>
    filter_upwards [ih, slc_add (ξ i) (∑ i ∈ s, ξ i)] with P h1 h2
    rw [Finset.sum_insert hi, Finset.sum_insert hi, h2, h1]

/-- A family of maps on slices. -/
abbrev Fam (τ κ : Type) : Type := Pl → (τ × Lam → HSum κ ℂ) → τ × Lam → HSum κ ℂ

/-- `T` acts on almost every slice by `F`. -/
def Acts (F : Fam τ κ) (T : Big o τ κ →L[ℂ] Big o τ κ) : Prop :=
  ∀ ξ, ∀ᵐ P ∂volume.restrict (dom o), slc (T ξ) P = F P (slc ξ P)

namespace Acts

variable {F F' : Fam τ κ} {S T : Big o τ κ →L[ℂ] Big o τ κ}

theorem unique (hS : Acts F S) (hT : Acts F T) : S = T := by
  ext1 ξ
  refine big_ext ?_
  filter_upwards [hS ξ, hT ξ] with P h1 h2
  rw [h1, h2]

theorem congr (h : Acts F T) (e : ∀ P ∈ dom o, ∀ x, F P x = F' P x) : Acts F' T := fun ξ => by
  filter_upwards [h ξ, ae_restrict_mem (measurableSet_dom o)] with P h1 hP
  rw [h1, e P hP]

theorem mul (hS : Acts F S) (hT : Acts F' T) : Acts (fun P x => F P (F' P x)) (S * T) :=
  fun ξ => by
    filter_upwards [hS (T ξ), hT ξ] with P h1 h2
    rw [mul_ap, h1, h2]

theorem add (hS : Acts F S) (hT : Acts F' T) : Acts (fun P x => F P x + F' P x) (S + T) :=
  fun ξ => by
    filter_upwards [hS ξ, hT ξ, slc_add (S ξ) (T ξ)] with P h1 h2 h3
    rw [add_apply, h3, h1, h2]

theorem sub (hS : Acts F S) (hT : Acts F' T) : Acts (fun P x => F P x - F' P x) (S - T) :=
  fun ξ => by
    filter_upwards [hS ξ, hT ξ, slc_sub (S ξ) (T ξ)] with P h1 h2 h3
    rw [sub_apply, h3, h1, h2]

theorem neg (hS : Acts F S) : Acts (fun P x => -F P x) (-S) := fun ξ => by
  filter_upwards [hS ξ, slc_neg (S ξ)] with P h1 h2
  rw [neg_apply, h2, h1]

theorem smul (c : ℂ) (hS : Acts F S) : Acts (fun P x => c • F P x) (c • S) := fun ξ => by
  filter_upwards [hS ξ, slc_smul c (S ξ)] with P h1 h2
  rw [smul_apply, h2, h1]

theorem zero : Acts (fun _ _ => 0) (0 : Big o τ κ →L[ℂ] Big o τ κ) := fun _ => slc_zero

theorem one : Acts (fun _ x => x) (1 : Big o τ κ →L[ℂ] Big o τ κ) :=
  fun _ => .of_forall fun _ => rfl

theorem sum {ι : Type*} (s : Finset ι) {F : ι → Fam τ κ}
    {T : ι → Big o τ κ →L[ℂ] Big o τ κ} (h : ∀ i ∈ s, Acts (F i) (T i)) :
    Acts (fun P x => ∑ i ∈ s, F i P x) (∑ i ∈ s, T i) := fun ξ => by
  filter_upwards [slc_sum s fun i => T i ξ, (eventually_all_finset s).2 fun i hi => h i hi ξ]
    with P h1 h2
  rw [sum_apply, h1]
  exact Finset.sum_congr rfl h2

end Acts

/-! ### Terms -/

/-- A term: target type, source type, offset, target cell, cell step. -/
abbrev Term (τ : Type) : Type := (τ × τ) × Lam × Idx × Idx

namespace Term

variable (z : Term τ)

def tgt : τ × Idx := (z.1.1, z.2.2.1)
def src : τ × Idx := (z.1.2, z.2.2.2 + z.2.2.1)
def off : Lam := z.2.1

/-- The inverse term. -/
def inv : Term τ := ((z.1.2, z.1.1), -z.2.1, z.2.2.2 + z.2.2.1, -z.2.2.2)

end Term

namespace Ker

variable [Fintype τ] (K : Ker o τ (HSum κ ℂ))

/-- The relative entry. -/
def rel (t t' : τ) (h : Lam) (q : Pl) : HSum κ ℂ →L[ℂ] HSum κ ℂ := K.k q (t, 0) (t', h)

theorem k_eq_rel (p : Pl) (a b : τ × Lam) :
    K.k p a b = K.rel a.1 b.1 (b.2 - a.2) (p - proj a.2) := K.k_rel p a b

open Classical in
/-- The coefficient of a term. -/
def tcoef (z : Term τ) (r : Pl) : HSum κ ℂ →L[ℂ] HSum κ ℂ :=
  if cell o (r + proj (-z.2.1)) = z.2.2.2 then K.rel z.1.1 z.1.2 z.2.1 (r + vec z.2.2.1)
  else 0

theorem dep_tcoef (z : Term τ) : ∃ L, DependsOn o L (K.tcoef z) := by
  obtain ⟨L, hL⟩ := (K.lcl (z.1.1, 0) (z.1.2, z.2.1)).shift' (lift z.2.2.1)
  refine ⟨shiftLines (-z.2.1) ∪ L, fun p hp q hq e => ?_⟩
  have h1 : cell o (p + proj (-z.2.1)) = cell o (q + proj (-z.2.1)) :=
    dependsOn_shift _ p hp q hq fun l hl => e l (Finset.mem_union_left _ hl)
  have h2 : K.rel z.1.1 z.1.2 z.2.1 (p + vec z.2.2.1) =
      K.rel z.1.1 z.1.2 z.2.1 (q + vec z.2.2.1) :=
    hL _ _ fun l hl => e l (Finset.mem_union_right _ hl)
  simp only [tcoef, h1, h2]

/-- The field of a term. -/
def tfld (z : Term τ) : Fld o κ :=
  ⟨ext' (K.dep_tcoef z).choose (K.tcoef z), isLocallyConstant_ext' (K.dep_tcoef z).choose_spec⟩

theorem tfld_pt (z : Term τ) {r : Pl} (hr : r ∈ dom o) : K.tfld z (pt o r) = K.tcoef z r :=
  ext'_pt (K.dep_tcoef z).choose_spec hr

/-- The operator of a term. -/
def top (z : Term τ) : Big o τ κ →L[ℂ] Big o τ κ :=
  slot z.tgt z.src (elem (gpart z.2.1) (K.tfld z))

open Classical in
/-- The action of a term. -/
def tact (z : Term τ) : Fam τ κ := fun P x a =>
  if a.1 = z.1.1 ∧ cell o (P - proj a.2) = z.2.2.1 ∧
      cell o (red o (P - proj a.2) + proj (-z.2.1)) = z.2.2.2 then
    K.k P a (z.1.2, a.2 + z.2.1) (x (z.1.2, a.2 + z.2.1))
  else 0

theorem acts_top (z : Term τ) : Acts (K.tact z) (K.top z) := fun ξ => by
  classical
  filter_upwards [ae_slc (coeFn_elem (gpart z.2.1) (K.tfld z) (ξ z.src)),
    ae_slc (Lp.coeFn_zero (HSum κ ℂ) 2 (productMeasure 10 (mu o)))] with P h1 h0
  funext ⟨t, l⟩
  simp only [top, slot_apply, tact]
  by_cases ht : (t, cell o (P - proj l)) = z.tgt
  · obtain ⟨rfl, hm⟩ := Prod.mk.inj ht
    have e : slc (incl z.tgt (elem (gpart z.2.1) (K.tfld z) (ξ z.src))) P (z.1.1, l) =
        elem (gpart z.2.1) (K.tfld z) (ξ z.src) (pt o (red o (P - proj l)), -gpart l) := by
      simp only [slc]; rw [ht, incl_apply_self]
    rw [e, h1, tfld_pt _ _ (red_mem _), tcoef]
    by_cases hd : cell o (red o (P - Shared.proj l) + Shared.proj (-z.2.1)) = z.2.2.2
    · rw [ite_eq_left hd, ite_eq_left ⟨rfl, hm, hd⟩, back_step, K.k_eq_rel P]
      simp only [add_sub_cancel_left, ← hm, red_add_vec_cell, slc, step_cell, step_red, hd,
        gpart_add, Term.src, neg_add, ← sub_eq_add_neg]
    · rw [ite_eq_right hd, ite_eq_right fun h => hd h.2.2]; rfl
  · rw [ite_eq_right fun h => ht (Prod.ext h.1 h.2.1)]
    simp only [slc]
    rw [incl_apply_ne ht]
    exact h0 l

/-- The cells meeting the support of `K`. -/
def cells : Finset Idx :=
  Finset.univ.biUnion fun t : τ => ((tiles o).fin (K.bnd t).choose).choose

theorem mem_cells {t t' : τ} {h : Lam} {q : Pl} (hq : K.rel t t' h q ≠ 0) :
    cell o q ∈ K.cells :=
  Finset.mem_biUnion.2 ⟨t, Finset.mem_univ _,
    ((tiles o).fin (K.bnd t).choose).choose_spec q
      ((K.bnd t).choose_spec q ⟨_, hq⟩).1 ((K.bnd t).choose_spec q ⟨_, hq⟩).2⟩

/-- All terms of `K`. -/
def terms : Finset (Term τ) :=
  Finset.univ ×ˢ K.offs.biUnion fun h =>
    ({h} : Finset Lam) ×ˢ K.cells ×ˢ window (proj (-h))

theorem mem_terms {z : Term τ} :
    z ∈ K.terms ↔ z.2.1 ∈ K.offs ∧ z.2.2.1 ∈ K.cells ∧ z.2.2.2 ∈ window (proj (-z.2.1)) := by
  obtain ⟨⟨t, t'⟩, h, m, d⟩ := z
  simp [terms]

/-- The realization of `K` on the big space. -/
def op : Big o τ κ →L[ℂ] Big o τ κ := ∑ z ∈ K.terms, K.top z

theorem sum_tact (P : Pl) (x : τ × Lam → HSum κ ℂ) :
    ∑ z ∈ K.terms, K.tact z P x = K.act P x := by
  classical
  funext ⟨t, l⟩
  rw [Finset.sum_apply]
  set m := cell o (P - proj l) with hm
  let f : τ × Lam → Term τ := fun z =>
    ((t, z.1), z.2, m, cell o (red o (P - proj l) + proj (-z.2)))
  have hinj : Set.InjOn f (Finset.univ ×ˢ K.offs : Finset (τ × Lam)) := by
    rintro ⟨a, b⟩ _ ⟨c, d⟩ _ e
    simp only [f, Prod.mk.injEq] at e
    rw [e.1.2, e.2.1]
  have hz : ∀ z ∈ K.terms, z ∉ (Finset.univ ×ˢ K.offs).image f → K.tact z P x (t, l) = 0 := by
    rintro ⟨⟨t₁, t₂⟩, h, m', d⟩ hzt hzn
    refine ite_eq_right ?_
    rintro ⟨rfl, rfl, hd⟩
    exact hzn (Finset.mem_image.2 ⟨(t₂, h), Finset.mem_product.2
      ⟨Finset.mem_univ _, (K.mem_terms.1 hzt).1⟩, by simp only [f]; rw [hd]⟩)
  have hval : ∀ z : τ × Lam, K.tact (f z) P x (t, l) = K.k P (t, l) (z.1, l + z.2)
      (x (z.1, l + z.2)) := fun z => ite_eq_left ⟨rfl, rfl, rfl⟩
  have hact : K.act P x (t, l) = ∑ z ∈ (Finset.univ ×ˢ K.offs : Finset (τ × Lam)),
      K.tact (f z) P x (t, l) := by
    simp only [hval]
    rw [act_eq_sum K P x (t, l) ((Finset.univ ×ˢ K.offs).image fun z : τ × Lam =>
      (z.1, l + z.2)) fun b hb => Finset.mem_image.2 ⟨(b.1, b.2 - l),
        Finset.mem_product.2 ⟨Finset.mem_univ _, K.mem_offs hb⟩, by simp⟩,
      Finset.sum_image]
    rintro ⟨a, b⟩ _ ⟨c, d⟩ _ e
    simpa using e
  rw [hact, ← Finset.sum_image (f := fun z => K.tact z P x (t, l)) hinj]
  by_cases hc : m ∈ K.cells
  · refine (Finset.sum_subset (fun z hz => ?_) hz).symm
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
    exact K.mem_terms.2 ⟨(Finset.mem_product.1 hw).2, hc, cell_add_mem_window o (red_mem _) _⟩
  · rw [Finset.sum_eq_zero fun z hzt => hz z hzt fun hzn => ?_,
      Finset.sum_eq_zero fun z hzn => ?_]
    · obtain ⟨w, _, rfl⟩ := Finset.mem_image.1 hzn
      rw [hval, K.k_eq_rel P, not_not.1 fun h => hc (K.mem_cells h)]; rfl
    · obtain ⟨w, _, rfl⟩ := Finset.mem_image.1 hzn
      exact hc (K.mem_terms.1 hzt).2.1

theorem acts : Acts K.act K.op :=
  (Acts.sum _ fun z _ => K.acts_top z).congr fun P _ x => K.sum_tact P x

/-! #### The adjoint -/

theorem rel_star (t t' : τ) (h : Lam) (q : Pl) :
    (star K).rel t' t (-h) (q - proj h) = star (K.rel t t' h q) := by
  rw [rel, star_k, ← K.equi _ _ _ h]
  simp [sh, rel]

theorem tcoef_inv (z : Term τ) (r : Pl) :
    (star K).tcoef z.inv (red o (r + proj (-z.2.1))) = star (K.tcoef z r) ∨ r ∉ dom o := by
  by_cases hr : r ∈ dom o
  swap; · exact .inr hr
  left
  obtain ⟨⟨t, t'⟩, h, m, d⟩ := z
  simp only [tcoef, Term.inv, neg_neg]
  have e1 : red o (r + proj (-h)) + proj h = r - vec (cell o (r + proj (-h))) := by
    rw [red, proj_neg]; abel
  have e0 : cell o r = 0 := hr
  rw [e1, cell_sub_vec, e0, zero_sub]
  simp only [neg_inj]
  split_ifs with hd
  · subst hd
    rw [vec_add, ← add_assoc, red_add_vec_cell, proj_neg, ← sub_eq_add_neg, sub_add_eq_add_sub,
      rel_star]
  · exact (star_zero (HSum κ ℂ →L[ℂ] HSum κ ℂ)).symm

theorem star_top (z : Term τ) : star (K.top z) = (star K).top z.inv := by
  have e1 : z.inv.tgt = z.src := rfl
  have e2 : z.inv.src = z.tgt := by simp [Term.inv, Term.src, Term.tgt]
  rw [top, top, star_slot, star_elem, e1, e2]
  congr 2
  · simp [Term.inv]
  · ext1 x
    have hc : Continuous fun x => adjFld (gpart z.2.1) (K.tfld z) x :=
      (adjFld _ _).continuous
    refine congrFun (X_funext hc ((star K).tfld z.inv).continuous fun r hr => ?_) x
    have hs : red o (r + proj z.2.1) ∈ dom o := red_mem _
    have e : red o (red o (r + proj z.2.1) + proj (-z.2.1)) = r := by
      rw [red_red_add, proj_neg, add_neg_cancel_right, red_of_mem hr]
    change star (K.tfld z (gpart z.2.1 +ᵥ pt o r)) = _
    rw [← move_eq_vadd, move_pt, ← pt_red, tfld_pt _ _ hs,
      tfld_pt _ _ hr]
    have := (K.tcoef_inv z _).resolve_right (not_not.2 hs)
    rw [e] at this
    exact this.symm


theorem sum_tact_inv (P : Pl) (x : τ × Lam → HSum κ ℂ) :
    ∑ z ∈ K.terms, (star K).tact z.inv P x = (star K).act P x := by
  classical
  funext ⟨t, l⟩
  rw [Finset.sum_apply]
  set m := cell o (P - Shared.proj l) with hm
  let f : τ × Lam → Term τ := fun z =>
    ((z.1, t), -z.2, cell o (red o (P - Shared.proj l) + Shared.proj (-z.2)) + m,
      -cell o (red o (P - Shared.proj l) + Shared.proj (-z.2)))
  have hf : ∀ z, (f z).inv =
      ((t, z.1), z.2, m, cell o (red o (P - Shared.proj l) + Shared.proj (-z.2))) := fun z => by
    simp [f, Term.inv]
  let s : Finset (τ × Lam) := Finset.univ ×ˢ K.offs.image (- ·)
  have hs : ∀ z : τ × Lam, z ∈ s ↔ -z.2 ∈ K.offs := fun z => by
    simp only [s, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun ⟨h, hh, e⟩ => by rwa [← e, neg_neg], fun h => ⟨_, h, neg_neg _⟩⟩
  have hinj : Set.InjOn f s := by
    rintro ⟨a, b⟩ _ ⟨c, d⟩ _ e
    simp only [f, Prod.mk.injEq, neg_inj] at e
    rw [e.1.1, e.2.1]
  have hval : ∀ z : τ × Lam, (star K).tact (f z).inv P x (t, l) =
      (star K).k P (t, l) (z.1, l + z.2) (x (z.1, l + z.2)) := fun z => by
    rw [hf]; exact ite_eq_left ⟨rfl, rfl, rfl⟩
  have hact : (star K).act P x (t, l) = ∑ z ∈ s, (star K).tact (f z).inv P x (t, l) := by
    simp only [hval]
    rw [act_eq_sum _ P x (t, l) (s.image fun z : τ × Lam => (z.1, l + z.2)) fun b hb =>
        Finset.mem_image.2 ⟨(b.1, b.2 - l), (hs _).2 (by
          rw [neg_sub]; exact K.mem_offs (p := P) (a := b) (b := (t, l)) fun e =>
            hb (by rw [star_k, e, star_zero])), by simp⟩,
      Finset.sum_image]
    rintro ⟨a, b⟩ _ ⟨c, d⟩ _ e
    simpa using e
  rw [hact, ← Finset.sum_image (f := fun z => (star K).tact z.inv P x (t, l)) hinj]
  have h1 : ∑ z ∈ K.terms, (star K).tact z.inv P x (t, l) =
      ∑ z ∈ K.terms ∪ s.image f, (star K).tact z.inv P x (t, l) := by
    refine Finset.sum_subset Finset.subset_union_left fun z hz hzn => ?_
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 (Finset.mem_union.1 hz |>.resolve_left hzn)
    rw [hval]
    by_contra hne
    have hk : K.k P (w.1, l + w.2) (t, l) ≠ 0 := fun e => hne (by
      rw [star_k, e, star_zero]; rfl)
    rw [K.k_eq_rel] at hk
    have hc := K.mem_cells hk
    rw [step_cell] at hc
    refine hzn (K.mem_terms.2 ⟨(hs w).1 hw, hc, ?_⟩)
    change -cell o (red o (P - Shared.proj l) + Shared.proj (-w.2)) ∈ window (Shared.proj (- -w.2))
    rw [neg_neg]
    set r := red o (P - Shared.proj l)
    have := cell_add_mem_window o (red_mem (o := o) (r + Shared.proj (-w.2))) (Shared.proj w.2)
    have e1 : red o (r + Shared.proj (-w.2)) + Shared.proj w.2 =
        r - vec (cell o (r + Shared.proj (-w.2))) := by
      rw [red, proj_neg]; abel
    have e0 : cell o r = 0 := red_mem _
    rwa [e1, cell_sub_vec, e0, zero_sub] at this
  rw [h1]
  refine (Finset.sum_subset Finset.subset_union_right fun z _ hzn => ?_).symm
  have hz := (Finset.mem_union.1 ‹_›).resolve_right hzn
  obtain ⟨⟨t₂, t₁⟩, h, m', d⟩ := z
  refine ite_eq_right ?_
  rintro ⟨h1, h2, h3⟩
  change t = t₁ at h1
  change m = d + m' at h2
  change cell o (red o (P - Shared.proj l) + Shared.proj (- -h)) = -d at h3
  subst h1
  refine hzn (Finset.mem_image.2 ⟨(t₂, -h), (hs _).2 ?_, ?_⟩)
  · change - -h ∈ _
    rw [neg_neg]
    exact (K.mem_terms.1 hz).1
  · rw [neg_neg] at h3
    simp only [f, h3, neg_neg, h2]
    congr 3
    abel

/-! #### Homomorphism laws -/

theorem op_eq {K L : Ker o τ (HSum κ ℂ)} (h : ∀ p x, K.act p x = L.act p x) : K.op = L.op :=
  (K.acts.congr fun p _ x => h p x).unique L.acts

@[simp] theorem op_star : (star K).op = star K.op := by
  have : star K.op = ∑ z ∈ K.terms, (star K).top z.inv := by
    rw [op, star_eq_adjoint, map_sum]
    exact Finset.sum_congr rfl fun z _ => K.star_top z
  rw [this]
  have hA : Acts (star K).act (∑ z ∈ K.terms, (star K).top z.inv) :=
    (Acts.sum K.terms (F := fun z => (star K).tact z.inv) fun z _ =>
      (star K).acts_top z.inv).congr fun P _ x => K.sum_tact_inv P x
  exact (star K).acts.unique hA

@[simp] theorem op_zero : (0 : Ker o τ (HSum κ ℂ)).op = 0 :=
  ((acts 0).congr fun p _ x => act_zero' p x).unique Acts.zero

@[simp] theorem op_add (L : Ker o τ (HSum κ ℂ)) : (K + L).op = K.op + L.op :=
  (acts _).unique ((K.acts.add L.acts).congr fun p _ x => (act_add' K L p x).symm)

@[simp] theorem op_sub (L : Ker o τ (HSum κ ℂ)) : (K - L).op = K.op - L.op :=
  (acts _).unique ((K.acts.sub L.acts).congr fun p _ x => (act_sub' K L p x).symm)

@[simp] theorem op_neg : (-K).op = -K.op :=
  (acts _).unique (K.acts.neg.congr fun p _ x => (act_neg K p x).symm)

@[simp] theorem op_smul (c : ℂ) : (c • K).op = c • K.op :=
  (acts _).unique ((K.acts.smul c).congr fun p _ x => (act_smul' c K p x).symm)

@[simp] theorem op_mul (L : Ker o τ (HSum κ ℂ)) : (K * L).op = K.op * L.op :=
  (acts _).unique ((K.acts.mul L.acts).congr fun p _ x => (act_mul K L p x).symm)

@[simp] theorem op_sum {ι : Type*} (s : Finset ι) (L : ι → Ker o τ (HSum κ ℂ)) :
    (sum s L).op = ∑ i ∈ s, (L i).op :=
  (acts _).unique ((Acts.sum s fun i _ => (L i).acts).congr fun p _ x =>
    (act_sum s L p x).symm)

/-! #### Membership in the multiplier algebra -/

variable [Countable κ]

theorem top_mul_cut (z : Term τ) (b : (τ × Idx) × κ) :
    K.top z * (bigFrame o τ κ).cut {b} ∈ (bigFrame o τ κ).Loc :=
  slot_mul_cut_mem_loc (fun j => ⟨_, _, _, _, fun _ => mono_mem _ _, elem_tens _ _ j⟩) b

theorem op_mul_cut (b : (τ × Idx) × κ) :
    K.op * (bigFrame o τ κ).cut {b} ∈ (bigFrame o τ κ).Loc := by
  rw [op, Finset.sum_mul]
  exact Frame.sum_mem_loc _ fun z _ => K.top_mul_cut z b

theorem op_mem_mult : K.op ∈ (bigFrame o τ κ).Mult :=
  nest_mem_mult K.op_mul_cut fun b => by rw [← op_star]; exact (star K).op_mul_cut b

/-! #### Conjugation -/

/-- Entrywise complex conjugation. -/
def cj : Ker o τ (HSum κ ℂ) := K.mapE (kConj κ).op (kConj κ).op_zero

omit [Countable κ] in
theorem slc_conj (ξ : Big o τ κ) : ∀ᵐ P ∂volume.restrict (dom o),
    slc (((vConj (kConj κ)).pi (τ × Idx)).toFun ξ) P = fun a => (kConj κ).toFun (slc ξ P a) := by
  filter_upwards [ae_slc_all (ι := τ × Idx) fun a => coeFn_vConj (kConj κ) (ξ a)] with P hP
  funext a; exact hP (a.1, _) a.2

theorem op_cj : K.cj.op = (nestConj 10 (mu o) (τ × Idx) κ).op K.op := by
  refine K.cj.acts.unique fun ξ => ?_
  set c : AntiInv (Big o τ κ) := (vConj (kConj κ)).pi (τ × Idx)
  filter_upwards [slc_conj ξ, K.acts (c.toFun ξ), slc_conj (K.op (c.toFun ξ))] with P h1 h2 h3
  change slc (c.toFun (K.op (c.toFun ξ))) P = _
  rw [h3, h2, h1]
  funext a
  rw [cj, act_mapE, act, map_sum]
  rfl

/-- All entries are real. -/
def IsReal : Prop := ∀ p a b, (kConj κ).op (K.k p a b) = K.k p a b

theorem conj_op (h : K.IsReal) : (nestConj 10 (mu o) (τ × Idx) κ).op K.op = K.op := by
  rw [← op_cj]; congr 1; exact ext h

/-! #### Trace -/

theorem slc_ev [DecidableEq τ] (t : τ) (m : Idx) (i : κ) :
    ∀ᵐ P ∂volume.restrict (dom o), slc ((bigFrame o τ κ).ev ((t, m), i)) P =
      Pi.single (t, lift (-m)) (incl i 1) := by
  filter_upwards [ae_slc (coeFn_tens (incl i (1 : ℂ)) (traceVec 10 (mu o))),
    ae_slc (o := o) (Q := fun q => traceVec 10 (mu o) q = if q.2 = 0 then 1 else 0)
      isTraceVector_traceVec,
    ae_slc (Lp.coeFn_zero (HSum κ ℂ) 2 (productMeasure 10 (mu o))),
    ae_restrict_mem (measurableSet_dom o)] with P h1 h2 h0 hP
  funext ⟨t', l⟩
  change (incl (t, m) (tens _ (incl i (1 : ℂ)) (traceVec 10 (mu o))) : Big o τ κ)
    (t', cell o (P - Shared.proj l)) (pt o (red o (P - Shared.proj l)), -gpart l) = _
  have hc : ∀ l, gpart l = 0 → (cell o (P - Shared.proj l) = m ↔ l = lift (-m)) := fun l hl => by
    have e : l = lift (ipart l) := by
      conv_lhs => rw [← lift_add_gLam l]
      rw [hl, gLam_zero, add_zero]
    rw [e]
    change cell o (P - vec (ipart l)) = m ↔ _
    rw [cell_sub_vec, show cell o P = 0 from hP, zero_sub, neg_eq_iff_eq_neg]
    exact ⟨fun h => by rw [h], fun h => by simpa using congrArg ipart h⟩
  by_cases e : (t', l) = (t, lift (-m))
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    rw [Pi.single_eq_same, (hc _ (gpart_lift _)).2 rfl, incl_apply_self, h1, h2]
    simp
  · rw [Pi.single_eq_of_ne e]
    by_cases e' : (t', cell o (P - Shared.proj l)) = (t, m)
    · obtain ⟨rfl, hm⟩ := Prod.mk.inj e'
      rw [hm, incl_apply_self, h1, h2]
      have : gpart l ≠ 0 := fun hg => e (by rw [(hc l hg).1 hm])
      simp [this]
    · rw [incl_apply_ne e']; exact h0 l

/-- The diagonal coefficient of `K` at type `t` and coordinate `i`. -/
def dco (t : τ) (i : κ) (q : Pl) : ℂ := K.k q (t, 0) (t, 0) (incl i 1) i

theorem dg_op (t : τ) (m : Idx) (i : κ) :
    (bigFrame o τ κ).dg K.op ((t, m), i) = ∫ p in tile o m, K.dco t i p := by
  classical
  rw [Frame.dg_eq_ctrace, ctrace_eq_integral, Frame.blk]
  change ∫ x, (bigFrame o τ κ).C ((t, m), i) (K.op ((bigFrame o τ κ).ev ((t, m), i))) (x, 0)
    ∂mu o = _
  rw [nestFrame_C]
  set ξ := (bigFrame o τ κ).ev ((t, m), i)
  have hint : Integrable (fun x => coord i (K.op ξ (t, m)) (x, 0)) (mu o) :=
    integrable_slice _ 0
  rw [integral_mu hint.aestronglyMeasurable,
    ← (measurePreserving_tile o m).integral_comp
      (MeasurableEquiv.addRight (vec m)).measurableEmbedding]
  refine integral_congr_ae ?_
  filter_upwards [ae_sliceX (coeFn_coord i (K.op ξ (t, m))) 0, K.acts ξ, slc_ev t m i,
    ae_restrict_mem (measurableSet_dom o)] with P h1 h2 h3 hP
  have e : P - Shared.proj (lift (-m)) = P + vec m := by
    change P - vec (-m) = _; rw [vec_neg, sub_neg_eq_add]
  have := congrFun h2 (t, lift (-m))
  rw [h3, act_single, K.k_rel] at this
  simp only [slc, e, add_vec_mem_dom hP, red_add_vec_of_mem m hP, gpart_lift, neg_zero,
    sub_self] at this
  rw [h1, this, dco]

theorem isCut_dco (t : τ) (i : κ) : IsCut o (K.dco t i) :=
  isCut_mk ((K.lcl (t, 0) (t, 0)).map fun B => B (incl i 1) i)
    ((K.bnd t).mono fun p hp => ⟨(t, 0), fun e => hp (by simp [dco, e])⟩)

/-- Every entry of `K` takes values in the coordinates `F`. -/
def RangeIn (F : Finset κ) : Prop := ∀ p a b v i, i ∉ F → K.k p a b v i = 0

theorem op_mem_tc {F : Finset κ} (h : K.RangeIn F) : K.op ∈ (bigFrame o τ κ).TC := by
  classical
  refine Frame.tc_of_cut (F := ((Finset.univ ×ˢ K.cells) ×ˢ F)) K.op_mem_mult ?_
  ext1 ξ
  rw [mul_ap, ← sub_eq_zero]
  refine (bigFrame o τ κ).eq_zero_of_C rfl ?_
  rintro ⟨⟨t, m⟩, i⟩
  rw [map_sub, sub_eq_zero]
  by_cases hb : ((t, m), i) ∈ ((Finset.univ ×ˢ K.cells) ×ˢ F)
  · exact (bigFrame o τ κ).C_cut_of_mem hb _
  rw [(bigFrame o τ κ).C_cut_of_notMem hb, nestFrame_C]
  symm
  apply Lp.ext
  refine ae_of_sliceX fun g => ?_
  have hz : ∀ᵐ P ∂volume.restrict (dom o), ∀ l : Lam,
      (i ∉ F ∨ cell o (P - Shared.proj l) ∉ K.cells) → slc (K.op ξ) P (t, l) i = 0 := by
    filter_upwards [K.acts ξ] with P hP l hn
    rw [hP]
    rcases hn with hi | hm
    · rw [act, ← evl_apply, map_sum]
      exact Finset.sum_eq_zero fun b _ => h _ _ _ _ _ hi
    · rw [act_eq_sum K P _ _ ∅ fun b hb => ?_]
      · rfl
      · rw [K.k_eq_rel] at hb; exact absurd (K.mem_cells hb) hm
  have hn : i ∉ F ∨ m ∉ K.cells := by
    by_contra hc
    rw [not_or, not_not, not_not] at hc
    exact hb (by simp [hc])
  filter_upwards [ae_of_slc (Q := fun m q => (i ∉ F ∨ m ∉ K.cells) → K.op ξ (t, m) q i = 0)
    hz m g, ae_sliceX (coeFn_coord i (K.op ξ (t, m))) g,
    ae_sliceX (Lp.coeFn_zero ℂ 2 (productMeasure 10 (mu o))) g] with r h1 h2 h3
  rw [h2, h3]; exact h1 hn

/-- The trace of a kernel with values in finitely many coordinates. -/
theorem tr_op {F : Finset κ} (h : K.RangeIn F) :
    (bigFrame o τ κ).tr K.op = ∑ t, ∑ i ∈ F, (∫ p, K.dco t i p).re := by
  classical
  have hz : ∀ t i, i ∉ F → ∀ p, K.dco t i p = 0 := fun t i hi p => h _ _ _ _ _ hi
  have h1 : ∀ t m, HasSum (fun i => (bigFrame o τ κ).dg K.op ((t, m), i))
      (∑ i ∈ F, ∫ p in tile o m, K.dco t i p) := fun t m => by
    simp only [fun i => K.dg_op t m i]
    exact hasSum_sum_of_ne_finset_zero fun i hi => by simp [hz t i hi]
  have h2 : ∀ t, HasSum (fun m => ∑ i ∈ F, ∫ p in tile o m, K.dco t i p)
      (∑ i ∈ F, ∫ p, K.dco t i p) := fun t =>
    hasSum_sum fun i _ => (tiles o).hasSum_integral (K.isCut_dco t i)
  have h3 := (Frame.TC.hasSum (K.op_mem_tc h)).prod_fiberwise fun a => h1 a.1 a.2
  have h4 := h3.prod_fiberwise h2
  rw [← Frame.TC.re_ctr (K.op_mem_tc h), h4.unique (hasSum_fintype _)]
  simp

end Ker

end

end GapLabelling.Oper
end
