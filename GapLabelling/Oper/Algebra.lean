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

public import GapLabelling.Oper.Plane

@[expose] public section

section
/-!
# The algebraic crossed product of the cut plane and its trace

`pmono h f` is the operator `f u_h` on `L²(ℝ²) ⊗ ℓ²(Λ)`. `palg o` is the span of such
operators with `f` a complex cut function, and `ptrace` is its trace.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace GapLabelling.Oper

open MeasureTheory GapLabelling.Shared GapLabelling.Arith Filter Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal ComplexConjugate

noncomputable section

/-! ### Closure properties of cut functions -/

section Cut

variable {o : Off} {A B C : Type} [Zero A] [Zero B] [Zero C] {f : Pl → A} {g : Pl → B}

theorem cut_zero : IsCut o (0 : Pl → A) := ⟨⟨0, by simp⟩, ∅, by simp⟩

theorem cut_map (hf : IsCut o f) (φ : A → B) (hφ : φ 0 = 0) : IsCut o fun p => φ (f p) := by
  obtain ⟨⟨R, hR⟩, L, hL⟩ := hf
  exact ⟨⟨R, fun p hp => hR p fun h => hp (by simp [h, hφ])⟩, L,
    fun p q h => by simp only [hL p q h]⟩

theorem cut_map₂ (hf : IsCut o f) (hg : IsCut o g) (φ : A → B → C) (hφ : φ 0 0 = 0) :
    IsCut o fun p => φ (f p) (g p) := by
  obtain ⟨⟨R, hR⟩, L, hL⟩ := hf
  obtain ⟨⟨R', hR'⟩, L', hL'⟩ := hg
  refine ⟨⟨max R R', fun p hp => ?_⟩, L ∪ L', fun p q h => ?_⟩
  · by_cases h : f p = 0
    · have := hR' p fun h' => hp (by simp [h, h', hφ])
      exact ⟨this.1.trans (le_max_right _ _), this.2.trans (le_max_right _ _)⟩
    · have := hR p h
      exact ⟨this.1.trans (le_max_left _ _), this.2.trans (le_max_left _ _)⟩
  · simp only [hL p q fun l hl => h l (Finset.mem_union_left _ hl),
      hL' p q fun l hl => h l (Finset.mem_union_right _ hl)]

theorem cut_intCast {f : Pl → ℤ} (hf : IsCut o f) : IsCut o fun p => (f p : ℂ) :=
  cut_map hf (fun k : ℤ => (k : ℂ)) (by simp)

theorem cut_add {f g : Pl → ℂ} (hf : IsCut o f) (hg : IsCut o g) : IsCut o (f + g) :=
  cut_map₂ hf hg (· + ·) (add_zero 0)

theorem cut_sub {f g : Pl → ℂ} (hf : IsCut o f) (hg : IsCut o g) : IsCut o (f - g) :=
  cut_map₂ hf hg (· - ·) (sub_zero 0)

theorem cut_mul {f g : Pl → ℂ} (hf : IsCut o f) (hg : IsCut o g) : IsCut o (f * g) :=
  cut_map₂ hf hg (· * ·) (mul_zero 0)

theorem cut_smul {f : Pl → ℂ} (c : ℂ) (hf : IsCut o f) : IsCut o (c • f) :=
  cut_map hf (c • ·) (smul_zero c)

theorem cut_star {f : Pl → ℂ} (hf : IsCut o f) : IsCut o (star f) :=
  cut_map hf star (star_zero ℂ)

theorem cut_sum {κ : Type*} (s : Finset κ) {f : κ → Pl → ℂ} (hf : ∀ i ∈ s, IsCut o (f i)) :
    IsCut o (∑ i ∈ s, f i) :=
  Finset.sum_induction f (IsCut o) (fun _ _ => cut_add) cut_zero hf

/-- The translate `(pshift h f) p = f (p - π h)`. -/
def pshift (h : Lam) (f : Pl → A) : Pl → A := fun p => f (p - proj h)

@[simp] theorem pshift_apply (h : Lam) (f : Pl → A) (p : Pl) : pshift h f p = f (p - proj h) :=
  rfl

theorem cut_shift (h : Lam) (hf : IsCut o f) : IsCut o (pshift h f) := by
  obtain ⟨⟨R, hR⟩, L, hL⟩ := hf
  refine ⟨⟨R + |(proj h).1| + |(proj h).2|, fun p hp => ?_⟩, L.image (pull (-h)),
    fun p q e => hL _ _ fun l hl => ?_⟩
  · obtain ⟨h1, h2⟩ := hR _ hp
    have e1 := abs_add_le (p.1 - (proj h).1) (proj h).1
    have e2 := abs_add_le (p.2 - (proj h).2) (proj h).2
    simp only [sub_add_cancel, Prod.fst_sub, Prod.snd_sub] at *
    constructor <;> linarith [abs_nonneg (proj h).1, abs_nonneg (proj h).2]
  · have := e _ (Finset.mem_image_of_mem (pull (-h)) hl)
    simpa [sub_eq_add_neg] using this

theorem integrable_cutC {f : Pl → ℂ} (hf : IsCut o f) : Integrable f := by
  obtain ⟨C, hC⟩ := ((isCut_finite_range hf).image norm).bddAbove
  obtain ⟨⟨R, hR⟩, -⟩ := id hf
  let K : Set Pl := Set.Icc (-R) R ×ˢ Set.Icc (-R) R
  have hfin : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.2 (isCompact_Icc.prod isCompact_Icc).measure_ne_top
  have h1 : IntegrableOn f K :=
    Integrable.of_bound (isCut_measurable hf).aestronglyMeasurable C
      (.of_forall fun p => hC ⟨_, ⟨p, rfl⟩, rfl⟩)
  refine (integrableOn_iff_integrable_of_support_subset fun p hp => ?_).1 h1
  have := hR p hp
  exact ⟨abs_le.1 this.1, abs_le.1 this.2⟩

theorem integral_pshift (h : Lam) (f : Pl → ℂ) : ∫ p, pshift h f p = ∫ p, f p :=
  integral_sub_right_eq_self f (proj h)

/-- The indicator of the parallelogram `tile o m`. -/
def tileInd (o : Off) (m : Idx) : Pl → ℤ := fun p => if cell o p = m then 1 else 0

theorem cut_tileInd (m : Idx) : IsCut o (tileInd o m) := by
  obtain ⟨R, hR⟩ := (tiles o).bdd m
  refine ⟨⟨R, fun p hp => hR p (by_contra fun h => hp (ite_eq_right h))⟩,
    Finset.univ.image (edge m), fun p q e => ?_⟩
  have : ∀ k, bit o (edge m k) p = bit o (edge m k) q := fun k =>
    bit_iff.2 (e _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
  have h : decide (cell o p = m) = decide (cell o q = m) := by
    rw [← inCell_bit, ← inCell_bit]; simp only [inCell, this]
  simp only [decide_eq_decide] at h
  simp only [tileInd, h]

end Cut

/-! ### Monomials -/

/-- `f` is measurable and bounded. -/
def Bdd (f : Pl → ℂ) : Prop := Measurable f ∧ ∃ C, ∀ p, ‖f p‖ ≤ C

theorem bdd_of_cut {o : Off} {f : Pl → ℂ} (hf : IsCut o f) : Bdd f :=
  ⟨isCut_measurable hf, ((isCut_finite_range hf).image norm).bddAbove.imp
    fun _ hC p => hC ⟨_, ⟨p, rfl⟩, rfl⟩⟩

theorem bdd_const (c : ℂ) : Bdd fun _ => c := ⟨measurable_const, _, fun _ => le_rfl⟩
theorem bdd_zero : Bdd 0 := bdd_const 0
theorem Bdd.add {f g : Pl → ℂ} (hf : Bdd f) (hg : Bdd g) : Bdd (f + g) := by
  obtain ⟨C, hC⟩ := hf.2; obtain ⟨D, hD⟩ := hg.2
  exact ⟨hf.1.add hg.1, C + D, fun p => (norm_add_le _ _).trans (add_le_add (hC p) (hD p))⟩
theorem Bdd.mul {f g : Pl → ℂ} (hf : Bdd f) (hg : Bdd g) : Bdd (f * g) := by
  obtain ⟨C, hC⟩ := hf.2; obtain ⟨D, hD⟩ := hg.2
  exact ⟨hf.1.mul hg.1, C * D, fun p => by
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul (hC p) (hD p) (norm_nonneg _) ((norm_nonneg _).trans (hC p))⟩
theorem Bdd.smul {f : Pl → ℂ} (c : ℂ) (hf : Bdd f) : Bdd (c • f) := by
  obtain ⟨C, hC⟩ := hf.2
  exact ⟨hf.1.const_smul c, ‖c‖ * C, fun p => by
    rw [Pi.smul_apply, norm_smul]; exact mul_le_mul_of_nonneg_left (hC p) (norm_nonneg _)⟩
theorem Bdd.star {f : Pl → ℂ} (hf : Bdd f) : Bdd (star f) := by
  obtain ⟨C, hC⟩ := hf.2
  exact ⟨Complex.continuous_conj.measurable.comp hf.1, C, fun p => by simpa using hC p⟩
theorem Bdd.shift {f : Pl → ℂ} (h : Lam) (hf : Bdd f) : Bdd (pshift h f) :=
  ⟨hf.1.comp (measurable_sub_const _), hf.2.imp fun _ hC _ => hC _⟩

open Classical in
/-- Multiplication by `f` on `PH`. -/
def pmul (f : Pl → ℂ) : POp :=
  if hf : Bdd f then mulOp (c := fun q : Pl × Lam => f q.1)
    (hf.1.comp measurable_fst).aestronglyMeasurable fun q => hf.2.choose_spec q.1 else 0

theorem actsMul_pmul {f : Pl → ℂ} (hf : Bdd f) : ActsMul (fun q : Pl × Lam => f q.1) (pmul f) := by
  rw [pmul, dite_eq_left hf]; exact coeFn_mulOp _ _

theorem isPMul_pmul {f : Pl → ℂ} (hf : Bdd f) : IsPMul f (pmul f) := actsMul_pmul hf

/-- Translation by `h` on `PH`. -/
def ptrans (h : Lam) : POp := compOp (mp_pback h)

theorem actsComp_ptrans (h : Lam) : ActsComp (pback h) (ptrans h) := actsComp_compOp _

theorem isPTrans_ptrans (h : Lam) : IsPTrans h (ptrans h) := actsComp_ptrans h

theorem ptrans_add (h k : Lam) : ptrans (h + k) = ptrans h * ptrans k := by
  refine (actsComp_ptrans _).unique fun ξ => ?_
  filter_upwards [(actsComp_ptrans h).mul (actsComp_ptrans k) (mp_pback h) ξ] with q hq
  rw [hq]; simp [pback, sub_sub]

theorem ptrans_zero : ptrans 0 = 1 :=
  (actsComp_ptrans 0).unique fun ξ => .of_forall fun q => by simp [pback]

theorem star_ptrans (h : Lam) : star (ptrans h) = ptrans (-h) := by
  let e : Pl × Lam ≃ᵐ Pl × Lam :=
    { toFun := pback h
      invFun := pback (-h)
      left_inv := fun q => by simp [pback]
      right_inv := fun q => by simp [pback]
      measurable_toFun := (mp_pback h).measurable
      measurable_invFun := (mp_pback (-h)).measurable }
  exact ActsComp.star (e := e) (actsComp_ptrans (-h)) (actsComp_ptrans h) (mp_pback h)

theorem pmul_mul {f g : Pl → ℂ} (hf : Bdd f) (hg : Bdd g) : pmul (f * g) = pmul f * pmul g :=
  (actsMul_pmul (hf.mul hg)).unique ((actsMul_pmul hf).mul (actsMul_pmul hg))

theorem star_pmul {f : Pl → ℂ} (hf : Bdd f) : star (pmul f) = pmul (star f) :=
  (actsMul_pmul hf.star).star (actsMul_pmul hf) fun q => star_star (f q.1)

theorem pmul_add {f g : Pl → ℂ} (hf : Bdd f) (hg : Bdd g) : pmul (f + g) = pmul f + pmul g :=
  (actsMul_pmul (hf.add hg)).unique fun ξ => by
    filter_upwards [Lp.coeFn_add (pmul f ξ) (pmul g ξ), actsMul_pmul hf ξ,
      actsMul_pmul hg ξ] with q h1 h2 h3
    change (pmul f ξ + pmul g ξ) q = _
    rw [h1, Pi.add_apply, h2, h3, Pi.add_apply, add_mul]

theorem pmul_smul {f : Pl → ℂ} (c : ℂ) (hf : Bdd f) : pmul (c • f) = c • pmul f :=
  (actsMul_pmul (hf.smul c)).unique fun ξ => by
    filter_upwards [Lp.coeFn_smul c (pmul f ξ), actsMul_pmul hf ξ] with q h1 h2
    change (c • pmul f ξ) q = _
    rw [h1, Pi.smul_apply, h2, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]

theorem pmul_zero : pmul 0 = 0 :=
  (actsMul_pmul bdd_zero).unique fun ξ => by
    filter_upwards [Lp.coeFn_zero ℂ 2 planeMeasure] with q h
    change (0 : PH) q = _
    rw [h]; simp

theorem pmul_one : pmul 1 = 1 :=
  (actsMul_pmul (bdd_const 1)).unique fun ξ => .of_forall fun q => by simp

theorem ptrans_mul_pmul (h : Lam) {f : Pl → ℂ} (hf : Bdd f) :
    ptrans h * pmul f = pmul (pshift h f) * ptrans h := by
  ext1 ξ; apply Lp.ext
  filter_upwards [actsComp_ptrans h (pmul f ξ),
    (mp_pback h).quasiMeasurePreserving.ae (actsMul_pmul hf ξ),
    actsMul_pmul (hf.shift h) (ptrans h ξ), actsComp_ptrans h ξ] with q h1 h2 h3 h4
  rw [mul_ap, mul_ap, h1, h2, h3, h4]; rfl

/-- The monomial `f u_h`. -/
def pmono (h : Lam) (f : Pl → ℂ) : POp := pmul f * ptrans h

theorem actsW_pmono (h : Lam) {f : Pl → ℂ} (hf : Bdd f) :
    ActsW (fun q => f q.1) (pback h) (pmono h f) :=
  actsW_gen (isPMul_pmul hf) (isPTrans_ptrans h)

theorem pmono_mul (h k : Lam) {f g : Pl → ℂ} (hf : Bdd f) (hg : Bdd g) :
    pmono h f * pmono k g = pmono (h + k) (f * pshift h g) := by
  unfold pmono
  rw [pmul_mul hf (hg.shift h), ptrans_add, mul_assoc, ← mul_assoc (ptrans h),
    ptrans_mul_pmul h hg]
  simp only [mul_assoc]

theorem star_pmono (h : Lam) {f : Pl → ℂ} (hf : Bdd f) :
    star (pmono h f) = pmono (-h) (pshift (-h) (star f)) := by
  unfold pmono
  rw [star_mul, star_ptrans, star_pmul hf, ptrans_mul_pmul _ hf.star]

theorem pmono_zero_left (f : Pl → ℂ) : pmono 0 f = pmul f := by
  rw [pmono, ptrans_zero, mul_one]

theorem pmono_add (h : Lam) {f g : Pl → ℂ} (hf : Bdd f) (hg : Bdd g) :
    pmono h (f + g) = pmono h f + pmono h g := by
  rw [pmono, pmul_add hf hg, add_mul]; rfl

theorem pmono_smul (h : Lam) (c : ℂ) {f : Pl → ℂ} (hf : Bdd f) :
    pmono h (c • f) = c • pmono h f := by
  rw [pmono, pmul_smul c hf, smul_mul_assoc]; rfl

theorem pmono_zero (h : Lam) : pmono h 0 = 0 := by rw [pmono, pmul_zero, zero_mul]

theorem norm_pmono_le (h : Lam) {f : Pl → ℂ} (hf : Bdd f) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ p, ‖f p‖ ≤ C) : ‖pmono h f‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC0 fun ξ => by
    rw [← (actsComp_ptrans h).norm_apply (mp_pback h) ξ]
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [actsMul_pmul hf (ptrans h ξ)] with q hq
    change ‖pmul f (ptrans h ξ) q‖ ≤ _
    rw [hq, norm_mul]
    exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)

/-! ### The algebraic crossed product -/

variable {o : Off}

/-- The algebraic crossed product `C_c^∞(X_⊥) ⋊ Λ`. -/
def palg (o : Off) : Submodule ℂ POp :=
  Submodule.span ℂ {T | ∃ (h : Lam) (f : Pl → ℂ), IsCut o f ∧ T = pmono h f}

theorem pmono_mem_palg (h : Lam) {f : Pl → ℂ} (hf : IsCut o f) : pmono h f ∈ palg o :=
  Submodule.subset_span ⟨h, f, hf, rfl⟩

theorem pmul_mem_palg {f : Pl → ℂ} (hf : IsCut o f) : pmul f ∈ palg o := by
  rw [← pmono_zero_left]; exact pmono_mem_palg 0 hf

theorem palg_induction {P : POp → Prop}
    (gen : ∀ (h : Lam) (f : Pl → ℂ), IsCut o f → P (pmono h f)) (zero : P 0)
    (add : ∀ S T, S ∈ palg o → T ∈ palg o → P S → P T → P (S + T))
    (smul : ∀ (c : ℂ) T, T ∈ palg o → P T → P (c • T)) {T : POp} (hT : T ∈ palg o) : P T := by
  induction hT using Submodule.span_induction with
  | mem T hT => obtain ⟨h, f, hf, rfl⟩ := hT; exact gen h f hf
  | zero => exact zero
  | add S T hS hT h1 h2 => exact add S T hS hT h1 h2
  | smul c T hT h => exact smul c T hT h

theorem mul_mem_palg {S T : POp} (hS : S ∈ palg o) (hT : T ∈ palg o) : S * T ∈ palg o := by
  induction hS using Submodule.span_induction with
  | zero => rw [zero_mul]; exact zero_mem _
  | add S S' _ _ h1 h2 => rw [add_mul]; exact add_mem h1 h2
  | smul c S _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h
  | mem _ hm =>
    obtain ⟨h, f, hf, rfl⟩ := hm
    induction hT using Submodule.span_induction with
    | zero => rw [mul_zero]; exact zero_mem _
    | add S S' _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
    | smul c S _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h
    | mem _ hm =>
      obtain ⟨k, g, hg, rfl⟩ := hm
      rw [pmono_mul h k (bdd_of_cut hf) (bdd_of_cut hg)]
      exact pmono_mem_palg _ (cut_mul hf (cut_shift h hg))

theorem star_mem_palg {T : POp} (hT : T ∈ palg o) : star T ∈ palg o := by
  induction hT using Submodule.span_induction with
  | zero => rw [star_zero POp]; exact zero_mem _
  | add S S' _ _ h1 h2 => rw [star_add (R := POp) S S']; exact add_mem h1 h2
  | smul c S _ h => rw [star_smul]; exact Submodule.smul_mem _ _ h
  | mem _ hm =>
    obtain ⟨h, f, hf, rfl⟩ := hm
    rw [star_pmono h (bdd_of_cut hf)]
    exact pmono_mem_palg _ (cut_shift _ (cut_star hf))

theorem ptrans_mul_mem_palg (k : Lam) {T : POp} (hT : T ∈ palg o) : ptrans k * T ∈ palg o := by
  induction hT using Submodule.span_induction with
  | zero => rw [mul_zero]; exact zero_mem _
  | add S S' _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
  | smul c S _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h
  | mem _ hm =>
    obtain ⟨h, f, hf, rfl⟩ := hm
    have : ptrans k = pmono k 1 := by rw [pmono, pmul_one, one_mul]
    rw [this, pmono_mul (f := 1) k h (bdd_const 1) (bdd_of_cut hf), one_mul]
    exact pmono_mem_palg _ (cut_shift k hf)

theorem mul_ptrans_mem_palg (k : Lam) {T : POp} (hT : T ∈ palg o) : T * ptrans k ∈ palg o := by
  have := star_mem_palg (ptrans_mul_mem_palg (-k) (star_mem_palg hT))
  rwa [star_mul, star_star, star_ptrans, neg_neg] at this

theorem pmono_mem_span (h : Lam) {f : Pl → ℂ} (hf : IsCut o f) :
    pmono h f ∈ Submodule.span ℂ (gens o) := by
  classical
  obtain ⟨L, hL⟩ := isCut_lines hf
  obtain ⟨G, hG⟩ := factors_pat hL
  let ind' : (L → Bool) → Pl → ℤ := fun b p => if G b ≠ 0 ∧ pat o L p = b then 1 else 0
  have hcut : ∀ b, IsCut o (ind' b) := fun b => by
    obtain ⟨⟨R, hR⟩, -⟩ := hf
    refine ⟨⟨R, fun p hp => hR p ?_⟩, L, fun p q e => ?_⟩
    · simp only [ind', ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hp
      rw [hG, hp.2]; exact hp.1
    · have : pat o L p = pat o L q := funext fun l => bit_iff.2 (e l l.2)
      simp only [ind', this]
  have key : ∀ s : Finset (L → Bool),
      pmono h (fun p => ∑ b ∈ s, G b * (ind' b p : ℂ)) ∈ Submodule.span ℂ (gens o) ∧
        IsCut o fun p => ∑ b ∈ s, G b * (ind' b p : ℂ) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨by rw [show (fun _ : Pl => (0 : ℂ)) = 0 from rfl, pmono_zero]; exact zero_mem _,
        cut_zero⟩
    | insert b s hb ih =>
      simp only [Finset.sum_insert hb]
      have h1 := cut_smul (G b) (cut_intCast (hcut b))
      refine ⟨?_, cut_add h1 ih.2⟩
      change pmono h ((G b • fun p => (ind' b p : ℂ)) + fun p => ∑ b ∈ s, G b * (ind' b p : ℂ))
        ∈ _
      rw [pmono_add h (bdd_of_cut h1) (bdd_of_cut ih.2),
        pmono_smul h _ (bdd_of_cut (cut_intCast (hcut b)))]
      exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨ind' b, h, _, _, hcut b, isPMul_pmul (bdd_of_cut (cut_intCast (hcut b))),
          isPTrans_ptrans h, rfl⟩)) ih.1
  have : f = fun p => ∑ b, G b * (ind' b p : ℂ) := by
    funext p
    rw [Finset.sum_eq_single (pat o L p) (fun b _ hb => by simp [ind', Ne.symm hb]) (by simp),
      hG]
    by_cases h0 : G (pat o L p) = 0 <;> simp [ind', h0]
  rw [this]; exact (key _).1

theorem palg_eq (o : Off) : palg o = Submodule.span ℂ (gens o) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨h, f, hf, rfl⟩; exact pmono_mem_span h hf
  · rintro _ ⟨f, h, M, U, hf, hM, hU, rfl⟩
    have hc := cut_intCast hf
    rw [ActsMul.unique hM (actsMul_pmul (bdd_of_cut hc)), ActsComp.unique hU (actsComp_ptrans h)]
    exact pmono_mem_palg h hc

theorem planeAlgebra_eq_closure (o : Off) : planeAlgebra o = closure (palg o : Set POp) := by
  rw [palg_eq]; rfl

theorem mem_plane_of_palg {T : POp} (hT : T ∈ palg o) : T ∈ planeAlgebra o := by
  rw [planeAlgebra_eq_closure]; exact subset_closure hT

/-! ### Closure properties of `planeAlgebra` -/

theorem isClosed_plane (o : Off) : IsClosed (planeAlgebra o) := isClosed_closure

theorem zero_mem_plane : (0 : POp) ∈ planeAlgebra o := mem_plane_of_palg (zero_mem _)

theorem add_mem_plane {S T : POp} (hS : S ∈ planeAlgebra o) (hT : T ∈ planeAlgebra o) :
    S + T ∈ planeAlgebra o := by
  rw [planeAlgebra_eq_closure] at *
  exact map_mem_closure₂ continuous_add hS hT fun _ h _ h' => add_mem h h'

theorem mul_mem_plane {S T : POp} (hS : S ∈ planeAlgebra o) (hT : T ∈ planeAlgebra o) :
    S * T ∈ planeAlgebra o := by
  rw [planeAlgebra_eq_closure] at *
  exact map_mem_closure₂ continuous_mul hS hT fun _ h _ h' => mul_mem_palg h h'

theorem smul_mem_plane (c : ℂ) {T : POp} (hT : T ∈ planeAlgebra o) :
    c • T ∈ planeAlgebra o := by
  rw [planeAlgebra_eq_closure] at *
  exact map_mem_closure (continuous_const_smul c) hT fun _ h => Submodule.smul_mem _ c h

theorem sub_mem_plane {S T : POp} (hS : S ∈ planeAlgebra o) (hT : T ∈ planeAlgebra o) :
    S - T ∈ planeAlgebra o := by
  rw [planeAlgebra_eq_closure] at *
  exact map_mem_closure₂ continuous_sub hS hT fun _ h _ h' => sub_mem h h'

theorem continuous_star_op {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] : Continuous (star : (E →L[ℂ] E) → E →L[ℂ] E) := continuous_star

theorem star_mem_plane {T : POp} (hT : T ∈ planeAlgebra o) : star T ∈ planeAlgebra o := by
  rw [planeAlgebra_eq_closure] at *
  exact map_mem_closure continuous_star_op hT fun _ h => star_mem_palg h

theorem sum_mem_plane {κ : Type*} (s : Finset κ) {T : κ → POp}
    (h : ∀ i ∈ s, T i ∈ planeAlgebra o) : ∑ i ∈ s, T i ∈ planeAlgebra o :=
  Finset.sum_induction T (· ∈ planeAlgebra o) (fun _ _ => add_mem_plane) zero_mem_plane h

theorem ptrans_mul_mem_plane (k : Lam) {T : POp} (hT : T ∈ planeAlgebra o) :
    ptrans k * T ∈ planeAlgebra o := by
  rw [planeAlgebra_eq_closure] at *
  exact map_mem_closure (f := (ptrans k * ·)) (by fun_prop) hT
    fun _ h => ptrans_mul_mem_palg k h

theorem mul_ptrans_mem_plane (k : Lam) {T : POp} (hT : T ∈ planeAlgebra o) :
    T * ptrans k ∈ planeAlgebra o := by
  rw [planeAlgebra_eq_closure] at *
  exact map_mem_closure (f := (· * ptrans k)) (by fun_prop) hT
    fun _ h => mul_ptrans_mem_palg k h

/-! ### The trace -/

theorem val_add (S T : POp) (A : Set Pl) (l : Lam) : val (S + T) A l = val S A l + val T A l := by
  simp [val, inner_add_right]

theorem val_sub (S T : POp) (A : Set Pl) (l : Lam) : val (S - T) A l = val S A l - val T A l := by
  simp [val, inner_sub_right]

theorem val_smul (c : ℂ) (T : POp) (A : Set Pl) (l : Lam) : val (c • T) A l = c * val T A l := by
  simp [val, inner_smul_right]

theorem val_zero (A : Set Pl) (l : Lam) : val 0 A l = 0 := by simp [val]

theorem val_star (T : POp) (A : Set Pl) (l : Lam) : val (star T) A l = conj (val T A l) := by
  rw [val, val, inner_star_right, inner_conj_symm]

theorem val_pmono (h : Lam) {f : Pl → ℂ} (hf : Bdd f) {S : Set Pl} (hS : Adm S) :
    val (pmono h f) S 0 = if h = 0 then ∫ p in S, f p else 0 := by
  rw [val, inner_ind hS]
  have hae : ∀ᵐ p ∂(volume : Measure Pl), pmono h f (ind S 0) (p, 0) =
      f p * (S ×ˢ {(0 : Lam)}).indicator (fun _ => 1) (pback h (p, 0)) := by
    refine ae_slice (μ := volume) (p := fun q => pmono h f (ind S 0) q =
      f q.1 * (S ×ˢ {(0 : Lam)}).indicator (fun _ => 1) (pback h q)) ?_ 0
    filter_upwards [actsW_pmono h hf (ind S 0),
      (mp_pback h).quasiMeasurePreserving.ae (coeFn_ind hS 0)] with q h1 h2
    rw [h1, h2]
  split_ifs with hh
  · subst hh
    refine setIntegral_congr_ae hS.1 ?_
    filter_upwards [hae] with p hp hpS
    simp [hp, pback, hpS]
  · refine (setIntegral_eq_zero_of_ae_eq_zero ?_)
    filter_upwards [hae] with p hp _
    simp [hp, pback, hh]

theorem Tiling.hasSum_integral (A : Tiling) {f : Pl → ℂ} (hf : IsCut o f) :
    HasSum (fun m => ∫ p in A.piece m, f p) (∫ p, f p) := by
  obtain ⟨⟨R, hR⟩, -⟩ := id hf
  obtain ⟨F, hF⟩ := A.fin R
  have hz : ∀ p, f p ≠ 0 → A.idx p ∈ F := fun p hp => hF p (hR p hp).1 (hR p hp).2
  have hU : ∫ p in ⋃ m ∈ F, A.piece m, f p = ∫ p, f p :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by
      by_contra h; exact hp (Set.mem_biUnion (hz p h) rfl)
  rw [← hU, integral_biUnion_finset F (fun m _ => (A.adm m).1)
    (fun m _ m' _ h => Set.disjoint_left.2 fun p h1 h2 => h (h1.symm.trans h2))
    fun m _ => (integrable_cutC hf).integrableOn]
  refine hasSum_sum_of_ne_finset_zero fun m hm =>
    setIntegral_eq_zero_of_forall_eq_zero fun p hp => ?_
  by_contra h
  exact hm ((show A.idx p = m from hp) ▸ hz p h)

/-- The complex trace of an element of `palg o`. -/
def ptrace (T : POp) : ℂ := ∑' m, val T (squares.piece m) 0

theorem exists_hasSum_val (A : Tiling) {T : POp} (hT : T ∈ palg o) :
    ∃ r, HasSum (fun m => val T (A.piece m) 0) r ∧
      HasSum (fun m => val T (squares.piece m) 0) r := by
  induction hT using Submodule.span_induction with
  | zero => exact ⟨0, by simp [val_zero], by simp [val_zero]⟩
  | add S T _ _ h1 h2 =>
    obtain ⟨r, a, b⟩ := h1; obtain ⟨r', a', b'⟩ := h2
    exact ⟨r + r', by simpa only [val_add] using a.add a',
      by simpa only [val_add] using b.add b'⟩
  | smul c T _ h =>
    obtain ⟨r, a, b⟩ := h
    exact ⟨c * r, by simpa only [val_smul] using a.mul_left c,
      by simpa only [val_smul] using b.mul_left c⟩
  | mem _ hm =>
    obtain ⟨h, f, hf, rfl⟩ := hm
    have e : ∀ B : Tiling, HasSum (fun m => val (pmono h f) (B.piece m) 0)
        (if h = 0 then ∫ p, f p else 0) := fun B => by
      simp only [val_pmono h (bdd_of_cut hf) (B.adm _)]
      split_ifs
      · exact B.hasSum_integral hf
      · exact hasSum_zero
    exact ⟨_, e A, e _⟩

/-- The trace of an algebraic element may be computed over any tiling. -/
theorem hasSum_ptrace (A : Tiling) {T : POp} (hT : T ∈ palg o) :
    HasSum (fun m => val T (A.piece m) 0) (ptrace T) := by
  obtain ⟨r, a, b⟩ := exists_hasSum_val A hT
  rwa [ptrace, b.tsum_eq]

theorem ptrace_pmono (h : Lam) {f : Pl → ℂ} (hf : IsCut o f) :
    ptrace (pmono h f) = if h = 0 then ∫ p, f p else 0 := by
  refine (hasSum_ptrace squares (pmono_mem_palg h hf)).unique ?_
  simp only [val_pmono h (bdd_of_cut hf) (squares.adm _)]
  split_ifs
  · exact squares.hasSum_integral hf
  · exact hasSum_zero

theorem ptrace_pmul {f : Pl → ℂ} (hf : IsCut o f) : ptrace (pmul f) = ∫ p, f p := by
  rw [← pmono_zero_left, ptrace_pmono 0 hf, ite_eq_left rfl]

theorem ptrace_zero : ptrace 0 = 0 := by simp [ptrace, val_zero]

theorem ptrace_add {S T : POp} (hS : S ∈ palg o) (hT : T ∈ palg o) :
    ptrace (S + T) = ptrace S + ptrace T := by
  refine (hasSum_ptrace squares (add_mem hS hT)).unique ?_
  simpa only [val_add] using (hasSum_ptrace squares hS).add (hasSum_ptrace squares hT)

theorem ptrace_sub {S T : POp} (hS : S ∈ palg o) (hT : T ∈ palg o) :
    ptrace (S - T) = ptrace S - ptrace T := by
  refine (hasSum_ptrace squares (sub_mem hS hT)).unique ?_
  simpa only [val_sub] using (hasSum_ptrace squares hS).sub (hasSum_ptrace squares hT)

theorem ptrace_smul (c : ℂ) {T : POp} (hT : T ∈ palg o) : ptrace (c • T) = c * ptrace T := by
  refine (hasSum_ptrace squares (Submodule.smul_mem _ c hT)).unique ?_
  simpa only [val_smul] using (hasSum_ptrace squares hT).mul_left c

theorem ptrace_sum {κ : Type*} (s : Finset κ) {T : κ → POp} (h : ∀ i ∈ s, T i ∈ palg o) :
    ptrace (∑ i ∈ s, T i) = ∑ i ∈ s, ptrace (T i) := by
  refine (hasSum_ptrace squares (Submodule.sum_mem _ h)).unique ?_
  convert hasSum_sum fun i hi => hasSum_ptrace squares (h i hi) using 2 with m
  simp [val, inner_sum]

theorem ptrace_star (T : POp) : ptrace (star T) = conj (ptrace T) := by
  simp only [ptrace, val_star, Complex.conj_tsum]

theorem ptrace_comm {S T : POp} (hS : S ∈ palg o) (hT : T ∈ palg o) :
    ptrace (S * T) = ptrace (T * S) := by
  induction hS using Submodule.span_induction with
  | zero => simp
  | add S S' a b h1 h2 =>
    rw [add_mul, mul_add, ptrace_add (mul_mem_palg a hT) (mul_mem_palg b hT),
      ptrace_add (mul_mem_palg hT a) (mul_mem_palg hT b), h1, h2]
  | smul c S a h =>
    rw [smul_mul_assoc, mul_smul_comm, ptrace_smul c (mul_mem_palg a hT),
      ptrace_smul c (mul_mem_palg hT a), h]
  | mem _ hm =>
    obtain ⟨h, f, hf, rfl⟩ := hm
    have a := pmono_mem_palg h hf
    induction hT using Submodule.span_induction with
    | zero => simp
    | add S S' b c h1 h2 =>
      rw [add_mul, mul_add, ptrace_add (mul_mem_palg a b) (mul_mem_palg a c),
        ptrace_add (mul_mem_palg b a) (mul_mem_palg c a), h1, h2]
    | smul c S b h =>
      rw [smul_mul_assoc, mul_smul_comm, ptrace_smul c (mul_mem_palg a b),
        ptrace_smul c (mul_mem_palg b a), h]
    | mem _ hm =>
      obtain ⟨k, g, hg, rfl⟩ := hm
      rw [pmono_mul h k (bdd_of_cut hf) (bdd_of_cut hg),
        pmono_mul k h (bdd_of_cut hg) (bdd_of_cut hf),
        ptrace_pmono _ (cut_mul hf (cut_shift h hg)),
        ptrace_pmono _ (cut_mul hg (cut_shift k hf)), add_comm k h]
      split_ifs with e
      · obtain rfl : k = -h := eq_neg_of_add_eq_zero_right e
        rw [← integral_pshift h (g * pshift (-h) f)]
        congr 1; funext p
        simp [mul_comm]
      · rfl

/-! ### `HasPTrace` -/

theorem isCell_ind (m : Idx) : IsCell m (ind (squares.piece m) 0) := by
  filter_upwards [coeFn_ind (squares.adm m) 0] with q h
  rw [h]
  by_cases hq : q.2 = 0 ∧ (⌊q.1.1⌋, ⌊q.1.2⌋) = m
  · have hm : q ∈ squares.piece m ×ˢ {(0 : Lam)} := ⟨hq.2, hq.1⟩
    rw [ite_eq_left hq, Set.indicator_of_mem hm]
  · have hm : q ∉ squares.piece m ×ˢ {(0 : Lam)} := fun h => hq ⟨h.2, h.1⟩
    rw [ite_eq_right hq, Set.indicator_of_notMem hm]

theorem hasPTrace_iff {T : POp} {r : ℝ} :
    HasPTrace T r ↔ HasSum (fun m => (val T (squares.piece m) 0).re) r := by
  refine ⟨?_, fun h => ⟨_, isCell_ind, h⟩⟩
  rintro ⟨ξ, hξ, hs⟩
  have : ξ = fun m => ind (squares.piece m) 0 :=
    funext fun m => Lp.ext ((hξ m).trans (isCell_ind m).symm)
  rwa [this] at hs

theorem hasPTrace_of_palg {T : POp} (hT : T ∈ palg o) : HasPTrace T (ptrace T).re :=
  hasPTrace_iff.2 (Complex.hasSum_re (hasSum_ptrace squares hT))

theorem hasPTrace_unique {T : POp} {r r' : ℝ} (h : HasPTrace T r) (h' : HasPTrace T r') :
    r = r' := (hasPTrace_iff.1 h).unique (hasPTrace_iff.1 h')

/-- A projection over `palg o` realizes its trace. -/
theorem isPProjTrace_of_palg {k : ℕ} (p : Matrix (Fin k) (Fin k) POp)
    (hp : ∀ i j, p i j ∈ palg o) (h : IsStarProjection p) :
    IsPProjTrace o (∑ i, (ptrace (p i i)).re) :=
  ⟨k, p, _, fun i j => mem_plane_of_palg (hp i j), h, fun i => hasPTrace_of_palg (hp i i), rfl⟩

end

end GapLabelling.Oper
end
