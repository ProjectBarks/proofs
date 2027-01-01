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

public import GapLabelling.Oper.Frame

@[expose] public section

section
/-!
# The multiplier algebra of `Loc`

`Φ.Mult` is the closed unital star algebra of all bounded operators `T` on `E` with
`T * K ∈ Loc` and `K * T ∈ Loc` for every `K ∈ Loc`. Its unit is the identity of `E`, so
that powers, Neumann series and inverses are the usual ones. Every element of `Mult`
commutes with `supp` (`comm_supp_of_mult`), and `supp` itself lies in `Mult`; the
operators supported in `supp` form the corner `supp * Mult * supp`.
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

/-! ### More on blocks and cuts -/

theorem inner_V_C (a : ι) (x : Hilbert n μ) (y : E) : ⟪Φ.V a x, y⟫_ℂ = ⟪x, Φ.C a y⟫_ℂ :=
  (adjoint_inner_right _ _ _).symm

theorem inner_C_V (a : ι) (x : Hilbert n μ) (y : E) : ⟪y, Φ.V a x⟫_ℂ = ⟪Φ.C a y, x⟫_ℂ :=
  (adjoint_inner_left _ _ _).symm

theorem norm_V (a : ι) (x : Hilbert n μ) : ‖Φ.V a x‖ = ‖x‖ := by
  have := congrArg Complex.re (Φ.inner_same a x x)
  rw [re_inner_self, re_inner_self] at this
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this

theorem hasSum_C (x : E) : HasSum (fun a => ‖Φ.C a x‖ ^ 2) (‖Φ.supp x‖ ^ 2) := Φ.parseval x

theorem inner_supp_left (x y : E) : ⟪Φ.supp x, y⟫_ℂ = ⟪x, Φ.supp y⟫_ℂ := by
  conv_lhs => rw [← Φ.star_supp]
  exact inner_star_left _ _ _

theorem norm_sq_cut (F : Finset ι) (x : E) : ‖Φ.cut F x‖ ^ 2 = ∑ a ∈ F, ‖Φ.C a x‖ ^ 2 := by
  have h := hasSum_C (Φ := Φ) (Φ.cut F x)
  rw [← mul_ap, Φ.supp_cut] at h
  refine h.unique ?_
  have : HasSum (fun a => ‖Φ.C a (Φ.cut F x)‖ ^ 2) (∑ a ∈ F, ‖Φ.C a (Φ.cut F x)‖ ^ 2) :=
    hasSum_sum_of_ne_finset_zero fun a ha => by simp [Φ.C_cut_of_notMem ha]
  rwa [Finset.sum_congr rfl fun a ha => by rw [Φ.C_cut_of_mem ha]] at this

/-- The cuts converge strongly to `supp`. -/
theorem tendsto_cut (x : E) : Tendsto (fun F => Φ.cut F x) atTop (𝓝 (Φ.supp x)) := by
  have e : ∀ F, ‖Φ.supp x - Φ.cut F x‖ ^ 2 = ‖Φ.supp x‖ ^ 2 - ∑ a ∈ F, ‖Φ.C a x‖ ^ 2 := by
    intro F
    have h1 : ⟪Φ.supp x, Φ.cut F x⟫_ℂ = ⟪Φ.cut F x, Φ.cut F x⟫_ℂ := by
      have e1 : Φ.cut F (Φ.supp x) = Φ.cut F x := by rw [← mul_ap, Φ.cut_supp]
      have e2 : Φ.cut F (Φ.cut F x) = Φ.cut F x := by rw [← mul_ap, Φ.cut_cut subset_rfl]
      have e3 := inner_star_left (Φ.cut F) (Φ.supp x) (Φ.cut F x)
      rw [Φ.star_cut, e1, e2] at e3
      exact e3.symm
    have h2 : ⟪Φ.cut F x, Φ.supp x⟫_ℂ = ⟪Φ.cut F x, Φ.cut F x⟫_ℂ := by
      rw [← inner_conj_symm, h1, inner_conj_symm]
    rw [← norm_sq_cut, ← re_inner_self, ← re_inner_self, ← re_inner_self]
    simp only [inner_sub_left, inner_sub_right, h1, h2, Complex.sub_re]
    ring
  have t : Tendsto (fun F => ‖Φ.supp x - Φ.cut F x‖ ^ 2) atTop (𝓝 0) := by
    simp only [e]
    have t0 : Tendsto (fun F : Finset ι => ∑ a ∈ F, ‖Φ.C a x‖ ^ 2) atTop (𝓝 (‖Φ.supp x‖ ^ 2)) :=
      hasSum_C x
    have t1 := t0.const_sub (‖Φ.supp x‖ ^ 2)
    rwa [sub_self] at t1
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have := t.sqrt
  simp only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at this
  simpa only [norm_sub_rev] using this

theorem hasSum_V_C (x : E) : HasSum (fun a => Φ.V a (Φ.C a x)) (Φ.supp x) := by
  have := tendsto_cut (Φ := Φ) x
  simp only [cut_apply] at this
  exact this

theorem supp_mul_supp : Φ.supp * Φ.supp = Φ.supp := by
  ext x
  rw [mul_ap]
  refine ((hasSum_V_C (Φ.supp x))).unique ?_
  simpa only [Φ.C_supp] using hasSum_V_C (Φ := Φ) x

theorem isStarProjection_supp : IsStarProjection Φ.supp := ⟨supp_mul_supp, Φ.star_supp⟩

theorem isStarProjection_cut (F : Finset ι) : IsStarProjection (Φ.cut F) :=
  ⟨Φ.cut_cut subset_rfl, Φ.star_cut F⟩

theorem norm_cut_le (F : Finset ι) : ‖Φ.cut F‖ ≤ 1 :=
  (isStarProjection_cut (Φ := Φ) F).norm_le

theorem norm_supp_le : ‖Φ.supp‖ ≤ 1 := (isStarProjection_supp (Φ := Φ)).norm_le

theorem blk_add (a b : ι) (S T : E →L[ℂ] E) : Φ.blk a b (S + T) = Φ.blk a b S + Φ.blk a b T := by
  ext x; simp
theorem blk_sub (a b : ι) (S T : E →L[ℂ] E) : Φ.blk a b (S - T) = Φ.blk a b S - Φ.blk a b T := by
  ext x; simp
theorem blk_zero (a b : ι) : Φ.blk a b 0 = 0 := by ext x; simp
theorem blk_smul (a b : ι) (c : ℂ) (T : E →L[ℂ] E) : Φ.blk a b (c • T) = c • Φ.blk a b T := by
  ext x; simp
theorem blk_sum {κ : Type*} (a b : ι) (s : Finset κ) (T : κ → E →L[ℂ] E) :
    Φ.blk a b (∑ i ∈ s, T i) = ∑ i ∈ s, Φ.blk a b (T i) := by ext x; simp

theorem blk_cut_self {F : Finset ι} {a : ι} (ha : a ∈ F) : Φ.blk a a (Φ.cut F) = 1 := by
  ext x; simp [Φ.cut_V_of_mem ha]

theorem blk_cut_of_ne {F : Finset ι} {a b : ι} (h : a ≠ b ∨ a ∉ F) :
    Φ.blk a b (Φ.cut F) = 0 := by
  ext x
  by_cases ha : a ∈ F
  · simp [Φ.C_cut_of_mem ha, Φ.C_V_ne (h.resolve_right (not_not.2 ha))]
  · simp [Φ.C_cut_of_notMem ha]

theorem blk_supp_self (a : ι) : Φ.blk a a Φ.supp = 1 := by ext x; simp [Φ.supp_V]
theorem blk_supp_of_ne {a b : ι} (h : a ≠ b) : Φ.blk a b Φ.supp = 0 := by
  ext x; simp [Φ.supp_V, Φ.C_V_ne h]

theorem blk_cut_mul (F : Finset ι) (T : E →L[ℂ] E) (a b : ι) :
    Φ.blk a b (Φ.cut F * T) = Φ.blk a a (Φ.cut F) * Φ.blk a b T := by
  by_cases ha : a ∈ F
  · rw [blk_cut_self ha, one_mul]; ext x; simp [Φ.C_cut_of_mem ha]
  · rw [blk_cut_of_ne (.inr ha), zero_mul]; ext x; simp [Φ.C_cut_of_notMem ha]

theorem blk_mul_cut (F : Finset ι) (T : E →L[ℂ] E) (a b : ι) :
    Φ.blk a b (T * Φ.cut F) = Φ.blk a b T * Φ.blk b b (Φ.cut F) := by
  by_cases hb : b ∈ F
  · rw [blk_cut_self hb, mul_one]; ext x; simp [Φ.cut_V_of_mem hb]
  · rw [blk_cut_of_ne (.inr hb), mul_zero]; ext x; simp [Φ.cut_V_of_notMem hb]

theorem blk_supp_mul (T : E →L[ℂ] E) (a b : ι) : Φ.blk a b (Φ.supp * T) = Φ.blk a b T := by
  ext x; simp [Φ.C_supp]
theorem blk_mul_supp (T : E →L[ℂ] E) (a b : ι) : Φ.blk a b (T * Φ.supp) = Φ.blk a b T := by
  ext x; simp [Φ.supp_V]

/-- The operator with the single block `B` in position `(a, b)`. -/
def single (Φ : Frame n μ ι E) (a b : ι) (B : Op n μ) : E →L[ℂ] E := Φ.V a ∘L B ∘L Φ.C b

theorem single_apply (a b : ι) (B : Op n μ) (x : E) :
    Φ.single a b B x = Φ.V a (B (Φ.C b x)) := rfl

theorem blk_single_self (a b : ι) (B : Op n μ) : Φ.blk a b (Φ.single a b B) = B := by
  ext x; simp [single_apply]

theorem blk_single_of_ne {a b a' b' : ι} (h : ¬(a' = a ∧ b' = b)) (B : Op n μ) :
    Φ.blk a' b' (Φ.single a b B) = 0 := by
  ext x
  by_cases hb : b = b'
  · subst hb
    simp [single_apply, Φ.C_V_ne (fun e : a' = a => h ⟨e, rfl⟩)]
  · simp [single_apply, Φ.C_V_ne hb]

theorem supp_mul_single (a b : ι) (B : Op n μ) : Φ.supp * Φ.single a b B = Φ.single a b B := by
  ext x; simp [single_apply, Φ.supp_V]

theorem single_mul_supp (a b : ι) (B : Op n μ) : Φ.single a b B * Φ.supp = Φ.single a b B := by
  ext x; simp [single_apply, Φ.C_supp]

theorem star_single (a b : ι) (B : Op n μ) : star (Φ.single a b B) = Φ.single b a (star B) := by
  simp [single, C, star_eq_adjoint, adjoint_comp, comp_assoc]

theorem cut_mul_mul_cut (F G : Finset ι) (T : E →L[ℂ] E) :
    Φ.cut F * T * Φ.cut G = ∑ a ∈ F, ∑ b ∈ G, Φ.single a b (Φ.blk a b T) := by
  ext x
  simp only [mul_ap, cut_apply, map_sum, sum_apply, single_apply, blk_apply]
  exact Finset.sum_comm

theorem norm_blk_le (a b : ι) (T : E →L[ℂ] E) : ‖Φ.blk a b T‖ ≤ ‖T‖ := by
  refine opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  rw [← norm_V (Φ := Φ) b x]
  refine le_trans ?_ (T.le_opNorm _)
  have h1 : ‖Φ.C a (T (Φ.V b x))‖ ^ 2 ≤ ‖Φ.supp (T (Φ.V b x))‖ ^ 2 :=
    le_hasSum (hasSum_C _) a fun _ _ => sq_nonneg _
  have h2 : ‖Φ.supp (T (Φ.V b x))‖ ≤ ‖T (Φ.V b x)‖ :=
    (Φ.supp.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) norm_supp_le)
  exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1).trans h2

/-! ### Closure properties of `Loc` -/

variable [TopologicalSpace X] [AddAction (Lattice n) X]

theorem loc_zero : (0 : E →L[ℂ] E) ∈ Φ.Loc := (Corner.zero ∅).loc

theorem isClosed_loc : IsClosed Φ.Loc := isClosed_closure

theorem add_mem_loc {S T : E →L[ℂ] E} (hS : S ∈ Φ.Loc) (hT : T ∈ Φ.Loc) : S + T ∈ Φ.Loc :=
  loc_binop (· + ·) continuous_add (fun _ _ _ => Corner.add) hS hT

theorem smul_mem_loc (c : ℂ) {T : E →L[ℂ] E} (hT : T ∈ Φ.Loc) : c • T ∈ Φ.Loc :=
  map_mem_closure (f := (c • ·)) (by fun_prop) hT fun _ ⟨F, h⟩ => ⟨F, h.smul c⟩

theorem neg_mem_loc {T : E →L[ℂ] E} (hT : T ∈ Φ.Loc) : -T ∈ Φ.Loc := by
  simpa using loc_sub loc_zero hT

theorem sum_mem_loc {κ : Type*} (s : Finset κ) {T : κ → E →L[ℂ] E}
    (h : ∀ i ∈ s, T i ∈ Φ.Loc) : ∑ i ∈ s, T i ∈ Φ.Loc :=
  Finset.sum_induction T (· ∈ Φ.Loc) (fun _ _ => add_mem_loc) loc_zero h

theorem loc_mul_supp {T : E →L[ℂ] E} (hT : T ∈ Φ.Loc) : T * Φ.supp = T := by
  have := congrArg star (loc_supp (loc_star hT))
  rwa [star_mul, star_star, Φ.star_supp] at this

theorem corner_cut (F : Finset ι) : Φ.Corner F (Φ.cut F) := by
  refine ⟨Φ.cut_cut subset_rfl, Φ.cut_cut subset_rfl, fun a b => ?_⟩
  by_cases h : a = b ∧ a ∈ F
  · obtain ⟨rfl, ha⟩ := h
    rw [blk_cut_self ha]; exact one_mem _
  · rw [blk_cut_of_ne (not_and_or.1 h)]; exact zero_mem _

theorem cut_mem_loc (F : Finset ι) : Φ.cut F ∈ Φ.Loc := (corner_cut F).loc

theorem corner_single {F : Finset ι} {a b : ι} (ha : a ∈ F) (hb : b ∈ F) {B : Op n μ}
    (hB : B ∈ crossedProduct n μ) : Φ.Corner F (Φ.single a b B) := by
  refine ⟨by ext x; simp [single_apply, Φ.cut_V_of_mem ha],
    by ext x; simp [single_apply, Φ.C_cut_of_mem hb], fun a' b' => ?_⟩
  by_cases h : a' = a ∧ b' = b
  · obtain ⟨rfl, rfl⟩ := h; rwa [blk_single_self]
  · rw [blk_single_of_ne h]; exact zero_mem _

theorem single_mem_loc (a b : ι) {B : Op n μ} (hB : B ∈ crossedProduct n μ) :
    Φ.single a b B ∈ Φ.Loc := by
  classical
  exact (corner_single (F := {a, b}) (by simp) (by simp) hB).loc

theorem cut_mul_mul_cut_mem_loc (F G : Finset ι) {T : E →L[ℂ] E}
    (hT : ∀ a b, Φ.blk a b T ∈ crossedProduct n μ) : Φ.cut F * T * Φ.cut G ∈ Φ.Loc := by
  rw [cut_mul_mul_cut]
  exact sum_mem_loc _ fun a _ => sum_mem_loc _ fun b _ => single_mem_loc a b (hT a b)

theorem norm_cut_mul_le (F : Finset ι) (T : E →L[ℂ] E) : ‖Φ.cut F * T‖ ≤ ‖T‖ :=
  (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_cut_le F))

theorem norm_mul_cut_le (F : Finset ι) (T : E →L[ℂ] E) : ‖T * Φ.cut F‖ ≤ ‖T‖ :=
  (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (norm_cut_le F))

/-- Elements of `Loc` are norm limits of their compressions to finite corners. -/
theorem tendsto_compress {T : E →L[ℂ] E} (hT : T ∈ Φ.Loc) :
    Tendsto (fun F => Φ.cut F * T * Φ.cut F) atTop (𝓝 T) := by
  classical
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨A, ⟨F₀, hA⟩, hd⟩ := Metric.mem_closure_iff.1 hT (ε / 2) (by positivity)
  rw [dist_eq_norm] at hd
  refine ⟨F₀, fun F hF => ?_⟩
  have hA' := hA.mono hF
  have e : Φ.cut F * T * Φ.cut F - T = Φ.cut F * (T - A) * Φ.cut F - (T - A) := by
    rw [mul_sub, sub_mul, hA'.1, hA'.2.1]; abel
  rw [dist_eq_norm, e]
  have := (norm_mul_cut_le (Φ := Φ) F _).trans (norm_cut_mul_le (Φ := Φ) F (T - A))
  linarith [norm_sub_le (Φ.cut F * (T - A) * Φ.cut F) (T - A)]

theorem tendsto_cut_mul {T : E →L[ℂ] E} (hT : T ∈ Φ.Loc) :
    Tendsto (fun F => Φ.cut F * T) atTop (𝓝 T) := by
  classical
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨A, ⟨F₀, hA⟩, hd⟩ := Metric.mem_closure_iff.1 hT (ε / 2) (by positivity)
  rw [dist_eq_norm] at hd
  refine ⟨F₀, fun F hF => ?_⟩
  have e : Φ.cut F * T - T = Φ.cut F * (T - A) - (T - A) := by
    rw [mul_sub, (hA.mono hF).1]; abel
  rw [dist_eq_norm, e]
  linarith [norm_cut_mul_le (Φ := Φ) F (T - A), norm_sub_le (Φ.cut F * (T - A)) (T - A)]

theorem tendsto_mul_cut {T : E →L[ℂ] E} (hT : T ∈ Φ.Loc) :
    Tendsto (fun F => T * Φ.cut F) atTop (𝓝 T) := by
  have := (tendsto_cut_mul (loc_star hT)).star
  simpa [star_mul, Φ.star_cut] using this

/-- An operator with blocks in the crossed product that is a norm limit of compressions
lies in `Loc`. -/
theorem mem_loc_of_compress {T : E →L[ℂ] E} (hT : ∀ a b, Φ.blk a b T ∈ crossedProduct n μ)
    (h : ∀ ε > 0, ∃ F G, ‖T - Φ.cut F * T * Φ.cut G‖ < ε) : T ∈ Φ.Loc := by
  rw [← (isClosed_loc (Φ := Φ)).closure_eq]
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨F, G, hF⟩ := h ε hε
  exact ⟨_, cut_mul_mul_cut_mem_loc F G hT, by rwa [dist_eq_norm]⟩

/-- An operator supported in `supp` with blocks in the crossed product vanishing off a
finite set of indices lies in `Loc`. -/
theorem mem_loc_of_blk {F : Finset ι} {T : E →L[ℂ] E} (hl : Φ.supp * T = T)
    (hr : T * Φ.supp = T) (hT : ∀ a b, Φ.blk a b T ∈ crossedProduct n μ)
    (h : ∀ a b, a ∉ F ∨ b ∉ F → Φ.blk a b T = 0) : T ∈ Φ.Loc :=
  Corner.loc (F := F) ⟨(Φ.cut_eq_of_blk hl hr h).1, (Φ.cut_eq_of_blk hl hr h).2, hT⟩

/-! ### Multipliers -/

variable (Φ) in
/-- The two-sided multipliers of `Loc`. -/
def Mult : StarSubalgebra ℂ (E →L[ℂ] E) where
  carrier := {M | ∀ K ∈ Φ.Loc, M * K ∈ Φ.Loc ∧ K * M ∈ Φ.Loc}
  mul_mem' hM hN K hK := ⟨by rw [mul_assoc]; exact (hM _ (hN K hK).1).1,
    by rw [← mul_assoc]; exact (hN _ (hM K hK).2).2⟩
  add_mem' hM hN K hK := ⟨by rw [add_mul]; exact add_mem_loc (hM K hK).1 (hN K hK).1,
    by rw [mul_add]; exact add_mem_loc (hM K hK).2 (hN K hK).2⟩
  algebraMap_mem' c K hK := by
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    exact ⟨smul_mem_loc c hK, smul_mem_loc c hK⟩
  star_mem' {M} hM K hK := by
    constructor
    · simpa using loc_star (hM _ (loc_star hK)).2
    · simpa using loc_star (hM _ (loc_star hK)).1

theorem mem_mult_iff {M : E →L[ℂ] E} :
    M ∈ Φ.Mult ↔ ∀ K ∈ Φ.Loc, M * K ∈ Φ.Loc ∧ K * M ∈ Φ.Loc := Iff.rfl

theorem mult_mul_loc {M K : E →L[ℂ] E} (hM : M ∈ Φ.Mult) (hK : K ∈ Φ.Loc) : M * K ∈ Φ.Loc :=
  (hM K hK).1

theorem loc_mul_mult {M K : E →L[ℂ] E} (hK : K ∈ Φ.Loc) (hM : M ∈ Φ.Mult) : K * M ∈ Φ.Loc :=
  (hM K hK).2

theorem isClosed_mult : IsClosed (Φ.Mult : Set (E →L[ℂ] E)) := by
  change IsClosed {M : E →L[ℂ] E | ∀ K ∈ Φ.Loc, M * K ∈ Φ.Loc ∧ K * M ∈ Φ.Loc}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun K => isClosed_iInter fun _ =>
    (isClosed_loc.preimage (f := fun M : E →L[ℂ] E => M * K) (by fun_prop)).inter
      (isClosed_loc.preimage (f := fun M : E →L[ℂ] E => K * M) (by fun_prop))

instance : IsClosed (Φ.Mult : Set (E →L[ℂ] E)) := isClosed_mult

theorem mult_of_loc {T : E →L[ℂ] E} (hT : T ∈ Φ.Loc) : T ∈ Φ.Mult :=
  fun _ hK => ⟨loc_mul hT hK, loc_mul hK hT⟩

theorem supp_mem_mult : Φ.supp ∈ Φ.Mult := fun K hK => by
  rw [loc_supp hK, loc_mul_supp hK]; exact ⟨hK, hK⟩

theorem tsum_mem_mult {κ : Type*} {T : κ → E →L[ℂ] E} (h : ∀ i, T i ∈ Φ.Mult) :
    ∑' i, T i ∈ Φ.Mult := tsum_mem isClosed_mult h

/-- Criterion for membership in `Mult`: it suffices to test on the finite cuts. -/
theorem mem_mult_of_cut {M : E →L[ℂ] E} (hl : ∀ F, M * Φ.cut F ∈ Φ.Loc)
    (hr : ∀ F, Φ.cut F * M ∈ Φ.Loc) : M ∈ Φ.Mult := fun K hK => by
  refine ⟨loc_induction (P := fun K => M * K ∈ Φ.Loc)
      (isClosed_loc.preimage (f := fun K : E →L[ℂ] E => M * K) (by fun_prop))
      (fun F K hK => ?_) hK,
    loc_induction (P := fun K => K * M ∈ Φ.Loc)
      (isClosed_loc.preimage (f := fun K : E →L[ℂ] E => K * M) (by fun_prop))
      (fun F K hK => ?_) hK⟩
  · rw [← hK.1, ← mul_assoc]; exact loc_mul (hl F) hK.loc
  · rw [← hK.2.1, mul_assoc]; exact loc_mul hK.loc (hr F)

theorem blk_mem_of_mult {M : E →L[ℂ] E} (hM : M ∈ Φ.Mult) (a b : ι) :
    Φ.blk a b M ∈ crossedProduct n μ := by
  have := loc_blk (mult_mul_loc hM (cut_mem_loc {b})) a b
  rwa [blk_mul_cut, blk_cut_self (Finset.mem_singleton_self b), mul_one] at this

/-- Multipliers commute with `supp`. -/
theorem comm_supp_of_mult {M : E →L[ℂ] E} (hM : M ∈ Φ.Mult) : Φ.supp * M = M * Φ.supp := by
  have left : ∀ M ∈ Φ.Mult, Φ.supp * (M * Φ.supp) = M * Φ.supp := fun M hM => by
    ext x
    have h := hasSum_V_C (Φ := Φ) x
    have h1 := (Φ.supp * M).hasSum h
    have h2 := M.hasSum h
    refine h1.unique ?_
    convert h2 using 1
    rotate_left
    rfl
    funext a
    have := congrArg (fun T : E →L[ℂ] E => T (Φ.V a (Φ.C a x)))
      (loc_supp (mult_mul_loc hM (cut_mem_loc {a})))
    simpa [Φ.cut_V_of_mem (Finset.mem_singleton_self a)] using this
  have h2 := congrArg star (left _ (star_mem hM))
  simp only [star_mul, star_star, Φ.star_supp] at h2
  rw [← h2, mul_assoc, left M hM]

/-! ### Inverses -/

/-- The inverse of a multiplier that is invertible on `E` is a multiplier. -/
theorem inverse_mem_mult {M : E →L[ℂ] E} (hM : M ∈ Φ.Mult) : Ring.inverse M ∈ Φ.Mult := by
  by_cases hu : IsUnit M
  · have hu' : IsUnit (⟨M, hM⟩ : Φ.Mult) := (StarSubalgebra.coe_isUnit Φ.Mult).1 hu
    obtain ⟨u, hu⟩ := hu'
    have e : M = ((u : Φ.Mult) : E →L[ℂ] E) := by rw [hu]
    have e1 : M * ((u⁻¹ : (Φ.Mult)ˣ) : Φ.Mult) = 1 := by
      rw [e]; exact congrArg Subtype.val u.mul_inv
    have e2 : (((u⁻¹ : (Φ.Mult)ˣ) : Φ.Mult) : E →L[ℂ] E) * M = 1 := by
      rw [e]; exact congrArg Subtype.val u.inv_mul
    rw [show M = ((⟨M, _, e1, e2⟩ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) from rfl, Ring.inverse_unit]
    exact ((u⁻¹ : (Φ.Mult)ˣ) : Φ.Mult).2
  · rw [Ring.inverse_non_unit _ hu]; exact zero_mem _

theorem mem_mult_of_inv {M U : E →L[ℂ] E} (hM : M ∈ Φ.Mult) (h1 : M * U = 1)
    (h2 : U * M = 1) : U ∈ Φ.Mult := by
  have := inverse_mem_mult hM
  rwa [show M = ((⟨M, U, h1, h2⟩ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) from rfl, Ring.inverse_unit]
    at this

/-- If `D ∈ Mult` maps the projection `p` to the projection `q` and has a two-sided inverse
`U` from `q` to `p` among bounded operators, then `U ∈ Mult`. -/
theorem mem_mult_of_inv_between {p q D U : E →L[ℂ] E} (hp : p ∈ Φ.Mult)
    (hD : D ∈ Φ.Mult) (sp : IsStarProjection p) (sq : IsStarProjection q)
    (hDp : D * p = D) (hqD : q * D = D)
    (hUq : U * q = U) (hpU : p * U = U) (h1 : U * D = p) (h2 : D * U = q) : U ∈ Φ.Mult := by
  have pp := sp.isIdempotentElem.eq
  have hpD : p * star D = star D := by
    rw [← sp.isSelfAdjoint.star_eq, ← star_mul, hDp]
  have hUp : star U * p = star U := by
    rw [← sp.isSelfAdjoint.star_eq, ← star_mul, hpU]
  have hqU : q * star U = star U := by
    rw [← sq.isSelfAdjoint.star_eq, ← star_mul, hUq]
  have h1' : star D * star U = p := by rw [← star_mul, h1, sp.isSelfAdjoint.star_eq]
  have h2' : star U * star D = q := by rw [← star_mul, h2, sq.isSelfAdjoint.star_eq]
  have c1 : star D * D * (U * star U) = p := by
    rw [mul_assoc, ← mul_assoc D, h2, hqU, h1']
  have c2 : U * star U * (star D * D) = p := by
    rw [mul_assoc, ← mul_assoc (star U), h2', hqD, h1]
  have z1 : star D * D * (1 - p) = 0 := by rw [mul_sub, mul_one, mul_assoc, hDp, sub_self]
  have z2 : (1 - p) * (star D * D) = 0 := by rw [sub_mul, one_mul, ← mul_assoc, hpD, sub_self]
  have z3 : U * star U * (1 - p) = 0 := by rw [mul_sub, mul_one, mul_assoc, hUp, sub_self]
  have z4 : (1 - p) * (U * star U) = 0 := by rw [sub_mul, one_mul, ← mul_assoc, hpU, sub_self]
  have z5 : (1 - p) * (1 - p) = 1 - p := by rw [mul_sub, mul_one, sub_mul, one_mul, pp]; simp
  have mA : star D * D + (1 - p) ∈ Φ.Mult :=
    add_mem (mul_mem (star_mem hD) hD) (sub_mem (one_mem _) hp)
  have mB : U * star U + (1 - p) ∈ Φ.Mult := mem_mult_of_inv mA
    (by rw [add_mul, mul_add, mul_add, c1, z1, z4, z5]; simp)
    (by rw [add_mul, mul_add, mul_add, c2, z3, z2, z5]; simp)
  have : (U * star U + (1 - p)) * star D = U := by
    rw [add_mul, mul_assoc, h2', hUq, sub_mul, one_mul, hpD, sub_self, add_zero]
  rw [← this]
  exact mul_mem mB (star_mem hD)

end Frame

end

end GapLabelling.Oper
end
