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

public import GapLabelling.Oper.Operators

@[expose] public section

section
/-!
# Frames of orthogonal copies of `L²(X) ⊗ ℓ²(ℤⁿ)` and traces of close projections
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace GapLabelling.Oper

open MeasureTheory Filter Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal

noncomputable section

/-! ### Correcting an approximate projection -/

section Newton

variable {A : Type*} [NormedRing A] [StarRing A] [NormedAlgebra ℂ A] [StarModule ℂ A]
  [CompleteSpace A] [ContinuousStar A]

/-- One Newton step towards a projection. -/
def newton (a : A) : A := a * a + a * a + a * a - (a * a * a + a * a * a)

theorem newton_sub (a : A) : newton a - a = -((a * a - a) * (a + a - 1)) := by
  unfold newton; noncomm_ring

theorem newton_defect (a : A) : newton a * newton a - newton a =
    (a * a - a) * (a * a - a) * ((a * a - a) + (a * a - a) + (a * a - a) + (a * a - a)
      - (1 + 1 + 1)) := by
  unfold newton; noncomm_ring

theorem norm_newton_defect_le {a : A} (h1 : ‖(1 : A)‖ ≤ 1) (h : ‖a * a - a‖ ≤ 1 / 8) :
    ‖newton a * newton a - newton a‖ ≤ ‖a * a - a‖ / 2 := by
  rw [newton_defect]
  set e := a * a - a
  have h3 : ‖e + e + e + e - (1 + 1 + 1)‖ ≤ 4 := by
    have a1 := norm_sub_le (e + e + e + e) (1 + 1 + 1)
    have a2 := norm_add_le (e + e + e) e
    have a3 := norm_add_le (e + e) e
    have a4 := norm_add_le e e
    have a5 := norm_add_le (1 + 1 : A) 1
    have a6 := norm_add_le (1 : A) 1
    linarith
  have he := norm_nonneg e
  calc ‖e * e * (e + e + e + e - (1 + 1 + 1))‖ ≤ ‖e‖ * ‖e‖ * 4 :=
        (norm_mul_le _ _).trans (mul_le_mul (norm_mul_le _ _) h3 (norm_nonneg _)
          (by positivity))
    _ ≤ ‖e‖ / 2 := by nlinarith

theorem norm_newton_sub_le {a : A} (h1 : ‖(1 : A)‖ ≤ 1) (h : ‖a‖ ≤ 2) :
    ‖newton a - a‖ ≤ 5 * ‖a * a - a‖ := by
  rw [newton_sub, norm_neg, mul_comm]
  refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  have := norm_sub_le (a + a) 1
  have := norm_add_le a a
  linarith

/-- A self-adjoint approximate projection in a closed set stable under `+`, `-`, `*` is close
to a projection in that set. -/
theorem exists_proj_near {S : Set A} (hS : IsClosed S) (hadd : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S)
    (hsub : ∀ x ∈ S, ∀ y ∈ S, x - y ∈ S) (hmul : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S)
    (h1 : ‖(1 : A)‖ ≤ 1) {a : A} (ha : a ∈ S) (hsa : star a = a) (hn : ‖a‖ ≤ 3 / 2)
    (he : ‖a * a - a‖ ≤ 1 / 40) :
    ∃ q ∈ S, IsStarProjection q ∧ ‖q - a‖ ≤ 1 / 4 := by
  let f : ℕ → A := fun j => newton^[j] a
  have fs : ∀ j, f (j + 1) = newton (f j) := fun j => Function.iterate_succ_apply' _ _ _
  have inv : ∀ j, f j ∈ S ∧ star (f j) = f j ∧ ‖f j * f j - f j‖ ≤ 1 / 40 / 2 ^ j ∧
      ‖f j - a‖ ≤ 1 / 4 - 1 / 4 / 2 ^ j := by
    intro j
    induction j with
    | zero => exact ⟨ha, hsa, by simpa [f] using he, by simp [f]⟩
    | succ j ih =>
      obtain ⟨m, s, d, r⟩ := ih
      have hp : (0 : ℝ) < 2 ^ j := by positivity
      have hp1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
      have hd : 1 / 40 / 2 ^ j ≤ (1 / 40 : ℝ) := div_le_self (by norm_num) hp1
      have hr : (0 : ℝ) < 1 / 4 / 2 ^ j := by positivity
      have hna : ‖f j‖ ≤ 2 := by
        have := norm_le_insert' (f j) a
        linarith
      have hstep := norm_newton_sub_le h1 hna
      rw [fs]
      refine ⟨?_, ?_, ?_, ?_⟩
      · have m2 := hmul _ m _ m
        have m3 := hmul _ m2 _ m
        exact hsub _ (hadd _ (hadd _ m2 _ m2) _ m2) _ (hadd _ m3 _ m3)
      · simp only [newton, star_sub, star_add, star_mul, s, mul_assoc]
      · refine (norm_newton_defect_le h1 (by linarith)).trans ?_
        rw [pow_succ, ← div_div]; linarith
      · have := norm_sub_le_norm_sub_add_norm_sub (newton (f j)) (f j) a
        have e1 : (1 / 4 / 2 ^ j : ℝ) = 10 * (1 / 40 / 2 ^ j) := by ring
        rw [pow_succ, ← div_div]; linarith
  have hc : CauchySeq f := by
    refine cauchySeq_of_le_geometric_two (C := 1 / 4) fun j => ?_
    obtain ⟨m, s, d, r⟩ := inv j
    have hr : (0 : ℝ) < 1 / 4 / 2 ^ j := by positivity
    have hna : ‖f j‖ ≤ 2 := by
      have := norm_le_insert' (f j) a
      linarith
    rw [dist_comm, dist_eq_norm, fs]
    refine (norm_newton_sub_le h1 hna).trans ?_
    have e1 : (1 / 4 / 2 / 2 ^ j : ℝ) = 5 * (1 / 40 / 2 ^ j) := by ring
    linarith
  obtain ⟨q, hq⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨q, hS.mem_of_tendsto hq (.of_forall fun j => (inv j).1), ⟨?_, ?_⟩, ?_⟩
  · change q * q = q
    rw [← sub_eq_zero]
    have t1 : Tendsto (fun j => f j * f j - f j) atTop (𝓝 (q * q - q)) :=
      (hq.mul hq).sub hq
    have t2 : Tendsto (fun j : ℕ => (1 / 40 : ℝ) / 2 ^ j) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).const_mul (1 / 40)
      simpa [div_eq_mul_inv] using this
    exact norm_le_zero_iff.1 (le_of_tendsto_of_tendsto' t1.norm t2 fun j => (inv j).2.2.1)
  · change star q = q
    have t1 : Tendsto (fun j => star (f j)) atTop (𝓝 (star q)) := hq.star
    simp only [fun j => (inv j).2.1] at t1
    exact tendsto_nhds_unique t1 hq
  · refine le_of_tendsto' (hq.sub_const a).norm fun j => ?_
    have hr : (0 : ℝ) < 1 / 4 / 2 ^ j := by positivity
    linarith [(inv j).2.2.2]

end Newton

/-! ### Frames -/

theorem re_inner_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x : E) :
    (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x

theorem inner_star_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (S : E →L[ℂ] E) (x y : E) : ⟪(star S) x, y⟫_ℂ = ⟪x, S y⟫_ℂ :=
  adjoint_inner_left S y x

theorem inner_star_right {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (S : E →L[ℂ] E) (x y : E) : ⟪x, (star S) y⟫_ℂ = ⟪S x, y⟫_ℂ :=
  adjoint_inner_right S x y

theorem inner_star_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (S T : E →L[ℂ] E) (x : E) : ⟪x, (star S * T) x⟫_ℂ = ⟪S x, T x⟫_ℂ :=
  adjoint_inner_right S x (T x)

theorem mul_ap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (S T : E →L[ℂ] E)
    (x : E) : (S * T) x = S (T x) := rfl

variable (n : ℕ) {X : Type} [MeasurableSpace X] (μ : Measure X) (ι E : Type)
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A family of isometric embeddings of `L²(X) ⊗ ℓ²(ℤⁿ)` with orthogonal ranges exhausting
the range of the projection `supp`. -/
structure Frame where
  /-- The embeddings. -/
  V : ι → Hilbert n μ →L[ℂ] E
  /-- The projection onto the span of the ranges. -/
  supp : E →L[ℂ] E
  inner_same : ∀ a x y, ⟪V a x, V a y⟫_ℂ = ⟪x, y⟫_ℂ
  inner_ne : ∀ a b, a ≠ b → ∀ x y, ⟪V a x, V b y⟫_ℂ = 0
  supp_V : ∀ a x, supp (V a x) = V a x
  star_supp : star supp = supp
  parseval : ∀ x, HasSum (fun a => ‖adjoint (V a) x‖ ^ 2) (‖supp x‖ ^ 2)

variable {n μ ι E}

namespace Frame

variable (Φ : Frame n μ ι E)

/-- The adjoint of `V a`. -/
def C (a : ι) : E →L[ℂ] Hilbert n μ := adjoint (Φ.V a)

@[simp] theorem C_V_same (a : ι) (x : Hilbert n μ) : Φ.C a (Φ.V a x) = x :=
  ext_inner_left ℂ fun y => by rw [C, adjoint_inner_right, Φ.inner_same]

theorem C_V_ne {a b : ι} (h : a ≠ b) (x : Hilbert n μ) : Φ.C a (Φ.V b x) = 0 :=
  ext_inner_left ℂ fun y => by rw [C, adjoint_inner_right, Φ.inner_ne a b h, inner_zero_right]

theorem C_supp (a : ι) (x : E) : Φ.C a (Φ.supp x) = Φ.C a x :=
  ext_inner_left ℂ fun y => by
    rw [C, adjoint_inner_right, adjoint_inner_right, ← Φ.star_supp, inner_star_right, Φ.supp_V]

theorem eq_zero_of_C {x : E} (hx : Φ.supp x = x) (h : ∀ a, Φ.C a x = 0) : x = 0 := by
  have := Φ.parseval x
  change HasSum (fun a => ‖Φ.C a x‖ ^ 2) _ at this
  simp only [h, norm_zero, hx] at this
  have h2 : ‖x‖ ^ 2 = 0 := this.unique (by simp)
  simpa using h2

/-- The block `(a, b)` of `T`. -/
def blk (a b : ι) (T : E →L[ℂ] E) : Op n μ := Φ.C a ∘L T ∘L Φ.V b

@[simp] theorem blk_apply (a b : ι) (T : E →L[ℂ] E) (x : Hilbert n μ) :
    Φ.blk a b T x = Φ.C a (T (Φ.V b x)) := rfl

theorem star_blk (a b : ι) (T : E →L[ℂ] E) : star (Φ.blk a b T) = Φ.blk b a (star T) := by
  simp [blk, C, star_eq_adjoint, adjoint_comp, comp_assoc]

theorem continuous_blk (a b : ι) : Continuous (Φ.blk a b) := by
  unfold blk; fun_prop

/-- The projection onto the ranges of `V a`, `a ∈ F`. -/
def cut (F : Finset ι) : E →L[ℂ] E := ∑ a ∈ F, Φ.V a ∘L Φ.C a

theorem cut_apply (F : Finset ι) (x : E) : Φ.cut F x = ∑ a ∈ F, Φ.V a (Φ.C a x) := by
  simp [cut]

theorem C_cut_of_mem {F : Finset ι} {a : ι} (ha : a ∈ F) (x : E) :
    Φ.C a (Φ.cut F x) = Φ.C a x := by
  rw [cut_apply, map_sum, Finset.sum_eq_single a (fun b _ hb => Φ.C_V_ne hb.symm _)
    (fun h => absurd ha h), C_V_same]

theorem C_cut_of_notMem {F : Finset ι} {a : ι} (ha : a ∉ F) (x : E) :
    Φ.C a (Φ.cut F x) = 0 := by
  rw [cut_apply, map_sum]
  exact Finset.sum_eq_zero fun b hb => Φ.C_V_ne (fun h : a = b => ha (h ▸ hb)) _

theorem cut_V_of_mem {F : Finset ι} {a : ι} (ha : a ∈ F) (x : Hilbert n μ) :
    Φ.cut F (Φ.V a x) = Φ.V a x := by
  rw [cut_apply, Finset.sum_eq_single a (fun b _ hb => by rw [Φ.C_V_ne hb, map_zero])
    (fun h => absurd ha h), C_V_same]

theorem cut_V_of_notMem {F : Finset ι} {a : ι} (ha : a ∉ F) (x : Hilbert n μ) :
    Φ.cut F (Φ.V a x) = 0 := by
  rw [cut_apply]
  exact Finset.sum_eq_zero fun b hb => by
    rw [Φ.C_V_ne (fun h : b = a => ha (h ▸ hb)), map_zero]

theorem star_cut (F : Finset ι) : star (Φ.cut F) = Φ.cut F := by
  simp [cut, C, star_eq_adjoint, adjoint_comp]

theorem cut_cut {F F' : Finset ι} (h : F ⊆ F') : Φ.cut F' * Φ.cut F = Φ.cut F := by
  ext x
  rw [mul_ap, Φ.cut_apply F, map_sum]
  exact Finset.sum_congr rfl fun a ha => Φ.cut_V_of_mem (h ha) _

theorem cut_cut' {F F' : Finset ι} (h : F ⊆ F') : Φ.cut F * Φ.cut F' = Φ.cut F := by
  have := congrArg star (Φ.cut_cut h)
  rwa [star_mul, star_cut, star_cut] at this

theorem supp_cut (F : Finset ι) : Φ.supp * Φ.cut F = Φ.cut F := by
  ext x
  rw [mul_ap, cut_apply, map_sum]
  simp [Φ.supp_V]

theorem cut_supp (F : Finset ι) : Φ.cut F * Φ.supp = Φ.cut F := by
  ext x; simp [cut_apply, C_supp]

/-- An operator supported in `supp` whose blocks vanish off `F` is supported in `F`. -/
theorem cut_eq_of_blk {F : Finset ι} {T : E →L[ℂ] E} (hl : Φ.supp * T = T)
    (hr : T * Φ.supp = T) (h : ∀ a b, a ∉ F ∨ b ∉ F → Φ.blk a b T = 0) :
    Φ.cut F * T = T ∧ T * Φ.cut F = T := by
  have left : ∀ T : E →L[ℂ] E, Φ.supp * T = T → T * Φ.supp = T →
      (∀ a b, a ∉ F → Φ.blk a b T = 0) → Φ.cut F * T = T := by
    intro T hl hr h
    ext x
    rw [mul_ap, ← sub_eq_zero]
    have hT : Φ.supp (T x) = T x := by rw [← mul_ap, hl]
    refine Φ.eq_zero_of_C ?_ fun a => ?_
    · rw [map_sub, hT, ← mul_ap, supp_cut]
    · rw [map_sub, sub_eq_zero]
      by_cases ha : a ∈ F
      · exact Φ.C_cut_of_mem ha _
      rw [Φ.C_cut_of_notMem ha]
      symm
      refine ext_inner_right ℂ fun y => ?_
      rw [inner_zero_left, C, adjoint_inner_left, ← inner_star_right]
      have : (star T) (Φ.V a y) = 0 := by
        refine Φ.eq_zero_of_C ?_ fun b => ?_
        · rw [← mul_ap, ← Φ.star_supp, ← star_mul, hr]
        · rw [← blk_apply, ← star_blk, h a b ha, star_zero (Op n μ)]; rfl
      rw [this, inner_zero_right]
  refine ⟨left T hl hr fun a b ha => h a b (.inl ha), ?_⟩
  have := left (star T) (by rw [← Φ.star_supp, ← star_mul, hr])
    (by rw [← Φ.star_supp, ← star_mul, hl]) fun a b ha => by
      rw [← star_blk, h b a (.inr ha), star_zero (Op n μ)]
  have := congrArg star this
  rwa [star_mul, star_star, star_cut] at this

/-! ### Corners and their closure -/

variable [TopologicalSpace X] [AddAction (Lattice n) X]

/-- Operators supported in the finite set `F` of blocks, with blocks in the crossed
product. -/
def Corner (F : Finset ι) (T : E →L[ℂ] E) : Prop :=
  Φ.cut F * T = T ∧ T * Φ.cut F = T ∧ ∀ a b, Φ.blk a b T ∈ crossedProduct n μ

variable {Φ}

theorem Corner.mono {F F' : Finset ι} {T : E →L[ℂ] E} (h : Φ.Corner F T) (hF : F ⊆ F') :
    Φ.Corner F' T :=
  ⟨by rw [← h.1, ← mul_assoc, Φ.cut_cut hF], by rw [← h.2.1, mul_assoc, Φ.cut_cut' hF],
    h.2.2⟩

theorem Corner.zero (F : Finset ι) : Φ.Corner F 0 :=
  ⟨mul_zero _, zero_mul _, fun a b => by
    have : Φ.blk a b 0 = 0 := by ext x; simp
    rw [this]; exact zero_mem _⟩

theorem Corner.add {F : Finset ι} {S T : E →L[ℂ] E} (hS : Φ.Corner F S)
    (hT : Φ.Corner F T) : Φ.Corner F (S + T) :=
  ⟨by rw [mul_add, hS.1, hT.1], by rw [add_mul, hS.2.1, hT.2.1], fun a b => by
    have : Φ.blk a b (S + T) = Φ.blk a b S + Φ.blk a b T := by ext x; simp
    rw [this]; exact add_mem (hS.2.2 a b) (hT.2.2 a b)⟩

theorem Corner.sub {F : Finset ι} {S T : E →L[ℂ] E} (hS : Φ.Corner F S)
    (hT : Φ.Corner F T) : Φ.Corner F (S - T) :=
  ⟨by rw [mul_sub, hS.1, hT.1], by rw [sub_mul, hS.2.1, hT.2.1], fun a b => by
    have : Φ.blk a b (S - T) = Φ.blk a b S - Φ.blk a b T := by ext x; simp
    rw [this]; exact sub_mem (hS.2.2 a b) (hT.2.2 a b)⟩

theorem Corner.smul {F : Finset ι} {T : E →L[ℂ] E} (c : ℂ) (hT : Φ.Corner F T) :
    Φ.Corner F (c • T) :=
  ⟨by rw [mul_smul_comm, hT.1], by rw [smul_mul_assoc, hT.2.1], fun a b => by
    have : Φ.blk a b (c • T) = c • Φ.blk a b T := by ext x; simp
    rw [this]; exact SMulMemClass.smul_mem c (hT.2.2 a b)⟩

theorem Corner.star {F : Finset ι} {T : E →L[ℂ] E} (hT : Φ.Corner F T) :
    Φ.Corner F (star T) :=
  ⟨by rw [← Φ.star_cut, ← star_mul, hT.2.1], by rw [← Φ.star_cut, ← star_mul, hT.1],
    fun a b => by rw [← star_blk]; exact star_mem (hT.2.2 b a)⟩

theorem blk_mul_of_cut {F : Finset ι} {S : E →L[ℂ] E} (hS : S * Φ.cut F = S)
    (T : E →L[ℂ] E) (a b : ι) :
    Φ.blk a b (S * T) = ∑ c ∈ F, Φ.blk a c S * Φ.blk c b T := by
  ext x
  conv_lhs => rw [← hS]
  simp [cut_apply]

theorem Corner.mul {F : Finset ι} {S T : E →L[ℂ] E} (hS : Φ.Corner F S)
    (hT : Φ.Corner F T) : Φ.Corner F (S * T) :=
  ⟨by rw [← mul_assoc, hS.1], by rw [mul_assoc, hT.2.1], fun a b => by
    rw [blk_mul_of_cut hS.2.1]; exact sum_mem fun c _ => mul_mem (hS.2.2 a c) (hT.2.2 c b)⟩

theorem isClosed_corner (F : Finset ι) : IsClosed {T | Φ.Corner F T} := by
  have h3 : IsClosed {T | ∀ a b, Φ.blk a b T ∈ crossedProduct n μ} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_crossedProduct.preimage (Φ.continuous_blk a b)
  have h1 : IsClosed {T | Φ.cut F * T = T} := isClosed_eq (by fun_prop) continuous_id
  have h2 : IsClosed {T | T * Φ.cut F = T} := isClosed_eq (by fun_prop) continuous_id
  exact h1.inter (h2.inter h3)

variable (Φ) in
/-- Norm limits of operators in finite corners. -/
def Loc : Set (E →L[ℂ] E) := closure {T | ∃ F, Φ.Corner F T}

theorem Corner.loc {F : Finset ι} {T : E →L[ℂ] E} (h : Φ.Corner F T) : T ∈ Φ.Loc :=
  subset_closure ⟨F, h⟩

theorem loc_induction {P : (E →L[ℂ] E) → Prop} (hP : IsClosed {T | P T})
    (h : ∀ F T, Φ.Corner F T → P T) {T : E →L[ℂ] E} (hT : T ∈ Φ.Loc) : P T :=
  closure_minimal (t := {T | P T}) (by rintro T ⟨F, hF⟩; exact h F T hF) hP hT

theorem loc_blk {T : E →L[ℂ] E} (hT : T ∈ Φ.Loc) (a b : ι) :
    Φ.blk a b T ∈ crossedProduct n μ :=
  loc_induction (P := fun T => Φ.blk a b T ∈ crossedProduct n μ)
    (isClosed_crossedProduct.preimage (Φ.continuous_blk a b)) (fun _ _ h => h.2.2 a b) hT

theorem loc_supp {T : E →L[ℂ] E} (hT : T ∈ Φ.Loc) : Φ.supp * T = T :=
  loc_induction (P := fun T => Φ.supp * T = T) (isClosed_eq (by fun_prop) continuous_id)
    (fun F T h => by rw [← h.1, ← mul_assoc, supp_cut]) hT

theorem loc_star {T : E →L[ℂ] E} (hT : T ∈ Φ.Loc) : star T ∈ Φ.Loc :=
  map_mem_closure continuous_star hT fun _ ⟨F, h⟩ => ⟨F, h.star⟩

theorem loc_binop (op : (E →L[ℂ] E) → (E →L[ℂ] E) → E →L[ℂ] E)
    (hop : Continuous fun p : (E →L[ℂ] E) × (E →L[ℂ] E) => op p.1 p.2)
    (h : ∀ F S T, Φ.Corner F S → Φ.Corner F T → Φ.Corner F (op S T))
    {S T : E →L[ℂ] E} (hS : S ∈ Φ.Loc) (hT : T ∈ Φ.Loc) : op S T ∈ Φ.Loc := by
  classical
  exact map_mem_closure₂ hop hS hT fun S ⟨F, h1⟩ T ⟨F', h2⟩ =>
    ⟨F ∪ F', h _ S T (h1.mono Finset.subset_union_left) (h2.mono Finset.subset_union_right)⟩

theorem loc_mul {S T : E →L[ℂ] E} (hS : S ∈ Φ.Loc) (hT : T ∈ Φ.Loc) : S * T ∈ Φ.Loc :=
  loc_binop (· * ·) continuous_mul (fun _ _ _ => Corner.mul) hS hT

theorem loc_sub {S T : E →L[ℂ] E} (hS : S ∈ Φ.Loc) (hT : T ∈ Φ.Loc) : S - T ∈ Φ.Loc :=
  loc_binop (· - ·) continuous_sub (fun _ _ _ => Corner.sub) hS hT

/-! ### The Hilbert–Schmidt pairing -/

variable [IsFiniteMeasure μ] [OpensMeasurableSpace X] [CompactSpace X] [Invariant n μ]
  [ContinuousVAdd (Lattice n) X]

variable (Φ) in
/-- The trace vector in the copy `b`. -/
def ev (b : ι) : E := Φ.V b (traceVec n μ)

variable (Φ) in
/-- `S` is Hilbert–Schmidt with respect to the frame. -/
abbrev HS (S : E →L[ℂ] E) : Prop := Summable fun b => ‖S (Φ.ev b)‖ ^ 2

variable (Φ) in
/-- The squared Hilbert–Schmidt norm. -/
def hs (S : E →L[ℂ] E) : ℝ := ∑' b, ‖S (Φ.ev b)‖ ^ 2

theorem hasSum_blk {S : E →L[ℂ] E} (hS : S ∈ Φ.Loc) (b : ι) :
    HasSum (fun a => ‖Φ.blk a b S (traceVec n μ)‖ ^ 2) (‖S (Φ.ev b)‖ ^ 2) := by
  have := Φ.parseval (S (Φ.ev b))
  rwa [← mul_ap, loc_supp hS] at this

theorem sum_star_le {S : E →L[ℂ] E} (hS : S ∈ Φ.Loc) (h : Φ.HS S) (G : Finset ι) :
    ∑ b ∈ G, ‖(star S) (Φ.ev b)‖ ^ 2 ≤ Φ.hs S := by
  have hsum : HasSum (fun a => ∑ b ∈ G, ‖Φ.blk b a S (traceVec n μ)‖ ^ 2)
      (∑ b ∈ G, ‖(star S) (Φ.ev b)‖ ^ 2) := by
    refine hasSum_sum fun b _ => ?_
    convert hasSum_blk (loc_star hS) b using 2 with a
    rw [← star_blk, norm_star_apply_traceVec (loc_blk hS b a)]
  refine hasSum_le (fun a => ?_) hsum h.hasSum
  exact sum_le_hasSum G (fun _ _ => by positivity) (hasSum_blk hS a)

theorem HS.star {S : E →L[ℂ] E} (h : Φ.HS S) (hS : S ∈ Φ.Loc) : Φ.HS (star S) :=
  summable_of_sum_le (fun _ => by positivity) (sum_star_le hS h)

theorem hs_star {S : E →L[ℂ] E} (h : Φ.HS S) (hS : S ∈ Φ.Loc) : Φ.hs (star S) = Φ.hs S := by
  refine le_antisymm (Real.tsum_le_of_sum_le (fun _ => by positivity) (sum_star_le hS h)) ?_
  have := sum_star_le (loc_star hS) (h.star hS)
  rw [star_star] at this
  exact Real.tsum_le_of_sum_le (fun _ => by positivity) this

theorem sq_mul_le (T S : E →L[ℂ] E) (x : E) : ‖(T * S) x‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖S x‖ ^ 2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2

theorem HS.lmul {S : E →L[ℂ] E} (h : Φ.HS S) (T : E →L[ℂ] E) : Φ.HS (T * S) :=
  Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun b => sq_mul_le T S (Φ.ev b))
    (Summable.mul_left (‖T‖ ^ 2) h)

theorem hs_mul_le {S : E →L[ℂ] E} (h : Φ.HS S) (T : E →L[ℂ] E) :
    Φ.hs (T * S) ≤ ‖T‖ ^ 2 * Φ.hs S := by
  rw [hs, hs, ← tsum_mul_left]
  exact (HS.lmul h T).tsum_le_tsum (fun _ => sq_mul_le T S _) (Summable.mul_left _ h)

theorem HS.add {S T : E →L[ℂ] E} (hS : Φ.HS S) (hT : Φ.HS T) : Φ.HS (S + T) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun b => ?_)
    ((Summable.add hS hT).mul_left 2)
  have := norm_add_le (S (Φ.ev b)) (T (Φ.ev b))
  change ‖S (Φ.ev b) + T (Φ.ev b)‖ ^ 2 ≤ _
  nlinarith [norm_nonneg (S (Φ.ev b) + T (Φ.ev b)),
    sq_nonneg (‖S (Φ.ev b)‖ - ‖T (Φ.ev b)‖)]

theorem HS.sub {S T : E →L[ℂ] E} (hS : Φ.HS S) (hT : Φ.HS T) : Φ.HS (S - T) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun b => ?_)
    ((Summable.add hS hT).mul_left 2)
  have := norm_sub_le (S (Φ.ev b)) (T (Φ.ev b))
  change ‖S (Φ.ev b) - T (Φ.ev b)‖ ^ 2 ≤ _
  nlinarith [norm_nonneg (S (Φ.ev b) - T (Φ.ev b)),
    sq_nonneg (‖S (Φ.ev b)‖ - ‖T (Φ.ev b)‖)]

variable (Φ) in
/-- The real part of the trace `∑ ⟨e_b, A e_b⟩`. -/
def tr (A : E →L[ℂ] E) : ℝ := ∑' b, (⟪Φ.ev b, A (Φ.ev b)⟫_ℂ).re

theorem polar (x y : E) : (⟪x, y⟫_ℂ).re = (‖x + y‖ ^ 2 - ‖x - y‖ ^ 2) / 4 := by
  rw [← re_inner_self, ← re_inner_self]
  have : (⟪y, x⟫_ℂ).re = (⟪x, y⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) y x
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    Complex.add_re, Complex.sub_re, this]
  ring

theorem hasSum_tr {S T : E →L[ℂ] E} (hS : Φ.HS S) (hT : Φ.HS T) :
    HasSum (fun b => (⟪Φ.ev b, (star S * T) (Φ.ev b)⟫_ℂ).re)
      ((Φ.hs (S + T) - Φ.hs (S - T)) / 4) := by
  have := ((Summable.hasSum (hS.add hT)).sub (Summable.hasSum (hS.sub hT))).div_const 4
  convert this using 2 with b
  · rw [inner_star_mul, polar]; rfl
  · rfl

theorem tr_eq {S T : E →L[ℂ] E} (hS : Φ.HS S) (hT : Φ.HS T) :
    Φ.tr (star S * T) = (Φ.hs (S + T) - Φ.hs (S - T)) / 4 := (hasSum_tr hS hT).tsum_eq

theorem tr_comm {S T : E →L[ℂ] E} (hS : Φ.HS S) (hT : Φ.HS T) (lS : S ∈ Φ.Loc)
    (lT : T ∈ Φ.Loc) : Φ.tr (star S * T) = Φ.tr (T * star S) := by
  have := tr_eq (hT.star lT) (hS.star lS)
  rw [star_star] at this
  have ladd : S + T ∈ Φ.Loc :=
    loc_binop (· + ·) continuous_add (fun _ _ _ => Corner.add) lS lT
  rw [this, tr_eq hS hT, add_comm (star T), ← star_add, hs_star (hS.add hT) ladd]
  congr 2
  rw [← hs_star (hS.sub hT) (loc_sub lS lT), star_sub]
  exact tsum_congr fun b => by rw [← norm_neg]; congr 2; simp

theorem tr_self (S : E →L[ℂ] E) : Φ.tr (star S * S) = Φ.hs S := by
  simp only [tr, hs, inner_star_mul, re_inner_self]

theorem tr_sub {S T T' : E →L[ℂ] E} (hS : Φ.HS S) (hT : Φ.HS T) (hT' : Φ.HS T') :
    Φ.tr (star S * (T - T')) = Φ.tr (star S * T) - Φ.tr (star S * T') := by
  rw [tr_eq hS hT, tr_eq hS hT']
  refine HasSum.tsum_eq ?_
  convert (hasSum_tr hS hT).sub (hasSum_tr hS hT') using 2 with b
  simp [mul_sub]

theorem abs_tr_le {S : E →L[ℂ] E} (hS : Φ.HS S) (T : E →L[ℂ] E) :
    |Φ.tr (star S * (T * S))| ≤ ‖T‖ * Φ.hs S := by
  rw [tr, ← Real.norm_eq_abs]
  refine tsum_of_norm_bounded ((Summable.hasSum hS).mul_left ‖T‖) fun b => ?_
  rw [inner_star_mul, Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  have := T.le_opNorm (S (Φ.ev b))
  rw [mul_ap]
  nlinarith [norm_nonneg (S (Φ.ev b))]

/-! ### Close projections have the same trace -/

/-- `K ^ j * P`, kept inside `Loc`. -/
def pw (K P : E →L[ℂ] E) : ℕ → E →L[ℂ] E
  | 0 => P
  | j + 1 => K * pw K P j

theorem pw_loc {K P : E →L[ℂ] E} (hK : K ∈ Φ.Loc) (hP : P ∈ Φ.Loc) (j : ℕ) :
    pw K P j ∈ Φ.Loc := by
  induction j with
  | zero => exact hP
  | succ j ih => exact loc_mul hK ih

theorem pw_hs {K P : E →L[ℂ] E} (hP : Φ.HS P) (j : ℕ) : Φ.HS (pw K P j) := by
  induction j with
  | zero => exact hP
  | succ j ih => exact HS.lmul ih K

theorem pw_eq (K P : E →L[ℂ] E) (j : ℕ) : pw K P j = K ^ j * P := by
  induction j with
  | zero => simp [pw]
  | succ j ih => rw [pw, ih, pow_succ', mul_assoc]

theorem tr_step {K P Q : E →L[ℂ] E} (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hK : K * P = P - P * Q * P) (cP : Commute K P) (cQ : Commute K Q) (sP : Φ.HS P)
    (j : ℕ) :
    Φ.tr (P * (K ^ j * P)) - Φ.tr (P * (K ^ (j + 1) * P)) =
      Φ.tr (star (Q * P) * (K ^ j * (Q * P))) := by
  have s1 := pw_hs (K := K) sP j
  have s2 := pw_hs (K := K) sP (j + 1)
  rw [pw_eq] at s1 s2
  have := tr_sub sP s1 s2
  rw [hP.isSelfAdjoint.star_eq] at this
  rw [← this]
  congr 1
  have e1 : K ^ j * P - K ^ (j + 1) * P = K ^ j * (P * Q * P) := by
    rw [pow_succ, mul_assoc, hK]; noncomm_ring
  rw [e1, star_mul, hP.isSelfAdjoint.star_eq, hQ.isSelfAdjoint.star_eq]
  have c1 := ((cP.mul_right cQ).pow_left j).eq
  have c2 := (cP.pow_left j).eq
  have pp' : ∀ x, P * (P * x) = P * x := fun x => by rw [← mul_assoc, hP.isIdempotentElem.eq]
  have qq' : ∀ x, Q * (Q * x) = Q * x := fun x => by rw [← mul_assoc, hQ.isIdempotentElem.eq]
  rw [← mul_assoc (P * Q), ← c1, ← mul_assoc P, ← c2]
  simp only [mul_assoc, pp', qq']

theorem abs_tr_pow_le {K P : E →L[ℂ] E} (hP : IsStarProjection P) (sP : Φ.HS P)
    (hK : ‖K‖ ≤ 1 / 2) (j : ℕ) : |Φ.tr (P * (K ^ j * P))| ≤ (1 / 2) ^ j * Φ.hs P := by
  have := abs_tr_le sP (K ^ j)
  rw [hP.isSelfAdjoint.star_eq] at this
  refine this.trans (mul_le_mul_of_nonneg_right ?_ (tsum_nonneg fun _ => sq_nonneg _))
  have h0 : ‖K ^ j‖ ≤ ‖K‖ ^ j := by
    rcases j with _ | j
    · rw [pow_zero, pow_zero]; exact norm_id_le
    · exact norm_pow_le' K j.succ_pos
  exact h0.trans (pow_le_pow_left₀ (norm_nonneg _) hK j)

/-- Two projections at distance at most `1/2` have the same trace. -/
theorem hs_eq_of_close {P Q : E →L[ℂ] E} (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (lP : P ∈ Φ.Loc) (lQ : Q ∈ Φ.Loc) (sP : Φ.HS P) (sQ : Φ.HS Q) (hd : ‖P - Q‖ ≤ 1 / 2) :
    Φ.hs P = Φ.hs Q := by
  have pp := hP.isIdempotentElem.eq
  have qq := hQ.isIdempotentElem.eq
  have pp' : ∀ x, P * (P * x) = P * x := fun x => by rw [← mul_assoc, pp]
  have qq' : ∀ x, Q * (Q * x) = Q * x := fun x => by rw [← mul_assoc, qq]
  set K := (P - Q) * (P - Q) with hKdef
  have lK : K ∈ Φ.Loc := loc_mul (loc_sub lP lQ) (loc_sub lP lQ)
  have kP : K * P = P - P * Q * P := by
    simp only [hKdef, mul_sub, sub_mul, mul_assoc, pp, qq, pp', qq']; abel
  have kP' : P * K = P - P * Q * P := by
    simp only [hKdef, mul_sub, sub_mul, mul_assoc, pp, qq, pp', qq']; abel
  have kQ : K * Q = Q - Q * P * Q := by
    simp only [hKdef, mul_sub, sub_mul, mul_assoc, pp, qq, pp', qq']; abel
  have kQ' : Q * K = Q - Q * P * Q := by
    simp only [hKdef, mul_sub, sub_mul, mul_assoc, pp, qq, pp', qq']; abel
  have cP : Commute K P := kP.trans kP'.symm
  have cQ : Commute K Q := kQ.trans kQ'.symm
  have sK : star K = K := by
    rw [hKdef, star_mul, star_sub, hP.isSelfAdjoint.star_eq, hQ.isSelfAdjoint.star_eq]
  have nK : ‖K‖ ≤ 1 / 2 := (norm_mul_le _ _).trans (by nlinarith [norm_nonneg (P - Q)])
  have key : ∀ j, Φ.tr (P * (K ^ j * P)) - Φ.tr (Q * (K ^ j * Q)) = Φ.hs P - Φ.hs Q := by
    intro j
    induction j with
    | zero =>
      have a := tr_self (Φ := Φ) P
      have b := tr_self (Φ := Φ) Q
      rw [hP.isSelfAdjoint.star_eq] at a
      rw [hQ.isSelfAdjoint.star_eq] at b
      simp [a, b]
    | succ j ih =>
      have a := tr_step hP hQ kP cP cQ sP j
      have b := tr_step hQ hP kQ cQ cP sQ j
      have s1 := HS.lmul sP Q
      have s2 := pw_hs (K := K) s1 j
      have l2 := pw_loc lK (loc_mul lQ lP) j
      rw [pw_eq] at s2 l2
      rw [tr_comm s1 s2 (loc_mul lQ lP) l2] at a
      have e : K ^ j * (Q * P) * star (Q * P) = star (P * Q) * (K ^ j * (P * Q)) := by
        rw [star_mul, star_mul, hP.isSelfAdjoint.star_eq, hQ.isSelfAdjoint.star_eq]
        have : Q * P * (K ^ j * (P * Q)) = K ^ j * (Q * (P * (P * Q))) := by
          rw [← mul_assoc, ((cQ.mul_right cP).pow_left j).eq.symm, mul_assoc, mul_assoc]
        rw [this]; simp only [mul_assoc, pp']
      rw [e, ← b] at a
      linarith
  have bound : ∀ j : ℕ, |Φ.hs P - Φ.hs Q| ≤ (1 / 2) ^ j * (Φ.hs P + Φ.hs Q) := fun j => by
    rw [← key j, mul_add]
    exact (abs_sub _ _).trans (add_le_add (abs_tr_pow_le hP sP nK j)
      (abs_tr_pow_le hQ sQ nK j))
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
    (by norm_num)).mul_const (Φ.hs P + Φ.hs Q)
  rw [zero_mul] at t
  exact sub_eq_zero.1 (abs_nonpos_iff.1 (ge_of_tendsto' t bound))

/-! ### The transfer theorem -/

theorem Corner.ev_eq_zero {F : Finset ι} {T : E →L[ℂ] E} (h : Φ.Corner F T) {b : ι}
    (hb : b ∉ F) : T (Φ.ev b) = 0 := by
  rw [← h.2.1, mul_ap, ev, Φ.cut_V_of_notMem hb, map_zero]

theorem Corner.hs {F : Finset ι} {T : E →L[ℂ] E} (h : Φ.Corner F T) : Φ.HS T :=
  summable_of_ne_finset_zero (s := F) fun b hb => by simp [h.ev_eq_zero hb]

/-- The trace of a projection in `Loc` lies in `traceRange`. -/
theorem hs_mem_traceRange {P : E →L[ℂ] E} (hP : IsStarProjection P) (lP : P ∈ Φ.Loc)
    (sP : Φ.HS P) : Φ.hs P ∈ traceRange n μ := by
  classical
  obtain ⟨A, ⟨F, hA⟩, hd⟩ := Metric.mem_closure_iff.1 lP (1 / 200) (by norm_num)
  rw [dist_eq_norm] at hd
  have h1 : ‖(1 : E →L[ℂ] E)‖ ≤ 1 := norm_id_le
  set a : E →L[ℂ] E := (1 / 2 : ℂ) • (A + star A) with hadef
  have ha : Φ.Corner F a := (hA.add hA.star).smul _
  have hhalf : star (1 / 2 : ℂ) = 1 / 2 := by simp
  have hsa : star a = a := by rw [hadef, star_smul, hhalf, star_add, star_star, add_comm]
  have hda : ‖a - P‖ ≤ 1 / 200 := by
    have e : a - P = (1 / 2 : ℂ) • ((A - P) + star (A - P)) := by
      rw [hadef, star_sub, hP.isSelfAdjoint.star_eq]; module
    rw [e, norm_smul]
    have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
    rw [this]
    have := norm_add_le (A - P) (star (A - P))
    rw [norm_star, norm_sub_rev] at this
    linarith
  have nP := hP.norm_le
  have na : ‖a‖ ≤ 3 / 2 := by linarith [norm_le_insert' a P]
  have ne : ‖a * a - a‖ ≤ 1 / 40 := by
    have e : a * a - a = (a - P) * a + P * (a - P) - (a - P) := by
      rw [sub_mul, mul_sub, hP.isIdempotentElem.eq]; abel
    rw [e]
    have b1 := (norm_mul_le (a - P) a).trans (mul_le_mul hda na (norm_nonneg _) (by norm_num))
    have b2 := (norm_mul_le P (a - P)).trans (mul_le_mul nP hda (norm_nonneg _) (by norm_num))
    have b3 := norm_add_le ((a - P) * a) (P * (a - P))
    have b4 := norm_sub_le ((a - P) * a + P * (a - P)) (a - P)
    linarith
  obtain ⟨Q, hQ, pQ, dQ⟩ := exists_proj_near (S := {T | Φ.Corner F T}) (isClosed_corner F)
    (fun _ h _ h' => Corner.add h h') (fun _ h _ h' => Corner.sub h h')
    (fun _ h _ h' => Corner.mul h h') h1 ha hsa na ne
  have hQ : Φ.Corner F Q := hQ
  rw [hs_eq_of_close hP pQ lP hQ.loc sP hQ.hs (by
    rw [norm_sub_rev]; linarith [norm_sub_le_norm_sub_add_norm_sub Q a P])]
  let M : Matrix F F (Op n μ) := Matrix.of fun i j => Φ.blk i j Q
  have hM : IsStarProjection M := by
    constructor
    · ext i j : 1
      change ∑ c : F, Φ.blk i c Q * Φ.blk c j Q = Φ.blk i j Q
      rw [Finset.sum_coe_sort F fun c => Φ.blk i c Q * Φ.blk c j Q, ← blk_mul_of_cut hQ.2.1,
        pQ.isIdempotentElem.eq]
    · ext i j : 1
      change star (Φ.blk j i Q) = Φ.blk i j Q
      rw [star_blk, pQ.isSelfAdjoint.star_eq]
  convert mem_traceRange M (fun i j => hQ.2.2 i j) hM using 1
  have := tr_self (Φ := Φ) Q
  rw [pQ.isSelfAdjoint.star_eq, pQ.isIdempotentElem.eq] at this
  rw [← this, tr, tsum_eq_sum (s := F) fun b hb => by simp [hQ.ev_eq_zero hb],
    ← Finset.sum_coe_sort F]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [trace_eq_re, ctrace]
  change _ = (⟪_, adjoint (Φ.V i) (Q (Φ.V i _))⟫_ℂ).re
  rw [adjoint_inner_right]; rfl

end Frame

end

end GapLabelling.Oper
end
