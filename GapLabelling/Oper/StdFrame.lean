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
# The standard frame and operators given by blocks

`StdH n μ ι = ℓ²(ι, Hilbert n μ)` carries the frame `stdFrame n μ ι` with `supp = 1`.
`ofBlocks B h` is the operator with blocks `B a b` when the blocks satisfy Schur bounds.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace GapLabelling.Oper

open MeasureTheory Filter Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal ComplexConjugate lp

noncomputable section

/-! ### Hilbert sums of copies of one space -/

section Sum

variable {ι H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The Hilbert sum of copies of `H` indexed by `ι`. -/
abbrev HSum (ι H : Type) [NormedAddCommGroup H] : Type := lp (fun _ : ι => H) 2

theorem hasSum_sq (x : HSum ι H) : HasSum (fun a => ‖x a‖ ^ 2) (‖x‖ ^ 2) := by
  simpa using lp.hasSum_norm (p := 2) (by norm_num) x

theorem memℓp_two {f : ι → H} {C : ℝ} (h : ∀ s : Finset ι, ∑ a ∈ s, ‖f a‖ ^ 2 ≤ C) :
    Memℓp f 2 := memℓp_gen' (C := C) (by simpa using h)

theorem norm_sq_le_of_sum {x : HSum ι H} {C : ℝ} (h : ∀ s : Finset ι, ∑ a ∈ s, ‖x a‖ ^ 2 ≤ C) :
    ‖x‖ ^ 2 ≤ C := (hasSum_sq x).tsum_eq ▸ Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) h

open Classical in
/-- Inclusion of the copy `a`. -/
def incl (a : ι) : H →L[ℂ] HSum ι H := lp.singleContinuousLinearMap ℂ (fun _ : ι => H) 2 a

/-- Evaluation at `a`. -/
def evl (a : ι) : HSum ι H →L[ℂ] H := lp.evalCLM ℂ (fun _ : ι => H) 2 a

@[simp] theorem evl_apply (a : ι) (x : HSum ι H) : evl a x = x a := rfl

open Classical in
theorem incl_def (a : ι) (x : H) : incl a x = lp.single (E := fun _ : ι => H) 2 a x := rfl

@[simp] theorem incl_apply_self (a : ι) (x : H) : incl a x a = x := by
  classical rw [incl_def]; exact lp.single_apply_self (E := fun _ : ι => H) 2 a x

theorem incl_apply_ne {a b : ι} (h : b ≠ a) (x : H) : incl a x b = 0 := by
  classical rw [incl_def]; exact lp.single_apply_ne (E := fun _ : ι => H) 2 a x h

theorem inner_incl_left (a : ι) (x : H) (y : HSum ι H) : ⟪incl a x, y⟫_ℂ = ⟪x, y a⟫_ℂ := by
  classical rw [incl_def]; exact lp.inner_single_left (G := fun _ : ι => H) a x y

theorem inner_incl_right (a : ι) (x : H) (y : HSum ι H) : ⟪y, incl a x⟫_ℂ = ⟪y a, x⟫_ℂ := by
  classical rw [incl_def]; exact lp.inner_single_right (G := fun _ : ι => H) a x y

theorem adjoint_incl (a : ι) : adjoint (incl (H := H) a) = evl a := by
  ext1 y
  exact ext_inner_left ℂ fun x => by rw [adjoint_inner_right, inner_incl_left]; rfl

theorem adjoint_evl (a : ι) : adjoint (evl (H := H) a) = incl a := by
  rw [← adjoint_incl, adjoint_adjoint]

theorem norm_incl (a : ι) (x : H) : ‖incl a x‖ = ‖x‖ := by
  classical rw [incl_def]; exact lp.norm_single (E := fun _ : ι => H) (by norm_num) a x

theorem hasSum_incl (x : HSum ι H) : HasSum (fun a => incl a (x a)) x := by
  classical exact lp.hasSum_single (E := fun _ : ι => H) (by norm_num) x

theorem hsum_ext {x y : HSum ι H} (h : ∀ a, x a = y a) : x = y := lp.ext (funext h)

/-! #### The Schur test -/

/-- Schur bounds for a family of blocks: all row and column sums of `‖B a b‖` are at most
`R`. -/
structure SchurBound (B : ι → ι → H →L[ℂ] H) (R : ℝ) : Prop where
  nonneg : 0 ≤ R
  row : ∀ a (s : Finset ι), ∑ b ∈ s, ‖B a b‖ ≤ R
  col : ∀ b (s : Finset ι), ∑ a ∈ s, ‖B a b‖ ≤ R

variable {B : ι → ι → H →L[ℂ] H} {R : ℝ}

theorem SchurBound.summable_row (h : SchurBound B R) (a : ι) : Summable fun b => ‖B a b‖ :=
  summable_of_sum_le (fun _ => norm_nonneg _) (h.row a)

theorem SchurBound.summable_col (h : SchurBound B R) (b : ι) : Summable fun a => ‖B a b‖ :=
  summable_of_sum_le (fun _ => norm_nonneg _) (h.col b)

theorem SchurBound.row_le (h : SchurBound B R) (a : ι) : ∑' b, ‖B a b‖ ≤ R :=
  Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) (h.row a)

theorem SchurBound.col_le (h : SchurBound B R) (b : ι) : ∑' a, ‖B a b‖ ≤ R :=
  Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) (h.col b)

theorem le_norm_hsum (x : HSum ι H) (a : ι) : ‖x a‖ ≤ ‖x‖ :=
  lp.norm_apply_le_norm (by norm_num) x a

theorem SchurBound.summable_w (h : SchurBound B R) (x : HSum ι H) (a : ι) :
    Summable fun b => ‖B a b‖ * ‖x b‖ ^ 2 :=
  Summable.of_nonneg_of_le (fun _ => by positivity)
    (fun b => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (le_norm_hsum x b) 2) (norm_nonneg _))
    ((h.summable_row a).mul_right _)

theorem SchurBound.summable_apply (h : SchurBound B R) (x : HSum ι H) (a : ι) :
    Summable fun b => B a b (x b) :=
  Summable.of_norm_bounded ((h.summable_row a).mul_right ‖x‖) fun b =>
    ((B a b).le_opNorm _).trans (mul_le_mul_of_nonneg_left (le_norm_hsum x b) (norm_nonneg _))

theorem SchurBound.row_sq_le (h : SchurBound B R) (x : HSum ι H) (a : ι) :
    ‖∑' b, B a b (x b)‖ ^ 2 ≤ R * ∑' b, ‖B a b‖ * ‖x b‖ ^ 2 := by
  have s1 : Summable fun b => ‖B a b‖ * ‖x b‖ :=
    Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun b => mul_le_mul_of_nonneg_left (le_norm_hsum x b) (norm_nonneg _))
      ((h.summable_row a).mul_right _)
  have n1 : ‖∑' b, B a b (x b)‖ ≤ ∑' b, ‖B a b‖ * ‖x b‖ :=
    tsum_of_norm_bounded s1.hasSum fun b => (B a b).le_opNorm _
  refine (pow_le_pow_left₀ (norm_nonneg _) n1 2).trans ?_
  have t : Tendsto (fun s : Finset ι => ∑ b ∈ s, ‖B a b‖ * ‖x b‖) atTop
      (𝓝 (∑' b, ‖B a b‖ * ‖x b‖)) := s1.hasSum
  refine le_of_tendsto' (t.pow 2) fun s => ?_
  have a2 : (∑ b ∈ s, ‖B a b‖ * ‖x b‖) ^ 2 ≤
      (∑ b ∈ s, ‖B a b‖) * ∑ b ∈ s, ‖B a b‖ * ‖x b‖ ^ 2 :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => norm_nonneg _)
      (fun _ _ => by positivity) fun _ _ => le_of_eq (by ring)
  exact a2.trans (mul_le_mul (h.row a s)
    ((h.summable_w x a).sum_le_tsum s fun _ _ => by positivity) (by positivity) h.nonneg)

theorem SchurBound.sum_sq_le (h : SchurBound B R) (x : HSum ι H) (s : Finset ι) :
    ∑ a ∈ s, ‖∑' b, B a b (x b)‖ ^ 2 ≤ (R * ‖x‖) ^ 2 := by
  have hs : HasSum (fun b => ∑ a ∈ s, ‖B a b‖ * ‖x b‖ ^ 2)
      (∑ a ∈ s, ∑' b, ‖B a b‖ * ‖x b‖ ^ 2) :=
    hasSum_sum fun a _ => (h.summable_w x a).hasSum
  have : ∑ a ∈ s, ∑' b, ‖B a b‖ * ‖x b‖ ^ 2 ≤ R * ‖x‖ ^ 2 := by
    refine hasSum_le (fun b => ?_) hs ((hasSum_sq x).mul_left R)
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (h.col b s) (sq_nonneg _)
  calc ∑ a ∈ s, ‖∑' b, B a b (x b)‖ ^ 2 ≤ ∑ a ∈ s, R * ∑' b, ‖B a b‖ * ‖x b‖ ^ 2 :=
        Finset.sum_le_sum fun a _ => h.row_sq_le x a
    _ ≤ R * (R * ‖x‖ ^ 2) := by
        rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left this h.nonneg
    _ = _ := by ring

/-- The operator on `HSum ι H` with blocks `B a b` (from copy `b` to copy `a`). -/
def ofBlocks (B : ι → ι → H →L[ℂ] H) (h : SchurBound B R) : HSum ι H →L[ℂ] HSum ι H :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun a => ∑' b, B a b (x b), memℓp_two (h.sum_sq_le x)⟩
      map_add' := fun x y => hsum_ext fun a => by
        change ∑' b, B a b (x b + y b) = (∑' b, B a b (x b)) + ∑' b, B a b (y b)
        simp only [map_add]
        exact (h.summable_apply x a).tsum_add (h.summable_apply y a)
      map_smul' := fun c x => hsum_ext fun a => by
        change ∑' b, B a b (c • x b) = c • ∑' b, B a b (x b)
        simp only [map_smul]
        exact tsum_const_smul'' c } R fun x =>
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg h.nonneg (norm_nonneg _))).1
      (norm_sq_le_of_sum (h.sum_sq_le x))

theorem ofBlocks_apply (h : SchurBound B R) (x : HSum ι H) (a : ι) :
    ofBlocks B h x a = ∑' b, B a b (x b) := rfl

theorem norm_ofBlocks_le (h : SchurBound B R) : ‖ofBlocks B h‖ ≤ R :=
  LinearMap.mkContinuous_norm_le _ h.nonneg _

theorem ofBlocks_incl (h : SchurBound B R) (a b : ι) (x : H) :
    ofBlocks B h (incl b x) a = B a b x := by
  rw [ofBlocks_apply, tsum_eq_single b fun c hc => by rw [incl_apply_ne hc, map_zero],
    incl_apply_self]

/-- Finite propagation: blocks of norm at most `M`, at most `d` nonzero in each row and
column. -/
theorem SchurBound.of_finite {M : ℝ} {d : ℕ} (hM : 0 ≤ M) (hB : ∀ a b, ‖B a b‖ ≤ M)
    (row col : ι → Finset ι) (hrow : ∀ a b, B a b ≠ 0 → b ∈ row a)
    (hcol : ∀ a b, B a b ≠ 0 → a ∈ col b) (hr : ∀ a, (row a).card ≤ d)
    (hc : ∀ b, (col b).card ≤ d) : SchurBound B (d * M) := by
  classical
  have key : ∀ (f : ι → H →L[ℂ] H) (t : Finset ι), (∀ i, ‖f i‖ ≤ M) →
      (∀ i, f i ≠ 0 → i ∈ t) → t.card ≤ d → ∀ s : Finset ι, ∑ i ∈ s, ‖f i‖ ≤ d * M := by
    intro f t hf ht hd s
    rw [← Finset.sum_filter_of_ne (p := (· ∈ t)) fun i _ hi => ht i (norm_ne_zero_iff.1 hi)]
    calc ∑ i ∈ s.filter (· ∈ t), ‖f i‖ ≤ ∑ i ∈ s.filter (· ∈ t), M :=
          Finset.sum_le_sum fun i _ => hf i
      _ ≤ d * M := by
          rw [Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ hM
          exact_mod_cast (Finset.card_le_card fun i hi => (Finset.mem_filter.1 hi).2).trans hd
  exact ⟨by positivity, fun a => key _ _ (hB a) (hrow a) (hr a),
    fun b => key (fun a => B a b) _ (fun a => hB a b) (fun a => hcol a b) (hc b)⟩

/-- A diagonal family. -/
theorem SchurBound.diag [DecidableEq ι] {D : ι → H →L[ℂ] H} (hR : 0 ≤ R)
    (hD : ∀ a, ‖D a‖ ≤ R) : SchurBound (fun a b => if a = b then D a else 0) R := by
  have key : ∀ (c : ι) (f : ι → H →L[ℂ] H), ‖f c‖ ≤ R → (∀ i, i ≠ c → f i = 0) →
      ∀ s : Finset ι, ∑ i ∈ s, ‖f i‖ ≤ R := fun c f hc hf s => by
    by_cases hs : c ∈ s
    · rwa [Finset.sum_eq_single_of_mem c hs fun i _ hi => by rw [hf i hi, norm_zero]]
    · rwa [Finset.sum_eq_zero fun i hi => by rw [hf i fun e => hs (e ▸ hi), norm_zero]]
  exact ⟨hR, fun a => key a _ (by simpa using hD a) fun i hi => ite_eq_right (Ne.symm hi),
    fun b => key b _ (by simpa using hD b) fun i hi => ite_eq_right hi⟩

end Sum

/-! ### The standard frame -/

variable (n : ℕ) {X : Type} [MeasurableSpace X] (μ : Measure X) (ι : Type)

/-- The space of the standard frame. -/
abbrev StdH : Type := HSum ι (Hilbert n μ)

/-- The standard frame on `ℓ²(ι, Hilbert n μ)`. -/
def stdFrame : Frame n μ ι (StdH n μ ι) where
  V := incl
  supp := 1
  inner_same a x y := by rw [inner_incl_left, incl_apply_self]
  inner_ne a b h x y := by rw [inner_incl_left, incl_apply_ne h, inner_zero_right]
  supp_V _ _ := rfl
  star_supp := star_one _
  parseval x := by simp only [adjoint_incl]; exact hasSum_sq x

variable {n μ ι}

@[simp] theorem stdFrame_V (a : ι) : (stdFrame n μ ι).V a = incl a := rfl
@[simp] theorem stdFrame_supp : (stdFrame n μ ι).supp = 1 := rfl
@[simp] theorem stdFrame_C (a : ι) : (stdFrame n μ ι).C a = evl a := adjoint_incl a

theorem stdFrame_blk (a b : ι) (T : StdH n μ ι →L[ℂ] StdH n μ ι) (x : Hilbert n μ) :
    (stdFrame n μ ι).blk a b T x = T (incl b x) a := by
  rw [Frame.blk_apply, stdFrame_C]; rfl

theorem blk_ofBlocks {B : ι → ι → Op n μ} {R : ℝ} (h : SchurBound B R) (a b : ι) :
    (stdFrame n μ ι).blk a b (ofBlocks B h) = B a b := by
  ext1 x; rw [stdFrame_blk, ofBlocks_incl]

namespace Frame

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {Φ : Frame n μ ι E}

theorem norm_single_le (a b : ι) (B : Op n μ) : ‖Φ.single a b B‖ ≤ ‖B‖ := by
  refine opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  rw [single_apply, norm_V]
  refine (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  have h1 : ‖Φ.C b x‖ ^ 2 ≤ ‖Φ.supp x‖ ^ 2 := le_hasSum (hasSum_C _) b fun _ _ => sq_nonneg _
  exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1).trans
    ((Φ.supp.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) norm_supp_le))

variable [TopologicalSpace X] [AddAction (Lattice n) X]

theorem mul_cut_single_mem_loc {T : E →L[ℂ] E} (hT : Φ.supp * T = T) (b : ι)
    (hB : ∀ a, Φ.blk a b T ∈ crossedProduct n μ) (hs : Summable fun a => ‖Φ.blk a b T‖) :
    T * Φ.cut {b} ∈ Φ.Loc := by
  have hs' : Summable fun a => Φ.single a b (Φ.blk a b T) :=
    Summable.of_norm_bounded hs fun a => norm_single_le a b _
  have e : T * Φ.cut {b} = ∑' a, Φ.single a b (Φ.blk a b T) := by
    ext1 x
    have h1 := (apply ℂ E x).hasSum hs'.hasSum
    have h2 := hasSum_V_C (Φ := Φ) (T (Φ.V b (Φ.C b x)))
    rw [← mul_ap, hT] at h2
    rw [mul_ap, cut_apply, Finset.sum_singleton]
    exact h2.unique h1
  rw [e]
  exact isClosed_loc.mem_of_tendsto hs'.hasSum
    (.of_forall fun s => sum_mem_loc s fun a _ => single_mem_loc a b (hB a))

theorem mul_cut_mem_loc {T : E →L[ℂ] E} (h : ∀ b, T * Φ.cut {b} ∈ Φ.Loc) (F : Finset ι) :
    T * Φ.cut F ∈ Φ.Loc := by
  have : T * Φ.cut F = ∑ b ∈ F, T * Φ.cut {b} := by simp [cut, Finset.mul_sum]
  rw [this]; exact sum_mem_loc _ fun b _ => h b

/-- An operator supported in `supp` whose blocks lie in the crossed product and whose rows
and columns are absolutely summable in norm is a multiplier. -/
theorem mem_mult_of_summable {T : E →L[ℂ] E} (hl : Φ.supp * T = T) (hr : T * Φ.supp = T)
    (hB : ∀ a b, Φ.blk a b T ∈ crossedProduct n μ)
    (hrow : ∀ a, Summable fun b => ‖Φ.blk a b T‖)
    (hcol : ∀ b, Summable fun a => ‖Φ.blk a b T‖) : T ∈ Φ.Mult := by
  refine mem_mult_of_cut (mul_cut_mem_loc fun b =>
    mul_cut_single_mem_loc hl b (fun a => hB a b) (hcol b)) fun F => ?_
  have := loc_star (mul_cut_mem_loc (T := star T) (fun a =>
    mul_cut_single_mem_loc (by rw [← Φ.star_supp, ← star_mul, hr]) a
      (fun b => by rw [← star_blk]; exact star_mem (hB a b))
      (by simpa only [← star_blk, show ∀ B : Op n μ, ‖star B‖ = ‖B‖ from fun B => adjoint.norm_map B] using hrow a)) F)
  rwa [star_mul, star_star, Φ.star_cut] at this

end Frame

/-- The operator given by blocks in the crossed product with Schur bounds is a multiplier
of the standard frame. -/
theorem ofBlocks_mem_mult [TopologicalSpace X] [AddAction (Lattice n) X]
    {B : ι → ι → Op n μ} {R : ℝ} (h : SchurBound B R)
    (hB : ∀ a b, B a b ∈ crossedProduct n μ) : ofBlocks B h ∈ (stdFrame n μ ι).Mult :=
  Frame.mem_mult_of_summable (one_mul _) (mul_one _)
    (fun a b => by rw [blk_ofBlocks]; exact hB a b)
    (fun a => by simpa only [blk_ofBlocks] using h.summable_row a)
    (fun b => by simpa only [blk_ofBlocks] using h.summable_col b)

/-- Operators on the standard frame are determined by their blocks. -/
theorem stdFrame_ext {S T : StdH n μ ι →L[ℂ] StdH n μ ι}
    (h : ∀ a b, (stdFrame n μ ι).blk a b S = (stdFrame n μ ι).blk a b T) : S = T := by
  have := (stdFrame n μ ι).cut_eq_of_blk (F := ∅) (T := S - T) (one_mul _) (mul_one _)
    fun a b _ => by rw [Frame.blk_sub, h, sub_self]
  rw [← sub_eq_zero, ← this.1]; simp [Frame.cut]

end

end GapLabelling.Oper
end
