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

public import GapLabelling.Arith.Step

@[expose] public section

section
/-!
# The integral of a function cut by finitely many graphs `y = m i x + c i`

The integral is a combination of the primitives `prim (m i) (c i)` at crossing abscissae,
with integer weights summing to zero along each line and at each abscissa.
-/

noncomputable section

namespace GapLabelling.Arith

open MeasureTheory Finset


/-- A finite arrangement of non-vertical lines. -/
structure Arr (ι : Type*) where
  s : Finset ι
  m : ι → ℝ
  c : ι → ℝ
  inj : ∀ i ∈ s, ∀ j ∈ s, m i = m j → c i = c j → i = j

namespace Arr

variable {ι : Type*} (A : Arr ι)

def ht (i : ι) (x : ℝ) : ℝ := A.m i * x + A.c i

/-- Abscissa of the crossing of lines `i` and `j`. -/
def xc (i j : ι) : ℝ := (A.c j - A.c i) / (A.m i - A.m j)

/-- Crossing abscissae on line `i`. -/
def cuts (i : ι) : Finset ℝ := (A.s.filter fun j => A.m i ≠ A.m j).image (A.xc i)

/-- All crossing abscissae. -/
def allCuts : Finset ℝ := A.s.biUnion A.cuts

/-- Heights at abscissa `x`. -/
def hts (x : ℝ) : Finset ℝ := A.s.image fun i => A.ht i x

variable {A}

lemma ht_sub (i j : ι) (hm : A.m i ≠ A.m j) (x : ℝ) :
    A.ht i x - A.ht j x = (A.m i - A.m j) * (x - A.xc i j) := by
  have : A.m i - A.m j ≠ 0 := sub_ne_zero.mpr hm
  unfold ht xc; field_simp; ring

lemma xc_mem {i j : ι} (hj : j ∈ A.s) (hm : A.m i ≠ A.m j) : A.xc i j ∈ A.cuts i :=
  mem_image_of_mem _ (mem_filter.mpr ⟨hj, hm⟩)

lemma cuts_sub {i : ι} (hi : i ∈ A.s) : A.cuts i ⊆ A.allCuts :=
  fun _ h => mem_biUnion.mpr ⟨i, hi, h⟩

lemma ht_ne {i j : ι} (hi : i ∈ A.s) (hj : j ∈ A.s) (hij : i ≠ j) {x : ℝ}
    (hx : x ∉ A.cuts i) : A.ht i x ≠ A.ht j x := by
  intro h
  by_cases hm : A.m i = A.m j
  · exact hij (A.inj i hi j hj hm (by unfold ht at h; rw [hm] at h; linarith))
  · have := ht_sub i j hm x
    rw [h, sub_self] at this
    rcases mul_eq_zero.mp this.symm with h' | h'
    · exact hm (sub_eq_zero.mp h')
    · exact hx (sub_eq_zero.mp h' ▸ xc_mem hj hm)

lemma ht_lt_iff {i j : ι} (hj : j ∈ A.s) {x y : ℝ} (hx : x ∉ A.cuts i) (hy : y ∉ A.cuts i)
    (hxy : SameGap (A.cuts i) x y) : A.ht j x < A.ht i x ↔ A.ht j y < A.ht i y := by
  by_cases hm : A.m i = A.m j
  · simp [ht, hm]
  · have hmem := xc_mem hj hm
    have := hxy _ hmem
    have hx' : x ≠ A.xc i j := fun e => hx (e ▸ hmem)
    have hy' : y ≠ A.xc i j := fun e => hy (e ▸ hmem)
    rw [← sub_pos, ← sub_pos (a := A.ht i y), ht_sub i j hm, ht_sub i j hm, mul_pos_iff,
      mul_pos_iff]
    rcases lt_or_gt_of_ne hx' with h1 | h1 <;> rcases lt_or_gt_of_ne hy' with h2 | h2
    · simp [sub_neg.mpr h1, sub_neg.mpr h2, not_lt.mpr h1.le, not_lt.mpr h2.le]
    · linarith [this.mpr h2.le]
    · linarith [this.mp h1.le]
    · simp [sub_pos.mpr h1, sub_pos.mpr h2, not_lt.mpr h1.le, not_lt.mpr h2.le]

variable (A) in
/-- Hypotheses on the integrand. -/
structure Good (f : ℝ → ℝ → ℤ) (R : ℝ) : Prop where
  supp : ∀ x y, f x y ≠ 0 → |x| ≤ R ∧ |y| ≤ R
  const : ∀ x y x' y', (∀ i ∈ A.s, y ≠ A.ht i x ∧ y' ≠ A.ht i x') →
    (∀ i ∈ A.s, (A.ht i x < y ↔ A.ht i x' < y')) → f x y = f x' y'

variable {f : ℝ → ℝ → ℤ} {R : ℝ}

lemma notMem_hts {x y : ℝ} : y ∉ A.hts x ↔ ∀ i ∈ A.s, y ≠ A.ht i x := by
  simp [hts, eq_comm]

lemma lt_iff_le {a b : ℝ} (h : b ≠ a) : a < b ↔ a ≤ b :=
  ⟨le_of_lt, fun h' => lt_of_le_of_ne h' h.symm⟩

lemma Good.step (hf : A.Good f R) (x : ℝ) : IsStep (A.hts x) (f x) := by
  intro y y' hy hy' h
  rw [notMem_hts] at hy hy'
  refine hf.const x y x y' (fun i hi => ⟨hy i hi, hy' i hi⟩) fun i hi => ?_
  rw [lt_iff_le (hy i hi), lt_iff_le (hy' i hi)]
  exact h _ (mem_image_of_mem _ hi)

lemma Good.zero_of (hf : A.Good f R) {x y : ℝ} (h : R < |x| ∨ R < |y|) : f x y = 0 := by
  by_contra hc
  obtain ⟨h1, h2⟩ := hf.supp x y hc
  rcases h with h | h <;> linarith

lemma exists_far (B : Finset ℝ) (R : ℝ) : ∃ M, R < M ∧ ∀ b ∈ B, |b| < M := by
  refine ⟨|R| + 1 + ∑ b ∈ B, |b|, ?_, fun b hb => ?_⟩
  · have : 0 ≤ ∑ b ∈ B, |b| := sum_nonneg fun _ _ => abs_nonneg _
    linarith [le_abs_self R]
  · have := single_le_sum (f := fun b => |b|) (fun _ _ => abs_nonneg _) hb
    linarith [abs_nonneg R]

/-- A step function vanishing far out on the left vanishes left of all breakpoints. -/
lemma left_zero {B : Finset ℝ} {g : ℝ → ℤ} (hg : IsStep B g)
    (hR : ∀ x, R < |x| → x ∉ B → g x = 0) : ∀ x, (∀ b ∈ B, x < b) → g x = 0 := by
  intro x hx
  obtain ⟨M, hM, hB⟩ := exists_far B R
  have hlt : ∀ b ∈ B, -M < b := fun b hb => (abs_lt.mp (hB b hb)).1
  refine (hg x (-M) (fun h => lt_irrefl _ (hx _ h)) (fun h => lt_irrefl _ (hlt _ h))
    fun b hb => iff_of_false (not_le.mpr (hx b hb)) (not_le.mpr (hlt b hb))).trans ?_
  exact hR _ (lt_of_lt_of_le hM (by rw [abs_neg]; exact le_abs_self M)) fun h => lt_irrefl _ (hlt _ h)

lemma Good.sum_zero (hf : A.Good f R) (x : ℝ) : ∑ b ∈ A.hts x, jmp (A.hts x) (f x) b = 0 :=
  sum_jmp (hf.step x) (left_zero (R := R) (hf.step x) fun _ h _ => hf.zero_of (Or.inr h))
    (R := R) fun _ h _ => hf.zero_of (Or.inr (lt_of_lt_of_le h (le_abs_self _)))

variable (A f) in
/-- Jump across line `i` at abscissa `x`. -/
def jump (i : ι) (x : ℝ) : ℤ := jmp (A.hts x) (f x) (A.ht i x)

lemma sum_hts {M : Type*} [AddCommMonoid M] {x : ℝ} (hx : x ∉ A.allCuts) (F : ℝ → M) :
    ∑ b ∈ A.hts x, F b = ∑ i ∈ A.s, F (A.ht i x) :=
  sum_image fun i hi j hj h => by
    by_contra hij; exact ht_ne hi hj hij (fun h' => hx (cuts_sub hi h')) h

lemma Good.inner (hf : A.Good f R) {x : ℝ} (hx : x ∉ A.allCuts) :
    ∫ y, (f x y : ℝ) = -∑ i ∈ A.s, (A.jump f i x : ℝ) * A.ht i x := by
  have := integral_step (hf.step x)
    (left_zero (R := R) (hf.step x) fun _ h _ => hf.zero_of (Or.inr h)) (hf.sum_zero x) 0 1
  simp only [zero_mul, zero_add, mul_one, one_mul, prim, zero_div] at this
  rw [this, sum_hts hx]; rfl

lemma Good.jump_sum (hf : A.Good f R) {x : ℝ} (hx : x ∉ A.allCuts) :
    ∑ i ∈ A.s, A.jump f i x = 0 := by
  have := hf.sum_zero x
  rwa [sum_hts hx] at this

/-- The two sample points determining `jump i x`. -/
lemma sample_above (i : ι) (x : ℝ) :
    (∀ j ∈ A.s, rep (A.hts x) (A.ht i x) ≠ A.ht j x) ∧
    ∀ j ∈ A.s, (A.ht j x < rep (A.hts x) (A.ht i x) ↔ A.ht j x ≤ A.ht i x) := by
  obtain ⟨h1, h2⟩ := rep_spec (A.hts x) (A.ht i x)
  rw [notMem_hts] at h1
  exact ⟨h1, fun j hj => by
    rw [lt_iff_le (h1 j hj)]; exact (h2 _ (mem_image_of_mem _ hj)).symm⟩

lemma sample_below (i : ι) (x : ℝ) :
    (∀ j ∈ A.s, lrep (A.hts x) (A.ht i x) ≠ A.ht j x) ∧
    ∀ j ∈ A.s, (A.ht j x < lrep (A.hts x) (A.ht i x) ↔ A.ht j x < A.ht i x) := by
  obtain ⟨-, h1, h2⟩ := lrep_spec (A.hts x) (A.ht i x)
  rw [notMem_hts] at h1
  exact ⟨h1, fun j hj => by
    rw [lt_iff_le (h1 j hj)]; exact h2 _ (mem_image_of_mem _ hj)⟩

lemma Good.jump_step (hf : A.Good f R) {i : ι} (hi : i ∈ A.s) :
    IsStep (A.cuts i) (A.jump f i) := by
  intro x y hx hy hxy
  obtain ⟨a1, a2⟩ := sample_above (A := A) i x
  obtain ⟨a3, a4⟩ := sample_above (A := A) i y
  obtain ⟨b1, b2⟩ := sample_below (A := A) i x
  obtain ⟨b3, b4⟩ := sample_below (A := A) i y
  unfold jump jmp
  congr 1
  · refine hf.const _ _ _ _ (fun j hj => ⟨a1 j hj, a3 j hj⟩) fun j hj => ?_
    rw [a2 j hj, a4 j hj]
    by_cases hij : i = j
    · subst hij; simp
    · rw [← lt_iff_le (ht_ne hi hj hij hx), ← lt_iff_le (ht_ne hi hj hij hy)]
      exact ht_lt_iff hj hx hy hxy
  · refine hf.const _ _ _ _ (fun j hj => ⟨b1 j hj, b3 j hj⟩) fun j hj => ?_
    rw [b2 j hj, b4 j hj]
    exact ht_lt_iff hj hx hy hxy

lemma jump_far (hf : A.Good f R) (i : ι) {x : ℝ} (hx : R < |x|) : A.jump f i x = 0 := by
  simp [jump, jmp, hf.zero_of (Or.inl hx)]

lemma IsStep.mono' {B C : Finset ℝ} {g : ℝ → ℤ} (hg : IsStep C g) (hC : C ⊆ B) : IsStep B g :=
  fun x y hx hy h => hg x y (fun h' => hx (hC h')) (fun h' => hy (hC h')) (h.mono hC)

variable (A f) in
/-- Weight of line `i` at abscissa `v`. -/
def wt (i : ι) (v : ℝ) : ℤ := jmp A.allCuts (A.jump f i) v

lemma Good.wt_ne (hf : A.Good f R) {i : ι} (hi : i ∈ A.s) {v : ℝ} (h : A.wt f i v ≠ 0) :
    v ∈ A.cuts i := by
  by_contra hc; exact h (jmp_eq_zero (hf.jump_step hi) (cuts_sub hi) hc)

lemma Good.wt_line (hf : A.Good f R) {i : ι} (hi : i ∈ A.s) :
    ∑ v ∈ A.allCuts, A.wt f i v = 0 :=
  have hg := IsStep.mono' (hf.jump_step hi) (cuts_sub hi)
  sum_jmp hg (left_zero (R := R) hg fun _ h _ => jump_far hf i h) (R := R)
    fun _ h _ => jump_far hf i (lt_of_lt_of_le h (le_abs_self _))

lemma Good.wt_cut (hf : A.Good f R) (v : ℝ) : ∑ i ∈ A.s, A.wt f i v = 0 := by
  simp only [wt, jmp, sum_sub_distrib]
  rw [hf.jump_sum (rep_spec _ v).1, hf.jump_sum (lrep_spec _ v).2.1, sub_zero]

lemma ae_notMem (B : Finset ℝ) : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ B :=
  measure_eq_zero_iff_ae_notMem.mp (B.finite_toSet.measure_zero _)

lemma integrable_step {B : Finset ℝ} {g : ℝ → ℤ} (hg : IsStep B g)
    (h0 : ∀ x, (∀ b ∈ B, x < b) → g x = 0) (hs : ∑ b ∈ B, jmp B g b = 0) (α β : ℝ) :
    Integrable fun x => (g x : ℝ) * (α * x + β) := by
  refine (integrable_finsetSum B fun b _ =>
    (integrable_bump α β b).const_mul (jmp B g b : ℝ)).congr ?_
  filter_upwards [ae_notMem B] with x hx
  rw [expand hg h0 hx]
  have hs' : ∑ b ∈ B, (jmp B g b : ℝ) = 0 := by exact_mod_cast hs
  have : ∑ b ∈ B, (jmp B g b : ℝ) * bump α β b x =
      (∑ b ∈ B, if b ≤ x then (jmp B g b : ℝ) else 0) * (α * x + β)
      - (∑ b ∈ B, (jmp B g b : ℝ)) * ((if 0 ≤ x then 1 else 0) * (α * x + β)) := by
    rw [sum_mul, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun b _ => ?_
    unfold bump; split_ifs <;> ring
  rw [this, hs']; push_cast; ring

/-- **Sweep formula.** -/
lemma Good.integral (hf : A.Good f R) :
    ∫ x, ∫ y, (f x y : ℝ) = ∑ i ∈ A.s, ∑ v ∈ A.allCuts, (A.wt f i v : ℝ) * prim (A.m i) (A.c i) v := by
  have h0 : ∀ i ∈ A.s, ∀ x, (∀ b ∈ A.allCuts, x < b) → A.jump f i x = 0 := fun i hi =>
    left_zero (R := R) (IsStep.mono' (hf.jump_step hi) (cuts_sub hi))
      fun _ h _ => jump_far hf i h
  have : (fun x => ∫ y, (f x y : ℝ)) =ᵐ[volume]
      fun x => -∑ i ∈ A.s, (A.jump f i x : ℝ) * (A.m i * x + A.c i) := by
    filter_upwards [ae_notMem A.allCuts] with x hx
    exact hf.inner hx
  rw [integral_congr_ae this, integral_neg, integral_finsetSum _ fun i hi =>
    integrable_step (IsStep.mono' (hf.jump_step hi) (cuts_sub hi)) (h0 i hi) (hf.wt_line hi) _ _,
    ← sum_neg_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [integral_step (IsStep.mono' (hf.jump_step hi) (cuts_sub hi)) (h0 i hi) (hf.wt_line hi),
    neg_neg]
  rfl

end Arr
end GapLabelling.Arith
end
end
