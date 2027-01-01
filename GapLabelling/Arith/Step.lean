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

public import Mathlib

@[expose] public section

section
/-!
# Step functions on the line with finitely many breakpoints
-/

noncomputable section

namespace GapLabelling.Arith

open MeasureTheory Finset
open Set (Ico indicator)

/-- `x` and `y` lie in the same gap of `B`. -/
def SameGap (B : Finset ℝ) (x y : ℝ) : Prop := ∀ b ∈ B, (b ≤ x ↔ b ≤ y)

lemma SameGap.symm {B : Finset ℝ} {x y : ℝ} (h : SameGap B x y) : SameGap B y x :=
  fun b hb => (h b hb).symm

lemma SameGap.mono {B C : Finset ℝ} {x y : ℝ} (h : SameGap B x y) (hC : C ⊆ B) : SameGap C x y :=
  fun b hb => h b (hC hb)

/-- A point of the open gap containing `x`. -/
def rep (B : Finset ℝ) (x : ℝ) : ℝ :=
  if h1 : (B.filter (· ≤ x)).Nonempty then
    if h2 : (B.filter (x < ·)).Nonempty then
      ((B.filter (· ≤ x)).max' h1 + (B.filter (x < ·)).min' h2) / 2
    else (B.filter (· ≤ x)).max' h1 + 1
  else if h2 : (B.filter (x < ·)).Nonempty then (B.filter (x < ·)).min' h2 - 1 else 0

/-- A point of the open gap just left of `b`. -/
def lrep (B : Finset ℝ) (b : ℝ) : ℝ :=
  if h : (B.filter (· < b)).Nonempty then ((B.filter (· < b)).max' h + b) / 2 else b - 1

lemma rep_spec (B : Finset ℝ) (x : ℝ) : rep B x ∉ B ∧ SameGap B x (rep B x) := by
  unfold rep
  split_ifs with h1 h2 h2
  · set u := (B.filter (· ≤ x)).max' h1
    set v := (B.filter (x < ·)).min' h2
    have hu : u ∈ B ∧ u ≤ x := mem_filter.mp (max'_mem _ h1)
    have hv : v ∈ B ∧ x < v := mem_filter.mp (min'_mem _ h2)
    have key : ∀ b ∈ B, b ≤ u ∨ v ≤ b := fun b hb => by
      rcases le_or_gt b x with h | h
      · exact Or.inl (le_max' _ _ (mem_filter.mpr ⟨hb, h⟩))
      · exact Or.inr (min'_le _ _ (mem_filter.mpr ⟨hb, h⟩))
    refine ⟨fun h => ?_, fun b hb => ?_⟩
    · rcases key _ h with h | h <;> linarith
    · rcases key b hb with h | h <;> constructor <;> intro <;> linarith
  · set u := (B.filter (· ≤ x)).max' h1
    have hu : u ∈ B ∧ u ≤ x := mem_filter.mp (max'_mem _ h1)
    have key : ∀ b ∈ B, b ≤ u := fun b hb => by
      rcases le_or_gt b x with h | h
      · exact le_max' _ _ (mem_filter.mpr ⟨hb, h⟩)
      · exact absurd ⟨b, mem_filter.mpr ⟨hb, h⟩⟩ h2
    exact ⟨fun h => by linarith [key _ h], fun b hb => by
      have := key b hb; constructor <;> intro <;> linarith⟩
  · set v := (B.filter (x < ·)).min' h2
    have hv : v ∈ B ∧ x < v := mem_filter.mp (min'_mem _ h2)
    have key : ∀ b ∈ B, v ≤ b := fun b hb => by
      rcases le_or_gt b x with h | h
      · exact absurd ⟨b, mem_filter.mpr ⟨hb, h⟩⟩ h1
      · exact min'_le _ _ (mem_filter.mpr ⟨hb, h⟩)
    exact ⟨fun h => by linarith [key _ h], fun b hb => by
      have := key b hb; constructor <;> intro <;> linarith⟩
  · have : ∀ b ∈ B, False := fun b hb => by
      rcases le_or_gt b x with h | h
      · exact h1 ⟨b, mem_filter.mpr ⟨hb, h⟩⟩
      · exact h2 ⟨b, mem_filter.mpr ⟨hb, h⟩⟩
    exact ⟨this _, fun b hb => (this b hb).elim⟩

lemma lrep_spec (B : Finset ℝ) (b : ℝ) : lrep B b < b ∧ lrep B b ∉ B ∧
    ∀ c ∈ B, (c ≤ lrep B b ↔ c < b) := by
  unfold lrep
  split_ifs with h
  · set u := (B.filter (· < b)).max' h
    have hu : u ∈ B ∧ u < b := mem_filter.mp (max'_mem _ h)
    have key : ∀ c ∈ B, c < b → c ≤ u := fun c hc hcb => le_max' _ _ (mem_filter.mpr ⟨hc, hcb⟩)
    refine ⟨by linarith, fun hm => ?_, fun c hc => ⟨fun h' => by linarith, fun h' => ?_⟩⟩
    · have := key _ hm (by linarith); linarith
    · have := key c hc h'; linarith
  · have key : ∀ c ∈ B, ¬ c < b := fun c hc hcb => h ⟨c, mem_filter.mpr ⟨hc, hcb⟩⟩
    exact ⟨by linarith, fun hm => key _ hm (by linarith),
      fun c hc => ⟨fun h' => by linarith, fun h' => absurd h' (key c hc)⟩⟩

/-- `g` is constant on the gaps of `B`, off the breakpoints. -/
def IsStep (B : Finset ℝ) (g : ℝ → ℤ) : Prop :=
  ∀ x y, x ∉ B → y ∉ B → SameGap B x y → g x = g y

/-- The jump of `g` at `b`. -/
def jmp (B : Finset ℝ) (g : ℝ → ℤ) (b : ℝ) : ℤ := g (rep B b) - g (lrep B b)

lemma rep_congr {B : Finset ℝ} {x y : ℝ} (h : SameGap B x y) : rep B x = rep B y := by
  have e1 : B.filter (· ≤ x) = B.filter (· ≤ y) := filter_congr h
  have e2 : B.filter (x < ·) = B.filter (y < ·) :=
    filter_congr fun b hb => by rw [← not_le, ← not_le, h b hb]
  unfold rep; simp only [e1, e2]

/-- Expansion of a step function vanishing at `-∞`. -/
lemma expand {B : Finset ℝ} {g : ℝ → ℤ} (hg : IsStep B g)
    (h0 : ∀ x, (∀ b ∈ B, x < b) → g x = 0) {x : ℝ} (hx : x ∉ B) :
    g x = ∑ b ∈ B, if b ≤ x then jmp B g b else 0 := by
  rw [← sum_filter]
  induction hT : B.filter (· ≤ x) using Finset.induction_on_max generalizing x with
  | empty =>
    rw [sum_empty]; apply h0; intro b hb
    by_contra hc; push Not at hc
    have : b ∈ B.filter (· ≤ x) := mem_filter.mpr ⟨hb, hc⟩
    simp [hT] at this
  | insert a T hlt ih =>
    have haT : a ∈ B.filter (· ≤ x) := hT ▸ mem_insert_self a T
    obtain ⟨haB, hax⟩ := mem_filter.mp haT
    have hna : a ∉ T := fun h => lt_irrefl a (hlt a h)
    obtain ⟨hl1, hl2, hl3⟩ := lrep_spec B a
    have hT' : B.filter (· ≤ lrep B a) = T := by
      ext c; constructor
      · intro hc
        obtain ⟨hcB, hcl⟩ := mem_filter.mp hc
        have hca := (hl3 c hcB).mp hcl
        have : c ∈ insert a T := hT ▸ mem_filter.mpr ⟨hcB, by linarith⟩
        exact (mem_insert.mp this).resolve_left hca.ne
      · intro hc
        have : c ∈ B.filter (· ≤ x) := hT ▸ mem_insert_of_mem hc
        exact mem_filter.mpr ⟨(mem_filter.mp this).1, (hl3 c (mem_filter.mp this).1).mpr (hlt c hc)⟩
    have hsame : SameGap B a x := by
      intro c hc
      refine ⟨fun h => h.trans hax, fun h => ?_⟩
      have : c ∈ insert a T := hT ▸ mem_filter.mpr ⟨hc, h⟩
      rcases mem_insert.mp this with rfl | h'
      · exact le_rfl
      · exact (hlt c h').le
    rw [sum_insert hna, ← ih hl2 hT', jmp, rep_congr hsame,
      hg _ _ (rep_spec B x).1 hx (rep_spec B x).2.symm]
    ring

lemma jmp_eq_zero {B C : Finset ℝ} {g : ℝ → ℤ} (hg : IsStep C g) (hC : C ⊆ B) {b : ℝ}
    (hbC : b ∉ C) : jmp B g b = 0 := by
  obtain ⟨h1, h2⟩ := rep_spec B b
  obtain ⟨-, h3, h4⟩ := lrep_spec B b
  rw [jmp, sub_eq_zero]
  refine hg _ _ (fun h => h1 (hC h)) (fun h => h3 (hC h)) fun c hc => ?_
  rw [← h2 c (hC hc), h4 c (hC hc)]
  exact ⟨fun h => lt_of_le_of_ne h (fun e => hbC (e ▸ hc)), le_of_lt⟩

lemma sum_jmp {B : Finset ℝ} {g : ℝ → ℤ} (hg : IsStep B g)
    (h0 : ∀ x, (∀ b ∈ B, x < b) → g x = 0) {R : ℝ} (hR : ∀ x, R < x → x ∉ B → g x = 0) :
    ∑ b ∈ B, jmp B g b = 0 := by
  obtain ⟨M, hM⟩ := (insert R B).exists_le
  have hx : M + 1 ∉ B := fun h => by linarith [hM _ (mem_insert_of_mem h)]
  have := expand hg h0 hx
  rw [hR _ (by linarith [hM R (mem_insert_self _ _)]) hx] at this
  rw [this]
  exact sum_congr rfl fun b hb => by
    rw [ite_eq_left (by linarith [hM b (mem_insert_of_mem hb)])]

/-! ### Integration against an affine weight -/

/-- Primitive of `α x + β`. -/
def prim (α β x : ℝ) : ℝ := α * x ^ 2 / 2 + β * x

lemma integral_prim (α β a b : ℝ) : ∫ x in a..b, (α * x + β) = prim α β b - prim α β a := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := prim α β)]
  · intro x _
    have := (((hasDerivAt_pow 2 x).const_mul α).div_const 2).add ((hasDerivAt_id x).const_mul β)
    convert this using 1
    · rfl
    · simp; ring
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- `[b ≤ x] - [0 ≤ x]`, times the weight. -/
def bump (α β b x : ℝ) : ℝ :=
  ((if b ≤ x then 1 else 0) - (if 0 ≤ x then 1 else 0)) * (α * x + β)

lemma bump_eq (α β b : ℝ) : bump α β b = fun x =>
    (Ico b 0).indicator (fun x => α * x + β) x - (Ico 0 b).indicator (fun x => α * x + β) x := by
  funext x
  simp only [bump, indicator, Set.mem_Ico]
  by_cases h1 : b ≤ x <;> by_cases h2 : 0 ≤ x <;> simp [h1, h2, ← not_le]

lemma integrable_ind (α β a b : ℝ) :
    Integrable ((Ico a b).indicator fun x => α * x + β) := by
  rw [integrable_indicator_iff measurableSet_Ico]
  exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ico_subset_Icc_self

lemma integrable_bump (α β b : ℝ) : Integrable (bump α β b) := by
  rw [bump_eq]; exact (integrable_ind _ _ _ _).sub (integrable_ind _ _ _ _)

lemma integral_ind (α β a b : ℝ) : ∫ x, (Ico a b).indicator (fun x => α * x + β) x =
    if a ≤ b then prim α β b - prim α β a else 0 := by
  rw [integral_indicator measurableSet_Ico]
  split_ifs with h
  · rw [integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le h, integral_prim]
  · rw [Set.Ico_eq_empty_of_le (not_le.mp h).le]; simp

lemma integral_bump (α β b : ℝ) : ∫ x, bump α β b x = -prim α β b := by
  rw [bump_eq, integral_sub (integrable_ind _ _ _ _) (integrable_ind _ _ _ _), integral_ind,
    integral_ind]
  have h0 : prim α β 0 = 0 := by simp [prim]
  rw [h0]
  rcases lt_trichotomy b 0 with h | rfl | h
  · rw [ite_eq_left h.le, ite_eq_right (not_le.mpr h)]; ring
  · simp [h0]
  · rw [ite_eq_right (not_le.mpr h), ite_eq_left h.le]; ring

/-- The integral of a compactly supported step function against `α x + β`. -/
lemma integral_step {B : Finset ℝ} {g : ℝ → ℤ} (hg : IsStep B g)
    (h0 : ∀ x, (∀ b ∈ B, x < b) → g x = 0) (hs : ∑ b ∈ B, jmp B g b = 0) (α β : ℝ) :
    ∫ x, (g x : ℝ) * (α * x + β) = -∑ b ∈ B, (jmp B g b : ℝ) * prim α β b := by
  have hae : (fun x => (g x : ℝ) * (α * x + β)) =ᵐ[volume]
      fun x => ∑ b ∈ B, (jmp B g b : ℝ) * bump α β b x := by
    have : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ (B : Set ℝ) :=
      measure_eq_zero_iff_ae_notMem.mp (B.finite_toSet.measure_zero _)
    filter_upwards [this] with x hx
    rw [expand hg h0 hx]
    have hs' : ∑ b ∈ B, (jmp B g b : ℝ) = 0 := by exact_mod_cast hs
    have : ∑ b ∈ B, (jmp B g b : ℝ) * bump α β b x =
        (∑ b ∈ B, if b ≤ x then (jmp B g b : ℝ) else 0) * (α * x + β)
        - (∑ b ∈ B, (jmp B g b : ℝ)) * ((if 0 ≤ x then 1 else 0) * (α * x + β)) := by
      rw [sum_mul, sum_mul, ← sum_sub_distrib]
      refine sum_congr rfl fun b _ => ?_
      unfold bump; split_ifs <;> ring
    rw [this, hs']; push_cast; ring
  rw [integral_congr_ae hae, integral_finsetSum _ fun b _ => (integrable_bump α β b).const_mul _,
    ← sum_neg_distrib]
  exact sum_congr rfl fun b _ => by rw [integral_const_mul, integral_bump]; ring

end GapLabelling.Arith
end
end
