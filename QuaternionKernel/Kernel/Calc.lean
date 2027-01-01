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

/-!
# Composition and powers of nonnegative integral kernels
-/

@[expose] public section

namespace QuaternionKernel.Kernel

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

/-- Joint measurability of a kernel. -/
def KMeas (k : X → X → ℝ≥0∞) : Prop := Measurable fun p : X × X => k p.1 p.2

theorem KMeas.left {k : X → X → ℝ≥0∞} (hk : KMeas k) (x : X) : Measurable (k x) :=
  Measurable.of_uncurry_left hk

theorem KMeas.right {k : X → X → ℝ≥0∞} (hk : KMeas k) (y : X) : Measurable fun x => k x y :=
  Measurable.of_uncurry_right hk

/-- Composition of kernels. -/
def comp (k l : X → X → ℝ≥0∞) (x z : X) : ℝ≥0∞ := ∫⁻ y, k x y * l y z ∂μ

/-- `iter μ k n` is the `(n+1)`-fold power of `k`. -/
def iter (k : X → X → ℝ≥0∞) : ℕ → X → X → ℝ≥0∞
  | 0 => k
  | n + 1 => comp μ (iter k n) k

/-- The action of a kernel on functions. -/
def app (k : X → X → ℝ≥0∞) (f : X → ℝ≥0∞) (x : X) : ℝ≥0∞ := ∫⁻ y, k x y * f y ∂μ

variable {μ} [SFinite μ] {k l m : X → X → ℝ≥0∞}

theorem KMeas.comp (hk : KMeas k) (hl : KMeas l) : KMeas (comp μ k l) := by
  unfold KMeas QuaternionKernel.Kernel.comp
  refine Measurable.lintegral_prod_right (f := fun (p : X × X) y => k p.1 y * l y p.2) ?_
  exact (Measurable.comp hk (measurable_fst.fst.prodMk measurable_snd)).mul
    (Measurable.comp hl (measurable_snd.prodMk measurable_fst.snd))

theorem KMeas.iter (hk : KMeas k) (n : ℕ) : KMeas (iter μ k n) := by
  induction n with
  | zero => exact hk
  | succ n ih => exact ih.comp hk

theorem app_comp (hk : KMeas k) (hl : KMeas l) {f : X → ℝ≥0∞} (hf : Measurable f) (x : X) :
    app μ (comp μ k l) f x = app μ k (app μ l f) x := by
  unfold app comp
  calc ∫⁻ z, (∫⁻ y, k x y * l y z ∂μ) * f z ∂μ
      = ∫⁻ z, ∫⁻ y, k x y * (l y z * f z) ∂μ ∂μ := by
        refine lintegral_congr fun z => ?_
        rw [← lintegral_mul_const (f := fun y => k x y * l y z) _ ((hk.left x).mul (hl.right z))]
        simp only [mul_assoc]
    _ = ∫⁻ y, ∫⁻ z, k x y * (l y z * f z) ∂μ ∂μ := by
        refine lintegral_lintegral_swap ?_
        exact (((hk.left x).comp measurable_snd).mul
          ((Measurable.comp hl measurable_swap).mul (hf.comp measurable_fst))).aemeasurable
    _ = _ := by
        refine lintegral_congr fun y => ?_
        exact lintegral_const_mul _ ((hl.left y).mul hf)

theorem comp_assoc (hk : KMeas k) (hl : KMeas l) (hm : KMeas m) :
    comp μ (comp μ k l) m = comp μ k (comp μ l m) :=
  funext fun x => funext fun z => app_comp hk hl (hm.right z) x

omit [SFinite μ] in
theorem iter_succ (k : X → X → ℝ≥0∞) (n : ℕ) : iter μ k (n + 1) = comp μ (iter μ k n) k := rfl

theorem iter_add (hk : KMeas k) (a b : ℕ) :
    iter μ k (a + b + 1) = comp μ (iter μ k a) (iter μ k b) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [← add_assoc, iter_succ, ih, comp_assoc (hk.iter a) (hk.iter b) hk, ← iter_succ]

theorem iter_succ' (hk : KMeas k) (n : ℕ) : iter μ k (n + 1) = comp μ k (iter μ k n) := by
  have := iter_add (μ := μ) hk 0 n
  rwa [zero_add] at this

omit [SFinite μ] in
theorem app_one (k : X → X → ℝ≥0∞) (x : X) : app μ k (fun _ => 1) x = ∫⁻ y, k x y ∂μ := by
  simp [app]

theorem comp_mass (hk : KMeas k) (hl : KMeas l) (hk1 : ∀ x, ∫⁻ y, k x y ∂μ = 1)
    (hl1 : ∀ x, ∫⁻ y, l x y ∂μ = 1) (x : X) : ∫⁻ y, comp μ k l x y ∂μ = 1 := by
  rw [← app_one, app_comp hk hl measurable_const]
  have : app μ l (fun _ => 1) = fun _ => 1 := funext fun y => by rw [app_one, hl1]
  rw [this, app_one, hk1]

theorem iter_mass (hk : KMeas k) (hk1 : ∀ x, ∫⁻ y, k x y ∂μ = 1) (n : ℕ) (x : X) :
    ∫⁻ y, iter μ k n x y ∂μ = 1 := by
  induction n generalizing x with
  | zero => exact hk1 x
  | succ n ih => exact comp_mass (hk.iter n) hk ih hk1 x

/-- Iterating a one-step contraction. -/
theorem app_iter_le (hk : KMeas k) {f : X → ℝ≥0∞} (hf : Measurable f) {c : ℝ≥0∞}
    (h : ∀ x, app μ k f x ≤ c * f x) (n : ℕ) (x : X) :
    app μ (iter μ k n) f x ≤ c ^ (n + 1) * f x := by
  induction n with
  | zero => simpa [iter] using h x
  | succ n ih =>
    rw [iter_succ, app_comp (hk.iter n) hk hf]
    calc app μ (iter μ k n) (app μ k f) x ≤ ∫⁻ y, c * (iter μ k n x y * f y) ∂μ := by
          refine lintegral_mono fun y => ?_
          rw [mul_left_comm]; gcongr; exact h y
      _ = c * app μ (iter μ k n) f x := lintegral_const_mul _ (((hk.iter n).left x).mul hf)
      _ ≤ c * (c ^ (n + 1) * f x) := by gcongr
      _ = _ := by ring

omit [SFinite μ] in
theorem exists_of_comp_ne_zero {x z : X} (h : comp μ k l x z ≠ 0) :
    ∃ y, k x y ≠ 0 ∧ l y z ≠ 0 := by
  by_contra hne
  push Not at hne
  refine h ((lintegral_congr fun y => ?_).trans lintegral_zero)
  by_cases hy : k x y = 0
  · simp [hy]
  · simp [hne y hy]

omit [SFinite μ] in
/-- Range of an iterated kernel. -/
theorem iter_range {d : X → X → ℝ} (htri : ∀ x y z, d x z ≤ d x y + d y z) {L : ℝ}
    (hL : ∀ x y, k x y ≠ 0 → d x y ≤ L) (n : ℕ) {x y : X} (h : iter μ k n x y ≠ 0) :
    d x y ≤ (n + 1) * L := by
  induction n generalizing y with
  | zero => simpa using hL x y h
  | succ n ih =>
    obtain ⟨z, h1, h2⟩ := exists_of_comp_ne_zero h
    have := htri x z y
    have := ih h1
    have := hL z y h2
    push_cast; linarith

omit [SFinite μ] in
/-- A composed kernel is bounded by a bound on its second factor. -/
theorem comp_le (hk : KMeas k) {M : ℝ≥0∞} (hk1 : ∀ x, ∫⁻ y, k x y ∂μ = 1)
    (hM : ∀ y z, l y z ≤ M) (x z : X) : comp μ k l x z ≤ M := by
  calc comp μ k l x z ≤ ∫⁻ y, k x y * M ∂μ := lintegral_mono fun y => by gcongr; exact hM y z
    _ = M := by rw [lintegral_mul_const _ (hk.left x), hk1, one_mul]

theorem iter_le (hk : KMeas k) {M : ℝ≥0∞} (hk1 : ∀ x, ∫⁻ y, k x y ∂μ = 1)
    (hM : ∀ y z, k y z ≤ M) (n : ℕ) (x z : X) : iter μ k n x z ≤ M := by
  cases n with
  | zero => exact hM x z
  | succ n => exact comp_le (hk.iter n) (iter_mass hk hk1 n) hM x z

omit [SFinite μ] in
theorem comp_symm (hk : ∀ x y, k x y = k y x) (hl : ∀ x y, l x y = l y x) (x z : X) :
    comp μ k l x z = comp μ l k z x :=
  lintegral_congr fun y => by rw [hk, hl, mul_comm]

theorem iter_symm (hk : KMeas k) (hs : ∀ x y, k x y = k y x) (n : ℕ) (x y : X) :
    iter μ k n x y = iter μ k n y x := by
  induction n generalizing x y with
  | zero => exact hs x y
  | succ n ih =>
    rw [iter_succ' hk, comp_symm hs ih]; exact (congrFun (congrFun (iter_succ' hk n) y) x)

omit [SFinite μ] in
/-- Invariance under a measure preserving equivalence. -/
theorem comp_inv (e : X ≃ᵐ X) (he : MeasurePreserving e μ μ)
    (hk : ∀ x y, k (e x) (e y) = k x y) (hl : ∀ x y, l (e x) (e y) = l x y) (x z : X) :
    comp μ k l (e x) (e z) = comp μ k l x z := by
  unfold comp
  rw [he.lintegral_map_equiv (fun y => k (e x) y * l y (e z)) e]
  simp only [hk, hl]

omit [SFinite μ] in
theorem iter_inv (e : X ≃ᵐ X) (he : MeasurePreserving e μ μ)
    (hk : ∀ x y, k (e x) (e y) = k x y) (n : ℕ) (x z : X) :
    iter μ k n (e x) (e z) = iter μ k n x z := by
  induction n generalizing x z with
  | zero => exact hk x z
  | succ n ih => exact comp_inv e he ih hk x z

omit [SFinite μ] in
theorem app_inv (e : X ≃ᵐ X) (he : MeasurePreserving e μ μ)
    (hk : ∀ x y, k (e x) (e y) = k x y) (f : X → ℝ≥0∞) (x : X) :
    app μ k f (e x) = app μ k (fun y => f (e y)) x := by
  unfold app
  rw [he.lintegral_map_equiv (fun y => k (e x) y * f y) e]
  simp only [hk]

end

end QuaternionKernel.Kernel
