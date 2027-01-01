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

public import QuaternionKernel.Kernel.RealK

/-!
# Products of kernels over finitely many factors
-/

@[expose] public section

namespace QuaternionKernel.Kernel

open MeasureTheory Real Finset

noncomputable section

section Prod

variable {ι : Type} [Fintype ι] {E : ι → Type} [∀ i, MeasurableSpace (E i)]
  {μ : ∀ i, Measure (E i)} [∀ i, SigmaFinite (μ i)]

/-- The product kernel on `∀ i, E i`. -/
def prodK (k : ∀ i, E i → E i → ℝ) (x y : ∀ i, E i) : ℝ := ∏ i, k i (x i) (y i)

/-- The product kernel on `A × B`. -/
def prodK₂ {A B : Type} (k : A → A → ℝ) (l : B → B → ℝ) (x y : A × B) : ℝ :=
  k x.1 y.1 * l x.2 y.2

/-- `iterR μ k n` is the `(n+1)`-fold power of a real kernel. -/
def iterR {X : Type} [MeasurableSpace X] (μ : Measure X) (k : X → X → ℝ) : ℕ → X → X → ℝ
  | 0 => k
  | n + 1 => compR μ (iterR μ k n) k

theorem integral_prodK (k : ∀ i, E i → E i → ℝ) (x : ∀ i, E i) :
    ∫ y, prodK k x y ∂Measure.pi μ = ∏ i, ∫ y, k i (x i) y ∂μ i :=
  integral_fintype_prod_eq_prod fun i => k i (x i)

theorem compR_prodK (k l : ∀ i, E i → E i → ℝ) :
    compR (Measure.pi μ) (prodK k) (prodK l) = prodK fun i => compR (μ i) (k i) (l i) := by
  funext x z
  simp only [compR, prodK, ← prod_mul_distrib]
  exact integral_fintype_prod_eq_prod fun i y => k i (x i) y * l i y (z i)

theorem iterR_prodK (k : ∀ i, E i → E i → ℝ) (n : ℕ) :
    iterR (Measure.pi μ) (prodK k) n = prodK fun i => iterR (μ i) (k i) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterR, ih, compR_prodK]; rfl

omit [∀ i, SigmaFinite (μ i)] in
theorem measurable_prodK {k : ∀ i, E i → E i → ℝ}
    (hk : ∀ i, Measurable fun p : E i × E i => k i p.1 p.2) :
    Measurable fun p : (∀ i, E i) × (∀ i, E i) => prodK k p.1 p.2 :=
  Finset.measurable_prod _ fun i _ => (hk i).comp
    (((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd))

variable {A B : Type} [MeasurableSpace A] [MeasurableSpace B] {ν : Measure A} {ρ : Measure B}
  [SFinite ν] [SFinite ρ]

theorem integral_prodK₂ (k : A → A → ℝ) (l : B → B → ℝ) (x : A × B) :
    ∫ y, prodK₂ k l x y ∂ν.prod ρ = (∫ a, k x.1 a ∂ν) * ∫ b, l x.2 b ∂ρ :=
  integral_prod_mul (k x.1) (l x.2)

theorem compR_prodK₂ (k k' : A → A → ℝ) (l l' : B → B → ℝ) :
    compR (ν.prod ρ) (prodK₂ k l) (prodK₂ k' l') = prodK₂ (compR ν k k') (compR ρ l l') := by
  funext x z
  unfold compR prodK₂
  rw [← integral_prod_mul]
  exact integral_congr_ae (ae_of_all _ fun y => mul_mul_mul_comm _ _ _ _)

theorem iterR_prodK₂ (k : A → A → ℝ) (l : B → B → ℝ) (n : ℕ) :
    iterR (ν.prod ρ) (prodK₂ k l) n = prodK₂ (iterR ν k n) (iterR ρ l n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterR, ih, compR_prodK₂]; rfl

end Prod

namespace Space

variable {𝕜 X : Type} [RCLike 𝕜] [MeasurableSpace X] (H : Space 𝕜 X) {r : ℝ}

theorem toR_iter (hr : 0 < r) (n : ℕ) :
    toR (iter H.μ (H.bk r) n) = iterR H.μ (H.bkR r) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [H.toR_iter_succ hr, ih]; rfl

theorem walkR_eq_iterR (hr : 0 < r) (T : ℕ) : H.walkR r T = iterR H.μ (H.bkR r) (T + 1) :=
  H.toR_iter hr _

end Space

/-- `om T = ∏ i, exp (-e i * R i T) / T`. -/
def om {ι : Type} [Fintype ι] (e : ι → ℝ) (R : ι → ℕ → ℕ) (T : ℕ) : ℝ :=
  ∏ i, exp (-(e i * R i T)) / T

/-- Combining the window bounds of finitely many factors. -/
theorem exists_prod_windowBound {ι : Type} [Fintype ι] {E : ι → Type} {d : ∀ i, E i → E i → ℝ}
    {K : ∀ i, ℕ → E i → E i → ℝ} {e W : ι → ℝ} {R : ι → ℕ → ℕ}
    (h : ∀ i, ∃ c₂ c₃ C : ℝ, ∃ T₀ : ℕ, 0 < c₂ ∧ 0 < c₃ ∧ ∀ T, T₀ ≤ T →
      c₂ * T ≤ R i T ∧ R i T ≤ C * T ∧ ∀ x y, R i T ≤ d i x y → d i x y ≤ R i T + W i →
        c₃ * exp (-(e i * R i T)) / T ≤ K i T x y) :
    ∃ c₂ c₃ C : ℝ, ∃ T₀ : ℕ, 0 < c₂ ∧ 0 < c₃ ∧ ∀ T, T₀ ≤ T →
      (∀ i, c₂ * T ≤ R i T ∧ R i T ≤ C * T) ∧
        ∀ x y : ∀ i, E i, (∀ i, R i T ≤ d i (x i) (y i) ∧ d i (x i) (y i) ≤ R i T + W i) →
          c₃ * om e R T ≤ prodK (fun i => K i T) x y := by
  choose c₂ c₃ C T₀ h2 h3 hR using h
  obtain ⟨a, ha, hA⟩ : ∃ a : ℝ, 0 < a ∧ ∀ i, a ≤ c₂ i := by
    rcases isEmpty_or_nonempty ι with _ | _
    · exact ⟨1, one_pos, isEmptyElim⟩
    · obtain ⟨i, hi⟩ := Finite.exists_min c₂; exact ⟨_, h2 i, hi⟩
  refine ⟨a, ∏ i, c₃ i, ∑ i, |C i|, univ.sup T₀, ha, prod_pos fun i _ => h3 i,
    fun T hT => ?_⟩
  have hT' : ∀ i, T₀ i ≤ T := fun i => (le_sup (f := T₀) (mem_univ i)).trans hT
  refine ⟨fun i => ⟨?_, ?_⟩, fun x y hxy => ?_⟩
  · exact le_trans (by gcongr; exact hA i) (hR i T (hT' i)).1
  · refine (hR i T (hT' i)).2.1.trans ?_
    gcongr
    exact (le_abs_self _).trans (single_le_sum (f := fun i => |C i|)
      (fun _ _ => abs_nonneg _) (mem_univ i))
  · rw [om, ← prod_mul_distrib]
    refine prod_le_prod₀ (fun i _ => by have := h3 i; positivity) fun i _ => ?_
    rw [← mul_div_assoc]
    exact (hR i T (hT' i)).2.2 _ _ (hxy i).1 (hxy i).2

end

end QuaternionKernel.Kernel
