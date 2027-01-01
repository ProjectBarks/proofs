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

public import QuaternionKernel.Kernel.Ball

/-!
# Real-valued versions of the kernels
-/

@[expose] public section

namespace QuaternionKernel.Kernel

open QuaternionKernel.Hyperbolic MeasureTheory Real
open scoped ENNReal

noncomputable section

variable {X : Type} [MeasurableSpace X]

/-- A nonnegative kernel read in `ℝ`. -/
def toR (k : X → X → ℝ≥0∞) (x y : X) : ℝ := (k x y).toReal

omit [MeasurableSpace X] in
theorem toR_nonneg (k : X → X → ℝ≥0∞) (x y : X) : 0 ≤ toR k x y := ENNReal.toReal_nonneg

theorem KMeas.toR {k : X → X → ℝ≥0∞} (hk : KMeas k) :
    Measurable fun p : X × X => toR k p.1 p.2 := Measurable.ennreal_toReal hk

/-- Real composition of kernels. -/
def compR (μ : Measure X) (k l : X → X → ℝ) (x z : X) : ℝ := ∫ y, k x y * l y z ∂μ

theorem toR_comp {μ : Measure X} {k l : X → X → ℝ≥0∞} (hk : KMeas k) (hl : KMeas l)
    (hk' : ∀ x y, k x y ≠ ∞) (hl' : ∀ x y, l x y ≠ ∞) :
    toR (comp μ k l) = compR μ (toR k) (toR l) := by
  funext x z
  unfold toR comp compR
  rw [← integral_toReal (f := fun y => k x y * l y z)
    ((hk.left x).mul (hl.right z)).aemeasurable
    (ae_of_all _ fun y => (ENNReal.mul_ne_top (hk' x y) (hl' y z)).lt_top)]
  simp only [ENNReal.toReal_mul]

theorem integral_toR {μ : Measure X} {k : X → X → ℝ≥0∞} (hk : KMeas k)
    (hk' : ∀ x y, k x y ≠ ∞) (x : X) : ∫ y, toR k x y ∂μ = (∫⁻ y, k x y ∂μ).toReal :=
  integral_toReal (hk.left x).aemeasurable (ae_of_all _ fun y => (hk' x y).lt_top)

theorem integrable_toR {μ : Measure X} {k : X → X → ℝ≥0∞} (hk : KMeas k) {x : X}
    (h : ∫⁻ y, k x y ∂μ ≠ ∞) : Integrable (toR k x) μ :=
  integrable_toReal_of_lintegral_ne_top (hk.left x).aemeasurable h

omit [MeasurableSpace X] in
theorem le_toR {k : X → X → ℝ≥0∞} {x y : X} {c : ℝ} (hk : k x y ≠ ∞)
    (h : ENNReal.ofReal c ≤ k x y) : c ≤ toR k x y :=
  (ENNReal.ofReal_le_iff_le_toReal hk).1 h

namespace Space

variable {𝕜 : Type} [RCLike 𝕜] (H : Space 𝕜 X) {r : ℝ}

/-- The real-valued ball kernel. -/
def bkR (r : ℝ) : X → X → ℝ := toR (H.bk r)

/-- The real-valued walk kernel. -/
def walkR (r : ℝ) (T : ℕ) : X → X → ℝ := toR (H.walk r T)

theorem bk_ne_top (hr : 0 < r) (x y : X) : H.bk r x y ≠ ∞ :=
  ne_top_of_le_ne_top (H.dens_ne_top hr) (H.bk_le r x y)

theorem iter_bk_ne_top (hr : 0 < r) (n : ℕ) (x y : X) : iter H.μ (H.bk r) n x y ≠ ∞ :=
  ne_top_of_le_ne_top (H.dens_ne_top hr)
    (iter_le (H.kmeas_bk r) (H.bk_mass hr) (H.bk_le r) n x y)

theorem toR_iter_succ (hr : 0 < r) (n : ℕ) :
    toR (iter H.μ (H.bk r) (n + 1)) = compR H.μ (toR (iter H.μ (H.bk r) n)) (H.bkR r) :=
  toR_comp ((H.kmeas_bk r).iter n) (H.kmeas_bk r) (H.iter_bk_ne_top hr n) (H.bk_ne_top hr)

theorem walkR_succ (hr : 0 < r) (T : ℕ) :
    H.walkR r (T + 1) = compR H.μ (H.walkR r T) (H.bkR r) := H.toR_iter_succ hr _

theorem walkR_zero (hr : 0 < r) :
    H.walkR r 0 = compR H.μ (H.bkR r) (H.bkR r) := H.toR_iter_succ hr 0

theorem bkR_of_le {x y : X} (h : H.d x y ≤ r) : H.bkR r x y = (H.dens r).toReal := by
  rw [bkR, toR, H.bk_of_le h]

theorem bkR_le (hr : 0 < r) (x y : X) : H.bkR r x y ≤ (H.dens r).toReal :=
  ENNReal.toReal_mono (H.dens_ne_top hr) (H.bk_le r x y)

theorem walkR_le (hr : 0 < r) (T : ℕ) (x y : X) : H.walkR r T x y ≤ (H.dens r).toReal :=
  ENNReal.toReal_mono (H.dens_ne_top hr) (H.walk_le hr T x y)

theorem integral_bkR (hr : 0 < r) (x : X) : ∫ y, H.bkR r x y ∂H.μ = 1 := by
  rw [bkR, integral_toR (H.kmeas_bk r) (H.bk_ne_top hr), H.bk_mass hr]; rfl

theorem integral_walkR (hr : 0 < r) (T : ℕ) (x : X) : ∫ y, H.walkR r T x y ∂H.μ = 1 := by
  rw [walkR, integral_toR (H.kmeas_walk T) (H.walk_ne_top hr T), H.walk_mass hr]; rfl

theorem integrable_bkR (hr : 0 < r) (x : X) : Integrable (H.bkR r x) H.μ :=
  integrable_toR (H.kmeas_bk r) (by rw [H.bk_mass hr]; simp)

theorem integrable_walkR (hr : 0 < r) (T : ℕ) (x : X) : Integrable (H.walkR r T x) H.μ :=
  integrable_toR (H.kmeas_walk T) (by rw [H.walk_mass hr]; simp)

theorem bkR_range {x y : X} (h : H.bkR r x y ≠ 0) : H.d x y ≤ r :=
  H.le_of_bk_ne_zero fun h0 => h (by rw [bkR, toR, h0]; rfl)

theorem walkR_range (T : ℕ) {x y : X} (h : H.walkR r T x y ≠ 0) : H.d x y ≤ (T + 2) * r :=
  H.walk_range T fun h0 => h (by rw [walkR, toR, h0]; rfl)

theorem bkR_symm (x y : X) : H.bkR r x y = H.bkR r y x := by rw [bkR, toR, H.bk_symm]; rfl

theorem walkR_symm (T : ℕ) (x y : X) : H.walkR r T x y = H.walkR r T y x := by
  rw [walkR, toR, H.walk_symm]; rfl

open Classical in
/-- The radius `R(T)` of Lemma 12 for the walk of step radius `r` and window width `W`. -/
def rad (r W : ℝ) : ℕ → ℕ :=
  if h : 0 ≤ W ∧ 9 + W ≤ r then (H.exists_windowBound_walk h.1 h.2).choose else fun _ => 0

theorem windowBound_rad {W : ℝ} (hW : 0 ≤ W) (hr : 9 + W ≤ r) :
    WindowBound H (H.walk r) W (H.rad r W) := by
  rw [rad, dite_eq_left ⟨hW, hr⟩]; exact (H.exists_windowBound_walk hW hr).choose_spec

/-- **Lemma 12** for the real-valued walk kernel. -/
theorem windowBound_walkR {W : ℝ} (hW : 0 ≤ W) (hr : 9 + W ≤ r) :
    ∃ c₂ c₃ C : ℝ, ∃ T₀ : ℕ, 0 < c₂ ∧ 0 < c₃ ∧ ∀ T, T₀ ≤ T →
      c₂ * T ≤ H.rad r W T ∧ H.rad r W T ≤ C * T ∧
        ∀ x y, H.rad r W T ≤ H.d x y → H.d x y ≤ H.rad r W T + W →
          c₃ * exp (-(growth 𝕜 * H.rad r W T)) / T ≤ H.walkR r T x y := by
  obtain ⟨c₂, c₃, C, T₀, h2, h3, h⟩ := H.windowBound_rad hW hr
  refine ⟨c₂, c₃, C, T₀, h2, h3, fun T hT => ?_⟩
  obtain ⟨h4, h5, h6⟩ := h T hT
  exact ⟨h4, h5, fun x y a b =>
    le_toR (H.walk_ne_top (by linarith) T x y) (h6 x y a b)⟩

end Space

end

end QuaternionKernel.Kernel
