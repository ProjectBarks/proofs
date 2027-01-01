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

public import QuaternionKernel.Kernel.Lower

/-!
# The uniform ball kernel and Lemma 12 for its powers
-/

@[expose] public section

namespace QuaternionKernel.Kernel

open QuaternionKernel.Hyperbolic MeasureTheory Real Finset
open scoped ENNReal

noncomputable section

variable {𝕜 X : Type} [RCLike 𝕜] [MeasurableSpace X]

namespace Space

variable (H : Space 𝕜 X)

/-- The density `1 / vol (ball r)`. -/
def dens (r : ℝ) : ℝ≥0∞ := (H.μ (H.ball H.o r))⁻¹

/-- The profile of the uniform ball kernel. -/
def bprof (r t : ℝ) : ℝ≥0∞ := if t ≤ r then H.dens r else 0

/-- The uniform kernel on the ball of radius `r`. -/
def bk (r : ℝ) : X → X → ℝ≥0∞ := H.radial (H.bprof r)

theorem meas_bprof (r : ℝ) : Measurable (H.bprof r) :=
  Measurable.ite measurableSet_Iic measurable_const measurable_const

theorem kmeas_bk (r : ℝ) : KMeas (H.bk r) := H.kmeas_radial (H.meas_bprof r)

theorem inv_bk (r : ℝ) : H.Inv (H.bk r) := H.inv_radial _

theorem bk_symm (r : ℝ) (x y : X) : H.bk r x y = H.bk r y x := H.radial_symm _ x y

theorem bk_of_le {r : ℝ} {x y : X} (h : H.d x y ≤ r) : H.bk r x y = H.dens r := ite_eq_left h

theorem le_of_bk_ne_zero {r : ℝ} {x y : X} (h : H.bk r x y ≠ 0) : H.d x y ≤ r := by
  by_contra h'; exact h (ite_eq_right h')

theorem bk_le (r : ℝ) (x y : X) : H.bk r x y ≤ H.dens r := by
  unfold bk radial bprof; split_ifs <;> simp

theorem bk_eq_indicator (r : ℝ) (x : X) : H.bk r x = (H.ball x r).indicator fun _ => H.dens r := by
  funext y
  by_cases h : H.d x y ≤ r <;> simp [bk, radial, bprof, ball, h]

theorem dens_ne_top {r : ℝ} (hr : 0 < r) : H.dens r ≠ ∞ :=
  ENNReal.inv_ne_top.2 (H.vol_ball_pos _ hr)

theorem dens_ne_zero (r : ℝ) : H.dens r ≠ 0 := ENNReal.inv_ne_zero.2 (H.vol_ball_ne_top _ _)

theorem dens_toReal_pos {r : ℝ} (hr : 0 < r) : 0 < (H.dens r).toReal :=
  ENNReal.toReal_pos (H.dens_ne_zero r) (H.dens_ne_top hr)

theorem bk_mass {r : ℝ} (hr : 0 < r) (x : X) : ∫⁻ y, H.bk r x y ∂H.μ = 1 := by
  rw [bk_eq_indicator, lintegral_indicator (H.meas_ball x r), setLIntegral_const,
    H.vol_ball x, dens, ENNReal.inv_mul_cancel (H.vol_ball_pos _ hr) (H.vol_ball_ne_top _ _)]

theorem massOn_bk {r : ℝ} {x : X} {S : Set X} (hS : MeasurableSet S) (h : S ⊆ H.ball x r) :
    H.massOn (H.bk r) x S = H.dens r * H.μ S := by
  rw [massOn, setLIntegral_congr_fun hS fun y hy => H.bk_of_le (h hy), setLIntegral_const]

theorem ball_mono (x : X) {r t : ℝ} (h : r ≤ t) : H.ball x r ⊆ H.ball x t :=
  fun _ hy => le_trans hy h

/-- A positive real lower bound for the mass of the ball kernel on a set of positive volume. -/
theorem exists_le_massOn_bk {r : ℝ} (hr : 0 < r) {x : X} {S : Set X} (hS : MeasurableSet S)
    (h : S ⊆ H.ball x r) (h0 : H.μ S ≠ 0) :
    ∃ a : ℝ, 0 < a ∧ ENNReal.ofReal a ≤ H.massOn (H.bk r) x S := by
  rw [H.massOn_bk hS h]
  have h1 : H.μ S ≠ ∞ := ne_top_of_le_ne_top (H.vol_ball_ne_top x r) (measure_mono h)
  refine ⟨(H.dens r * H.μ S).toReal, ENNReal.toReal_pos (mul_ne_zero (H.dens_ne_zero r) h0)
    (ENNReal.mul_ne_top (H.dens_ne_top hr) h1), ENNReal.ofReal_toReal_le⟩

/-- The ball kernel charges the complement of the ball of radius `r/4`. -/
theorem exists_far_bk {r : ℝ} (hr : 0 < r) : ∃ m : ℝ, 0 < m ∧
    ENNReal.ofReal m ≤ H.massOn (H.bk r) H.o {y | r / 4 ≤ H.d H.o y} := by
  set c := H.pt (transl (r / 2))
  have hc : H.d H.o c = r / 2 := by rw [d_o_pt, disp_transl, abs_of_pos (by positivity)]
  have hin : ∀ y ∈ H.ball c (r / 4), r / 4 ≤ H.d H.o y ∧ H.d H.o y ≤ r := fun y hy => by
    have hy' : H.d c y ≤ r / 4 := hy
    have h1 := H.d_triangle H.o c y
    have h2 := H.d_triangle H.o y c
    rw [H.d_comm y c] at h2
    constructor <;> linarith
  obtain ⟨m, hm, hle⟩ := H.exists_le_massOn_bk hr (H.meas_ball c _) (fun y hy => (hin y hy).2)
    (H.vol_ball_pos c (by positivity))
  exact ⟨m, hm, hle.trans (lintegral_mono_set fun y hy => (hin y hy).1)⟩

/-- The ball kernel as a step. -/
def bstep {r : ℝ} (hr : 0 < r) : Step H where
  f := H.bprof r
  meas := H.meas_bprof r
  mass := H.bk_mass hr H.o
  L := r
  reach t h := by by_contra h'; exact h (ite_eq_right h')
  δ := r / 4
  δ_pos := by positivity
  m := (H.exists_far_bk hr).choose
  m_pos := (H.exists_far_bk hr).choose_spec.1
  far := (H.exists_far_bk hr).choose_spec.2

/-- The walk kernel `K_T = bk r ^ (T+2)`. -/
def walk (r : ℝ) (T : ℕ) : X → X → ℝ≥0∞ := iter H.μ (H.bk r) (T + 1)

theorem walk_eq_sandwich {r : ℝ} (hr : 0 < r) {T : ℕ} (hT : 1 ≤ T) :
    H.walk r T = sandwich H (H.bk r) (H.bstep hr) (H.bk r) T := by
  obtain ⟨T, rfl⟩ := Nat.exists_eq_add_of_le' hT
  rw [walk, iter_succ' (H.kmeas_bk r)]; rfl

/-- **Lemma 12** for the powers of one ball kernel of radius at least `9 + W`. -/
theorem exists_windowBound_walk {r W : ℝ} (hW : 0 ≤ W) (hr : 9 + W ≤ r) :
    ∃ R : ℕ → ℕ, WindowBound H (H.walk r) W R := by
  have hr0 : 0 < r := by linarith
  obtain ⟨a, ha, hA⟩ := H.exists_le_massOn_bk hr0 (H.meas_ball H.o 1)
    (H.ball_mono _ (by linarith)) (H.vol_ball_pos _ one_pos)
  obtain ⟨R, hR⟩ := exists_windowBound (H.bstep hr0) (H.inv_bk r) (H.inv_bk r) (H.kmeas_bk r)
    hW ha (H.dens_toReal_pos hr0) hA fun y z h => by
      rw [H.bk_of_le (by linarith)]; exact ENNReal.ofReal_toReal_le
  exact ⟨R, hR.congr fun T hT => (H.walk_eq_sandwich hr0 hT).symm⟩

/-- **Lemma 12** with separate input, step and output radii. -/
theorem exists_windowBound_balls {ri r ro W : ℝ} (hi : 0 < ri) (hr : 0 < r) (hW : 0 ≤ W)
    (ho : 8 + ri + W ≤ ro) :
    ∃ R : ℕ → ℕ, WindowBound H (sandwich H (H.bk ri) (H.bstep hr) (H.bk ro)) W R := by
  have ho0 : 0 < ro := by linarith
  exact exists_windowBound (H.bstep hr) (H.inv_bk ri) (H.inv_bk ro) (H.kmeas_bk ri) hW one_pos
    (H.dens_toReal_pos ho0)
    (by rw [massOn, bk_eq_indicator, setLIntegral_indicator (H.meas_ball _ _), Set.inter_self,
      setLIntegral_const, dens, ENNReal.inv_mul_cancel (H.vol_ball_pos _ hi)
      (H.vol_ball_ne_top _ _)]; simp)
    fun y z h => by rw [H.bk_of_le (h.trans ho)]; exact ENNReal.ofReal_toReal_le

/-! ## Basic properties of `walk` -/

variable {r : ℝ}

theorem kmeas_walk (T : ℕ) : KMeas (H.walk r T) := (H.kmeas_bk r).iter _
theorem inv_walk (T : ℕ) : H.Inv (H.walk r T) := (H.inv_bk r).iter _
theorem walk_symm (T : ℕ) (x y : X) : H.walk r T x y = H.walk r T y x :=
  iter_symm (H.kmeas_bk r) (H.bk_symm r) _ x y
theorem walk_mass (hr : 0 < r) (T : ℕ) (x : X) : ∫⁻ y, H.walk r T x y ∂H.μ = 1 :=
  iter_mass (H.kmeas_bk r) (H.bk_mass hr) _ x
theorem walk_le (hr : 0 < r) (T : ℕ) (x y : X) : H.walk r T x y ≤ H.dens r :=
  iter_le (H.kmeas_bk r) (H.bk_mass hr) (H.bk_le r) _ x y
theorem walk_ne_top (hr : 0 < r) (T : ℕ) (x y : X) : H.walk r T x y ≠ ∞ :=
  ne_top_of_le_ne_top (H.dens_ne_top hr) (H.walk_le hr T x y)
theorem walk_range (T : ℕ) {x y : X} (h : H.walk r T x y ≠ 0) : H.d x y ≤ (T + 2) * r := by
  have := iter_range H.d_triangle (fun _ _ => H.le_of_bk_ne_zero) (T + 1) h
  push_cast at this; linarith
theorem walk_eq_radial (hr : 0 < r) (T : ℕ) :
    H.walk r T = H.radial ((H.bstep hr).prof (T + 1)) := (H.bstep hr).iter_eq_radial _

end Space

end

end QuaternionKernel.Kernel
