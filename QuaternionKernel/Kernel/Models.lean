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
public import QuaternionKernel.Hyperbolic.Space

/-!
# The two concrete models: `Hyp 𝕜` with `Hyp.vol` and `SL2 𝕜` with `haarG`
-/

@[expose] public section

namespace QuaternionKernel.Kernel

open QuaternionKernel.Hyperbolic MeasureTheory
open scoped ENNReal

noncomputable section

variable (𝕜 : Type) [RCLike 𝕜]

theorem ball_hyp (x : Hyp 𝕜) (r : ℝ) : {y | dist x y ≤ r} = Metric.closedBall x r := by
  ext y; simp [dist_comm]

/-- Hyperbolic space `Hyp 𝕜` with its invariant measure. -/
def hypSpace : Space 𝕜 (Hyp 𝕜) where
  μ := Hyp.vol 𝕜
  sfinite := inferInstance
  pt := Hyp.pt
  rep := Hyp.lift
  pt_rep := Hyp.pt_lift
  d := dist
  d_pt := Hyp.dist_pt
  act g := MeasurableEquiv.smul g
  act_pt := Hyp.smul_pt
  pres g := measurePreserving_smul g _
  meas_d := measurable_dist
  vol_pos r hr := by rw [ball_hyp]; exact (Hyp.vol_closedBall_pos _ hr).ne'
  vol_ne_top r := by rw [ball_hyp]; exact Hyp.vol_closedBall_ne_top _ _

/-- The group `SL2 𝕜` with Haar measure and the pseudometric `hdist`. -/
def grpSpace : Space 𝕜 (SL2 𝕜) where
  μ := haarG 𝕜
  sfinite := inferInstance
  pt := id
  rep := id
  pt_rep _ := rfl
  d := hdist
  d_pt _ _ := rfl
  act g := MeasurableEquiv.mulLeft g
  act_pt _ _ := rfl
  pres g := measurePreserving_mul_left _ g
  meas_d := measurable_hdist
  vol_pos _ hr := (haarG_ballG_pos 1 hr).ne'
  vol_ne_top r := haarG_ballG_ne_top 1 r

variable {𝕜}

@[simp] theorem hypSpace_μ : (hypSpace 𝕜).μ = Hyp.vol 𝕜 := rfl
@[simp] theorem hypSpace_d : (hypSpace 𝕜).d = dist := rfl
@[simp] theorem hypSpace_o : (hypSpace 𝕜).o = Hyp.o := rfl
@[simp] theorem hypSpace_act (g : SL2 𝕜) (x : Hyp 𝕜) : (hypSpace 𝕜).act g x = g • x := rfl
@[simp] theorem grpSpace_μ : (grpSpace 𝕜).μ = haarG 𝕜 := rfl
@[simp] theorem grpSpace_d : (grpSpace 𝕜).d = hdist := rfl
@[simp] theorem grpSpace_o : (grpSpace 𝕜).o = 1 := rfl
@[simp] theorem grpSpace_act (g x : SL2 𝕜) : (grpSpace 𝕜).act g x = g * x := rfl

end

end QuaternionKernel.Kernel
