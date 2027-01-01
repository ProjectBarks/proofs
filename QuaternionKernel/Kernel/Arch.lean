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

public import QuaternionKernel.Kernel.Inf
public import QuaternionKernel.Hyperbolic.Arch

/-!
# Lemma 12 on `HArch Q`
-/

@[expose] public section

namespace QuaternionKernel.Kernel

open QuaternionKernel.Hyperbolic Real Finset

noncomputable section

variable (Q : Alg)

/-- `om_T = ∏_w e^{-e_w R_w(T)} / T` with `e_w = w.mult`. -/
theorem omInf_arch (r W : ℝ) (T : ℕ) : omInf (archB Q) r W T =
    ∏ w : Q.Inf, exp (-((w.1.mult : ℝ) * radInf (archB Q) r W w T)) / T := by
  simp only [omInf, om, growth_archB]

theorem kInf_smul_arch {r : ℝ} (g : Q.G) (x y : HArch Q) :
    kInf (archB Q) r (g • x) (g • y) = kInf (archB Q) r x y := kInf_smul (toGArch Q g) x y

theorem walkInf_smul_arch {r : ℝ} (T : ℕ) (g : Q.G) (x y : HArch Q) :
    walkInf (archB Q) r T (g • x) (g • y) = walkInf (archB Q) r T x y :=
  walkInf_smul T (toGArch Q g) x y

/-- **Lemma 12** on `HArch Q`, for any window width `W` and any prescribed lower bound `L`
on the step radius. -/
theorem exists_walk_arch {W : ℝ} (hW : 0 ≤ W) (L : ℝ) :
    ∃ r : ℝ, ∃ R : Q.Inf → ℕ → ℕ, ∃ c₂ c₃ C : ℝ, ∃ T₀ : ℕ,
      0 < r ∧ L ≤ r ∧ R = radInf (archB Q) r W ∧ 0 < c₂ ∧ 0 < c₃ ∧ ∀ T, T₀ ≤ T →
        (∀ w, c₂ * T ≤ R w T ∧ R w T ≤ C * T) ∧
          ∀ x y : HArch Q, (∀ w, R w T ≤ HInf.d x y w ∧ HInf.d x y w ≤ R w T + W) →
            c₃ * ∏ w : Q.Inf, exp (-((w.1.mult : ℝ) * R w T)) / T ≤
              walkInf (archB Q) r T x y := by
  obtain ⟨c₂, c₃, C, T₀, h2, h3, hK⟩ := windowBound_inf (archB Q) hW (le_max_left (9 + W) L)
  refine ⟨max (9 + W) L, _, c₂, c₃, C, T₀, ?_, le_max_right _ _, rfl, h2, h3, fun T hT => ?_⟩
  · exact lt_max_of_lt_left (by linarith)
  · simpa only [omInf_arch] using hK T hT

end

end QuaternionKernel.Kernel
