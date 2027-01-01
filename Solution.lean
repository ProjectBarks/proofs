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

public import WaveKinetic.Main

/-!
# Solution

The theorem stated in `Challenge.lean`, with its proof.
-/

public section

namespace WaveKinetic

/-- **Global weak solutions, scaling laws and self-similar profiles with infinite mass.**
The kernel is the continuous extension of the symmetrized collision kernel and, for every
`1/2 < ρ < 1`, each measure in `X_ρ` starts a global weak solution in `X_ρ`; for data with
`W(0, r)` comparable to `A r^(2-ρ)`, every such solution accumulates mass near the origin at rate
`A Λ^(1-ρ)` behind a front at scale `Λ = (A² t)^(1/(2ρ-1))`; a self-similar profile with that
tail exists; and every nonzero profile is absolutely continuous on `(0, ∞)` and carries a
condensate. This answers, in this range and class, the questions on global existence without
finite mass and on the conjectured transfer laws in Section 5.2 of arXiv:1305.5746v1. -/
theorem global_existence_scaling_profiles :
    KernelSpec ∧ ∀ ρ : ℝ, 1 / 2 < ρ → ρ < 1 → Existence ρ ∧ Scaling ρ ∧ Profiles ρ :=
  Frame.main

end WaveKinetic
