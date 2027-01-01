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

public import DegreeSixKernel.Imports
public import DegreeSixKernel.LayerExclusion.L.Tw
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # The extension `Ghat ⋊ ⟨c⟩ → Ec ⋊ ⟨c⟩` with kernel `C₀` -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false

namespace LayerExclusion.L

noncomputable section
open DegreeSixKernel KernelCore Filter Topology

variable {Z : Setup}

instance Ctx.inv2E (W : Ctx Z) : Inv2 W.X.E := ⟨W.cE, W.cE_cE⟩
instance Ctx.inv2Ec (W : Ctx Z) : Inv2 W.Ec := ⟨W.cEc, W.cEc_cEc⟩
instance Ctx.topTwE (W : Ctx Z) : IsTopologicalGroup (Tw W.X.E) := Tw.isTop W.continuous_cE
instance Ctx.topTwEc (W : Ctx Z) : IsTopologicalGroup (Tw W.Ec) := Tw.isTop W.continuous_cEc

namespace Ctx
variable (W : Ctx Z)

/-- `Ghat ⋊ ⟨c⟩`. -/
abbrev TE : Type := Tw W.X.E
/-- `Ec ⋊ ⟨c⟩`. -/
abbrev TB : Type := Tw W.Ec

/-- The projection. -/
def θT : W.TE →* W.TB := Tw.map W.qc fun _ => rfl

theorem θT_inl (e : W.X.E) : W.θT (Tw.inl e) = Tw.inl (W.qc e) := rfl

theorem mem_ker_θT {x : W.TE} : x ∈ W.θT.ker ↔ x.g ∈ W.X.C0 ∧ x.b = false :=
  Tw.mem_ker_map.trans (and_congr_left' W.qc_eq_one)

end Ctx

end

end LayerExclusion.L
end
