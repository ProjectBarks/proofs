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
public import DegreeSixKernel.LayerExclusion.Ar.Emb
public import DegreeSixKernel.LayerExclusion.Ar.Root
public import DegreeSixKernel.LayerExclusion.Ar.Glob
public import DegreeSixKernel.LayerExclusion.Ar.Adj
public import DegreeSixKernel.LayerExclusion.Ar.Gen
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # The arithmetic for the front end of `Orbits` -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false

namespace LayerExclusion

noncomputable section
open NumberField IsDedekindDomain WithZero DegreeSixKernel KernelCore KernelCore.MN KernelCore.AM KernelCore.Ob

open LayerExclusion.Ar in
theorem arith : Arith where
  cub := exists_cub
  fld := exists_fld
  coord := exists_coord
  root := exists_rootA
  emb := exists_embA
  glob := exists_glob
  adj := exists_adj
  gen := exists_gen'

end

end LayerExclusion
end
