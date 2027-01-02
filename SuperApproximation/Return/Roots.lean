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

public import SuperApproximation.Return.RootsAbstract
public import SuperApproximation.Return.Pieces

/-!
# Uniqueness of `p`-power roots of matrices unipotent modulo a large prime `p`
-/

@[expose] public section

set_option linter.all false

/-- Uniqueness of `p`-power roots of matrices unipotent modulo a large prime `p`. -/
theorem StrongApprox.root : ProductTheory.Ret.RootC := fun _ d =>
  ⟨4 * d, fun _ hp _ hd _ _ _ _ _ _ ha hb E _ h =>
    StrongApprox.Rt.dv_sub_of_pow_pow hp hd (fun _ _ => Expansion.dv_of_nsmul_smat hp.pos) ha hb E h⟩
