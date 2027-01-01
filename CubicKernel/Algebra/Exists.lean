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

public import CubicKernel.Base
public import CubicKernel.Interface
public import CubicKernel.Algebra.Basic
public import CubicKernel.Algebra.Example

@[expose] public section

/-! # Existence of cubic division algebras, splittings and maximal orders -/

namespace CubicKernel.Arith

theorem existsAlg : CubicKernel.Core.Contract.Exists :=
  ⟨exists_cubic_division_algebra, fun _ _ _ _ _ h ↦ ⟨nonempty_splitting h, exists_isMaxOrder⟩⟩

end CubicKernel.Arith
