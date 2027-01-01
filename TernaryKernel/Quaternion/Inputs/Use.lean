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

public import TernaryKernel.Quaternion.Algebra.Main
public import TernaryKernel.Quaternion.Group.Main
public import TernaryKernel.Quaternion.Local.Main
public import TernaryKernel.Quaternion.Embed.Main
public import TernaryKernel.Quaternion.Approx.Main
public import TernaryKernel.Quaternion.Semilocal.Main
public import TernaryKernel.Quaternion.Metaplectic.Semi
public import TernaryKernel.Quaternion.Metaplectic.Margulis
public import TernaryKernel.Quaternion.Endgame.Semi
public import TernaryKernel.Quaternion.TameCover.Main

/-! # Entry points of the quaternion library for an arbitrary nonempty `S` -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace QLib

open Full QInputs

/-- The facts of `Bg` hold for every nonempty `S` avoiding `Ram`. -/
theorem bg (Z : Setup) (hS : ∀ v ∈ Z.S, ¬ Z.Ram v) (hne : Z.S.Nonempty) : Bg Z :=
  have hO := Full.Algebra.algebra.2.2 Z
  have hA := Full.Approx.approx1 Z ⟨hS, Or.inl hne⟩
  ⟨⟨hS, hne⟩, hO, ⟨⟨Full.Group.build hA⟩, Full.Group.unique, Full.Group.C_eq_bot_iff,
    Full.Group.congApi, Full.Group.api hO⟩, Full.Local.localTheory Z hO, hA,
    Full.Embed.embed _⟩

theorem semiAb (Z : Setup) (hB : Bg Z) : SemiAb Z := QSemilocal.main Z hB

theorem semiFull (Z : Setup) (hB : Bg Z) : SemiFull Z :=
  QMetaplectic.full (QEndgameCore.core QMetaplectic.margulis) Z hB (semiAb Z hB)

theorem locExt (Z : Setup) (hB : Bg Z) : LocExt Z := QTameCover.main Z hB

end QLib
