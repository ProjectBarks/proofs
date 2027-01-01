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
public import DegreeSixKernel.KernelCore.Exists
public import DegreeSixKernel.KernelCore.Orders
public import DegreeSixKernel.KernelCore.Approx
public import DegreeSixKernel.KernelCore.GroupApi
public import DegreeSixKernel.KernelCore.Isotropic
public import DegreeSixKernel.KernelCore.Embed
public import DegreeSixKernel.KernelCore.AbelianMP
public import DegreeSixKernel.KernelCore.MPMain
public import DegreeSixKernel.KernelCore.Bridge
public import DegreeSixKernel.LatticeDecay.Density
public import DegreeSixKernel.LatticeDecay.FinAb
public import DegreeSixKernel.LatticeDecay.Shell
public import DegreeSixKernel.CubicSupply.Classes
public import DegreeSixKernel.CubicSupply.Sieve
public import DegreeSixKernel.CubicSupply.Supply
public import DegreeSixKernel.CubicSupply.Ob.Main
public import DegreeSixKernel.LayerExclusion.Abelian
public import DegreeSixKernel.LayerExclusion.Nonabelian
public import DegreeSixKernel.CountCover.BadBound
public import DegreeSixKernel.CountCover.Meta
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! Assembly of all parts. -/

set_option autoImplicit false

namespace KernelCore

open DegreeSixKernel

theorem backC : Ob.BackC := CubicSupply.Ob.back' fun _ _ _ _ _ _ _ _ h ↦ h

theorem bridge_of (hOb : Contract.Orbits) (Z : Setup) : Bridge Z := by
  have hO := orders Z
  have hA := approx Z hO
  have hB : Contract.Base Z := ⟨hO, hA, groupApi Z hO hA⟩
  have hL := localApi Z hO
  obtain ⟨hE, hE'⟩ := embed Z hO
  obtain ⟨hAM, hS, hS'⟩ := abelianMP Z hO hA hL hE
  obtain ⟨hF, hFG⟩ := LatticeDecay.finAb Z hO
  have hMP := mp Z hO hA hL hE hAM hFG
  have hM := CountCover.metaBound Z hB hL hE hE' hAM hS hS'
  have hSup := CubicSupply.supply Z CubicSupply.sieve CountCover.badBound CubicSupply.classes hO
    (hOb Z hO hA hE) (LatticeDecay.shell Z hO)
  have hLB : Contract.LayerBase Z :=
    ⟨hB, hL, hM, LatticeDecay.density Z hB hL hE hMP hAM, hSup, hMP, hFG⟩
  exact bridge Z hB hL hS hF (fun X ↦ LayerExclusion.nonabelian Z hLB X (LayerExclusion.abelian Z hLB X)) hM

theorem solved_of (hOb : Contract.Orbits) : ((∃ (D : Type) (_ : DivisionRing D) (_ : Algebra ℚ D),
      Algebra.IsCentral ℚ D ∧ Module.finrank ℚ D = 6 ^ 2 ∧ Quaternionic D) ∧
    ∀ (D : Type) [DivisionRing D] [Algebra ℚ D] [Algebra.IsCentral ℚ D]
      [FiniteDimensional ℚ D], Module.finrank ℚ D = 6 ^ 2 → Quaternionic D →
      Nonempty (Splitting D 6) ∧ (∃ O : Submodule ℤ D, IsMaxOrder O) ∧
      ∀ (φ : Splitting D 6) (O : Submodule ℤ D) (hO : IsMaxOrder O)
        (S : Finset Place), (∀ v ∈ S, ¬ Anisotropic D v) → Conclusion φ hO.1 S) := by
  refine ⟨existsAlg.1, fun D _ _ _ _ hD hq ↦ ?_⟩
  obtain ⟨hφ, hO⟩ := existsAlg.2 D hD hq
  exact ⟨hφ, hO, fun φ O hmax ↦ bridge_of hOb ⟨6, rfl, by norm_num, D, hD, hq, φ, O, hmax⟩⟩

end KernelCore
end
