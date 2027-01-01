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

public import OddDegreeKernel.FieldCount.Result
public import OddDegreeKernel.Zeta.Result
public import OddDegreeKernel.Sieve.Result
public import OddDegreeKernel.Sieve.Count
public import OddDegreeKernel.Cusp.Result
public import OddDegreeKernel.Example.Result
public import OddDegreeKernel.DirectCount.Result
public import OddDegreeKernel.NonabelianLayers.Result
public import OddDegreeKernel.AbelianLayers.Result
public import OddDegreeKernel.Supply.Result
public import OddDegreeKernel.Orbits.Result
public import OddDegreeKernel.Moving.Result
public import OddDegreeKernel.Metaplectic.Emb
public import OddDegreeKernel.Shell.Result
public import OddDegreeKernel.AbelianQuotients.Result
public import OddDegreeKernel.Completion.Bridge
public import OddDegreeKernel.MargulisPlatonov.Result
import all OddDegreeKernel.FieldCount.Result
import all OddDegreeKernel.Zeta.Result
import all OddDegreeKernel.Sieve.Result
import all OddDegreeKernel.Example.Result
import all OddDegreeKernel.DirectCount.Result
import all OddDegreeKernel.NonabelianLayers.Result
import all OddDegreeKernel.AbelianLayers.Result
import all OddDegreeKernel.Supply.Result
import all OddDegreeKernel.Orbits.Result
import all OddDegreeKernel.Moving.Result
import all OddDegreeKernel.Metaplectic.Emb
import all OddDegreeKernel.Shell.Result
import all OddDegreeKernel.AbelianQuotients.Result
import all OddDegreeKernel.Completion.Bridge
import all OddDegreeKernel.MargulisPlatonov.Result

/-!
# Assembly of the proof

The congruence kernel of `SL₁(D)` is trivial for division algebras of odd degree `n ≥ 5`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace Inputs

open OddDegreeKernel

/-- The congruence subgroup property for one setup. -/
theorem csp (Z : Setup) : Z.CSP := by
  have hd : Deg Z.n := ⟨Z.odd, Z.five_le⟩
  have hO := LayerPart.orders Z
  have hA := LayerPart.approx Z hO
  have hE := LayerPart.embed Z hO
  have hI := LayerPart.isotropic Z hO
  have hG := CountPart.groupApi Z hO hA
  have hB : Contract.Base Z := ⟨hO, hA, hG⟩
  have hAM := abelianMP Z hO hA hE
  have hMP := LayerPart.mp Z hO hA hE hI hAM
  have hNC := CoverPart.noCentral Z hB hE hI hMP hAM
  have hMv := CountPart.moving Z hB hE hI hMP hAM hNC
  have hCnt := CountPart.count Z.n hd (CountPart.sieve Z.n hd (LayerPart.fieldCount Z.n hd))
    (DirectPart.badDirect Z.n hd (CountPart.cuspCount Z.n hd))
  have hSup := LayerPart.supply Z hCnt (CountPart.classes Z.n hd) hO (CountPart.orbits Z hO hA hE) (LayerPart.shell Z hO)
  have hL : Contract.LayerBase Z := ⟨hB, LayerPart.diag Z hO, hNC, hMv, hSup⟩
  obtain ⟨X⟩ := hG.1
  exact (hG.2 X).1.1 (LayerPart.nonabelian Z hL X (LayerPart.abelian Z hL X))

/-- The main theorem. -/
theorem main :
    (∃ (n : ℕ) (D : Type) (_ : DivisionRing D) (_ : Algebra ℚ D),
      Odd n ∧ 5 ≤ n ∧ Algebra.IsCentral ℚ D ∧ Module.finrank ℚ D = n ^ 2) ∧
    ∀ n : ℕ, Odd n → 5 ≤ n →
    ∀ (D : Type) [DivisionRing D] [Algebra ℚ D] [Algebra.IsCentral ℚ D]
      [FiniteDimensional ℚ D], Module.finrank ℚ D = n ^ 2 →
      Nonempty (Splitting D n) ∧ (∃ O : Submodule ℤ D, IsMaxOrder O) ∧
      ∀ (φ : Splitting D n) (O : Submodule ℤ D) (hO : IsMaxOrder O),
        (∀ S : Finset Place, (∀ v ∈ S, ¬ Anisotropic D v) →
          InducesArithmeticTopology φ hO.1 S ∧
            Function.Surjective (theta φ hO.1 S) ∧ kernel φ hO.1 S = ⊥) ∧
        CongruenceSubgroupProperty φ hO.1 := by
  refine ⟨LayerPart.existsAlg.1, fun n hodd h5 D _ _ _ _ hD ↦ ?_⟩
  obtain ⟨hφ, hO⟩ := LayerPart.existsAlg.2 n hodd h5 D hD
  refine ⟨hφ, hO, fun φ O hmax ↦ ?_⟩
  let Z : Setup := ⟨n, hodd, h5, D, hD, φ, O, hmax⟩
  have h := csp Z
  have hO := LayerPart.orders Z
  have hA := LayerPart.approx Z hO
  exact ⟨CountPart.bridge Z ⟨hO, hA, CountPart.groupApi Z hO hA⟩ (LayerPart.isotropic Z hO) h, h⟩

end Inputs
