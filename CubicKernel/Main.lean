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
public import CubicKernel.Supply.Export
public import CubicKernel.Isotropy.Export
public import CubicKernel.Encoding.Export
public import CubicKernel.BadBound.Main
public import CubicKernel.KernelCount.Ker
public import CubicKernel.Quotients.Gen
public import CubicKernel.Metaplectic.Emb
public import CubicKernel.Orbits.Export
public import CubicKernel.Embed.Export
public import CubicKernel.Algebra.Exists
public import CubicKernel.Algebra.Orders
public import CubicKernel.Algebra.Diag
public import CubicKernel.Approx.Approx
public import CubicKernel.Zeta.Classes
public import CubicKernel.Sieve.Export
public import CubicKernel.Sieve.Count
public import CubicKernel.Orbital.Export
public import CubicKernel.Group.GroupApi
public import CubicKernel.Group.Bridge
public import CubicKernel.Abelian.Main
public import CubicKernel.Nonabelian.Main
public import CubicKernel.Shell.ShellOf
public import CubicKernel.Moving.Main

@[expose] public section

/-! # Assembly of the parts -/

namespace CubicKernel.Core

open CubicKernel.Defs

theorem csp_of (hN : Contract.NoCentral) (hC : CubicKernel.Core.Count) (Z : Setup) : Z.CSP := by
  have hO := CubicKernel.Arith.orders Z
  have hA := CubicKernel.Arith.approx Z hO
  have hB : Contract.Base Z := ⟨hO, hA, CubicKernel.Layers.groupApi Z hO hA⟩
  have hE := CubicKernel.Layers.embed Z hO
  have hM := MPf.mp Z
  have hN' := hN Z hB hE hM
  have hS := CubicKernel.Arith.supply hC CubicKernel.Arith.classes Z hO (CubicKernel.Layers.orbits Z hO hA hE)
    (Sh.shell_of_orb (CubicKernel.Arith.orbCount Z hO))
  have hL : Contract.LayerBase Z :=
    ⟨hB, CubicKernel.Arith.diag Z hO, hN', Mv.moving Z hB hE hM hN', hS⟩
  obtain ⟨X⟩ := hB.2.2.1
  exact (hB.2.2.2 X).1.1 (CubicKernel.Layers.nonabelian Z hL X (CubicKernel.Layers.abelian Z hL X))

theorem asm (hcl : BB.Classify) : 
    (∃ (D : Type) (_ : DivisionRing D) (_ : Algebra ℚ D),
      Algebra.IsCentral ℚ D ∧ Module.finrank ℚ D = 9) ∧
    ∀ (D : Type) [DivisionRing D] [Algebra ℚ D] [Algebra.IsCentral ℚ D]
      [FiniteDimensional ℚ D], Module.finrank ℚ D = 9 →
      Nonempty (Splitting D) ∧ (∃ O : Submodule ℤ D, IsMaxOrder O) ∧
      ∀ (φ : Splitting D) (O : Submodule ℤ D) (hO : IsMaxOrder O),
        (∀ S : Finset Place, (∀ v ∈ S, ¬ Ramifies D v) →
          InducesArithmeticTopology φ hO.1 S ∧
            Function.Surjective (theta φ hO.1 S) ∧ kernel φ hO.1 S = ⊥) ∧
        CongruenceSubgroupProperty φ hO.1 := by
  have hC := CubicKernel.Arith.count CubicKernel.Arith.sieve (CubicKernel.Forms.badOf hcl CubicKernel.Arith.encode BB.kerCount)
  refine ⟨CubicKernel.Arith.existsAlg.1, fun D _ _ _ _ hD ↦ ⟨(CubicKernel.Arith.existsAlg.2 D hD).1,
    (CubicKernel.Arith.existsAlg.2 D hD).2, fun φ O hO ↦ ?_⟩⟩
  let Z : Setup := ⟨D, hD, φ, O, hO⟩
  have hc := csp_of CubicKernel.Layers.noCentral hC Z
  have hO' := CubicKernel.Arith.orders Z
  have hA := CubicKernel.Arith.approx Z hO'
  exact ⟨CubicKernel.Layers.bridge Z ⟨hO', hA, CubicKernel.Layers.groupApi Z hO' hA⟩ hc, hc⟩

end CubicKernel.Core
