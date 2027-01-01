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
public import DegreeSixKernel.KernelCore.AM.Main
public import DegreeSixKernel.KernelCore.MN.Facts
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! Continuity of abelian quotients of congruence subgroups. -/

set_option autoImplicit false

namespace KernelCore

open NumberField KernelCore.MN KernelCore.AM

theorem abelianMP : Contract.AbelianMP := fun Z hO _ _ _ ↦ by
  obtain ⟨K, _, _, _, _, ⟨e⟩⟩ := exists_split Z.D (by rw [Z.rank, Z.six])
  obtain ⟨Δ, hΔ, hunr⟩ := exists_unrQ K
  let W : SplField Z K := ⟨e.trans (Matrix.reindexAlgEquiv K K (finCongr Z.six.symm)), Δ, hΔ,
    fun S ↦ by
      obtain ⟨T, hT, hdisj⟩ := exists_disjQ K S.hm
      exact ⟨T, fun v hv ↦ mt S.abv.2 (hT v hv), hunr, hdisj⟩⟩
  refine ⟨abelianMP_of hO W, fun m q hq χ hχ ↦ ?_, semiAbOn_of hO W⟩
  have hfin : {v | Z.An v}.Finite := hO.finite_ram.subset fun v hv ↦ Ord.ram_of_an' hv
  have hN : ∀ m g, Z.NearOn hfin.toFinset m g ↔ Z.NearAn m g := fun m g ↦
    forall_congr' fun v ↦ imp_congr_left hfin.mem_toFinset
  obtain ⟨m', hm'⟩ := semiAbOn_of hO W hfin.toFinset (fun v ↦ hfin.mem_toFinset.2) m q hq χ
    fun g h hg hh ↦ hχ g h ((hN m g).1 hg) ((hN m h).1 hh)
  exact ⟨m', fun g hg ↦ hm' g ((hN m' g).2 hg)⟩

end KernelCore
end
