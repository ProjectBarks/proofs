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
public import CubicKernel.Embed.Main

@[expose] public section

/-! # `Embed` from the Hasse principle -/

namespace CubicKernel.Layers.EM

open CubicKernel.Core CubicKernel.Defs

theorem embed_of_hasse (hH : Hasse) (Z : Setup) (hO : OrderApi Z) : CubicKernel.Core.Embed Z := by
  intro a b c hirr hin
  refine exists_root_of_loc hH Z.rank hirr fun v ↦ ?_
  by_cases hv : Z.Ram v
  · exact Or.inr (no_root (hin v hv))
  · obtain ⟨M⟩ := hO.model v hv
    exact Or.inl ⟨(M.ψ.toAlgHom.restrictScalars ℚ).comp (Z.loc v)⟩

end CubicKernel.Layers.EM
