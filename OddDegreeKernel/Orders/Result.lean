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

public import OddDegreeKernel.Orders.Model
public import OddDegreeKernel.Brauer.Glob
import all OddDegreeKernel.Orders.Model
import all OddDegreeKernel.Brauer.Glob

/-! # Facts about the maximal order and embeddings of fields -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace LayerPart

open LayerPart.Ord

theorem orders : Inputs.Contract.Orders := fun Z ↦
  { finite_ram := EM.finite_not_split Z.rank
    char := fun x ↦ ⟨_, hasChar x⟩
    char_int := fun _ hx ↦ exists_chr_int (isIntegral_of_mem Z.maxO.1 hx)
    cayley := fun x _ h ↦ by rw [hasChar_iff.1 h]; exact aeval_chr x
    char_emb := fun _ _ _ hL ψ y ↦ hasChar_iff.2 (chr_emb hL ψ y).symm
    real := exists_real Z
    model := fun _ ↦ nonempty_model
    inNO_iff := fun _ hn x ↦ inNO_iff' hn x
    mem_gamma := fun g ↦ (mem_gamma' g).trans inNO_one.symm
    subgroup := fun v m ↦ ⟨Ksub Z v m, fun _ ↦ Iff.rfl, fun _ _ ↦ conj_mem_Ksub⟩
    anti := fun _ _ _ _ h hg ↦ Ksub_anti h hg
    index := fun _ m ↦ exists_index m
    cong := fun m hm ↦ ⟨congSub Z m, congSub_normal m, congSub_finiteIndex hm,
      fun _ ↦ mem_congSub hm⟩ }

theorem embed : Inputs.Contract.Embed := fun Z _ f hm hd hirr h ↦
  EM.exists_root_of_loc Z.odd Z.rank hm hd hirr fun v ↦ by
    by_cases hv : Z.Ram v
    · exact Or.inr (h v hv)
    · exact Or.inl ⟨restrictHom (not_isEmpty_iff.1 hv).some⟩

end LayerPart
