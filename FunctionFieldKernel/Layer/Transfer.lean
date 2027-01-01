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

public import Mathlib

/-!
# Transfer of local facts along an isomorphism

The local inputs are moved across an isomorphism between `G_v` and `SL₂(k_v)`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace NonabelianLayer

variable {G G' : Type*} [Group G] [Group G'] (e : G ≃* G')
include e

theorem comap_symm_comap (H : Subgroup G) :
    (H.comap e.symm.toMonoidHom).comap e.toMonoidHom = H := by
  ext x; simp

theorem eq_of_comap_symm_eq {H H' : Subgroup G}
    (h : H.comap e.symm.toMonoidHom = H'.comap e.symm.toMonoidHom) : H = H' := by
  rw [← comap_symm_comap e H, h, comap_symm_comap]

theorem eq_top_of_comap_symm {H : Subgroup G} (h : H.comap e.symm.toMonoidHom = ⊤) : H = ⊤ :=
  eq_of_comap_symm_eq e (h.trans (Subgroup.comap_top _).symm)

theorem no_finiteIndex_of_equiv (h : ∀ H : Subgroup G', H.FiniteIndex → H = ⊤)
    (H : Subgroup G) (hH : H.FiniteIndex) : H = ⊤ :=
  eq_top_of_comap_symm e (h _ inferInstance)

theorem maximal_of_equiv {K : Subgroup G'} (h : ∀ H : Subgroup G', K ≤ H → H = K ∨ H = ⊤)
    (H : Subgroup G) (hH : K.comap e.toMonoidHom ≤ H) :
    H = K.comap e.toMonoidHom ∨ H = ⊤ := by
  rcases h (H.comap e.symm.toMonoidHom) (fun k hk => hH (by simpa using hk)) with h' | h'
  · left
    refine eq_of_comap_symm_eq e (h'.trans ?_)
    ext x; simp
  · exact Or.inr (eq_top_of_comap_symm e h')

theorem normal_eq_top_of_equiv {K : Subgroup G'}
    (h : ∀ N : Subgroup G', N.Normal → K ≤ N → N = ⊤) (N : Subgroup G) (hN : N.Normal)
    (hK : K.comap e.toMonoidHom ≤ N) : N = ⊤ :=
  eq_top_of_comap_symm e (h _ inferInstance fun k hk => hK (by simpa using hk))

end NonabelianLayer
