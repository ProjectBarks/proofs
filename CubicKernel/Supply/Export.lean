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
public import CubicKernel.Supply.Main

@[expose] public section

/-! # The supply of good elements -/

namespace CubicKernel.Arith

open CubicKernel.Core Sup

theorem supply : CubicKernel.Core.Contract.Supply := by
  rintro ⟨m, hm, hcnt⟩ ⟨c₀, k, hc₀, hcl⟩ Z hapi horb ⟨μ, c₁, hc₁, hμ, heq, hsh⟩
  refine ⟨m, hm, fun d hd => ?_⟩
  obtain ⟨m₀, e, κ, hm₀, hcop, he, hκ, horb⟩ := horb d
  let R := req d hapi.finite_ram m₀ hm₀ hcop
  obtain ⟨N, c₂, hF, hc₂, hcnt⟩ := hcnt R
    ((Finset.card_image_of_injective _ prime_injective).trans hd)
  have ho : OrbitsAt d R N e κ := fun X P Q => horb R N X P Q rfl rfl
    (fun v hv => Finset.mem_union_left _ (Finset.mem_image_of_mem _
      (hapi.finite_ram.mem_toFinset.2 hv)))
    (fun p hp => Finset.mem_union_right _ hp) hF (dvd_of_fits rfl rfl rfl hF)
  obtain ⟨c, hc, hmass⟩ := exists_mass_bound (d := d) (R := R) rfl rfl hF he hκ hc₀ hc₁ hc₂ hcl
    ho hμ hsh hcnt
  exact noCover_of_mass (Finset.card_pos.1 (by omega)) hμ heq hc hmass

end CubicKernel.Arith
