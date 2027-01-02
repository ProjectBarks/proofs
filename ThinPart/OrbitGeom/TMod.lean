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

public import ThinPart.OrbitGeom.TDefect

@[expose] public section

set_option linter.all false

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option autoImplicit false
set_option linter.style.openClassical false

namespace OrbitGeom.Tor

open Module
open scoped Classical

noncomputable section

open Representation LinearMap TensorProduct TauCeti

/-- The constant in the modular comparison, depending only on the group order. -/
def kdef (g : ℕ) : ℕ := ((2 ^ g) ^ 2 + 1) * g

variable {k G : Type} [Field k] [Group G] [Fintype G]
variable {V F : Type} [AddCommGroup V] [Module k V] [Module.Finite k V]
  [AddCommGroup F] [Module k F] [Module.Finite k F]

theorem card_subgroups_le : Nat.card (Subgroup G) ≤ 2 ^ Fintype.card G := by
  have := Nat.card_le_card_of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective
  rwa [Nat.card_eq_fintype_card (α := Set G), Fintype.card_set] at this

/-- The modular comparison: if `V` has the class of `t` regular representations and small
Tate cohomology on a Sylow subgroup, then every subspace of `F ⊗ V` between the norms and
the invariants has dimension close to `t dim F`. -/
theorem modular_bound (p : ℕ) [Fact p.Prime] [CharP k p] [Finite k]
    (τ : Representation k G V) (t : ℕ) (ht : cls τ = t • permK0 k G G) (c : ℕ)
    (hc : ∀ (P : Subgroup G) [Fintype P], IsPGroup p P → ¬ p ∣ P.index →
      finrank k (invariants (τ.comp P.subtype)) ≤
        finrank k (range (Representation.norm (τ.comp P.subtype))) + c)
    (ρ : Representation k G F) (I : Submodule k (F ⊗[k] V)) (h1 : range (ρ.tprod τ).norm ≤ I)
    (h2 : I ≤ (ρ.tprod τ).invariants) :
    |(t * finrank k F : ℤ) - finrank k I| ≤ (kdef (Fintype.card G) * c * finrank k F : ℕ) ∧
      finrank k (ρ.tprod τ).invariants ≤
        finrank k (range (ρ.tprod τ).norm) + kdef (Fintype.card G) * c * finrank k F := by
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  obtain ⟨φ, hφ, hker⟩ := exists_idem_lnorm p τ P.1 P.isPGroup P.not_dvd_index c (hc _ P.isPGroup P.not_dvd_index)
  have hd := abs_defect_le p hφ t ht ρ
  have a1 : finrank k (range (proj ρ τ φ)) ≤ finrank k (range (ρ.tprod τ).norm) :=
    Submodule.finrank_mono (by rintro _ ⟨x, rfl⟩; exact proj_mem x)
  have a2 := Submodule.finrank_mono h1
  have a3 := Submodule.finrank_mono h2
  have a4 := (finrank_map_bounds ((linHom τ τ).norm φ) (ρ.tprod τ).invariants).2
  rw [← range_proj hφ] at a4
  have a5 : (Nat.card (Subgroup G) ^ 2 + 1) * (finrank k F * finrank k (ker ((linHom τ τ).norm φ)))
      ≤ kdef (Fintype.card G) * c * finrank k F := by
    rw [kdef, show ∀ a b c d : ℕ, a * b * c * d = a * (d * (b * c)) from fun _ _ _ _ => by ring]
    exact Nat.mul_le_mul (Nat.add_le_add_right (Nat.pow_le_pow_left card_subgroups_le 2) 1)
      (Nat.mul_le_mul_left _ hker)
  rw [add_mul, one_mul] at a5
  generalize finrank k F * finrank k (ker ((linHom τ τ).norm φ)) = u at *
  generalize Nat.card (Subgroup G) ^ 2 * u = w at *
  rw [abs_le] at hd ⊢
  omega

end

end OrbitGeom.Tor
