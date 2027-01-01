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
public import DegreeSixKernel.LayerExclusion.AB.Rep
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # The augmentation part of a representation of a `p`-group -/

set_option linter.unusedSectionVars false

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace LayerExclusion.AB

open Module Submodule Finset

noncomputable section

variable {F V G : Type*} [Field F] [AddCommGroup V] [Module F V] [Group G]
  (ρ : Representation F G V) (H : Subgroup G) (Y : Submodule F V)

/-- The span of the vectors `h y - y`, `h ∈ H`, `y ∈ Y`. -/
def aug : Submodule F V := span F {z | ∃ h ∈ H, ∃ y ∈ Y, ρ h y - y = z}

variable {ρ H Y}

theorem sub_mem_aug {h : G} (hh : h ∈ H) {y : V} (hy : y ∈ Y) : ρ h y - y ∈ aug ρ H Y :=
  subset_span ⟨h, hh, y, hy, rfl⟩

theorem aug_le {Z : Submodule F V} (hZ : ∀ h ∈ H, ∀ y ∈ Y, ρ h y - y ∈ Z) : aug ρ H Y ≤ Z :=
  span_le.2 (by rintro _ ⟨h, hh, y, hy, rfl⟩; exact hZ h hh y hy)

theorem aug_le_self (hY : ∀ h ∈ H, ∀ y ∈ Y, ρ h y ∈ Y) : aug ρ H Y ≤ Y :=
  aug_le fun h hh y hy => sub_mem (hY h hh y hy) hy

theorem aug_stable {g : G} (hg : ∀ h ∈ H, g * h * g⁻¹ ∈ H) (hY : ∀ y ∈ Y, ρ g y ∈ Y) {z : V}
    (hz : z ∈ aug ρ H Y) : ρ g z ∈ aug ρ H Y := by
  refine (aug_le (Z := (aug ρ H Y).comap (ρ g)) fun h hh y hy => ?_) hz
  rw [mem_comap, map_sub, ← rep_mul, show g * h = g * h * g⁻¹ * g by group, rep_mul]
  exact sub_mem_aug (hg h hh) (hY y hy)

/-- The restriction of a representation to a stable subspace. -/
def subrep (hY : ∀ g, ∀ y ∈ Y, ρ g y ∈ Y) : Representation F G Y where
  toFun g := (ρ g).restrict (hY g)
  map_one' := by ext y; simp
  map_mul' g h := by ext y; simp

@[simp] theorem coe_subrep (hY : ∀ g, ∀ y ∈ Y, ρ g y ∈ Y) (g : G) (y : Y) :
    (subrep hY g y : V) = ρ g y := rfl

/-- The action of `H` on a stable subspace, by permutations. -/
def permH (hY : ∀ h ∈ H, ∀ y ∈ Y, ρ h y ∈ Y) : H →* Equiv.Perm Y where
  toFun h :=
    { toFun := fun y => ⟨ρ h y, hY h h.2 y y.2⟩
      invFun := fun y => ⟨ρ (h : G)⁻¹ y, hY _ (inv_mem h.2) y y.2⟩
      left_inv := fun y => Subtype.ext (ρ.inv_self_apply _ _)
      right_inv := fun y => Subtype.ext (ρ.self_inv_apply _ _) }
  map_one' := by ext y; simp
  map_mul' g h := by ext y; simp

/-- In a finite representation of a `p`-group in characteristic different from `p`, the
augmentation part has no nonzero fixed vectors. -/
theorem eq_zero_of_mem_aug [Finite Y] {p : ℕ} (hp : p.Prime) (hpF : (p : F) ≠ 0)
    (hY : ∀ h ∈ H, ∀ y ∈ Y, ρ h y ∈ Y)
    (hpow : ∀ h ∈ H, ∃ j : ℕ, ∀ y ∈ Y, ρ (h ^ p ^ j) y = y)
    {z : V} (hz : z ∈ aug ρ H Y) (hfix : ∀ h ∈ H, ρ h z = z) : z = 0 := by
  classical
  have := Fact.mk hp
  let I := (permH hY).range
  have : Fintype I := Fintype.ofFinite _
  have hI : ∀ i : I, ∃ h : H, ∀ y : Y, ((i.1 y : Y) : V) = ρ h y := by
    rintro ⟨_, h, rfl⟩; exact ⟨h, fun _ => rfl⟩
  have hpg : IsPGroup p I := by
    rintro ⟨_, h, rfl⟩
    obtain ⟨j, hj⟩ := hpow h h.2
    refine ⟨j, Subtype.ext ?_⟩
    rw [Subgroup.coe_pow, ← map_pow]
    ext y
    exact hj y y.2
  obtain ⟨n, hn⟩ := hpg.exists_card_eq
  let Av : Y → V := fun y => ∑ i : I, ((i.1 y : Y) : V)
  have hAv0 : Av 0 = 0 := sum_eq_zero fun i _ => by
    obtain ⟨h, e⟩ := hI i; rw [e]; simp
  have hAvadd : ∀ y y', Av (y + y') = Av y + Av y' := fun y y' => by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by obtain ⟨h, e⟩ := hI i; simp [e]
  have hAvsmul : ∀ (c : F) y, Av (c • y) = c • Av y := fun c y => by
    rw [smul_sum]
    exact sum_congr rfl fun i _ => by obtain ⟨h, e⟩ := hI i; simp [e]
  have hAvsub : ∀ y y', Av (y - y') = Av y - Av y' := fun y y' => by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by obtain ⟨h, e⟩ := hI i; simp [e]
  let K : Submodule F V :=
    { carrier := {z | ∃ hz : z ∈ Y, Av ⟨z, hz⟩ = 0}
      zero_mem' := ⟨zero_mem _, hAv0⟩
      add_mem' := by
        rintro _ _ ⟨ha, ha'⟩ ⟨hb, hb'⟩
        exact ⟨add_mem ha hb, (hAvadd ⟨_, ha⟩ ⟨_, hb⟩).trans (by rw [ha', hb', add_zero])⟩
      smul_mem' := by
        rintro c _ ⟨ha, ha'⟩
        exact ⟨smul_mem _ c ha, (hAvsmul c ⟨_, ha⟩).trans (by rw [ha', smul_zero])⟩ }
  have hle : aug ρ H Y ≤ K := aug_le fun h hh y hy => by
    refine ⟨sub_mem (hY h hh y hy) hy, (hAvsub ⟨_, hY h hh y hy⟩ ⟨y, hy⟩).trans ?_⟩
    rw [sub_eq_zero]
    exact Fintype.sum_equiv (Equiv.mulRight ((permH hY).rangeRestrict ⟨h, hh⟩)) _ _ fun _ => rfl
  obtain ⟨hzY, hz0⟩ := hle hz
  have : Av ⟨z, hzY⟩ = ((p ^ n : ℕ) : F) • z := by
    simp only [Av]
    rw [sum_congr rfl fun i _ => (show ((i.1 ⟨z, hzY⟩ : Y) : V) = z by
      obtain ⟨h, e⟩ := hI i; rw [e]; exact hfix h h.2), sum_const, card_univ,
      ← Nat.card_eq_fintype_card, hn, Nat.cast_smul_eq_nsmul]
  rw [this, Nat.cast_pow] at hz0
  exact (smul_eq_zero.1 hz0).resolve_left (pow_ne_zero _ hpF)

end

end LayerExclusion.AB
end
