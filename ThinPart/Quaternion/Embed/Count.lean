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

-- Copied from an earlier Lean development on quaternion groups from the same proof search.

public import Mathlib

@[expose] public section

set_option linter.all false

/-!
# Counting indices in commutative groups

The Herbrand quotient of an involution, computed with relative indices.
-/

set_option autoImplicit false

namespace GapTheory.QF.Embed

open Subgroup

variable {G H : Type*} [CommGroup G] [CommGroup H]

theorem sup_relIndex (A B C : Subgroup G) : (A ⊔ B).relIndex C = (B ⊔ A).relIndex C := by
  rw [sup_comm]

theorem inf_relIndex_of_le {A C : Subgroup G} (B : Subgroup G) (h : C ≤ A) :
    (A ⊓ B).relIndex C = B.relIndex C := by
  rw [← inf_relIndex_right, inf_right_comm, inf_eq_right.mpr h, inf_comm, inf_relIndex_right]

/-- Multiplicativity of relative indices through a join. -/
theorem relIndex_mul_sup {A B C : Subgroup G} (hA : A ≤ B) (hC : C ≤ B) :
    A.relIndex C * (C ⊔ A).relIndex B = A.relIndex B := by
  rw [← relIndex_sup_right (H := C) (K := A)]
  exact relIndex_mul_relIndex _ _ _ le_sup_right (sup_le hC hA)

/-- The index formula for the image of a pair of subgroups. -/
theorem relIndex_map_mul (f : G →* H) {A B : Subgroup G} (h : A ≤ B) :
    (A.map f).relIndex (B.map f) * A.relIndex (B ⊓ f.ker) = A.relIndex B := by
  have h1 : (A.map f).relIndex (B.map f) = (A ⊔ (B ⊓ f.ker)).relIndex B := by
    rw [← relIndex_comap, comap_map_eq, ← inf_relIndex_right, ← inf_relIndex_right (A ⊔ _)]
    congr 1
    apply le_antisymm
    · rintro x ⟨hx, hxB⟩
      obtain ⟨a, ha, c, hc, rfl⟩ := mem_sup.mp hx
      exact ⟨mem_sup.mpr ⟨a, ha, c, ⟨(mul_mem_cancel_left (h ha)).mp hxB, hc⟩, rfl⟩, hxB⟩
    · exact inf_le_inf_right _ (sup_le_sup_left inf_le_right _)
  rw [h1, sup_relIndex, mul_comm]
  exact relIndex_mul_sup h inf_le_left

/-- An endomorphism of a group with finite quotient by `M`. -/
theorem relIndex_endo (f : G →* G) {M U : Subgroup G} (h : M ≤ U) (hU : U.map f ≤ U)
    (hM : M.map f ≤ M) (hfin : M.relIndex U ≠ 0) :
    (U.map f ⊔ M).relIndex U = M.relIndex (U ⊓ (M.comap f)) := by
  have h1 : (U.map f ⊔ M).relIndex U * M.relIndex (U.map f) = M.relIndex U := by
    rw [mul_comm]; exact relIndex_mul_sup h hU
  have h2 : M.relIndex (U.map f) * M.relIndex (U ⊓ M.comap f) = M.relIndex U := by
    rw [← relIndex_comap, ← inf_relIndex_right (M.comap f), inf_comm (M.comap f), mul_comm]
    exact relIndex_mul_relIndex _ _ _ (le_inf h (map_le_iff_le_comap.mp hM)) inf_le_left
  apply mul_right_cancel₀ (b := M.relIndex (U.map f))
  · intro h0; rw [h0, mul_zero] at h1; exact hfin h1.symm
  · rw [h1, mul_comm, h2]

theorem relIndex_ne_zero_of_le_left {A B C : Subgroup G} (h : A ≤ B) (hA : A.relIndex C ≠ 0) :
    B.relIndex C ≠ 0 := fun h0 => hA (relIndex_eq_zero_of_le_left h h0)

theorem herbrand_side (D T : G →* G) {M U : Subgroup G} (h : M ≤ U)
    (hfin : M.relIndex U ≠ 0) (hDU : U.map D ≤ U) (hDM : M.map D ≤ M)
    (hDT : ∀ g, T (D g) = 1) (h1 : M ⊓ T.ker ≤ M.map D) :
    M.relIndex U * (U.map D).relIndex (U ⊓ T.ker) =
      M.relIndex (U ⊓ D.ker) * M.relIndex (U ⊓ T.ker) := by
  have hDle : U.map D ≤ U ⊓ T.ker := le_inf hDU (by rintro _ ⟨g, -, rfl⟩; exact hDT g)
  have hP : U ⊓ M.comap D = (U ⊓ D.ker) ⊔ M := by
    apply le_antisymm
    · rintro x ⟨hxU, hxM⟩
      obtain ⟨m, hm, hmx⟩ := Subgroup.mem_map.mp (h1 ⟨hxM, hDT x⟩)
      refine Subgroup.mem_sup.mpr ⟨x / m, ⟨U.div_mem hxU (h hm), ?_⟩, m, hm, div_mul_cancel _ _⟩
      show D (x / m) = 1
      rw [map_div, hmx, div_self']
    · refine sup_le (inf_le_inf_left _ fun x hx => ?_) (le_inf h (map_le_iff_le_comap.mp hDM))
      rw [mem_comap, MonoidHom.mem_ker.mp hx]; exact one_mem _
  have e1 := relIndex_endo D h hDU hDM hfin
  rw [hP, relIndex_sup_right] at e1
  have e2 := relIndex_mul_sup h hDU
  rw [e1] at e2
  have e3 := relIndex_mul_relIndex (M ⊓ (U ⊓ T.ker)) (U.map D) (U ⊓ T.ker)
    (fun x hx => map_mono h (h1 ⟨hx.1, hx.2.2⟩)) hDle
  rw [inf_relIndex_right, ← inf_relIndex_right (M ⊓ _), inf_assoc, inf_eq_right.mpr hDle,
    inf_relIndex_right] at e3
  rw [← e2, ← e3]; ring

/-- The Herbrand quotient of a pair of endomorphisms with an acyclic subgroup of finite index. -/
theorem relIndex_herbrand (D T : G →* G) {M U : Subgroup G} (h : M ≤ U)
    (hfin : M.relIndex U ≠ 0) (hDU : U.map D ≤ U) (hTU : U.map T ≤ U)
    (hDM : M.map D ≤ M) (hTM : M.map T ≤ M)
    (hDT : ∀ g, T (D g) = 1) (hTD : ∀ g, D (T g) = 1)
    (h1 : M ⊓ T.ker ≤ M.map D) (h2 : M ⊓ D.ker ≤ M.map T) :
    (U.map T).relIndex (U ⊓ D.ker) = (U.map D).relIndex (U ⊓ T.ker) := by
  apply mul_left_cancel₀ hfin
  rw [herbrand_side D T h hfin hDU hDM hDT h1, herbrand_side T D h hfin hTU hTM hTD h2, mul_comm]

/-- The index of the image of an endomorphism that is injective on a finite index subgroup. -/
theorem relIndex_endo_inj (f : G →* G) {M U : Subgroup G} (h : M ≤ U)
    (hfin : M.relIndex U ≠ 0) (hU : U.map f ≤ U) (hM : M.map f ≤ M)
    (hinj : M ⊓ f.ker = ⊥) :
    (U.map f).relIndex U = Nat.card (U ⊓ f.ker : Subgroup G) * (M.map f).relIndex M := by
  have e1 := relIndex_map_mul f h
  have e2 := relIndex_mul_relIndex (M.map f) (U.map f) U (map_mono h) hU
  have e3 := relIndex_mul_relIndex (M.map f) M U hM h
  have e4 := relIndex_mul_card M (U ⊓ f.ker)
  rw [← inf_assoc, inf_eq_left.mpr h, hinj, card_bot, mul_one] at e4
  rw [e4] at e1
  have h0 : (M.map f).relIndex (U.map f) ≠ 0 := left_ne_zero_of_mul (e1 ▸ hfin)
  apply mul_left_cancel₀ h0
  rw [e2, ← e3, ← e1]; ring

/-- The difference and the norm for an involution. -/
def dif (σ : G →* G) : G →* G := MonoidHom.id G / σ

def trc (σ : G →* G) : G →* G := MonoidHom.id G * σ

theorem dif_apply (σ : G →* G) (g : G) : dif σ g = g / σ g := rfl
theorem trc_apply (σ : G →* G) (g : G) : trc σ g = g * σ g := rfl

theorem relIndex_double (A : Subgroup (Multiplicative ℤ)) (hA : A ≠ ⊥) :
    (A.map (powMonoidHom 2)).relIndex A = 2 := by
  obtain ⟨⟨g, hgA⟩, hg⟩ := IsCyclic.exists_generator (α := A)
  have hgen : ∀ x ∈ A, ∃ n : ℤ, g ^ n = x := fun x hx => by
    obtain ⟨n, hn⟩ := hg ⟨x, hx⟩; exact ⟨n, congrArg Subtype.val hn⟩
  have hg0 : g.toAdd ≠ 0 := fun h0 => hA (eq_bot_iff.mpr fun x hx => by
    obtain ⟨n, rfl⟩ := hgen x hx
    rw [show g = 1 from Multiplicative.toAdd.injective h0, one_zpow]; exact one_mem _)
  refine relIndex_eq_two_iff_exists_notMem_and.mpr ⟨g, hgA, ?_, fun b hb => ?_⟩
  · rintro ⟨x, hx, hxg⟩
    obtain ⟨n, rfl⟩ := hgen x hx
    have h3 : 2 * (n * g.toAdd) = g.toAdd := by
      simpa using congrArg Multiplicative.toAdd hxg
    have : 2 * n = 1 := mul_right_cancel₀ hg0 (by rw [mul_assoc, h3, one_mul])
    omega
  · obtain ⟨n, rfl⟩ := hgen b hb
    rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact Or.inr ⟨g ^ m, zpow_mem hgA m, by rw [powMonoidHom_apply, ← zpow_natCast, ← _root_.zpow_mul]; congr 1; push_cast; ring⟩
    · exact Or.inl ⟨g ^ (m + 1), zpow_mem hgA _, by
        rw [powMonoidHom_apply, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_add_one]; congr 1; push_cast; ring⟩

/-- The norm index for an involution with an acyclic subgroup of the kernel of a valuation. -/
theorem index_trc (σ : G →* G) (hσ : ∀ g, σ (σ g) = g) (ν : G →* Multiplicative ℤ)
    (hν : ∀ g, ν (σ g) = ν g) (hν0 : ν.range ≠ ⊥) {M : Subgroup G} (h : M ≤ ν.ker)
    (hfin : M.relIndex ν.ker ≠ 0) (hσM : ∀ g ∈ M, σ g ∈ M)
    (h90 : (trc σ).ker ≤ (dif σ).range)
    (h1 : M ⊓ (trc σ).ker ≤ M.map (dif σ)) (h2 : M ⊓ (dif σ).ker ≤ M.map (trc σ)) :
    (trc σ).range.relIndex (dif σ).ker = 2 := by
  have hDT : ∀ g, trc σ (dif σ g) = 1 := fun g => by
    rw [trc_apply, dif_apply, map_div, hσ, div_mul_div_cancel', div_self']
  have hTD : ∀ g, dif σ (trc σ g) = 1 := fun g => by
    rw [trc_apply, dif_apply, map_mul, hσ, mul_comm (σ g), div_self']
  have hD : (dif σ).range ≤ ν.ker := by
    rintro _ ⟨g, rfl⟩; rw [MonoidHom.mem_ker, dif_apply, map_div, hν, div_self']
  have hT : (trc σ).ker ≤ ν.ker := fun g hg => by
    have : ν (trc σ g) = 1 := by rw [MonoidHom.mem_ker.mp hg, map_one]
    rw [trc_apply, map_mul, hν] at this
    have h3 : (ν g).toAdd + (ν g).toAdd = 0 := congrArg Multiplicative.toAdd this
    apply Multiplicative.toAdd.injective
    show (ν g).toAdd = 0
    omega
  have hmap : ∀ f : G →* G, (∀ g ∈ ν.ker, f g ∈ ν.ker) → ν.ker.map f ≤ ν.ker :=
    fun f hf => map_le_iff_le_comap.mpr hf
  have hσU : ∀ g ∈ ν.ker, σ g ∈ ν.ker := fun g hg => by
    rw [MonoidHom.mem_ker, hν]; exact hg
  have hTU := hmap (trc σ) fun g hg => mul_mem hg (hσU g hg)
  have hDU := hmap (dif σ) fun g _ => hD ⟨g, rfl⟩
  have e := relIndex_herbrand (dif σ) (trc σ) h hfin hDU hTU
    (map_le_iff_le_comap.mpr fun g hg => div_mem hg (hσM g hg))
    (map_le_iff_le_comap.mpr fun g hg => mul_mem hg (hσM g hg)) hDT hTD h1 h2
  -- the kernel of the norm is the image of the difference
  have hK : ν.ker ⊓ (trc σ).ker = (dif σ).range := by
    rw [inf_eq_right.mpr hT]
    exact le_antisymm h90 (by rintro _ ⟨g, rfl⟩; exact hDT g)
  rw [hK] at e
  have e1 : (ν.ker.map (dif σ)).relIndex (dif σ).range = (ν.ker ⊔ (dif σ).ker).index := by
    rw [MonoidHom.range_eq_map, relIndex_map_map, top_sup_eq, relIndex_top_right]
  -- norms of units
  have e2 : ν.ker.map (trc σ) = ν.ker ⊓ (trc σ).range := by
    apply le_antisymm (le_inf hTU (map_le_range _ _))
    rintro _ ⟨hx, g, rfl⟩
    refine ⟨g, ?_, rfl⟩
    have : ν (trc σ g) = 1 := hx
    rw [trc_apply, map_mul, hν] at this
    have h3 : (ν g).toAdd + (ν g).toAdd = 0 := congrArg Multiplicative.toAdd this
    apply Multiplicative.toAdd.injective
    show (ν g).toAdd = 0
    omega
    -- the valuation side
  let d : Multiplicative ℤ →* Multiplicative ℤ := powMonoidHom 2
  have hd : ∀ g, ν (trc σ g) = d (ν g) := fun g => by
    rw [trc_apply, map_mul, hν]; exact (pow_two _).symm
  have e3 : (ν.ker ⊔ (dif σ).ker).index = ((dif σ).ker.map ν).relIndex ν.range := by
    rw [← index_comap, comap_map_eq, sup_comm]
  have e4 : ((trc σ).range).relIndex (dif σ).ker =
      (ν.ker.map (trc σ)).relIndex (ν.ker ⊓ (dif σ).ker) *
        ((trc σ).range.map ν).relIndex ((dif σ).ker.map ν) := by
    have hle : (trc σ).range ≤ (dif σ).ker := by rintro _ ⟨g, rfl⟩; exact hTD g
    rw [mul_comm, ← relIndex_map_mul ν hle, e2, inf_comm _ ν.ker,
      inf_relIndex_of_le _ inf_le_left]
  have e5 : (trc σ).range.map ν = ν.range.map d := by
    ext x
    simp only [mem_map, MonoidHom.mem_range]
    constructor
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩; exact ⟨_, ⟨g, rfl⟩, (hd g).symm⟩
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩; exact ⟨_, ⟨g, rfl⟩, hd g⟩
  rw [e4, e, e1, e3, mul_comm, e5]
  rw [relIndex_mul_relIndex]
  · exact relIndex_double ν.range hν0
  · rw [← e5]; exact map_mono (by rintro _ ⟨g, rfl⟩; exact hTD g)
  · exact map_le_range _ _

variable {G : Type*} [_root_.Group G]

/-- A finite set of labels separating cosets bounds the relative index. -/
theorem relIndex_le_card {A B : Subgroup G} {X : Type*} [Finite X] (f : G → X)
    (hf : ∀ g ∈ B, ∀ h ∈ B, f g = f h → g⁻¹ * h ∈ A) :
    A.relIndex B ≠ 0 ∧ A.relIndex B ≤ Nat.card X := by
  let φ : B ⧸ A.subgroupOf B → X := fun c => f (c.out : B)
  have hinj : Function.Injective φ := fun c c' h => by
    rw [← c.out_eq, ← c'.out_eq]
    exact QuotientGroup.eq.mpr (hf _ (c.out : B).2 _ (c'.out : B).2 h)
  have := Finite.of_injective φ hinj
  exact ⟨Nat.card_pos.ne', Nat.card_le_card_of_injective φ hinj⟩

end GapTheory.QF.Embed
