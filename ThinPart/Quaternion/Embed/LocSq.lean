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

public import ThinPart.Quaternion.Embed.Count
public import ThinPart.Quaternion.Embed.Forms
public import ThinPart.Quaternion.Local.Global

@[expose] public section

set_option linter.all false

/-!
# Square classes of a local field

The group of square classes of a nonarchimedean local field has at most `4 q ^ e` elements,
where `q` is the size of the residue field and `e` the valuation of `2`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GapTheory.QF.Embed

open Subgroup GapTheory.QF.Local

/-- The squares in a commutative group. -/
def sqs (G : Type*) [CommGroup G] : Subgroup G := (powMonoidHom 2 : G →* G).range

theorem sq_mem_sqs {G : Type*} [CommGroup G] (g : G) : g ^ 2 ∈ sqs G := ⟨g, rfl⟩

theorem mem_sqs_units {K : Type*} [Field K] {g : Kˣ} : g ∈ sqs Kˣ ↔ IsSquare (g : K) := by
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨h, by simp [sq]⟩
  · rintro ⟨h, hh⟩
    have : h ≠ 0 := fun h0 => g.ne_zero (by rw [hh, h0, mul_zero])
    exact ⟨Units.mk0 h this, Units.ext (by simp [sq, hh])⟩

theorem mul_self_mem_sqs {G : Type*} [CommGroup G] (g : G) : g * g ∈ sqs G := ⟨g, sq g⟩

variable {F : Type} [Field F] [LField F]

variable (F) in
/-- The valuation of `2`. -/
def e2 : ℕ := (ord (2 : F)).toNat

theorem e2_eq : (e2 F : ℤ) = ord (2 : F) := Int.toNat_of_nonneg ord_nonneg_two

theorem sm_two : Sm (e2 F) (2 : F) := by rw [e2_eq]; exact sm_ord _

theorem sm_two_iff {k : ℤ} {x : F} : Sm (k + e2 F) (2 * x) ↔ Sm k x := by
  rw [mul_comm, e2_eq]; exact sm_mul_iff' two_ne_zero

theorem sm_four_iff {k : ℤ} {x : F} : Sm (k + 2 * e2 F) (4 * x) ↔ Sm k x := by
  rw [show (4 : F) * x = 2 * (2 * x) by ring, show k + 2 * (e2 F : ℤ) = k + e2 F + e2 F by ring,
    sm_two_iff, sm_two_iff]

theorem sm_half {k : ℤ} {x : F} (h : Sm (k + e2 F) x) : Sm k (x / 2) := by
  rw [← sm_two_iff, mul_div_cancel₀ _ two_ne_zero]; exact h

theorem sm_quarter {k : ℤ} {x : F} (h : Sm (k + 2 * e2 F) x) : Sm k (x / 4) := by
  rw [← sm_four_iff, mul_div_cancel₀ _ (by norm_num)]; exact h

/-- A square root of `1 + ϖ^(k+e) O` inside `1 + ϖ^k O`, for `k > e`. -/
theorem exists_sqrt_deep {k : ℤ} (hk : e2 F < k) {d : F} (h : Sm (k + e2 F) (d - 1)) :
    ∃ z : F, z ^ 2 = d ∧ Sm k (z - 1) := by
  obtain ⟨z, hz, hz1⟩ := exists_sqrt_of_deep (d := d) (h.mono (by rw [← e2_eq]; omega))
  rw [← e2_eq] at hz1
  refine ⟨z, hz, ?_⟩
  have h1 : Sm (e2 F) (z + 1) := by
    rw [show z + 1 = (z - 1) + 2 by ring]; exact (hz1.mono (by omega)).add sm_two
  have h2 : ¬ Sm (e2 F + 1) (z + 1) := fun H => by
    have : Sm (e2 F + 1) (2 : F) := by
      rw [show (2 : F) = (z + 1) - (z - 1) by ring]; exact H.sub hz1
    rw [e2_eq] at this; exact not_sm_ord_succ two_ne_zero this
  rw [← sm_mul_iff h1 h2, show (z - 1) * (z + 1) = d - 1 by rw [← hz]; ring]
  exact h

variable (F) in
/-- The valuation on units. -/
def ordHom : Fˣ →* Multiplicative ℤ where
  toFun g := Multiplicative.ofAdd (ord (g : F))
  map_one' := by simp
  map_mul' g h := by simp [ord_mul g.ne_zero h.ne_zero]

theorem mem_ordHom_ker {g : Fˣ} : g ∈ (ordHom F).ker ↔ vl (g : F) = 1 := by
  rw [vl_eq_one_iff]
  exact ⟨fun h => ⟨g.ne_zero, congrArg Multiplicative.toAdd h⟩,
    fun h => congrArg Multiplicative.ofAdd h.2⟩

theorem sm_div_sub_one {k : ℤ} {x y : F} (hy : vl y = 1) :
    Sm k (x / y - 1) ↔ Sm k (x - y) := by
  rw [div_sub_one (ne_zero_of_unit hy), div_eq_mul_inv, sm_unit_mul_iff (unit_inv hy)]

variable (F) in
/-- The principal units `1 + ϖ^k O`, for `k ≥ 1`. -/
def prin (k : ℕ) : Subgroup Fˣ where
  carrier := {g | Sm (max k 1 : ℕ) ((g : F) - 1)}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    have hg : Sm (max k 1 : ℕ) ((g : F) - 1) := hg
    have hh : Sm (max k 1 : ℕ) ((h : F) - 1) := hh
    show Sm _ (((g * h : Fˣ) : F) - 1)
    rw [Units.val_mul, show (g : F) * h - 1 = (g - 1) * (h - 1) + (g - 1) + (h - 1) by ring]
    exact ((hg.mul' hh (by omega)).add hg).add hh
  inv_mem' {g} hg := by
    have hg : Sm (max k 1 : ℕ) ((g : F) - 1) := hg
    show Sm _ (((g⁻¹ : Fˣ) : F) - 1)
    rw [Units.val_inv_eq_inv_val, ← one_div,
      sm_div_sub_one (unit_of_sm_sub_one (hg.mono (by omega)))]
    exact sm_symm hg

theorem mem_prin {k : ℕ} (hk : 1 ≤ k) {g : Fˣ} : g ∈ prin F k ↔ Sm k ((g : F) - 1) := by
  show Sm (max k 1 : ℕ) _ ↔ _
  rw [max_eq_left hk]

theorem prin_anti {k l : ℕ} (h : k ≤ l) : prin F l ≤ prin F k := fun _ hg =>
  Sm.mono hg (by exact_mod_cast max_le_max h le_rfl)

theorem prin_le (k : ℕ) : prin F k ≤ (ordHom F).ker := fun _ hg =>
  mem_ordHom_ker.2 (unit_of_sm_sub_one (Sm.mono hg (by exact_mod_cast le_max_right k 1)))

theorem inv_mul_mem_prin {k : ℕ} (hk : 1 ≤ k) {g h : Fˣ} (hg : vl (g : F) = 1) :
    g⁻¹ * h ∈ prin F k ↔ Sm k ((h : F) - g) := by
  rw [mem_prin hk, Units.val_mul, Units.val_inv_eq_inv_val, ← div_eq_inv_mul, sm_div_sub_one hg]

theorem relIndex_prin_units {k : ℕ} (hk : 1 ≤ k) : (prin F k).relIndex (ordHom F).ker ≠ 0 :=
  (relIndex_le_card (fun g : Fˣ => res k (g : F)) fun g hg h hh e => by
    rw [mem_ordHom_ker] at hg hh
    rw [inv_mul_mem_prin hk hg]
    exact (res_eq_iff (sm_of_unit hh) (sm_of_unit hg)).1 e.symm).1

theorem relIndex_prin_le {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (prin F (k + n)).relIndex (prin F k) ≠ 0 ∧
      (prin F (k + n)).relIndex (prin F k) ≤ q F ^ n := by
  rw [← card_resn]
  refine relIndex_le_card (fun g : Fˣ => resAt k n ((g : F) - 1)) fun g hg h hh e => ?_
  rw [inv_mul_mem_prin (by omega) (mem_ordHom_ker.1 (prin_le k hg))]
  have := (resAt_eq_iff ((mem_prin hk).1 hh) ((mem_prin hk).1 hg)).1 e.symm
  simpa using this

theorem map_prin {k : ℕ} (hk : e2 F < k) :
    (prin F k).map (powMonoidHom 2) = prin F (k + e2 F) := by
  ext g
  rw [mem_prin (by omega)]
  constructor
  · rintro ⟨h, hh, rfl⟩
    have hh := (mem_prin (by omega)).1 hh
    rw [powMonoidHom_apply, Units.val_pow_eq_pow_val,
      show (h : F) ^ 2 - 1 = (h - 1) * (h - 1) + (h - 1) * 2 by ring]
    push_cast
    exact (hh.mul' hh (by omega)).add (hh.mul sm_two)
  · intro hg
    obtain ⟨z, hz, hz1⟩ := exists_sqrt_deep (k := k) (by exact_mod_cast hk) (by exact_mod_cast hg)
    have hz0 : z ≠ 0 := ne_zero_of_unit (unit_of_sm_sub_one (hz1.mono (by omega)))
    exact ⟨Units.mk0 z hz0, (mem_prin (by omega)).2 hz1, Units.ext (by simpa using hz)⟩

theorem eq_or_eq_of_sq {g : Fˣ} (h : g ^ 2 = 1) : g = 1 ∨ g = -1 := by
  have : (g : F) ^ 2 = 1 := by rw [← Units.val_pow_eq_pow_val, h]; rfl
  rcases sq_eq_one_iff.1 this with h | h
  · exact Or.inl (Units.ext h)
  · exact Or.inr (Units.ext h)

/-- The number of square classes of units. -/
theorem relIndex_sq_units :
    ((ordHom F).ker.map (powMonoidHom 2)).relIndex (ordHom F).ker ≠ 0 ∧
      ((ordHom F).ker.map (powMonoidHom 2)).relIndex (ordHom F).ker ≤ 2 * q F ^ e2 F := by
  set k := e2 F + 1 with hk
  have hk1 : 1 ≤ k := by omega
  have hfin := relIndex_prin_units (F := F) hk1
  obtain ⟨hfin2, hle⟩ := relIndex_prin_le (F := F) hk1 (e2 F)
  have hU : (ordHom F).ker.map (powMonoidHom 2) ≤ (ordHom F).ker := by
    rintro _ ⟨g, hg, rfl⟩; exact pow_mem hg 2
  have hinj : prin F k ⊓ (powMonoidHom 2 : Fˣ →* Fˣ).ker = ⊥ := by
    rw [eq_bot_iff]
    rintro g ⟨hg, hg2⟩
    rcases eq_or_eq_of_sq hg2 with rfl | rfl
    · exact one_mem _
    · have := (mem_prin hk1).1 hg
      have h3 : Sm (e2 F + 1) (2 : F) := by
        have := Sm.neg this
        convert this using 2 <;> push_cast [hk] <;> ring
      rw [e2_eq] at h3; exact absurd h3 (not_sm_ord_succ two_ne_zero)
  have hcard : Nat.card ((ordHom F).ker ⊓ (powMonoidHom 2 : Fˣ →* Fˣ).ker : Subgroup Fˣ) ≤ 2 := by
    rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq]
    refine (Set.ncard_le_ncard (t := {1, -1}) ?_ (Set.toFinite _)).trans ?_
    · exact fun g hg => eq_or_eq_of_sq hg.2
    · exact (Set.ncard_insert_le _ _).trans (by simp)
  have hM : (prin F k).map (powMonoidHom 2) ≤ prin F k := by
    rw [map_prin (by omega)]; exact prin_anti (by omega)
  refine ⟨?_, ?_⟩
  · refine relIndex_ne_zero_of_le_left (map_mono (prin_le k)) ?_
    rw [map_prin (by omega)]
    exact relIndex_ne_zero_trans hfin2 hfin
  · rw [relIndex_endo_inj _ (prin_le k) hfin hU hM hinj, map_prin (by omega)]
    exact Nat.mul_le_mul hcard hle

theorem ordHom_range : (ordHom F).range ≠ ⊥ := fun h => by
  have : ordHom F (Units.mk0 (π F) π_ne_zero) ∈ (ordHom F).range := ⟨_, rfl⟩
  rw [h, mem_bot] at this
  have := congrArg Multiplicative.toAdd this
  simp [ordHom] at this

/-- **Square classes of a local field.** -/
theorem index_sqs : (sqs Fˣ).index ≠ 0 ∧ (sqs Fˣ).index ≤ 4 * q F ^ e2 F := by
  obtain ⟨h1, h2⟩ := relIndex_sq_units (F := F)
  have e : (sqs Fˣ).map (ordHom F) = (ordHom F).range.map (powMonoidHom 2) := by
    rw [sqs, MonoidHom.range_eq_map, MonoidHom.range_eq_map (ordHom F), map_map, map_map]
    congr 1
    ext g; simp
  have := relIndex_map_mul (ordHom F) (le_top : sqs Fˣ ≤ ⊤)
  rw [e, ← MonoidHom.range_eq_map, relIndex_double _ ordHom_range, top_inf_eq,
    relIndex_top_right] at this
  have hle : (ordHom F).ker.map (powMonoidHom 2) ≤ sqs Fˣ := map_le_range _ _
  have h3 := relIndex_ne_zero_of_le_left hle h1
  have h4 := relIndex_le_of_le_left hle h1
  rw [← this]
  exact ⟨mul_ne_zero two_ne_zero h3, by nlinarith⟩

end GapTheory.QF.Embed

end
