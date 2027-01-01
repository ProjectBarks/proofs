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

public import OddDegreeKernel.Inputs
public import OddDegreeKernel.FieldCount.Bound
import all OddDegreeKernel.FieldCount.Bound

/-! # The bound on the number of fields -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace LayerPart

open Module NumberField Polynomial Finset IntermediateField

theorem FieldCount.isRoot_coe {L : IntermediateField ℚ ℂ} (a : 𝓞 L) :
    ((minpoly ℤ a).map (Int.castRingHom ℂ)).IsRoot ((a : L) : ℂ) := by
  have h : aeval (a : L) (minpoly ℤ a) = 0 := by
    rw [← RingOfIntegers.minpoly_coe, minpoly.aeval]
  have h2 : aeval ((a : L) : ℂ) (minpoly ℤ a) = 0 := by
    have := aeval_algHom_apply (algebraMap L ℂ).toIntAlgHom (a : L) (minpoly ℤ a)
    rw [h, map_zero] at this
    exact this
  rwa [IsRoot, eval_map, ← algebraMap_int_eq]

theorem fieldCount : Inputs.Contract.FieldCount := by
  classical
  rintro n ⟨hodd, h5⟩
  obtain ⟨C, hC, hF⟩ := exists_finset_minpoly.{0} hodd
  refine ⟨fieldCountExp n, n * C, ?_, fun Y hY S hS => ?_⟩
  · obtain ⟨k, rfl⟩ := hodd
    have hrk : Inputs.rk (2 * k + 1) = k := by unfold Inputs.rk; omega
    have hp : Inputs.pairs (2 * k + 1) = (2 * k + 1) * k := by
      unfold Inputs.pairs
      rw [Nat.add_sub_cancel, mul_left_comm, Nat.mul_div_cancel_left _ two_pos]
    rw [hrk, hp]
    have := fieldCountExp_lt h5
    push_cast at this ⊢
    linarith
  have hex : ∀ L ∈ S, ∃ p ∈ (hF Y hY).choose, ∃ x : ℂ, ℚ⟮x⟯ = L ∧
      (p.map (Int.castRingHom ℂ)).IsRoot x ∧ p.Monic ∧ p.natDegree = n := by
    intro L hL
    obtain ⟨hn, _, hreal, hD⟩ := hS L hL
    have hD0 : (0 : ℝ) ≤ discr L := by
      have := sign_discr L
      rw [IsTotallyReal.nrComplexPlaces_eq_zero, pow_zero, Int.sign_eq_one_iff_pos] at this
      exact_mod_cast this.le
    obtain ⟨a, hgen, ha⟩ := (hF Y hY).choose_spec.2 L hn (by rwa [abs_of_nonneg hD0])
    refine ⟨_, ha, ((a : L) : ℂ), ?_, ?_, minpoly.monic a.isIntegral, ?_⟩
    · rw [← lift_adjoin_simple, hgen, lift_top]
    · exact FieldCount.isRoot_coe a
    · rw [FieldCount.natDegree_minpoly_int, ← hn]
      exact (Field.primitive_element_iff_minpoly_natDegree_eq ℚ _).1 hgen
  choose! f hf x hx hroot hmon hdeg using hex
  have hcard : S.card ≤ n * (S.image f).card := by
    refine card_le_mul_card_image S n fun p hp => ?_
    obtain ⟨L0, hL0, rfl⟩ := mem_image.1 hp
    have hne : (f L0).map (Int.castRingHom ℂ) ≠ 0 := ((hmon L0 hL0).map _).ne_zero
    calc #{L ∈ S | f L = f L0} ≤ ((f L0).map (Int.castRingHom ℂ)).roots.toFinset.card := by
          refine card_le_card_of_injOn x (fun L hL => ?_) fun L hL L' hL' h => ?_
          · obtain ⟨hL, he⟩ := mem_filter.1 hL
            exact Multiset.mem_toFinset.2 ((mem_roots hne).2 (he ▸ hroot L hL))
          · rw [← hx L (mem_filter.1 hL).1, ← hx L' (mem_filter.1 hL').1, h]
      _ ≤ ((f L0).map (Int.castRingHom ℂ)).natDegree :=
          (Multiset.toFinset_card_le _).trans (card_roots' _)
      _ = n := by rw [(hmon L0 hL0).natDegree_map, hdeg L0 hL0]
  have hsub : (S.image f).card ≤ (hF Y hY).choose.card :=
    card_le_card fun p hp => by obtain ⟨L, hL, rfl⟩ := mem_image.1 hp; exact hf L hL
  calc (S.card : ℝ) ≤ n * (hF Y hY).choose.card := by
        exact_mod_cast hcard.trans (Nat.mul_le_mul_left _ hsub)
    _ ≤ n * (C * Y ^ fieldCountExp n) := by gcongr; exact (hF Y hY).choose_spec.1
    _ = _ := by ring

end LayerPart
