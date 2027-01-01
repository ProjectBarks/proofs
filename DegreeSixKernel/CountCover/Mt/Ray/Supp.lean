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
public import DegreeSixKernel.CountCover.Mt.Ray.IdeleApprox
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! Approximation with support in the unramified places of prime norm. These have density one
in every number field, so they generate every ray class group. -/

set_option autoImplicit false
set_option linter.all false
set_option linter.unusedSectionVars false
set_option linter.style.openClassical false

noncomputable section

namespace CountCover.Mt.Ray

open NumberField IsDedekindDomain Filter TauCeti.GlobalNumberFields
open scoped Topology
open Classical

variable {L : Type} [Field L] [NumberField L]

/-- The unramified places of prime norm outside `B`. -/
def good (B : Finset (Plc ℚ)) : Set (Plc L) :=
  {w | (Ideal.absNorm w.asIdeal).Prime ∧
    w.under (𝓞 ℚ) ∉ NumberField.Chebotarev.ramifiedPrimes ℚ L ∧ w.under (𝓞 ℚ) ∉ B}

theorem upperDense_good (B : Finset (Plc ℚ)) (T : Finset (Plc L)) :
    UpperDense 1 (good B \ (T : Set (Plc L))) := by
  obtain ⟨M, hM⟩ := exists_abs_zall_sub_lam_le L
  let F : Finset (Plc L) := T ∪ (HeightOneSpectrum.primesAbove_finite (𝓞 ℚ) (𝓞 L)
    (B ∪ NumberField.Chebotarev.ramifiedPrimes ℚ L).finite_toSet).toFinset
  refine ⟨M + 2 * Module.finrank ℚ L + F.card, (hM.and self_mem_nhdsWithin).frequently.mono ?_⟩
  rintro s ⟨h, hs⟩
  have hs : 1 < s := hs
  have h1 := zs_le_add_sum (Set.univ : Set (Plc L)) (good B \ (T : Set (Plc L)))
    ({true, false} : Finset Bool)
    (fun b => if b then TauCeti.higherDegreePrimes L else (F : Set (Plc L))) (fun v _ => by
      by_cases hp : (Ideal.absNorm v.asIdeal).Prime
      swap
      · exact Or.inr ⟨true, by simp, TauCeti.mem_higherDegreePrimes_iff_not_prime_absNorm.2 hp⟩
      by_cases hF : v ∈ F
      · exact Or.inr ⟨false, by simp, hF⟩
      simp only [F, Finset.mem_union, Set.Finite.mem_toFinset,
        HeightOneSpectrum.mem_primesAbove_iff, Finset.mem_coe, not_or] at hF
      exact Or.inl ⟨⟨hp, hF.2.2, hF.2.1⟩, hF.1⟩) hs
  rw [Finset.sum_pair (by decide)] at h1
  simp only [↓reduceIte, Bool.false_eq_true] at h1
  have h2 := zs_finset_le F (s := s) (by linarith)
  have h3 := TauCeti.primeIdealZetaSum_higherDegreePrimes_le (K := L) hs.le
  rw [abs_le] at h
  simp only [zall, zs, Nat.cast_one, div_one] at *
  linarith

/-- Every idele agrees, up to a principal idele, with one that is deep on `T` and a unit
outside `T` and the good places. -/
theorem exists_idele_approx (B : Finset (Plc ℚ)) (T : Finset (Plc L)) (m : ℕ)
    (x : IdeleGroup (𝓞 L) L) :
    ∃ α : Lˣ, (∀ v ∈ T, Valued.v (((v.ideleFiniteCoord
        (IdeleGroup.unitEmbedding (𝓞 L) L α * x) : (v.adicCompletion L)ˣ) :
          v.adicCompletion L) - 1) ≤ WithZero.exp (-(m : ℤ))) ∧
      ∀ v, v ∉ T → v ∉ good B → Valued.v (((v.ideleFiniteCoord
        (IdeleGroup.unitEmbedding (𝓞 L) L α * x) : (v.adicCompletion L)ˣ) :
          v.adicCompletion L)) = 1 := by
  have htop : (supp (good B \ (T : Set (Plc L)))).map (rc (md T m)) = ⊤ :=
    Subgroup.index_eq_one.1 (le_antisymm (index_supp_le one_pos (upperDense_good B T)
      fun v hv => hv.2) (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite))
  obtain ⟨y, hy, hyx⟩ : rc (md T m) x ∈ (supp (good B \ (T : Set (Plc L)))).map (rc (md T m)) :=
    htop ▸ Subgroup.mem_top _
  have h0 : ((x * y⁻¹ : IdeleGroup (𝓞 L) L) : IdeleClassGroup (𝓞 L) L) ∈
      raySubgroup (md T m) := by
    rw [← ker_rayClassQuotient, MonoidHom.mem_ker]
    change rc (md T m) _ = 1
    rw [map_mul, map_inv, hyx, mul_inv_cancel]
  obtain ⟨z, hz, _, ⟨β, rfl⟩, e⟩ := Subgroup.mem_sup.1 (mk_mem_raySubgroup_iff.1 h0)
  have hz' : IdeleGroup.unitEmbedding (𝓞 L) L β⁻¹ * x * y⁻¹ ∈
      ideleCongruenceSubgroup (md T m) := by
    rwa [mul_assoc, ← e, map_inv, mul_left_comm, inv_mul_cancel, mul_one]
  obtain ⟨h1, h2, -⟩ := mem_ideleCongruenceSubgroup_iff.1 hz'
  have hc : ∀ v : Plc L, v ∉ good B \ (T : Set (Plc L)) →
      v.ideleFiniteCoord (IdeleGroup.unitEmbedding (𝓞 L) L β⁻¹ * x * y⁻¹) =
        v.ideleFiniteCoord (IdeleGroup.unitEmbedding (𝓞 L) L β⁻¹ * x) := fun v hv => by
    rw [map_mul _ _ y⁻¹, map_inv _ y, hy.1 v hv, inv_one, mul_one]
  refine ⟨β⁻¹, fun v hv => ?_, fun v hv hw => ?_⟩
  · have hpow : v.asIdeal ^ (m + 1) ∣ (md T m).finitePart := Finset.dvd_prod_of_mem _ hv
    have hexp := (Modulus.pow_dvd_finitePart_iff_le_exponent (md T m) v).1 hpow
    have h := (h2 v (dvd_md.2 hv)).trans (WithZero.exp_le_exp.2 (show -(↑((md T m).exponent v) : ℤ)
      ≤ -(m : ℤ) by omega))
    rwa [hc v fun h => h.2 hv] at h
  · have h := h1 v (mt dvd_md.1 hv)
    rwa [hc v fun h => hw h.1] at h

/-- Approximation on `T` by an element that is a unit outside `T` and the good places. -/
theorem exists_approx_good (B : Finset (Plc ℚ)) (T : Finset (Plc L)) (m : ℕ)
    (α : Plc L → Lˣ) :
    ∃ β : Lˣ, (∀ v ∈ T, v.valuation L ((β : L) / (α v : L) - 1) ≤ WithZero.exp (-(m : ℤ))) ∧
      ∀ v, v ∉ T → v ∉ good B → v.valuation L β = 1 := by
  have hWT : ∀ v ∈ good B \ (T : Set (Plc L)), v ∉ T := fun v hv => hv.2
  obtain ⟨β, hβ, hβ'⟩ := exists_approx_of_index' (m := m) (N := 1) hWT
    (dvd_of_eq (le_antisymm (index_supp_le one_pos (upperDense_good B T) hWT)
      (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite))) α
  exact ⟨β, by simpa using hβ, fun v hv hw => hβ' v hv fun h => hw h.1⟩

/-- Approximation on `T` by a totally positive element that is a unit outside `T` and the good
places. -/
theorem exists_approx_pos (B : Finset (Plc ℚ)) (T : Finset (Plc L)) (m : ℕ)
    (α : Plc L → Lˣ) :
    ∃ β : Lˣ, (∀ v ∈ T, v.valuation L ((β : L) / (α v : L) - 1) ≤ WithZero.exp (-(m : ℤ))) ∧
      (∀ v, v ∉ T → v ∉ good B → v.valuation L β = 1) ∧
      ∀ (w : InfinitePlace L) (hw : w.IsReal), 0 < InfinitePlace.embedding_of_isReal hw β := by
  set x : IdeleGroup (𝓞 L) L := ∏ v ∈ T, IdeleGroup.ofAdicCompletion (𝓞 L) L v (locU v (α v))
  have hx : ∀ v : Plc L, v.ideleFiniteCoord x = if v ∈ T then locU v (α v) else 1 :=
    fun v => v.ideleFiniteCoord_prod_ofAdicCompletion T _
  have hxi : ∀ w : InfinitePlace L, w.ideleInfiniteCoord x = 1 := fun w => by
    simp [x, map_prod]
  have htop : (supp (good B \ (T : Set (Plc L)))).map (rc (md T m)) = ⊤ :=
    Subgroup.index_eq_one.1 (le_antisymm (index_supp_le one_pos (upperDense_good B T)
      fun v hv => hv.2) (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite))
  obtain ⟨y, hy, hyx⟩ : rc (md T m) x ∈ (supp (good B \ (T : Set (Plc L)))).map (rc (md T m)) :=
    htop ▸ Subgroup.mem_top _
  have h0 : ((x * y⁻¹ : IdeleGroup (𝓞 L) L) : IdeleClassGroup (𝓞 L) L) ∈
      raySubgroup (md T m) := by
    rw [← ker_rayClassQuotient, MonoidHom.mem_ker]
    change rc (md T m) _ = 1
    rw [map_mul, map_inv, hyx, mul_inv_cancel]
  obtain ⟨z, hz, _, ⟨β, rfl⟩, e⟩ := Subgroup.mem_sup.1 (mk_mem_raySubgroup_iff.1 h0)
  have hz' : IdeleGroup.unitEmbedding (𝓞 L) L β * x⁻¹ * y ∈
      ideleCongruenceSubgroup (md T m) := by
    have : IdeleGroup.unitEmbedding (𝓞 L) L β * x⁻¹ * y = z⁻¹ := by
      rw [eq_inv_iff_mul_eq_one, mul_right_comm, mul_comm _ z, ← mul_assoc z, e,
      mul_right_comm, inv_mul_cancel_right, mul_inv_cancel]
    rw [this]; exact inv_mem hz
  obtain ⟨h1, h2, h3⟩ := mem_ideleCongruenceSubgroup_iff.1 hz'
  have hc : ∀ v : Plc L, ((v.ideleFiniteCoord
      (IdeleGroup.unitEmbedding (𝓞 L) L β * x⁻¹ * y) : (v.adicCompletion L)ˣ) :
        v.adicCompletion L) =
      algebraMap L (v.adicCompletion L) β /
        ((v.ideleFiniteCoord x : (v.adicCompletion L)ˣ) : v.adicCompletion L) *
        ((v.ideleFiniteCoord y : (v.adicCompletion L)ˣ) : v.adicCompletion L) := fun v => by
    rw [map_mul, map_mul, map_inv, HeightOneSpectrum.ideleFiniteCoord_unitEmbedding,
      div_eq_mul_inv]
    simp only [Units.val_mul, Units.val_inv_eq_inv_val]
    rfl
  refine ⟨β, fun v hv => ?_, fun v hv hw => ?_, fun w hw => ?_⟩
  · have hpow : v.asIdeal ^ (m + 1) ∣ (md T m).finitePart := Finset.dvd_prod_of_mem _ hv
    have hexp := (Modulus.pow_dvd_finitePart_iff_le_exponent (md T m) v).1 hpow
    have h := (h2 v (dvd_md.2 hv)).trans (WithZero.exp_le_exp.2 (show -(↑((md T m).exponent v) : ℤ)
      ≤ -(m : ℤ) by omega))
    rw [hc, hx, ite_eq_left hv, hy.1 v fun h => h.2 hv,
      show ((locU v (α v) : (v.adicCompletion L)ˣ) : v.adicCompletion L) =
        algebraMap L (v.adicCompletion L) (α v) from rfl, Units.val_one, mul_one,
      ← map_div₀, ← map_one (algebraMap L (v.adicCompletion L)), ← map_sub,
      valued_alg] at h
    exact h
  · have h := h1 v (mt dvd_md.1 hv)
    rwa [hc, hx, ite_eq_right hv, hy.1 v fun h => hw h.1, Units.val_one, div_one, mul_one,
      valued_alg] at h
  · have h := h3 ⟨w, hw⟩ (Finset.mem_univ _)
    simp only [map_mul, map_inv, hxi, hy.2 w, inv_one, mul_one,
      InfinitePlace.ideleInfiniteCoord_unitEmbedding] at h
    simpa [NumberField.InfinitePlace.Completion.algebraMap_apply_eq_coe] using h

end CountCover.Mt.Ray
end
end
