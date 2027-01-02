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

public import ThinPart.LevelTheory.GlobalLevel

@[expose] public section

set_option linter.all false

/-!
# Powers of a prime times a lattice, read in a local basis

`LocPow L v j y` is the condition `Shared.InPow`: `y` lies in `v ^ j L` after localization
at `v`. It holds exactly when `y` lies in `B (π ^ j O ^ n)` for a local basis `B`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace LevelTheory

open Matrix IsDedekindDomain NumberField Place

noncomputable section

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

/-- `y` lies in `v ^ j L` after localization at `v`. -/
def LocPow (L : Submodule (𝓞 K) (Fin n → K)) (v : Prime' K) (j : ℕ) (y : Fin n → K) : Prop :=
  ∃ d : 𝓞 K, d ∉ v.asIdeal ∧ d • y ∈ (v.asIdeal ^ j) • L

theorem ds_inv_of_notMem {v : Prime' K} {d : 𝓞 K} (hd : d ∉ v.asIdeal) :
    (ofPrime v).Ds 0 (d : K)⁻¹ := by
  rw [ds_ofPrime, map_inv₀, (v.valuation_eq_one_iff_notMem (K := K)).2 hd]; simp

theorem ne_zero_of_notMem {v : Prime' K} {d : 𝓞 K} (hd : d ∉ v.asIdeal) : (d : K) ≠ 0 := by
  rintro h
  obtain rfl : d = 0 := by exact_mod_cast h
  exact hd (zero_mem _)

theorem exists_unif_pow (v : Prime' K) (j : ℕ) : ∃ a : 𝓞 K, a ∈ v.asIdeal ^ j ∧ (a : K) ≠ 0 ∧
    (ofPrime v).Ds (-(j : ℤ)) (a : K)⁻¹ := by
  obtain ⟨π, hπ⟩ := v.intValuation_exists_uniformizer
  have hπ' : v.valuation K (π : K) = WithZero.exp (-1) := by
    rw [v.valuation_of_algebraMap, hπ]
  have h0 := ne_of_unif hπ'
  refine ⟨π ^ j, (ds_coe_ofPrime v).1 ?_, by simpa using pow_ne_zero j h0, ?_⟩
  · rw [(ofVal_ofPrime v).ds_ord (by simpa using pow_ne_zero j h0)]
    push_cast; rw [ord_pow h0, ord_eq hπ']; simp
  · rw [(ofVal_ofPrime v).ds_ord (by simpa using pow_ne_zero j h0)]
    push_cast; rw [ord_inv (pow_ne_zero j h0), ord_pow h0, ord_eq hπ']; simp

variable {G : Type*} [Group G] (Y : LatRep K n G) (v : Prime' K)

namespace LatRep

/-- The `j`-th power of the prime times the localized lattice. -/
abbrev pw (j : ℤ) : AddSubgroup (Fin n → K) := (ofPrime v).colLat (Y.B v) j

variable {Y v}

theorem smul_mem_pw {i j k : ℤ} {a : K} {x : Fin n → K} (ha : (ofPrime v).Ds i a)
    (hx : x ∈ Y.pw v j) (hk : k ≤ i + j) : a • x ∈ Y.pw v k := by
  obtain ⟨y, hy, rfl⟩ := mem_colLat.1 hx
  exact mem_colLat.2 ⟨a • y, (Dv.smul ha hy).mono hk, mulVec_smul _ _ _⟩

theorem pw_zero {x : Fin n → K} : x ∈ Y.pw v 0 ↔ x ∈ loc v Y.L := (Y.mem v x).symm

theorem locPow_iff {j : ℕ} {y : Fin n → K} : LocPow Y.L v j y ↔ y ∈ Y.pw v j := by
  constructor
  · rintro ⟨d, hd, hy⟩
    have key : ∀ z ∈ (v.asIdeal ^ j) • Y.L, z ∈ Y.pw v j := fun z hz => by
      refine Submodule.smul_induction_on hz (fun a ha z hz => ?_) fun _ _ => add_mem
      exact smul_mem_pw ((ds_coe_ofPrime v).2 ha) (pw_zero.2 (mem_loc v hz)) (by simp)
    have := smul_mem_pw (ds_inv_of_notMem hd) (key _ hy) (k := j) (by simp)
    rwa [← algebraMap_smul K d y, smul_smul, inv_mul_cancel₀ (ne_zero_of_notMem hd),
      one_smul] at this
  · intro hy
    obtain ⟨a, ha, ha0, hai⟩ := exists_unif_pow v j
    obtain ⟨d, hd, hdy⟩ := exists_den_of_mem_loc v
      (pw_zero.1 (smul_mem_pw hai hy (k := 0) (by simp)))
    refine ⟨d, hd, ?_⟩
    have := Submodule.smul_mem_smul ha hdy
    rwa [smul_comm a d, ← algebraMap_smul K a, smul_smul, mul_inv_cancel₀ ha0, one_smul] at this

/-- The matrix `A` in the local basis. -/
def cjv (Y : LatRep K n G) (v : Prime' K) (A : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin n) (Fin n) K :=
  ((Y.B v)⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) * A * (Y.B v : Matrix (Fin n) (Fin n) K)

theorem dm_cjv_iff {j : ℕ} {A : Matrix (Fin n) (Fin n) K} :
    (ofPrime v).Dm j (Y.cjv v A) ↔ ∀ x ∈ Y.L, LocPow Y.L v j (A *ᵥ x) := by
  rw [cjv, dm_ρv_iff]
  simp only [locPow_iff]
  refine ⟨fun h x hx => h x (mem_loc v hx), fun h x hx => ?_⟩
  exact loc_induction v (p := fun x => A *ᵥ x ∈ Y.pw v j) hx h (by simp)
    (fun x y hx hy => by rw [mulVec_add]; exact add_mem hx hy)
    fun a ha x hx => by rw [mulVec_smul]; exact smul_mem_pw (ds_zero_iff.2 ha) hx (by simp)

theorem mem_congAt_iff {j : ℕ} {g : G} :
    g ∈ Y.congAt v j ↔ ∀ x ∈ Y.L, LocPow Y.L v j ((Y.ρ g - 1) *ᵥ x) := by
  rw [congAt, mem_cg, ρv_sub_one, ← dm_cjv_iff]; rfl

end LatRep

end

end LevelTheory
