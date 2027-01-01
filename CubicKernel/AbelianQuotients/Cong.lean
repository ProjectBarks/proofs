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
public import CubicKernel.AbelianQuotients.Cont
public import CubicKernel.AbelianQuotients.Calc

@[expose] public section

/-! # Congruence subgroups of `Dˣ` at the ramified places -/

open TensorProduct CubicKernel.Defs Module WithZero

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace CubicKernel.Core.AM

open CubicKernel.Arith

noncomputable section

variable {Z : Setup} {v : Place}

variable (Z) in
/-- The ramified places. -/
def ramS : Finset Place := (finite_ram' (Z := Z)).toFinset

@[simp] theorem mem_ramS : v ∈ ramS Z ↔ Z.Ram v := Set.Finite.mem_toFinset _

variable (Z) in
/-- The product of the ramified primes. -/
def md : ℕ := ∏ v ∈ ramS Z, v.prime

theorem md_ne : md Z ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ ↦ (prime_prime v).ne_zero

theorem md_cast_ne : (md Z : ℚ) ≠ 0 := Nat.cast_ne_zero.2 md_ne

theorem dvd_md : v.prime ∣ md Z ↔ Z.Ram v := by
  rw [md, (prime_prime v).prime.dvd_finsetProd_iff, ← mem_ramS]
  refine ⟨fun ⟨w, hw, h⟩ ↦ ?_, fun h ↦ ⟨v, h, dvd_rfl⟩⟩
  rwa [prime_injective ((Nat.prime_dvd_prime_iff_eq (prime_prime v) (prime_prime w)).1 h)]

theorem valued_md (hv : Z.Ram v) : Valued.v ((md Z : ℕ) : Kv v) = exp (-1) := by
  classical
  rw [md, ← Finset.mul_prod_erase _ _ (mem_ramS.2 hv), Nat.cast_mul, map_mul, valued_prime,
    valued_natCast_of_not_dvd, mul_one]
  rw [(prime_prime v).prime.dvd_finsetProd_iff]
  rintro ⟨w, hw, h⟩
  exact Finset.ne_of_mem_erase hw (prime_injective
    ((Nat.prime_dvd_prime_iff_eq (prime_prime v) (prime_prime w)).1 h)).symm

theorem abv_md : BN.Abv (md Z) v ↔ Z.Ram v := by
  rw [← dvd_md, BN.Abv, BN.vl, ← valued_ratCast, Rat.cast_natCast, ← vdeep_one_iff]
  simpa using vdeep_natCast_iff (v := v) (md Z) 1

theorem sm_md {k : ℕ} {q : ℚ} : BN.Sm (md Z) k q ↔ ∀ v, Z.Ram v → VDeep v k (q : Kv v) := by
  have key (v : Place) (hv : Z.Ram v) :
      BN.vl v q ≤ BN.vl v (md Z : ℚ) ^ k ↔ VDeep v k (q : Kv v) := by
    rw [BN.vl, ← valued_ratCast, ← valued_ratCast, Rat.cast_natCast, valued_md hv, ← exp_nsmul]
    simp [VDeep]
  exact forall_congr' fun v ↦ ⟨fun h hv ↦ (key v hv).1 (h (abv_md.2 hv)),
    fun h hv ↦ (key v (abv_md.1 hv)).2 (h (abv_md.1 hv))⟩

theorem nr_md {k : ℕ} {q : ℚ} : BN.Nr (md Z) k q ↔ ∀ v, Z.Ram v → VDeep v k ((q : Kv v) - 1) := by
  rw [BN.Nr, sm_md]; simp

/-- `x ≡ 0 mod m^k` at the ramified places. -/
def Dm (k : ℕ) (x : Z.D) : Prop := ∀ v, Z.Ram v → Dp v k (Z.loc v x)

theorem Dm.mono {j k : ℕ} {x : Z.D} (h : Dm k x) (hjk : j ≤ k) : Dm j x :=
  fun v hv ↦ (h v hv).mono (Int.ofNat_le.2 hjk)

theorem dm_zero (k : ℕ) : Dm k (0 : Z.D) := fun v _ ↦ by simpa using dp_zero _

theorem Dm.add {k : ℕ} {x y : Z.D} (hx : Dm k x) (hy : Dm k y) : Dm k (x + y) :=
  fun v hv ↦ by rw [map_add]; exact (hx v hv).add (hy v hv)

theorem Dm.neg {k : ℕ} {x : Z.D} (hx : Dm k x) : Dm k (-x) :=
  fun v hv ↦ by rw [map_neg]; exact (hx v hv).neg

theorem Dm.mul_left {k : ℕ} {x y : Z.D} (hx : Dm 0 x) (hy : Dm k y) : Dm k (x * y) :=
  fun v hv ↦ by rw [map_mul]; exact Dp.mul0 (hx v hv) (hy v hv)

theorem Dm.mul_right {k : ℕ} {x y : Z.D} (hx : Dm k x) (hy : Dm 0 y) : Dm k (x * y) :=
  fun v hv ↦ by rw [map_mul]; exact Dp.mul0' (hx v hv) (hy v hv)

theorem dm_of_sub_one {k : ℕ} {x : Z.D} (h : Dm k (x - 1)) : Dm 0 x := fun v hv ↦ by
  have := h v hv
  rw [map_sub, map_one] at this
  exact Dp.of_near dp_one this

theorem dm_mul_sub_one {k : ℕ} {x y : Z.D} (hx : Dm k (x - 1)) (hy : Dm k (y - 1)) :
    Dm k (x * y - 1) := by
  rw [show x * y - 1 = x * (y - 1) + (x - 1) by noncomm_ring]
  exact ((dm_of_sub_one hx).mul_left hy).add hx

variable (Z) in
/-- `U(k)`: units `≡ 1 mod m^k` at the ramified places. -/
def U (k : ℕ) : Subgroup Z.Dˣ where
  carrier := {x | Dm k ((x : Z.D) - 1) ∧ Dm k (((x⁻¹ : Z.Dˣ) : Z.D) - 1)}
  one_mem' := by simpa using dm_zero (Z := Z) k
  mul_mem' {x y} hx hy := ⟨dm_mul_sub_one hx.1 hy.1, by
    rw [mul_inv_rev]; exact dm_mul_sub_one hy.2 hx.2⟩
  inv_mem' {x} hx := ⟨hx.2, by rw [inv_inv]; exact hx.1⟩

theorem mem_U {k : ℕ} {x : Z.Dˣ} : x ∈ U Z k ↔ Dm k ((x : Z.D) - 1) ∧ Dm k ((x : Z.D)⁻¹ - 1) := by
  rw [← Units.val_inv_eq_inv_val]; rfl

theorem U_anti {j k : ℕ} (h : j ≤ k) : U Z k ≤ U Z j := fun _ hx ↦ ⟨hx.1.mono h, hx.2.mono h⟩

theorem dm_of_mem_U {k : ℕ} {x : Z.Dˣ} (h : x ∈ U Z k) : Dm k ((x : Z.D) - 1) := h.1

/-- A uniform bound over the ramified places. -/
theorem exists_ram_bound (P : Place → ℕ → Prop) (hmono : ∀ v j k, j ≤ k → P v j → P v k)
    (h : ∀ v, Z.Ram v → ∃ k, P v k) : ∃ k, ∀ v, Z.Ram v → P v k :=
  (BN.exists_bound (ramS Z) P (fun v ↦ hmono v) fun v hv ↦ h v (mem_ramS.1 hv)).imp
    fun _ hk v hv ↦ hk v (mem_ramS.2 hv)

/-- The norm is close to `1` near `1`. -/
theorem exists_nr (k : ℕ) : ∃ k', ∀ x : Z.D, Dm k' (x - 1) → BN.Nr (md Z) k (nrdQ x) := by
  obtain ⟨k', hk'⟩ := exists_ram_bound (Z := Z)
    (fun v j ↦ ∀ x : Z.D, (depD Z v).nb 1 j x → (depQ v).nb (nrdQ (1 : Z.D)) k (nrdQ x))
    (fun v _ _ hle h x hx ↦ h x ((depD Z v).anti 1 hle hx))
    fun v _ ↦ Cn.nrdD (v := v) (x₀ := (1 : Z.D)) Cn.id' k
  refine ⟨k', fun x hx ↦ sm_md.2 fun v hv ↦ ?_⟩
  have := hk' v hv x (hx v hv)
  rwa [map_one] at this

theorem exists_mem_U (k : ℕ) :
    ∃ k', ∀ x : Z.D, x ≠ 0 → Dm k' (x - 1) → ∃ u ∈ U Z k, (u : Z.D) = x := by
  obtain ⟨k', hk'⟩ := exists_nr (Z := Z) 1
  refine ⟨k + k', fun x hx0 hx ↦ ⟨Units.mk0 x hx0, ?_, rfl⟩⟩
  have hn := hk' x (hx.mono (Nat.le_add_left _ _))
  have hxk := hx.mono (Nat.le_add_right k k')
  have hinv : Dm 0 x⁻¹ := fun v hv ↦ dp_of_inR hv (by
    rw [InR, nrdB_loc, nrdQ_inv hx0, VDeep, valued_ratCast, map_inv₀,
      show v.valuation ℚ (nrdQ x) = 1 from hn.unit one_ne_zero (abv_md.2 hv)]
    simp)
  refine mem_U.2 ⟨hxk, ?_⟩
  rw [Units.val_mk0, show x⁻¹ - 1 = x⁻¹ * -(x - 1) by rw [neg_sub, mul_sub, mul_one,
    inv_mul_cancel₀ hx0]]
  exact hinv.mul_left hxk.neg

end

end CubicKernel.Core.AM
