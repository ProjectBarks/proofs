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

public import OddDegreeKernel.Orders.Val
public import OddDegreeKernel.NonabelianLayers.Model
import all OddDegreeKernel.Orders.Val

/-! # Depth and reduction modulo `p^n` in `ℚ_v` -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace LayerPart.NA

noncomputable section

open OddDegreeKernel Inputs NumberField IsDedekindDomain

/-- `ℤ_v`. -/
abbrev Ov (v : Place) : ValuationSubring (Kv v) := v.adicCompletionIntegers ℚ

theorem prime_prime (v : Place) : v.prime.Prime := Rat.HeightOneSpectrum.prime_natGenerator v

theorem natCast_ne_zero' (v : Place) {n : ℕ} (hn : n ≠ 0) : (n : Kv v) ≠ 0 := Nat.cast_ne_zero.2 hn

theorem prime_ne_zero (v : Place) : (v.prime : Kv v) ≠ 0 :=
  natCast_ne_zero' v (prime_prime v).ne_zero

theorem valued_prime_pow (v : Place) (k : ℕ) :
    Valued.v ((v.prime : Kv v) ^ k) = WithZero.exp (-(k : ℤ)) := by
  rw [← zpow_natCast, Ord.valued_pow_prime]

theorem vdeep_pow_iff {v : Place} (k : ℕ) (x : Kv v) :
    VDeep v k x ↔ ((v.prime : Kv v) ^ k)⁻¹ * x ∈ Ov v :=
  (Ord.vdeep_of_eq (valued_prime_pow v k)).trans Ord.mem_Ov.symm

theorem inv_natCast_mem_Ov {v : Place} {n : ℕ} (h : ¬ v.prime ∣ n) : (n : Kv v)⁻¹ ∈ Ov v :=
  Ord.mem_Ov.2 (Ord.vdeep_inv (Ord.valued_natCast_of_not_dvd h))

variable {v : Place}

instance factPrime (v : Place) : Fact v.prime.Prime := ⟨prime_prime v⟩

instance neZeroPow (v : Place) (n : ℕ) : NeZero (v.prime ^ n) :=
  ⟨pow_ne_zero _ (prime_prime v).ne_zero⟩

variable (v) in
/-- `p^n` in `ℚ_v`. -/
abbrev pp (n : ℕ) : Kv v := (v.prime : Kv v) ^ n

theorem pp_ne (n : ℕ) : pp v n ≠ 0 := pow_ne_zero _ (prime_ne_zero v)

theorem pp_mem (n : ℕ) : pp v n ∈ Ov v := pow_mem (natCast_mem _ _) _

theorem pp_add (m n : ℕ) : pp v (m + n) = pp v m * pp v n := pow_add _ _ _

variable (v) in
/-- `x ∈ p^n ℤ_v`. -/
def Dp (n : ℕ) (x : Kv v) : Prop := x * (pp v n)⁻¹ ∈ Ov v

theorem Dp.iff {n : ℕ} {x : Kv v} : Dp v n x ↔ ∃ y ∈ Ov v, x = pp v n * y := by
  constructor
  · intro h
    exact ⟨_, h, by rw [mul_comm, mul_assoc, inv_mul_cancel₀ (pp_ne n), mul_one]⟩
  · rintro ⟨y, hy, rfl⟩
    rwa [Dp, mul_comm, ← mul_assoc, inv_mul_cancel₀ (pp_ne n), one_mul]

theorem Dp.vdeep {n : ℕ} {x : Kv v} : Dp v n x ↔ VDeep v n x := by
  rw [vdeep_pow_iff, Dp, mul_comm]

theorem Dp.zero_iff {x : Kv v} : Dp v 0 x ↔ x ∈ Ov v := by simp [Dp]

theorem Dp.zero (n : ℕ) : Dp v n 0 := by simp [Dp]

theorem Dp.add {n : ℕ} {x y : Kv v} (hx : Dp v n x) (hy : Dp v n y) : Dp v n (x + y) := by
  rw [Dp, add_mul]; exact add_mem hx hy

theorem Dp.neg {n : ℕ} {x : Kv v} (hx : Dp v n x) : Dp v n (-x) := by
  rw [Dp, neg_mul]; exact neg_mem hx

theorem Dp.sub {n : ℕ} {x y : Kv v} (hx : Dp v n x) (hy : Dp v n y) : Dp v n (x - y) := by
  rw [Dp, sub_mul]; exact sub_mem hx hy

theorem Dp.mul_left {n : ℕ} {x y : Kv v} (hx : Dp v n x) (hy : y ∈ Ov v) : Dp v n (y * x) := by
  rw [Dp, mul_assoc]; exact mul_mem hy hx

theorem Dp.mul_right {n : ℕ} {x y : Kv v} (hx : Dp v n x) (hy : y ∈ Ov v) : Dp v n (x * y) := by
  rw [mul_comm]; exact hx.mul_left hy

theorem Dp.mul {m n : ℕ} {x y : Kv v} (hx : Dp v m x) (hy : Dp v n y) : Dp v (m + n) (x * y) := by
  obtain ⟨a, ha, rfl⟩ := Dp.iff.mp hx
  obtain ⟨b, hb, rfl⟩ := Dp.iff.mp hy
  exact Dp.iff.mpr ⟨a * b, mul_mem ha hb, by ring⟩

theorem Dp.mem {n : ℕ} {x : Kv v} (hx : Dp v n x) : x ∈ Ov v := by
  obtain ⟨a, ha, rfl⟩ := Dp.iff.mp hx
  exact mul_mem (pp_mem n) ha

theorem Dp.mono {m n : ℕ} {x : Kv v} (h : m ≤ n) (hx : Dp v n x) : Dp v m x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨a, ha, rfl⟩ := Dp.iff.mp hx
  exact Dp.iff.mpr ⟨pp v k * a, mul_mem (pp_mem k) ha, by ring⟩

theorem Dp.self (n : ℕ) : Dp v n (pp v n) := Dp.iff.mpr ⟨1, one_mem _, (mul_one _).symm⟩

theorem Dp.pp_mul {m n : ℕ} {x : Kv v} : Dp v (m + n) (pp v m * x) ↔ Dp v n x := by
  have : pp v m * x * (pp v (m + n))⁻¹ = x * (pp v n)⁻¹ := by
    have := pp_ne (v := v) m
    rw [pp_add]; field_simp
  rw [Dp, this, Dp]

theorem Dp.sum {ι : Type*} {n : ℕ} {s : Finset ι} {f : ι → Kv v} (h : ∀ i ∈ s, Dp v n (f i)) :
    Dp v n (∑ i ∈ s, f i) := by
  rw [Dp, Finset.sum_mul]; exact sum_mem h

theorem Dp.symm {n : ℕ} {x y : Kv v} (h : Dp v n (x - y)) : Dp v n (y - x) := by
  simpa using h.neg

theorem Dp.trans {n : ℕ} {x y z : Kv v} (h : Dp v n (x - y)) (h' : Dp v n (y - z)) :
    Dp v n (x - z) := by simpa using h.add h'

theorem not_dp_one : ¬ Dp v 1 1 := by
  rw [Dp.vdeep, VDeep, map_one]; simp

theorem dp_natCast_iff (k a : ℕ) : Dp v k (a : Kv v) ↔ v.prime ^ k ∣ a :=
  Dp.vdeep.trans (Ord.vdeep_natCast_iff a k)

theorem valued_eq_one {x : Kv v} (hx : x ∈ Ov v) (h : ¬ Dp v 1 x) : Valued.v x = 1 := by
  have h1 : Valued.v x ≤ 1 := hx
  refine h1.eq_or_lt.resolve_right fun hlt => h ?_
  rw [Dp.vdeep, VDeep]
  rcases eq_or_ne (Valued.v x) 0 with h0 | h0
  · rw [h0]; exact bot_le
  rw [← WithZero.exp_log h0] at hlt ⊢
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at hlt
  rw [WithZero.exp_le_exp]; omega

theorem inv_mem_of_not_dp {x : Kv v} (hx : x ∈ Ov v) (h : ¬ Dp v 1 x) : x⁻¹ ∈ Ov v := by
  rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_inv₀, valued_eq_one hx h, inv_one]

theorem ne_zero_of_not_dp {n : ℕ} {x : Kv v} (h : ¬ Dp v n x) : x ≠ 0 := by
  rintro rfl; exact h (Dp.zero n)

theorem dp_of_exact {k : ℕ} {x : Kv v} (h : Valued.v x = WithZero.exp (-(k : ℤ))) :
    Dp v k x ∧ ¬ Dp v (k + 1) x := by
  rw [Dp.vdeep, Dp.vdeep, VDeep, VDeep, h]; simp

/-! ## Reduction -/

theorem exists_nat_near {x : Kv v} (hx : x ∈ Ov v) (n : ℕ) :
    ∃ a : ℕ, Dp v n (x - a) := by
  have hpos : 0 < ‖pp v n‖ := norm_pos_iff.2 (pp_ne n)
  obtain ⟨r, hr⟩ := Ord.exists_int_near v ((Ord.norm_le_one_iff_mem v x).2 hx) hpos
  obtain ⟨z, rfl⟩ := (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).symm.surjective r
  have hz : Dp v n (x - z) := by
    rw [Dp.vdeep, VDeep, ← valued_prime_pow, ← Valued.toNormedField.norm_le_iff, norm_sub_rev]
    simpa using hr.le
  have hN : (0 : ℤ) < (v.prime ^ n : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  refine ⟨(z % (v.prime ^ n : ℕ)).toNat, hz.trans ?_⟩
  have e : (((z % (v.prime ^ n : ℕ)).toNat : ℕ) : ℤ) = z - (v.prime ^ n : ℕ) * (z / (v.prime ^ n : ℕ)) := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hN.ne'), Int.emod_def]
  have e' : (z : Kv v) - ((z % (v.prime ^ n : ℕ)).toNat : ℕ) =
      pp v n * ((z / (v.prime ^ n : ℕ) : ℤ) : Kv v) := by
    rw [← Int.cast_natCast, e]; push_cast; simp only [pp]; ring
  rw [e']
  exact (Dp.self n).mul_right (intCast_mem _ _)

theorem natCast_eq_of_dp {n a b : ℕ} (h : Dp v n ((a : Kv v) - b)) :
    (a : ZMod (v.prime ^ n)) = b := by
  rcases le_total b a with hab | hab
  · rw [← Nat.cast_sub hab, dp_natCast_iff] at h
    rw [← sub_eq_zero, ← Nat.cast_sub hab, ZMod.natCast_eq_zero_iff]; exact h
  · have h := h.symm
    rw [← Nat.cast_sub hab, dp_natCast_iff] at h
    rw [eq_comm, ← sub_eq_zero, ← Nat.cast_sub hab, ZMod.natCast_eq_zero_iff]; exact h

variable (v) in
open Classical in
/-- Reduction modulo `p^n`, meaningful on `ℤ_v`. -/
def red (n : ℕ) (x : Kv v) : ZMod (v.prime ^ n) :=
  if h : x ∈ Ov v then ((exists_nat_near h n).choose : ℕ) else 0

theorem dp_red {x : Kv v} (hx : x ∈ Ov v) (n : ℕ) :
    ∃ a : ℕ, Dp v n (x - a) ∧ red v n x = a :=
  ⟨_, (exists_nat_near hx n).choose_spec, by rw [red, dif_pos hx]⟩

theorem red_eq {n a : ℕ} {x : Kv v} (h : Dp v n (x - a)) : red v n x = a := by
  have hx : x ∈ Ov v := by simpa using add_mem h.mem (natCast_mem (Ov v) a)
  obtain ⟨b, hb, e⟩ := dp_red hx n
  rw [e]; exact natCast_eq_of_dp (hb.symm.trans h)

theorem red_natCast (n a : ℕ) : red v n (a : Kv v) = a := red_eq (by simpa using Dp.zero n)

theorem red_zero (n : ℕ) : red v n 0 = 0 := by simpa using red_natCast (v := v) n 0

theorem red_one (n : ℕ) : red v n 1 = 1 := by simpa using red_natCast (v := v) n 1

theorem red_add {n : ℕ} {x y : Kv v} (hx : x ∈ Ov v) (hy : y ∈ Ov v) :
    red v n (x + y) = red v n x + red v n y := by
  obtain ⟨a, ha, e⟩ := dp_red hx n
  obtain ⟨b, hb, e'⟩ := dp_red hy n
  rw [e, e', ← Nat.cast_add]
  refine red_eq ?_
  convert ha.add hb using 1; push_cast; ring

theorem red_mul {n : ℕ} {x y : Kv v} (hx : x ∈ Ov v) (hy : y ∈ Ov v) :
    red v n (x * y) = red v n x * red v n y := by
  obtain ⟨a, ha, e⟩ := dp_red hx n
  obtain ⟨b, hb, e'⟩ := dp_red hy n
  rw [e, e', ← Nat.cast_mul]
  refine red_eq ?_
  convert (ha.mul_right hy).add (hb.mul_left (natCast_mem (Ov v) a)) using 1; push_cast; ring

theorem red_neg {n : ℕ} {x : Kv v} (hx : x ∈ Ov v) : red v n (-x) = -red v n x := by
  rw [eq_neg_iff_add_eq_zero, ← red_add (neg_mem hx) hx, neg_add_cancel, red_zero]

theorem red_sub {n : ℕ} {x y : Kv v} (hx : x ∈ Ov v) (hy : y ∈ Ov v) :
    red v n (x - y) = red v n x - red v n y := by
  rw [sub_eq_add_neg, red_add hx (neg_mem hy), red_neg hy, sub_eq_add_neg]

theorem red_eq_zero_iff {n : ℕ} {x : Kv v} (hx : x ∈ Ov v) : red v n x = 0 ↔ Dp v n x := by
  constructor
  · intro h
    obtain ⟨a, ha, e⟩ := dp_red hx n
    rw [e, ZMod.natCast_eq_zero_iff, ← dp_natCast_iff] at h
    simpa using ha.add h
  · intro h; simpa using red_eq (a := 0) (by simpa using h)

theorem red_eq_iff {n : ℕ} {x y : Kv v} (hx : x ∈ Ov v) (hy : y ∈ Ov v) :
    red v n x = red v n y ↔ Dp v n (x - y) := by
  rw [← red_eq_zero_iff (sub_mem hx hy), red_sub hx hy, sub_eq_zero]

theorem dvd'_red_iff {k n : ℕ} (hk : k ≤ n) {x : Kv v} (hx : x ∈ Ov v) :
    Dvd' v.prime k (red v n x) ↔ Dp v k x := by
  obtain ⟨a, ha, e⟩ := dp_red hx n
  rw [e, dvd'_natCast_iff hk, ← dp_natCast_iff]
  exact ⟨fun h => by simpa using (ha.mono hk).add h, fun h => by simpa using h.sub (ha.mono hk)⟩

theorem red_val {n : ℕ} (a : ZMod (v.prime ^ n)) : red v n (a.val : Kv v) = a := by
  rw [red_natCast, ZMod.natCast_zmod_val]

end

end LayerPart.NA
