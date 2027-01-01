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

public import Mathlib

/-!
# The integers of a discretely valued field of odd residue characteristic

`Val K` records a subring `O` of `K` with a uniformizer `τ` and a finite set `dig` of
representatives of `O / τ O`. `v.D n x` means `x ∈ τ ^ n O`.
-/

@[expose] public section

namespace QuaternionKernel.Abelian

open Finset

/-- A discrete valuation ring inside the field `K`, with finite residue field of odd
characteristic `p`. -/
structure Val (K : Type*) [Field K] where
  O : Subring K
  τ : K
  p : ℕ
  τ_mem : τ ∈ O
  τ_ne : τ ≠ 0
  inv_τ : τ⁻¹ ∉ O
  /-- Elements of `O` outside `τ O` are units. -/
  inv_mem : ∀ x ∈ O, x * τ⁻¹ ∉ O → x⁻¹ ∈ O
  p_mem : (p : K) * τ⁻¹ ∈ O
  p_pos : 0 < p
  two_inv : (2 : K)⁻¹ ∈ O
  two_ne : (2 : K) ≠ 0
  /-- Every element of `K` has bounded denominator. -/
  denom : ∀ x : K, ∃ k : ℕ, τ ^ k * x ∈ O
  /-- A finite set meeting every class of `O / τ O`. -/
  cov : Finset K
  cov_mem : ∀ r ∈ cov, r ∈ O
  cov_spec : ∀ x ∈ O, ∃ r ∈ cov, (x - r) * τ⁻¹ ∈ O

namespace Val

variable {K : Type*} [Field K] {v : Val K}

/-- `x ∈ τ ^ n O`. -/
def D (v : Val K) (n : ℕ) (x : K) : Prop := x * (v.τ ^ n)⁻¹ ∈ v.O

/-- `x` is a unit of `O`. -/
def U (v : Val K) (x : K) : Prop := x ∈ v.O ∧ x * v.τ⁻¹ ∉ v.O

theorem pow_ne (n : ℕ) : v.τ ^ n ≠ 0 := pow_ne_zero _ v.τ_ne

theorem pow_mem (n : ℕ) : v.τ ^ n ∈ v.O := v.O.pow_mem v.τ_mem n

theorem D_zero_iff {x : K} : v.D 0 x ↔ x ∈ v.O := by simp [D]

theorem D_one_iff {x : K} : v.D 1 x ↔ x * v.τ⁻¹ ∈ v.O := by simp [D]

theorem D_iff {n : ℕ} {x : K} : v.D n x ↔ ∃ y ∈ v.O, x = v.τ ^ n * y := by
  constructor
  · intro h
    exact ⟨_, h, by rw [mul_comm, mul_assoc, inv_mul_cancel₀ (pow_ne n), mul_one]⟩
  · rintro ⟨y, hy, rfl⟩
    rwa [D, mul_comm, ← mul_assoc, inv_mul_cancel₀ (pow_ne n), one_mul]

theorem D.zero (n : ℕ) : v.D n 0 := by simp [D]

theorem D.add {n : ℕ} {x y : K} (hx : v.D n x) (hy : v.D n y) : v.D n (x + y) := by
  rw [D, add_mul]; exact v.O.add_mem hx hy

theorem D.neg {n : ℕ} {x : K} (hx : v.D n x) : v.D n (-x) := by
  rw [D, neg_mul]; exact v.O.neg_mem hx

theorem D.sub {n : ℕ} {x y : K} (hx : v.D n x) (hy : v.D n y) : v.D n (x - y) := by
  rw [D, sub_mul]; exact v.O.sub_mem hx hy

theorem D.mul_left {n : ℕ} {x y : K} (hx : v.D n x) (hy : y ∈ v.O) : v.D n (y * x) := by
  rw [D, mul_assoc]; exact v.O.mul_mem hy hx

theorem D.mul_right {n : ℕ} {x y : K} (hx : v.D n x) (hy : y ∈ v.O) : v.D n (x * y) := by
  rw [mul_comm]; exact hx.mul_left hy

theorem D.mul {m n : ℕ} {x y : K} (hx : v.D m x) (hy : v.D n y) : v.D (m + n) (x * y) := by
  obtain ⟨a, ha, rfl⟩ := D_iff.mp hx
  obtain ⟨b, hb, rfl⟩ := D_iff.mp hy
  exact D_iff.mpr ⟨a * b, v.O.mul_mem ha hb, by ring⟩

theorem D.mem {n : ℕ} {x : K} (hx : v.D n x) : x ∈ v.O := by
  obtain ⟨a, ha, rfl⟩ := D_iff.mp hx
  exact v.O.mul_mem (pow_mem n) ha

theorem D.mono {m n : ℕ} {x : K} (h : m ≤ n) (hx : v.D n x) : v.D m x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨a, ha, rfl⟩ := D_iff.mp hx
  exact D_iff.mpr ⟨v.τ ^ k * a, v.O.mul_mem (pow_mem k) ha, by ring⟩

theorem D_pow (n : ℕ) : v.D n (v.τ ^ n) := D_iff.mpr ⟨1, v.O.one_mem, (mul_one _).symm⟩

theorem D_pow_mul {m n : ℕ} {x : K} : v.D (m + n) (v.τ ^ m * x) ↔ v.D n x := by
  have : v.τ ^ m * x * (v.τ ^ (m + n))⁻¹ = x * (v.τ ^ n)⁻¹ := by
    have := pow_ne (v := v) m
    rw [pow_add]; field_simp
  rw [D, this, D]

theorem D_τ_mul {n : ℕ} {x : K} : v.D (n + 1) (v.τ * x) ↔ v.D n x := by
  have := D_pow_mul (v := v) (m := 1) (n := n) (x := x)
  rwa [pow_one, add_comm] at this

theorem not_D_one : ¬ v.D 1 1 := by rw [D_one_iff, one_mul]; exact v.inv_τ

/-! ## Units -/

theorem U_iff {x : K} : v.U x ↔ x ∈ v.O ∧ ¬ v.D 1 x := by rw [U, D_one_iff]

theorem U_of {x : K} (hx : x ∈ v.O) (h : ¬ v.D 1 x) : v.U x := U_iff.mpr ⟨hx, h⟩

theorem U.ne {x : K} (hx : v.U x) : x ≠ 0 := by
  rintro rfl; exact (U_iff.mp hx).2 (D.zero 1)

theorem U.inv_mem {x : K} (hx : v.U x) : x⁻¹ ∈ v.O := v.inv_mem x hx.1 hx.2

theorem U.inv {x : K} (hx : v.U x) : v.U x⁻¹ := U_of hx.inv_mem fun h => not_D_one (v := v) (by
  have := h.mul_left hx.1
  rwa [mul_inv_cancel₀ hx.ne] at this)

theorem U.mul {x y : K} (hx : v.U x) (hy : v.U y) : v.U (x * y) :=
  U_of (v.O.mul_mem hx.1 hy.1) fun h => (U_iff.mp hy).2 (by
    have := h.mul_left hx.inv_mem
    rwa [inv_mul_cancel_left₀ hx.ne] at this)

theorem U.sq {x : K} (hx : v.U x) : v.U (x ^ 2) := by rw [_root_.sq]; exact hx.mul hx

theorem U.one : v.U 1 := U_of v.O.one_mem not_D_one

theorem U.D_mul {n : ℕ} {x y : K} (hx : v.U x) (h : v.D n (x * y)) : v.D n y := by
  have := h.mul_left hx.inv_mem
  rwa [inv_mul_cancel_left₀ hx.ne] at this

theorem U_of_sub {x y : K} (hx : v.U x) (h : v.D 1 (y - x)) : v.U y := by
  have hy : y ∈ v.O := by simpa using v.O.add_mem h.mem hx.1
  exact U_of hy fun h' => (U_iff.mp hx).2 (by simpa using h'.sub h)

theorem U_two : v.U 2 := U_of (ofNat_mem v.O 2) fun h => not_D_one (v := v) (by
  have := h.mul_left v.two_inv
  rwa [inv_mul_cancel₀ v.two_ne] at this)

/-- A nonzero nonunit multiple: if `c ∈ O` is outside `τ ^ (n+1) O` and `t ∈ τ ^ n O`, then
`t ∈ c O`. -/
theorem exists_mul_eq {n : ℕ} {c t : K} (hc : c ∈ v.O) (hc' : ¬ v.D (n + 1) c) (ht : v.D n t) :
    ∃ y ∈ v.O, c * y = t := by
  induction n generalizing c t with
  | zero =>
    have hu : v.U c := U_of hc hc'
    exact ⟨c⁻¹ * t, v.O.mul_mem hu.inv_mem ht.mem, mul_inv_cancel_left₀ hu.ne t⟩
  | succ n ih =>
    by_cases h1 : v.D 1 c
    · obtain ⟨c', hc'', rfl⟩ := D_iff.mp h1
      obtain ⟨t', ht', rfl⟩ := D_iff.mp ht
      rw [pow_one] at hc' ⊢
      have ht'' : v.D n (v.τ ^ n * t') := D_iff.mpr ⟨t', ht', rfl⟩
      obtain ⟨y, hy, he⟩ := ih hc'' (fun h => hc' (D_τ_mul.mpr h)) ht''
      exact ⟨y, hy, by rw [mul_assoc, he]; ring⟩
    · have hu : v.U c := U_of hc h1
      exact ⟨c⁻¹ * t, v.O.mul_mem hu.inv_mem ht.mem, mul_inv_cancel_left₀ hu.ne t⟩

/-- Principal units with equal squares modulo `τ ^ n` are equal modulo `τ ^ n`. -/
theorem D_sub_of_sq {n : ℕ} {x y : K} (hx : v.D 1 (x - 1)) (hy : v.D 1 (y - 1))
    (h : v.D n (x ^ 2 - y ^ 2)) : v.D n (x - y) := by
  have hu : v.U (x + y) := U_of_sub U_two (by
    convert hx.add hy using 1; ring)
  exact hu.D_mul (by convert h using 1; ring)

/-! ## Representatives -/

/-- A finite set meeting every class of `O / τ ^ n O`. -/
theorem exists_cover (n : ℕ) :
    ∃ s : Finset K, (∀ r ∈ s, r ∈ v.O) ∧ ∀ x ∈ v.O, ∃ r ∈ s, v.D n (x - r) := by
  classical
  induction n with
  | zero => exact ⟨{0}, by simp, fun x hx => ⟨0, by simp, by simpa [D_zero_iff] using hx⟩⟩
  | succ n ih =>
    obtain ⟨s, hs, hcov⟩ := ih
    refine ⟨(v.cov ×ˢ s).image fun q => q.1 + v.τ * q.2, ?_, fun x hx => ?_⟩
    · intro r hr
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp hr
      rw [mem_product] at hab
      exact v.O.add_mem (v.cov_mem a hab.1) (v.O.mul_mem v.τ_mem (hs b hab.2))
    · obtain ⟨a, ha, hxa⟩ := v.cov_spec x hx
      obtain ⟨b, hb, hxb⟩ := hcov _ hxa
      refine ⟨a + v.τ * b, mem_image.mpr ⟨(a, b), mem_product.mpr ⟨ha, hb⟩, rfl⟩, ?_⟩
      have := D_τ_mul.mpr hxb
      convert this using 1
      have := v.τ_ne
      field_simp; ring

/-- The expansion of `k` in base two with digits in powers of `τ`. -/
def dig (v : Val K) : ℕ → ℕ → K
  | 0, _ => 0
  | n + 1, k => (k % 2 : ℕ) + v.τ * dig v n (k / 2)

theorem dig_mem (n k : ℕ) : v.dig n k ∈ v.O := by
  induction n generalizing k with
  | zero => exact v.O.zero_mem
  | succ n ih => exact v.O.add_mem (natCast_mem v.O _) (v.O.mul_mem v.τ_mem (ih _))

theorem eq_of_D_dig {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (h : v.D n (v.dig n a - v.dig n b)) : a = b := by
  induction n generalizing a b with
  | zero => simp at ha hb; omega
  | succ n ih =>
    rw [pow_succ] at ha hb
    simp only [dig] at h
    have h1 : v.D 1 (v.τ * (v.dig n (a / 2) - v.dig n (b / 2))) :=
      D_τ_mul.mpr (D_zero_iff.mpr (v.O.sub_mem (dig_mem _ _) (dig_mem _ _)))
    have h2 : v.D 1 (((a % 2 : ℕ) : K) - ((b % 2 : ℕ) : K)) := by
      convert (h.mono (Nat.le_add_left 1 n)).sub h1 using 1; ring
    have hmod : a % 2 = b % 2 := by
      rcases Nat.mod_two_eq_zero_or_one a with h3 | h3 <;>
        rcases Nat.mod_two_eq_zero_or_one b with h4 | h4 <;> rw [h3, h4] at h2 ⊢
      · exact absurd (by simpa using h2.neg) not_D_one
      · exact absurd (by simpa using h2) not_D_one
    have h5 : v.D n (v.dig n (a / 2) - v.dig n (b / 2)) := by
      rw [hmod] at h
      exact D_τ_mul.mp (by convert h using 1; ring)
    have := ih (by omega) (by omega) h5
    omega

/-- The principal unit `1 + τ dig n k`. -/
def pu (v : Val K) (n k : ℕ) : K := 1 + v.τ * v.dig n k

theorem D_pu (n k : ℕ) : v.D 1 (v.pu n k - 1) := by
  rw [pu, add_sub_cancel_left]
  exact D_τ_mul.mpr (D_zero_iff.mpr (dig_mem n k))

theorem U_pu (n k : ℕ) : v.U (v.pu n k) := U_of_sub U.one (D_pu n k)

theorem eq_of_D_pu {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (h : v.D (n + 1) (v.pu n a ^ 2 - v.pu n b ^ 2)) : a = b := by
  have := D_sub_of_sq (D_pu n a) (D_pu n b) h
  exact eq_of_D_dig ha hb (D_τ_mul.mp (by convert this using 1; simp only [pu]; ring))

end Val

end QuaternionKernel.Abelian
