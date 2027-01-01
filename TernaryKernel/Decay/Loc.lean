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

/-! # A field with a `p`-adic filtration -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace ShellLib.Dc

noncomputable section

/-- A field `F` with a subring `O` such that `O / p^k O` is covered by the integers,
integers prime to `p` are units of `O`, and `F = O[1/p]`. -/
structure Loc (F : Type*) [Field F] where
  p : ℕ
  prime : p.Prime
  O : Subring F
  ne : (p : F) ≠ 0
  nat_ne : ∀ n : ℕ, n ≠ 0 → (n : F) ≠ 0
  approx : ∀ x ∈ O, ∀ k : ℕ, ∃ m : ℤ, (x - m) / (p : F) ^ k ∈ O
  inv_mem : ∀ m : ℤ, ¬ (p : ℤ) ∣ m → (m : F)⁻¹ ∈ O
  exh : ∀ x : F, ∃ k : ℕ, (p : F) ^ k * x ∈ O

namespace Loc

variable {F : Type*} [Field F] (K : Loc F)

/-- `p ^ i`. -/
def pw (i : ℤ) : F := (K.p : F) ^ i

theorem pw_ne (i : ℤ) : K.pw i ≠ 0 := zpow_ne_zero _ K.ne

theorem pw_add (i j : ℤ) : K.pw (i + j) = K.pw i * K.pw j := zpow_add₀ K.ne i j

theorem pw_nat (k : ℕ) : K.pw k = (K.p : F) ^ k := zpow_natCast _ _

theorem pw_zero : K.pw 0 = 1 := zpow_zero _

theorem pw_neg (i : ℤ) : K.pw (-i) = (K.pw i)⁻¹ := zpow_neg _ _

theorem pw_mem (k : ℕ) : K.pw k ∈ K.O := by rw [pw_nat]; exact pow_mem (natCast_mem _ _) _

/-- `p^{-i} O`. -/
def ball (i : ℤ) : AddSubgroup F where
  carrier := {x | K.pw i * x ∈ K.O}
  add_mem' {a b} ha hb := by
    change K.pw i * (a + b) ∈ K.O; rw [mul_add]; exact add_mem ha hb
  zero_mem' := by change K.pw i * 0 ∈ K.O; simp
  neg_mem' {a} ha := by change K.pw i * -a ∈ K.O; rw [mul_neg]; exact neg_mem ha

variable {K}

theorem mem_ball {i : ℤ} {x : F} : x ∈ K.ball i ↔ K.pw i * x ∈ K.O := Iff.rfl

theorem mem_ball_zero {x : F} : x ∈ K.ball 0 ↔ x ∈ K.O := by rw [mem_ball, pw_zero, one_mul]

theorem ball_mono {i j : ℤ} (h : i ≤ j) : K.ball i ≤ K.ball j := by
  intro x hx
  obtain ⟨k, rfl⟩ := Int.le.dest h
  rw [mem_ball, add_comm, pw_add, mul_assoc]
  exact mul_mem (K.pw_mem k) hx

theorem mul_mem_ball {i : ℤ} {c x : F} (hc : c ∈ K.O) (hx : x ∈ K.ball i) : c * x ∈ K.ball i := by
  rw [mem_ball, mul_left_comm]; exact mul_mem hc hx

theorem pw_mul_mem_ball {i j : ℤ} {x : F} : K.pw j * x ∈ K.ball i ↔ x ∈ K.ball (i + j) := by
  rw [mem_ball, mem_ball, pw_add, mul_assoc]

theorem exists_ball (x : F) : ∃ k : ℕ, x ∈ K.ball k := by
  obtain ⟨k, hk⟩ := K.exh x; exact ⟨k, by rwa [mem_ball, pw_nat]⟩

/-- Every element of `ball (i + k)` is congruent to `m p^{-(i+k)}`, `m < p^k`, modulo
`ball i`. -/
theorem exists_near {i : ℤ} (k : ℕ) {x : F} (hx : x ∈ K.ball (i + k)) :
    ∃ m : ℕ, m < K.p ^ k ∧ x - m * K.pw (-(i + k)) ∈ K.ball i := by
  obtain ⟨m, hm⟩ := K.approx _ hx k
  have hpos : 0 < K.p ^ k := pow_pos K.prime.pos k
  have hN : (0 : ℤ) < (K.p ^ k : ℕ) := by exact_mod_cast hpos
  have hr : (((m % (K.p ^ k : ℕ)).toNat : ℕ) : ℤ) = m % (K.p ^ k : ℕ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hN.ne')
  refine ⟨(m % (K.p ^ k : ℕ)).toNat, ?_, ?_⟩
  · have := Int.emod_lt_of_pos m hN; omega
  have e : K.pw i = K.pw (i + k) / (K.p : F) ^ k := by
    rw [pw_add, pw_nat, mul_div_cancel_right₀ _ (pow_ne_zero _ K.ne)]
  have e2 : K.pw i * (x - (((m % (K.p ^ k : ℕ)).toNat : ℕ) : F) * K.pw (-(i + k))) =
      (K.pw (i + k) * x - m) / (K.p : F) ^ k + ((m / (K.p ^ k : ℕ) : ℤ) : F) := by
    have hm' : (m : F) = (K.p : F) ^ k * ((m / (K.p ^ k : ℕ) : ℤ) : F) +
        (((m % (K.p ^ k : ℕ)).toNat : ℕ) : F) := by
      have h1 : m = (K.p ^ k : ℕ) * (m / (K.p ^ k : ℕ)) + ((m % (K.p ^ k : ℕ)).toNat : ℕ) := by
        rw [hr, Int.mul_ediv_add_emod]
      have h2 := congrArg (Int.cast : ℤ → F) h1
      rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Nat.cast_pow] at h2
      exact h2
    have := pow_ne_zero k K.ne
    have := K.pw_ne (i + k)
    rw [e, pw_neg]
    generalize (((m % (K.p ^ k : ℕ)).toNat : ℕ) : F) = r at *
    generalize ((m / (K.p ^ k : ℕ) : ℤ) : F) = q at *
    rw [hm']; field_simp; ring
  rw [mem_ball, e2]; exact add_mem hm (intCast_mem _ _)

/-- A nonzero integer of absolute value `< p^J` divides `p^{J-1}` in `O`. -/
theorem exists_inv {J : ℕ} {δ : ℤ} (h0 : δ ≠ 0) (hJ : δ.natAbs < K.p ^ J) :
    ∃ c ∈ K.O, c * δ = K.pw ((J : ℤ) - 1) := by
  obtain ⟨k, u, hu, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.2 h0) K.p
    K.prime.ne_one
  have hu0 : u ≠ 0 := by rintro rfl; exact hu (dvd_zero _)
  have hk : k < J := by
    by_contra hk
    have : K.p ^ J ≤ δ.natAbs := e ▸ (Nat.pow_le_pow_right K.prime.pos (not_lt.1 hk)).trans
      (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hu0))
    omega
  obtain ⟨l, hl⟩ := Int.le.dest (show (k : ℤ) ≤ J - 1 by omega)
  have hinv : (u : F)⁻¹ ∈ K.O := by
    simpa using K.inv_mem u (by exact_mod_cast hu)
  have huF : (u : F) ≠ 0 := K.nat_ne u hu0
  have key : K.pw l * (u : F)⁻¹ * (δ.natAbs : F) = K.pw ((J : ℤ) - 1) := by
    rw [← hl, pw_add, pw_nat, pw_nat, e]; push_cast; field_simp
  have hc := mul_mem (K.pw_mem l) hinv
  rcases Int.natAbs_eq δ with h | h
  · refine ⟨_, hc, ?_⟩
    rw [← key]; congr 1
    conv_lhs => rw [h]
    simp
  · refine ⟨_, neg_mem hc, ?_⟩
    rw [← key]
    conv_lhs => rw [h]
    simp

end Loc

end

end ShellLib.Dc
