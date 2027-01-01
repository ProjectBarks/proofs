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
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Generic reductions modulo a test prime (Section 8) -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace CubicSupply.Gen

open Finset

variable {v : ℕ} [hv : Fact v.Prime]

/-- `hl l = (l + 2 + 1/l)/4`. -/
def hl (l : ZMod v) : ZMod v := (l + 2 + l⁻¹) / 4

theorem char_ne (h4 : v % 4 = 1) : ringChar (ZMod v) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]; omega

theorem four_ne (h4 : v % 4 = 1) : (4 : ZMod v) ≠ 0 := by
  intro h
  have : ((4 : ℕ) : ZMod v) = 0 := by exact_mod_cast h
  have h5 := hv.out.two_le
  have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff _ _).1 this)
  omega

theorem two_ne (h4 : v % 4 = 1) : (2 : ZMod v) ≠ 0 := fun h =>
  four_ne h4 (by linear_combination 2 * h)

theorem hl_inv (l : ZMod v) : hl l⁻¹ = hl l := by unfold hl; rw [inv_inv]; ring

theorem hl_eq_iff (h4 : v % 4 = 1) {l m : ZMod v} (hl0 : l ≠ 0) (hm0 : m ≠ 0) :
    hl l = hl m ↔ l = m ∨ l = m⁻¹ := by
  constructor
  · intro h
    unfold hl at h
    rw [div_left_inj' (four_ne h4)] at h
    have : (l - m) * (l * m - 1) = 0 := by
      have e1 := mul_inv_cancel₀ hl0
      have e2 := mul_inv_cancel₀ hm0
      linear_combination l * m * h - m * e1 + l * e2
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl (sub_eq_zero.1 h)
    · exact Or.inr (eq_inv_of_mul_eq_one_left (sub_eq_zero.1 h))
  · rintro (rfl | rfl)
    exacts [rfl, hl_inv m]

/-- `l` is a unit with `l² ≠ 1`. -/
def Adm (l : ZMod v) : Prop := l ≠ 0 ∧ l ^ 2 ≠ 1

theorem Adm.inv {l : ZMod v} (h : Adm l) : Adm l⁻¹ :=
  ⟨inv_ne_zero h.1, by rw [inv_pow, Ne, inv_eq_one]; exact h.2⟩

theorem Adm.ne_inv {l : ZMod v} (h : Adm l) : l ≠ l⁻¹ := fun e =>
  h.2 (by rw [sq]; nth_rw 2 [e]; exact mul_inv_cancel₀ h.1)

theorem qc_inv (l : ZMod v) : quadraticChar (ZMod v) l⁻¹ = quadraticChar (ZMod v) l := by
  by_cases h : l = 0
  · simp [h]
  have h1 : quadraticChar (ZMod v) l * quadraticChar (ZMod v) l⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ h, map_one]
  rcases quadraticChar_dichotomy h with h2 | h2 <;> rw [h2] at h1 ⊢ <;> linarith

theorem qc_neg_one (h4 : v % 4 = 1) : quadraticChar (ZMod v) (-1) = 1 :=
  (quadraticChar_one_iff_isSquare (neg_ne_zero.2 one_ne_zero)).2
    (ZMod.exists_sq_eq_neg_one_iff.2 (by omega))

/-- The triple `(l₀, l₁, l₂)` is generic. -/
structure GenT (l : Fin 3 → ZMod v) : Prop where
  adm : ∀ i, Adm (l i)
  inj : Function.Injective fun i => hl (l i)
  sq : ∃ i, quadraticChar (ZMod v) (l i) = 1
  nsq : ∃ i, quadraticChar (ZMod v) (l i) = -1

/-- The six eigenvalues are distinct. -/
theorem GenT.distinct (h4 : v % 4 = 1) {l : Fin 3 → ZMod v} (h : GenT l) :
    Function.Injective fun p : Fin 3 × Bool => if p.2 then (l p.1)⁻¹ else l p.1 := by
  have key : ∀ p : Fin 3 × Bool, hl (if p.2 then (l p.1)⁻¹ else l p.1) = hl (l p.1) := by
    rintro ⟨i, _ | _⟩ <;> simp [hl_inv]
  rintro ⟨i, a⟩ ⟨j, b⟩ e
  simp only at e
  obtain rfl : i = j := h.inj (by
    have := congrArg hl e
    rwa [key (i, a), key (j, b)] at this)
  cases a <;> cases b <;> simp at e
  · rfl
  · exact absurd e (h.adm i).ne_inv
  · exact absurd e.symm (h.adm i).ne_inv
  · rfl

theorem one_ne_neg (h4 : v % 4 = 1) : (1 : ZMod v) ≠ -1 := fun h =>
  two_ne h4 (by linear_combination h)

theorem aux_no_neg (h4 : v % 4 = 1) {u : ℕ} (hu : Odd u) (r : ℕ) :
    ∀ (x y : ZMod v) (k : ℕ), x ^ (2 ^ r * u) = 1 → y ^ (2 ^ r * u) = -1 →
      x ^ k = -1 → y ^ k = -1 → False := by
  induction r with
  | zero =>
    intro x y k hx _ hxk _
    have : (x ^ k) ^ u = (x ^ u) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm]
    simp only [pow_zero, one_mul] at hx
    rw [hxk, hx, one_pow, hu.neg_one_pow] at this
    exact one_ne_neg h4 this.symm
  | succ r ih =>
    intro x y k hx hy hxk hyk
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ho
    · refine ih (x ^ 2) (y ^ 2) m ?_ ?_ ?_ ?_
      · rw [← pow_mul, ← hx]; ring_nf
      · rw [← pow_mul, ← hy]; ring_nf
      · rw [← pow_mul, two_mul, hxk]
      · rw [← pow_mul, two_mul, hyk]
    · have : (y ^ k) ^ (2 ^ (r + 1) * u) = (y ^ (2 ^ (r + 1) * u)) ^ k := by
        rw [← pow_mul, ← pow_mul, mul_comm]
      have he : Even (2 ^ (r + 1) * u) := (Nat.even_pow.2 ⟨even_two, by omega⟩).mul_right _
      rw [hyk, hy, ho.neg_one_pow, he.neg_one_pow] at this
      exact one_ne_neg h4 this

/-- No power is `-1`. -/
theorem GenT.no_neg (h4 : v % 4 = 1) {l : Fin 3 → ZMod v} (h : GenT l) (k : ℕ) :
    ¬ ∀ i, l i ^ k = -1 := by
  intro hk
  obtain ⟨i, hi⟩ := h.sq
  obtain ⟨j, hj⟩ := h.nsq
  have ei := (quadraticChar_one_iff_isSquare (h.adm i).1).1 hi
  have ej := quadraticChar_neg_one_iff_not_isSquare.1 hj
  rw [ZMod.euler_criterion v (h.adm i).1] at ei
  rw [ZMod.euler_criterion v (h.adm j).1] at ej
  have hf : (l j ^ (v / 2)) ^ 2 = 1 := by
    rw [← pow_mul, show v / 2 * 2 = v - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one (h.adm j).1
  replace ej := (sq_eq_one_iff.1 hf).resolve_left ej
  obtain ⟨r, u, hu, hru⟩ := Nat.exists_eq_two_pow_mul_odd (n := v / 2) (by
    have := hv.out.two_le; omega)
  rw [hru] at ei ej
  exact aux_no_neg h4 hu r _ _ k ei ej (hk i) (hk j)

end CubicSupply.Gen
end
