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

import all FunctionFieldKernel.ClassField.Exposed

public import FunctionFieldKernel.ClassField.Idl

/-! Combinatorics of the transfer between two commuting cyclic actions. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace ClassField

open TauCeti Filter
open scoped Topology

noncomputable section

/-! ### Cyclic products -/

section Cyc
variable {G H : Type} [CommGroup G] [CommGroup H] (s : G →* G)

/-- `∏_{i<n} s^i x`. -/
def cn (n : ℕ) : G →* G := normMap s n

theorem cn_apply (n : ℕ) (x : G) : cn s n x = ∏ i ∈ Finset.range n, s^[i] x := normMap_apply s n x

theorem cn_zero (x : G) : cn s 0 x = 1 := by simp [cn_apply]

theorem cn_one (x : G) : cn s 1 x = x := by simp [cn_apply]

theorem cn_succ (n : ℕ) (x : G) : cn s (n + 1) x = cn s n x * s^[n] x := by
  rw [cn_apply, cn_apply, Finset.prod_range_succ]

theorem cn_succ' (n : ℕ) (x : G) : cn s (n + 1) x = x * s (cn s n x) := by
  rw [cn_apply, cn_apply, Finset.prod_range_succ', map_prod, mul_comm]
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]

theorem cn_add (n k : ℕ) (x : G) : cn s (n + k) x = cn s n x * s^[n] (cn s k x) := by
  induction k with
  | zero => simp [cn_zero]
  | succ k ih => rw [← add_assoc, cn_succ, cn_succ, ih, iterate_map_mul, mul_assoc,
      Function.iterate_add_apply]

theorem cn_diff (n : ℕ) (x : G) : s (cn s n x) / cn s n x = s^[n] x / x := by
  rw [div_eq_div_iff_mul_eq_mul, mul_comm (s _), ← cn_succ', cn_succ, mul_comm]

theorem cn_diff' (n : ℕ) (x : G) : cn s n (s x / x) = s^[n] x / x := by
  rw [map_div, ← cn_diff]
  congr 1
  rw [cn_apply, cn_apply, map_prod]
  exact Finset.prod_congr rfl fun i _ => by
    rw [← Function.iterate_succ_apply s, Function.iterate_succ_apply']

/-- The `k`-th iterate as a homomorphism. -/
def it (k : ℕ) : G →* G where
  toFun := s^[k]
  map_one' := iterate_map_one s k
  map_mul' := iterate_map_mul s k

theorem it_apply (k : ℕ) (x : G) : it s k x = s^[k] x := rfl

theorem cn_mul (g f : ℕ) (x : G) : cn (it s g) f (cn s g x) = cn s (g * f) x := by
  induction f with
  | zero => simp [cn_zero]
  | succ f ih =>
    rw [cn_succ, ih, Nat.mul_succ, cn_add]
    congr 1
    change (s^[g])^[f] _ = _
    rw [← Function.iterate_mul]

theorem map_cn (φ : G →* H) (t : H →* H) (h : ∀ x, φ (s x) = t (φ x)) (n : ℕ) (x : G) :
    φ (cn s n x) = cn t n (φ x) := by
  induction n with
  | zero => simp [cn_zero]
  | succ n ih => rw [cn_succ', cn_succ', map_mul, h, ih]

theorem cn_fixed {x : G} (h : s x = x) (n : ℕ) : cn s n x = x ^ n := by
  induction n with
  | zero => simp [cn_zero]
  | succ n ih => rw [cn_succ, ih, Function.iterate_fixed h, pow_succ]

theorem apply_cn {n : ℕ} {x : G} (h : s^[n] x = x) : s (cn s n x) = cn s n x := by
  have := cn_diff s n x
  rwa [h, div_self', div_eq_one] at this

theorem cn_apply_self {n : ℕ} {x : G} (h : s^[n] x = x) : cn s n (s x) = cn s n x := by
  have := cn_diff' s n x
  rwa [h, div_self', map_div, div_eq_one] at this

theorem cn_iter {n : ℕ} {x : G} (h : s^[n] x = x) (k : ℕ) : cn s n (s^[k] x) = cn s n x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', cn_apply_self, ih]
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, h]

end Cyc

/-! ### Hilbert 90 for an automorphism -/

section H90
variable {E : Type} [Field E]

/-- The action of a ring automorphism on units. -/
def au (s : E ≃+* E) : Eˣ →* Eˣ := Units.map (s : E →* E)

@[simp] theorem coe_au (s : E ≃+* E) (x : Eˣ) : (au s x : E) = s x := rfl

theorem au_pow (s : E ≃+* E) (i : ℕ) (x : Eˣ) : (au s)^[i] x = au (s ^ i) x := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', ih, pow_succ']; rfl

theorem au_pow_self {s : E ≃+* E} {n : ℕ} (h : s ^ n = 1) (x : Eˣ) : (au s)^[n] x = x := by
  rw [au_pow, h]; rfl

/-- Hilbert's Theorem 90. -/
theorem h90 (s : E ≃+* E) {n : ℕ} (hn : 0 < n) (hs : orderOf s = n) (x : Eˣ)
    (hx : cn (au s) n x = 1) : ∃ z : Eˣ, au s z / z = x := by
  classical
  have hli : LinearIndependent E fun i : Fin n => ((s ^ (i : ℕ) : E ≃+* E) : E → E) :=
    (linearIndependent_monoidHom E E).comp (fun i : Fin n => ((s ^ (i : ℕ) : E ≃+* E) : E →* E))
      fun i j h => Fin.ext (pow_injOn_Iio_orderOf (x := s) (by rw [hs]; exact i.2)
        (by rw [hs]; exact j.2) (RingEquiv.ext fun y => DFunLike.congr_fun h y))
  obtain ⟨t, ht⟩ : ∃ t : E, ∑ i ∈ Finset.range n, (cn (au s) i x : E) * (s ^ i) t ≠ 0 := by
    by_contra! h
    refine (cn (au s) 0 x).ne_zero (Fintype.linearIndependent_iff.1 hli
      (fun i => cn (au s) i x) (funext fun t => ?_) ⟨0, hn⟩)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [Fin.sum_univ_eq_sum_range (fun i => (cn (au s) i x : E) * (s ^ i) t)]
    exact h t
  set z := ∑ i ∈ Finset.range n, (cn (au s) i x : E) * (s ^ i) t with hz
  have hper : s ^ n = 1 := hs ▸ pow_orderOf_eq_one s
  have key : (x : E) * s z = z := by
    have e : (x : E) * s z = ∑ i ∈ Finset.range n, (cn (au s) (i + 1) x : E) * (s ^ (i + 1)) t := by
      rw [hz, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [cn_succ', Units.val_mul, coe_au, map_mul, mul_assoc, pow_succ']; rfl
    have e2 := Finset.sum_range_succ (fun i => (cn (au s) i x : E) * (s ^ i) t) n
    rw [Finset.sum_range_succ', hx, hper, cn_zero, pow_zero] at e2
    rw [e]; exact add_right_cancel e2
  refine ⟨(Units.mk0 z ht)⁻¹, Units.ext ?_⟩
  rw [Units.val_div_eq_div_val, coe_au, Units.val_inv_eq_inv_val, Units.val_mk0, map_inv₀,
    div_inv_eq_mul, inv_mul_eq_iff_eq_mul₀ ((map_ne_zero s).2 ht), mul_comm, key]

end H90

/-! ### The potential on the grid -/

/-- If `σ^α τ^β` preserves the orders, then `l m ∣ m α A + l β B`. -/
theorem grid_dvd (V U : ℕ → ℕ → ℤ) (l m α β : ℕ) (A B : ℤ)
    (h : ∀ i j, V i (j + 1) - V i j = U (i + 1) j - U i j)
    (hA : ∀ i j, ∑ k ∈ Finset.range l, V (i + k) j = A)
    (hB : ∀ i j, ∑ k ∈ Finset.range m, U i (j + k) = B)
    (hV : ∀ i j, V (i + α) (j + β) = V i j) (hU : ∀ i j, U (i + α) (j + β) = U i j) :
    (l * m : ℤ) ∣ m * α * A + l * β * B := by
  let Φ : ℕ → ℕ → ℤ := fun i j => ∑ k ∈ Finset.range i, V k 0 + ∑ k ∈ Finset.range j, U i k
  have hU' : ∀ i j, Φ i (j + 1) = Φ i j + U i j := fun i j => by
    simp only [Φ, Finset.sum_range_succ, add_assoc]
  have hV' : ∀ i j, Φ (i + 1) j = Φ i j + V i j := fun i j => by
    induction j with
    | zero => simp [Φ, Finset.sum_range_succ]
    | succ j ih => rw [hU', hU', ih]; linarith [h i j]
  have hA' : ∀ i j, Φ (i + l) j = Φ i j + A := fun i j => by
    rw [← hA i j]
    clear hA
    induction l with
    | zero => simp
    | succ l ih => rw [← add_assoc, hV', ih, Finset.sum_range_succ, add_assoc]
  have hB' : ∀ i j, Φ i (j + m) = Φ i j + B := fun i j => by
    rw [← hB i j]
    clear hB
    induction m with
    | zero => simp
    | succ m ih => rw [← add_assoc, hU', ih, Finset.sum_range_succ, add_assoc]
  have hAk : ∀ k i j, Φ (i + l * k) j = Φ i j + k * A := fun k i j => by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, ← add_assoc, hA', ih]; push_cast; ring
  have hBk : ∀ k i j, Φ i (j + m * k) = Φ i j + k * B := fun k i j => by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, ← add_assoc, hB', ih]; push_cast; ring
  have hc : ∀ i j, Φ (i + α) (j + β) - Φ i j = Φ α β - Φ 0 0 := fun i j => by
    induction i generalizing j with
    | zero =>
      induction j with
      | zero => simp
      | succ j ih => rw [Nat.succ_add, hU', hU', hU]; linarith
    | succ i ih => rw [Nat.succ_add, hV', hV', hV]; linarith [ih j]
  have hck : ∀ k : ℕ, Φ (α * k) (β * k) - Φ 0 0 = k * (Φ α β - Φ 0 0) := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, Nat.mul_succ]; push_cast; linarith [hc (α * k) (β * k)]
  refine ⟨Φ α β - Φ 0 0, ?_⟩
  have h1 := hck (l * m)
  have h2 := hAk (m * α) 0 (m * (l * β))
  have h3 := hBk (l * β) 0 0
  rw [zero_add] at h2 h3
  rw [show α * (l * m) = l * (m * α) by ring, show β * (l * m) = m * (l * β) by ring, h2, h3] at h1
  push_cast at h1
  linarith

end

end ClassField
