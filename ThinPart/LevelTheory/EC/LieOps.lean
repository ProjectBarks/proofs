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

public import ThinPart.LevelTheory.EC.ExpCalc

@[expose] public section

set_option linter.all false

/-!
# Group operations in logarithmic coordinates

`lmul K x y` is the truncated Baker–Campbell–Hausdorff product and `lad K z x` the truncated
adjoint action. Both stay inside every Lie subalgebra containing their arguments, and the
first-order estimates hold without restriction on the depths.
-/

namespace LevelTheory.EC

open Finset Ser

noncomputable section

section Defs
variable {A : Type*} [Ring A] [Algebra ℚ A]

/-- The truncated Baker–Campbell–Hausdorff product. -/
def lmul (K : ℕ) (x y : A) : A := ev (lg (ex (Ser.mono 1 x : Ser K A) * ex (Ser.mono 1 y)))

/-- The truncated adjoint action `exp (ad z) x`. -/
def lad (K : ℕ) (z x : A) : A := ev (conj (-(Ser.mono 1 z : Ser K A)) (Ser.mono 1 x))

variable {L : Submodule ℚ A} (hL : ∀ x ∈ L, ∀ y ∈ L, x * y - y * x ∈ L) {x y : A}
include hL

theorem lmul_mem_lie (K : ℕ) (hx : x ∈ L) (hy : y ∈ L) : lmul K x y ∈ L :=
  L.sum_mem (t := range K) fun n _ => inL_lg_ex_mul_ex hL (ord_mono x) (ord_mono y) (InL.mono' 1 hx)
    (InL.mono' 1 hy) n

theorem lad_mem_lie (K : ℕ) (hx : x ∈ L) (hy : y ∈ L) : lad K x y ∈ L :=
  L.sum_mem (t := range K) fun n _ => inL_conj hL (InL.mono' 1 hx).neg (InL.mono' 1 hy) n

end Defs

theorem texp_zero {A : Type*} [Ring A] [Algebra ℚ A] (K : ℕ) : texp K (0 : A) = 1 := by
  simp [texp_eq]

namespace Filt
variable {A : Type*} [Ring A] [Algebra ℚ A] {V : Filt A} {K : ℕ} {a b j : ℤ} {x y g h : A}

theorem mem0 (hg : g - 1 ∈ V.F 0) : g ∈ V.F 0 := by simpa using add_mem hg V.one_mem

theorem texp_mem0 (hx : x ∈ V.F 2) : texp K x ∈ V.F 0 :=
  mem0 (V.le (texp_sub_one_mem (by omega) hx) (by omega))

/-- Congruence modulo `F j` is compatible with products of integral elements. -/
theorem mul_congr {g' h' : A} (hg : g ∈ V.F 0) (hh : h' ∈ V.F 0)
    (h1 : g - g' ∈ V.F j) (h2 : h - h' ∈ V.F j) : g * h - g' * h' ∈ V.F j := by
  have : g * h - g' * h' = g * (h - h') + (g - g') * h' := by noncomm_ring
  rw [this]
  exact add_mem (V.mul' hg h2 (by omega)) (V.mul' h1 hh (by omega))

theorem lmul_sub (hK : 2 ≤ K) (ha : 2 ≤ a) (hb : 2 ≤ b) (hx : x ∈ V.F a) (hy : y ∈ V.F b) :
    lmul K x y - (x + y) ∈ V.F (a + b - 2) := by
  have h2 := ev_mem' (G_lg_mul (by omega) (by omega) (lift_mem (K := K) hx) (lift_mem hy))
    (j := a + b - 2) (by push_cast; omega)
  rwa [ev_sub, ev_add, ev_mono (by omega), ev_mono (by omega)] at h2

theorem lmul_mem (hK : 2 ≤ K) (ha : 2 ≤ a) (hx : x ∈ V.F a) (hy : y ∈ V.F a) :
    lmul K x y ∈ V.F a := by
  simpa using add_mem (V.le (lmul_sub hK ha ha hx hy) (j := a) (by omega)) (add_mem hx hy)

theorem texp_lmul (hK : 2 ≤ K) (hx : x ∈ V.F 2) (hy : y ∈ V.F 2) :
    texp K (lmul K x y) - texp K x * texp K y ∈ V.F K := by
  have hG := G_mul_sub_one le_rfl (G_ex_sub_one le_rfl (lift_mem0 (K := K) le_rfl hx))
    (G_ex_sub_one le_rfl (lift_mem0 le_rfl hy))
  have h1 := rel_texp (by omega) (G_lg le_rfl hG)
    (V.le (lmul_mem hK le_rfl hx hy) (by omega)) (by rw [lmul, sub_self]; exact zero_mem _)
  rw [ex_lg hG.1] at h1
  exact h1.diff ((rel_lift hK le_rfl hx).mul (rel_lift hK le_rfl hy))

theorem lad_sub (hK : 2 ≤ K) (ha : 2 ≤ a) (hx : x ∈ V.F a) (hy : y ∈ V.F b) :
    lad K x y - y ∈ V.F (a + b - 2) := by
  have h2 := ev_mem' (G_conj_sub (by omega) (neg_mem (lift_mem (K := K) hx)) (lift_mem hy))
    (j := a + b - 2) (by push_cast; omega)
  rwa [ev_sub, ev_mono (by omega)] at h2

theorem lad_mem (hK : 2 ≤ K) (ha : 2 ≤ a) (hx : x ∈ V.F a) (hy : y ∈ V.F b) :
    lad K x y ∈ V.F b := by
  simpa using add_mem (V.le (lad_sub hK ha hx hy) (j := b) (by omega)) hy

theorem lad_rem (hK : 3 ≤ K) (ha : 2 ≤ a) (hx : x ∈ V.F a) (hy : y ∈ V.F b) :
    lad K x y - y - (x * y - y * x) ∈ V.F (a + a + b - 4) := by
  have h2 := ev_mem' (G_conj_rem (by omega) (neg_mem (lift_mem (K := K) hx)) (lift_mem hy))
    (j := a + a + b - 4) (by push_cast; omega)
  rw [show (Ser.mono 1 y : Ser K A) * -Ser.mono 1 x - -Ser.mono 1 x * Ser.mono 1 y =
    Ser.mono 1 x * Ser.mono 1 y - Ser.mono 1 y * Ser.mono 1 x by noncomm_ring] at h2
  rwa [ev_sub, ev_sub, ev_sub, ev_mono (by omega), ev_mono_mul hK, ev_mono_mul hK] at h2

theorem texp_lad (hK : 2 ≤ K) (hx : x ∈ V.F 2) (hy : y ∈ V.F 2) :
    texp K (lad K x y) - texp K x * texp K y * texp K (-x) ∈ V.F K := by
  have hu := lift_mem0 (K := K) le_rfl hx
  have hw := lift_mem0 (K := K) le_rfl hy
  have h1 := rel_texp (by omega) (G_conj le_rfl (neg_mem hu) hw)
    (V.le (lad_mem hK le_rfl hx hy) (by omega)) (by rw [lad, sub_self]; exact zero_mem _)
  rw [ex_conj hu.1.neg hw.1, neg_neg] at h1
  have h2 := ((rel_lift hK le_rfl hx).mul (rel_lift hK le_rfl hy)).mul
    (rel_lift hK le_rfl (neg_mem hx))
  rw [mono_neg] at h2
  exact h1.diff h2

/-- Equivariance of the exponential under intertwining. -/
theorem texp_intertwine (hx : x ∈ V.F 2) (hy : y ∈ V.F 2) (hxy : g * x - y * g ∈ V.F j) :
    g * texp K x - texp K y * g ∈ V.F j := by
  have key : ∀ i : ℕ, g * x ^ (i + 1) - y ^ (i + 1) * g ∈ V.F (j + 2 * i) := by
    intro i
    induction i with
    | zero => simpa using hxy
    | succ i ih =>
      have : g * x ^ (i + 1 + 1) - y ^ (i + 1 + 1) * g =
          (g * x ^ (i + 1) - y ^ (i + 1) * g) * x + y ^ (i + 1) * (g * x - y * g) := by
        rw [pow_succ x (i + 1), pow_succ y (i + 1)]; noncomm_ring
      rw [this]
      exact add_mem (V.mul' ih hx (by push_cast; linarith))
        (V.mul' (V.pow_mem hy (i + 1)) hxy (by push_cast; linarith))
  rw [texp_eq, texp_eq, mul_add, add_mul, mul_one, one_mul, add_sub_add_left_eq_sub, mul_sum,
    sum_mul, ← sum_sub_distrib]
  refine sum_mem fun i _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
  exact fact_div_mem (V.le (key i) (by omega))

end Filt

end

end LevelTheory.EC
