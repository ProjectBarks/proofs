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

public import TernaryKernel.Layers.Torus

/-!
# The half-turn in the model coordinates

In the coordinates where the unipotent group `un x` is the first row, the half-turn `c` is
`[[-1, 0, 0], [0, 0, 1], [0, 1, 0]]` and sends `x` to `(-x₂, -x₁)`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace LayerLib

open TernaryKernel Matrix

noncomputable section

section Ring

variable {R : Type*} [CommRing R]

/-- The half-turn. -/
def sw : SL3 R := ⟨!![-1, 0, 0; 0, 0, 1; 0, 1, 0], by simp [det_fin_three]⟩

@[simp] theorem mat_sw : mat (sw : SL3 R) = !![-1, 0, 0; 0, 0, 1; 0, 1, 0] := rfl

theorem sw_mul_sw : (sw : SL3 R) * sw = 1 := by
  apply sl_ext
  rw [mat_mul, mat_sw, Matrix.mul_fin_three]
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp] theorem sw_inv : (sw : SL3 R)⁻¹ = sw := inv_eq_of_mul_eq_one_right sw_mul_sw

/-- The action of the half-turn on the unipotent group. -/
def swp (x : R × R) : R × R := (-x.2, -x.1)

@[simp] theorem swp_swp (x : R × R) : swp (swp x) = x := by simp [swp]

theorem swp_sub (x y : R × R) : swp (x - y) = swp x - swp y := by
  ext <;> simp [swp] <;> ring

theorem swp_add (x y : R × R) : swp (x + y) = swp x + swp y := by
  ext <;> simp [swp] <;> ring

theorem sw_mul_un (x : R × R) : sw * un x = un (swp x) * sw := by
  apply sl_ext
  simp [swp, Matrix.mul_fin_three]

theorem un_mul_sw (x : R × R) : un x * sw = sw * un (swp x) := by rw [sw_mul_un, swp_swp]

theorem sw_mul_dg (d d' : Fin 3 → R) (h : d 0 * d 1 * d 2 = 1) (h' : d' 0 * d' 1 * d' 2 = 1)
    (h0 : d' 0 = d 0) (h1 : d' 1 = d 2) (h2 : d' 2 = d 1) :
    sw * dg d h = dg d' h' * sw := by
  apply sl_ext
  change mat sw * diagonal d = diagonal d' * mat sw
  rw [mat_sw]
  ext i j
  rw [mul_diagonal, diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [h0, h1, h2]

end Ring

variable {v : Place}

theorem sw_mem_Cg0 : (sw : G3 v) ∈ Cg v 0 := mem_Cg0.2 fun i j => by
  fin_cases i <;> fin_cases j <;> simp

theorem Dp2.swp {n : ℕ} {x : Kv v × Kv v} (h : Dp2 n x) : Dp2 n (swp x) := ⟨h.2.neg, h.1.neg⟩

theorem swp_sc (c x : Kv v × Kv v) : swp (sc c x) = sc (c.2, c.1) (swp x) := by
  ext <;> simp [swp, sc]

theorem swp_sc' (c x : Kv v × Kv v) : sc c (swp x) = sc (sc c (-1, -1)) (x.2, x.1) := by
  ext <;> simp [swp, sc]

theorem sw_commute_bb (e : ℕ) : Commute (sw : G3 v) (bb v e) :=
  sw_mul_dg _ _ (bbd_det e) (bbd_det e) rfl rfl rfl

/-- Conjugation of a torus element by the half-turn. -/
def Tor.sw (t : Tor v) : Tor v :=
  ⟨![t.1 0, t.1 2, t.1 1], show t.1 0 * t.1 2 * t.1 1 = 1 by rw [mul_right_comm]; exact t.det⟩

theorem sw_mul_emb (t : Tor v) : sw * Tor.emb v t = Tor.emb v t.sw * sw :=
  sw_mul_dg _ _ t.ent_det t.sw.ent_det rfl rfl rfl

theorem Tor.sw_mem {n : ℕ} {t : Tor v} (h : Tor.emb v t ∈ Cg v n) : Tor.emb v t.sw ∈ Cg v n := by
  have := conj_mem_Cg sw_mem_Cg0 h
  rwa [sw_mul_emb, mul_inv_cancel_right] at this

theorem liftX_swap {n : ℕ} (x : Xi v.prime n) : Dp2 n (swp (liftX x) - liftX (swap (-1) x)) := by
  constructor
  · rw [Prod.fst_sub, ← red_eq_iff (liftX_mem x).swp.1.mem (liftX_mem _).1.mem]
    change red v n (-((x.2 : ZMod (v.prime ^ n)).val : Kv v)) = red v n _
    rw [red_neg (natCast_mem _ _), red_val, liftX, red_val]; simp [swap]
  · rw [Prod.snd_sub, ← red_eq_iff (liftX_mem x).swp.2.mem (liftX_mem _).2.mem]
    change red v n (-((x.1 : ZMod (v.prime ^ n)).val : Kv v)) = red v n _
    rw [red_neg (natCast_mem _ _), red_val, liftX, red_val]; simp [swap]

end

end LayerLib
