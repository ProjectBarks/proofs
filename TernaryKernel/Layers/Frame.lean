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

public import TernaryKernel.Layers.AdSys
public import TernaryKernel.Layers.Swap

/-!
# Changes of frame at an admissible place
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace LayerLib

open TernaryKernel CoreLib Matrix

noncomputable section

variable {Z : Setup} {v : Place}

theorem adm_ne_two (h : Z.Adm v) : v.prime ≠ 2 := fun e => h.1.2 (by
  rw [e, Setup.bad, mul_assoc, mul_assoc]; exact dvd_mul_right _ _)

theorem half_mem (h : v.prime ≠ 2) : (2 : Kv v)⁻¹ ∈ Ov v := by
  have : ¬ v.prime ∣ 2 := fun hd => h ((Nat.prime_dvd_prime_iff_eq (prime_prime v)
    Nat.prime_two).1 hd)
  simpa using inv_natCast_mem_Ov this

/-- The fixed frame carrying `sw` to `diag(1, -1, -1)`. -/
def frm (v : Place) : G3 v :=
  ⟨!![0, 1, 1; (2 : Kv v)⁻¹, 0, 0; 0, 1, -1], by
    have : CharZero (Kv v) := charZero_of_injective_algebraMap (algebraMap ℚ (Kv v)).injective
    simp [det_fin_three]; norm_num⟩

theorem frm_mem (h : v.prime ≠ 2) : frm v ∈ Cg v 0 := mem_Cg0.2 fun i j => by
  fin_cases i <;> fin_cases j <;> simp [frm, mat, half_mem h]

theorem frm_mul_sw : mat (frm v) * mat (sw : G3 v) = halfTurn * mat (frm v) := by
  change !![0, 1, 1; (2 : Kv v)⁻¹, 0, 0; 0, 1, -1] * !![-1, 0, 0; 0, 0, 1; 0, 1, 0] =
    diagonal ![1, -1, -1] * !![0, 1, 1; (2 : Kv v)⁻¹, 0, 0; 0, 1, -1]
  rw [Matrix.mul_fin_three]
  refine Matrix.ext fun i j => ?_
  rw [diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp

theorem mat_e_c (M : MatModel Z v) (hv : v ≠ Z.p) : mat (M.e (Z.toLoc v Z.c)) = halfTurn := by
  have e : mat (M.e (Z.toLoc v Z.c)) = ((halfTurn : M3 Z.K).map (Z.loc v)).map
      (evQ (RingHom.id _) M.r) := by
    refine Matrix.ext fun i j => (M.e_eq _ i j).trans ?_
    rw [lval_toLoc hv, Z.c_eq]; rfl
  rw [e]
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [halfTurn, evQ, Setup.loc, mapQ, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

theorem frm_conj (M : MatModel Z v) (hv : v ≠ Z.p) :
    (frm v)⁻¹ * M.e (Z.toLoc v Z.c) * frm v = sw := by
  rw [mul_assoc, inv_mul_eq_iff_eq_mul]
  apply sl_ext
  rw [mat_mul, mat_mul, frm_mul_sw, mat_e_c M hv]

/-- The change from the frame of `Datum.Good` to the model coordinates. -/
def rev3 {R : Type*} [CommRing R] : SL3 R :=
  ⟨!![0, 0, -1; 0, -1, 0; -1, 0, 0], by simp [det_fin_three]⟩

theorem mat_rev3 {R : Type*} [CommRing R] : mat (rev3 : SL3 R) = !![0, 0, -1; 0, -1, 0; -1, 0, 0] :=
  rfl

theorem rev3_mem : (rev3 : G3 v) ∈ Cg v 0 := mem_Cg0.2 fun i j => by
  rw [mat_rev3]; fin_cases i <;> fin_cases j <;> simp

theorem rev3_sw {R : Type} [CommRing R] {g : SL3 R} (h : mat g = swapMat) :
    rev3⁻¹ * g * rev3 = sw := by
  rw [mul_assoc, inv_mul_eq_iff_eq_mul]
  apply sl_ext
  rw [mat_mul, mat_mul, h, mat_rev3, mat_sw, swapMat, Matrix.mul_fin_three, Matrix.mul_fin_three]
  simp

theorem rev3_diag {g : G3 v} {a b c : Kv v} (h : IsDiag g ![a, b, c]) :
    IsDiag (rev3⁻¹ * g * rev3) ![c, b, a] := by
  have hd := isDiag_det h
  have hd' : (![c, b, a] : Fin 3 → Kv v) 0 * (![c, b, a] : Fin 3 → Kv v) 1 *
      (![c, b, a] : Fin 3 → Kv v) 2 = 1 := by
    simp at hd ⊢; linear_combination hd
  have : rev3⁻¹ * g * rev3 = dg _ hd' := by
    rw [mul_assoc, inv_mul_eq_iff_eq_mul]
    apply sl_ext
    rw [mat_mul, mat_mul, show mat g = diagonal _ from h, mat_rev3]
    change diagonal _ * _ = _ * diagonal _
    ext i j
    rw [mul_diagonal, diagonal_mul]
    fin_cases i <;> fin_cases j <;> simp
  rw [this]; rfl

theorem dp_r_inv {k : ℕ} (t : Tor v) : Dp v k (t.r.1 - 1) ↔ Dp v k ((t⁻¹).r.1 - 1) := by
  have key : ∀ t : Tor v, Dp v k (t.r.1 - 1) → Dp v k ((t⁻¹).r.1 - 1) := fun t h => by
    have e : (t⁻¹).r.1 * t.r.1 = 1 := congrArg Prod.fst t.r_inv_mul
    convert (h.mul_left (t⁻¹).r_mem.1.mem).neg using 1
    linear_combination e
  exact ⟨key t, fun h => by simpa using key _ h⟩

theorem ent_mk' {g : G3 v} {d : Fin 3 → Kv v} (h : IsDiag g d) (hg : g ∈ Cg v 0) :
    (Tor.mk' h hg).ent = d := rfl

/-- A good pair in model coordinates. -/
theorem gpair_of {k m : ℕ} (hv : v.prime ≠ 2) (hk : 1 ≤ k) {g g' : G3 v} {l a b : Kv v}
    (ht : IsDiag g ![1, l⁻¹, l]) (hs : IsDiag g' ![b, a, a]) (hg : g ∈ Cg v 0)
    (hg' : g' ∈ Cg v 0) (h1 : Dp v k (l - 1)) (h2 : ¬ Dp v (k + 1) (l - 1))
    (h3 : Dp v 1 (a / b - 1)) (h4 : ¬ Dp v m (a / b - 1)) :
    GPair k m (Tor.mk' ht hg) (Tor.mk' hs hg') := by
  have e1 : (Tor.mk' ht hg).r.1 = l := by
    change (1 : Kv v) / l⁻¹ = l; rw [one_div, inv_inv]
  have e2 : ((Tor.mk' hs hg')⁻¹).r.1 = a / b := by
    simp only [Tor.r, rt, Tor.ent_inv, inv_div_inv]; rfl
  refine ⟨hv, hk, rfl, by rwa [e1], by rwa [e1], rfl, ?_, ?_⟩
  · rw [dp_r_inv, e2]; exact h3
  · rw [dp_r_inv, e2]; exact h4

end

end LayerLib
