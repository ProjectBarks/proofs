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
public import DegreeSixKernel.LatticeDecay.Ei.Bd
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # A scaled filtration of the coordinate lattice. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.deprecated false

namespace LatticeDecay.Ei

open LatticeDecay.Ei.BN Module NumberField
open scoped Quaternion

noncomputable section
variable {F A : Type} [Field F] [NumberField F] [DivisionRing A] [Algebra F A] [IsCub F A]
  {m : ℕ}

theorem nsmul_eqA (n : ℕ) (y : A) : n • y = (n : F) • y := (Nat.cast_smul_eq_nsmul F n y).symm

/-- A scale for the filtration. -/
structure Sc (Q : Bd F A m) where
  σ : F
  hσ : σ ≠ 0
  deep : Sm m Q.B σ

namespace Sc
variable {Q : Bd F A m} (S : Sc Q)

theorem σ0 : Sm m 0 S.σ := S.deep.mono (Nat.zero_le _)

/-- The scale of level `t`. -/
def c (t : ℕ) : F := S.σ * (Q.M : F) ^ t

theorem c_ne (t : ℕ) : S.c t ≠ 0 := mul_ne_zero S.hσ (pow_ne_zero _ Q.M_ne')

theorem c_add (t j : ℕ) : S.c (t + j) = S.c t * (Q.M : F) ^ j := by rw [c, c, pow_add, mul_assoc]

theorem c_sm (t : ℕ) : Sm m (Q.B + Q.B * t) (S.c t) := S.deep.mul (Q.sm_M t)

theorem c0 (t : ℕ) : Sm m 0 (S.c t) := (S.c_sm t).mono (Nat.zero_le _)

theorem cB (t : ℕ) : Sm m (8 * Q.b) (S.c t) := (S.c_sm t).mono (Q.le_B.trans (Nat.le_add_right _ _))

/-- Level `t`. -/
def L (t : ℕ) : AddSubgroup A where
  carrier := {x | Co F m 0 ((S.c t)⁻¹ • x)}
  zero_mem' := by change Co F m 0 _; rw [smul_zero]; exact co_zero
  add_mem' hx hy := by change Co F m 0 _ at *; rw [smul_add]; exact Co.add hx hy
  neg_mem' hx := by change Co F m 0 _ at *; rw [smul_neg]; exact Co.neg hx

theorem mem_L {t : ℕ} {x : A} : x ∈ S.L t ↔ Co F m 0 ((S.c t)⁻¹ • x) := Iff.rfl

theorem smul_mem_L {t : ℕ} {x : A} : S.c t • x ∈ S.L t ↔ Co F m 0 x := by
  rw [mem_L, inv_smul_smul₀ (S.c_ne t)]

theorem elim {t : ℕ} {x : A} (h : x ∈ S.L t) : ∃ w, Co F m 0 w ∧ x = S.c t • w :=
  ⟨_, h, (smul_inv_smul₀ (S.c_ne t) x).symm⟩

/-- `d w ∈ L t` when `d / c t` is deep enough. -/
theorem mem_L_of {t b : ℕ} {d : F} {w : A} (hd : Sm m b (d / S.c t))
    (hw : Co F m 0 ((m : F) ^ b • w)) : d • w ∈ S.L t := by
  rw [mem_L, smul_smul, ← div_eq_inv_mul]
  exact co_of_bd (k := 0) Q.hm (by rwa [zero_add]) hw

theorem mem_L_of0 {t : ℕ} {d : F} {w : A} (hd : Sm m 0 (d / S.c t)) (hw : Co F m 0 w) :
    d • w ∈ S.L t := S.mem_L_of hd (by rwa [pow_zero, one_smul])

theorem anti : Antitone S.L := fun a b h x hx ↦ by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨w, hw, rfl⟩ := S.elim hx
  refine S.mem_L_of0 ?_ hw
  rw [c_add, mul_div_cancel_left₀ _ (S.c_ne a)]
  exact (sm_natCast _).pow _

theorem pow_mem_iff {t : ℕ} (j : ℕ) {x : A} : (Q.M : F) ^ j • x ∈ S.L (t + j) ↔ x ∈ S.L t := by
  rw [mem_L, mem_L, smul_smul, c_add, mul_inv,
    inv_mul_cancel_right₀ (pow_ne_zero _ Q.M_ne')]

theorem succ_mem_iff {t : ℕ} {x : A} : (Q.M : F) • x ∈ S.L (t + 1) ↔ x ∈ S.L t := by
  simpa using S.pow_mem_iff (t := t) 1

/-- An element of the next level, up to a bounded loss. -/
theorem loss_mem {t : ℕ} {w : A} (hw : Bc F m (8 * Q.b) w) : S.c (t + 1) • w ∈ S.L t :=
  S.mem_L_of (b := 8 * Q.b) (by
    rw [c_add, pow_one, mul_div_cancel_left₀ _ (S.c_ne t)]; exact Q.sm_M1) hw

/-- A quadratic term stays in the level. -/
theorem sq_mem0 {t : ℕ} {w : A} (hw : Bc F m (8 * Q.b) w) : (S.c t * S.c t) • w ∈ S.L t :=
  S.mem_L_of (b := 8 * Q.b) (by rw [mul_div_cancel_left₀ _ (S.c_ne t)]; exact S.cB t) hw

/-- A quadratic term. -/
theorem sq_mem {t s : ℕ} (hs : s + 1 ≤ t + t) {w : A} (hw : Bc F m (8 * Q.b) w) :
    (S.c t * S.c t) • w ∈ S.L s := by
  obtain ⟨u, hu⟩ : ∃ u, t + t = u + 1 := ⟨t + t - 1, by omega⟩
  refine S.anti (show s ≤ u by omega) ?_
  have e : S.c t * S.c t = S.c (u + 1) * S.σ := by
    rw [← hu]; simp only [c, pow_add]; ring
  rw [e, mul_smul]
  exact S.loss_mem (hw.smul0 S.σ0)

theorem mul_mem_L {t : ℕ} {x y : A} (hx : x ∈ S.L t) (hy : y ∈ S.L t) : x * y ∈ S.L t := by
  obtain ⟨w, hw, rfl⟩ := S.elim hx
  obtain ⟨w', hw', rfl⟩ := S.elim hy
  rw [smul_mul_smul_comm]
  exact S.sq_mem0 (Bc.mono (Q.mul w w' hw hw') (by omega))

theorem mul_mem_sq {t s : ℕ} (hs : s + 1 ≤ t + t) {x y : A} (hx : x ∈ S.L t) (hy : y ∈ S.L t) :
    x * y ∈ S.L s := by
  obtain ⟨w, hw, rfl⟩ := S.elim hx
  obtain ⟨w', hw', rfl⟩ := S.elim hy
  rw [smul_mul_smul_comm]
  exact S.sq_mem hs (Bc.mono (Q.mul w w' hw hw') (by omega))

theorem inv_mem_L {t : ℕ} {x : A} (hx : x ∈ S.L t) (h : nr F (x + 1) = 1) :
    (x + 1)⁻¹ - 1 ∈ S.L t := by
  rw [inv_sub_one_eq h]
  refine add_mem (neg_mem hx) ?_
  obtain ⟨w, hw, rfl⟩ := S.elim hx
  refine sub_mem (sub_mem ?_ ?_) ?_
  · rw [smul_mul_smul_comm]
    exact S.sq_mem0 (Bc.mono (Q.mul w w hw hw) (by omega))
  · rw [show tr F (S.c t • w) • S.c t • w = (S.c t * S.c t) • tr F w • w by
      rw [map_smul, smul_eq_mul, smul_smul, smul_smul]; congr 1; ring]
    exact S.sq_mem0 (Bc.mono (hw.mul_bd (Q.trb w hw)) (by omega))
  · rw [show nr F (S.c t • w) • (1 : A) = (S.c t * S.c t) • S.c t • nr F w • 1 by
      rw [nr_smul, smul_smul, smul_smul]; congr 1; ring]
    exact S.sq_mem0 ((Bc.smul (Q.quad hw).2 (Q.one : Bc F m Q.b _)).mono (by omega) |>.smul0
      (S.c0 t))

theorem pj_mem {t s : ℕ} (hs : s + 1 ≤ t + t) {x : A} (hx : x ∈ S.L t)
    (h : nr F (x + 1) = 1) : x - pj F x ∈ S.L s := by
  obtain ⟨w, hw, rfl⟩ := S.elim hx
  obtain ⟨τ, hτ, e⟩ := Q.tr_sq (S.c0 t) hw h
  rw [sub_pj, e, mul_left_comm, mul_smul]
  exact S.sq_mem hs ((Bc.smul (Bn.mul (Q.third : Bn m Q.b _) hτ) (Q.one : Bc F m Q.b _)).mono
    (by omega))

theorem co_of_mem {t : ℕ} {x : A} (hx : x ∈ S.L t) : Co F m t x := by
  obtain ⟨w, hw, rfl⟩ := S.elim hx
  have : 1 ≤ Q.B := Nat.le_add_left _ _
  exact Co.smul ((S.c_sm t).mono (j := t) (by nlinarith)) hw

end Sc

end

end LatticeDecay.Ei
end
