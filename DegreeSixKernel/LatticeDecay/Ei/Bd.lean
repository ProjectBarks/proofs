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
public import DegreeSixKernel.LatticeDecay.Ei.Lat
public import DegreeSixKernel.LatticeDecay.Ei.Fill
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Uniform bounds for the coordinate lattice. -/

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

/-- A predicate that holds for all large exponents. -/
def Ev (P : ℕ → Prop) : Prop := ∃ b, ∀ c, b ≤ c → P c

theorem Ev.and {P Q : ℕ → Prop} (h : Ev P) (h' : Ev Q) : Ev fun c ↦ P c ∧ Q c :=
  let ⟨b, hb⟩ := h; let ⟨b', hb'⟩ := h'
  ⟨max b b', fun c hc ↦ ⟨hb c (le_of_max_le_left hc), hb' c (le_of_max_le_right hc)⟩⟩

theorem Ev.imp {P Q : ℕ → Prop} (h : Ev P) (h' : ∀ c, P c → Q c) : Ev Q :=
  let ⟨b, hb⟩ := h; ⟨b, fun c hc ↦ h' c (hb c hc)⟩

theorem Ev.all {ι : Type} [Finite ι] {P : ι → ℕ → Prop} (h : ∀ i, Ev (P i)) :
    Ev fun c ↦ ∀ i, P i c := by
  have := Fintype.ofFinite ι
  choose b hb using h
  exact ⟨Finset.univ.sup b, fun c hc i ↦ hb i c ((Finset.le_sup (Finset.mem_univ i)).trans hc)⟩

theorem Ev.ex {P : ℕ → Prop} (h : Ev P) : ∃ c, P c := let ⟨b, hb⟩ := h; ⟨b, hb b le_rfl⟩

variable {m k j b : ℕ}

theorem ev_sm (hm : m ≠ 0) (x : F) : Ev fun b ↦ Sm m 0 ((m : F) ^ b * x) :=
  (exists_sm_mul hm x).imp fun _ h _ hc ↦ BN.bd_mono h hc

theorem ev_co (hm : m ≠ 0) (x : A) : Ev fun b ↦ Co F m 0 ((m : F) ^ b • x) :=
  (exists_co_bd hm x).imp fun _ h _ hc ↦ h.bd_mono hc

theorem ev_end (hm : m ≠ 0) (f : A →ₗ[F] A) :
    Ev fun b ↦ ∀ x, Co F m 0 x → Co F m 0 ((m : F) ^ b • f x) :=
  (exists_bd_end hm f).imp fun _ h _ hc x hx ↦ (h x hx).bd_mono hc

theorem ev_out (hm : m ≠ 0) (f : A →ₗ[F] F) :
    Ev fun b ↦ ∀ x, Co F m 0 x → Sm m 0 ((m : F) ^ b * f x) :=
  (exists_bd_out hm f).imp fun _ h _ hc x hx ↦ BN.bd_mono (h x hx) hc

theorem Co.mul_bd {c : F} {x : A} (hc : Sm m 0 ((m : F) ^ b * c)) (hx : Co F m 0 x) :
    Co F m 0 ((m : F) ^ b • c • x) := by rw [smul_smul]; exact hx.smul0 hc

theorem co_of_bd (hm : m ≠ 0) {c : F} {x : A} (hc : Sm m (k + b) c)
    (hx : Co F m 0 ((m : F) ^ b • x)) : Co F m k (c • x) :=
  shift_in hm (LinearMap.toSpanSingleton F A x) (fun d hd ↦ by
    rw [LinearMap.toSpanSingleton_apply, smul_comm]; exact hx.smul0 hd) hc

theorem sm_of_bd (hm : m ≠ 0) {c x : F} (hc : Sm m (k + b) c)
    (hx : Sm m 0 ((m : F) ^ b * x)) : Sm m k (c * x) := Sm.mul_bd hm hc hx

/-- Uniform bounds for the coordinate lattice. -/
structure Bd (F A : Type) [Field F] [NumberField F] [DivisionRing A] [Algebra F A] [IsCub F A]
    (m : ℕ) where
  hm : m ≠ 0
  b : ℕ
  mul : ∀ x y : A, Co F m 0 x → Co F m 0 y → Co F m 0 ((m : F) ^ b • (x * y))
  one : Co F m 0 ((m : F) ^ b • (1 : A))
  trb : ∀ x : A, Co F m 0 x → Sm m 0 ((m : F) ^ b * tr F x)
  prb : ∀ x : A, Co F m 0 x → Co F m 0 ((m : F) ^ b • prA F x)
  six : Sm m 0 ((m : F) ^ b * (1 / 6))

theorem nonempty_bd (hm : m ≠ 0) : Nonempty (Bd F A m) := by
  have h1 : Ev fun b ↦ ∀ x y : A, Co F m 0 x → Co F m 0 y → Co F m 0 ((m : F) ^ b • (x * y)) :=
    (exists_bd_mul (F := F) (A := A) hm).imp fun _ h _ hc x y hx hy ↦ (h x y hx hy).bd_mono hc
  obtain ⟨b, h1, h2, h3, h4, h5⟩ := (h1.and ((ev_co (F := F) hm (1 : A)).and ((ev_out (A := A) hm (tr F)).and
    ((ev_end (A := A) hm (prLA F)).and (ev_sm hm (1 / 6 : F)))))).ex
  exact ⟨⟨hm, b, h1, h2, h3, h4, h5⟩⟩

variable (F) in
/-- The traceless projection. -/
def pj (x : A) : A := (3 : F)⁻¹ • prA F x

theorem sub_pj (x : A) : x - pj F x = ((3 : F)⁻¹ * tr F x) • (1 : A) := by
  rw [pj, prA, smul_sub, inv_smul_smul₀ three_ne_zero, sub_sub_cancel, smul_smul]

theorem pj_smul (c : F) (x : A) : pj F (c • x) = c • pj F x := by
  rw [pj, pj, ← prLA_apply, map_smul, prLA_apply, smul_comm]

theorem sum_prA (w : A) : ∑ j, co F j w • prA F (ob F A j) = prA F w := by
  conv_rhs => rw [← sum_co (F := F) w]
  simp only [← prLA_apply, map_sum, map_smul]

theorem prA_smul (c : F) (x : A) : prA F (c • x) = c • prA F x := map_smul (prLA F) c x

/-- The inverse of `1 + x` when it has norm one. -/
theorem inv_sub_one_eq {x : A} (h : nr F (x + 1) = 1) :
    (x + 1)⁻¹ - 1 = -x + (x * x - tr F x • x - nr F x • 1) := by
  have h0 : x + 1 ≠ 0 := ne_of_nr (F := F) (by rw [h]; exact one_ne_zero)
  have e := adjA_eq (F := F) h0
  rw [h, one_smul] at e
  rw [nr_add_one] at h
  have hm : mid F (x + 1) = 3 + 2 * tr F x + mid F x := by
    have h2 : (x + 1) ^ 2 = x ^ 2 + (2 : F) • x + 1 := by rw [two_smul]; noncomm_ring
    simp only [mid, h2, map_add, map_smul, tr_one, smul_eq_mul]; ring
  have h3 : ∀ y : A, (3 : F) • y = y + y + y := fun y ↦ by
    rw [show (3 : F) = 2 + 1 by norm_num, add_smul, two_smul, one_smul]
  rw [← e, adjA, hm, map_add, tr_one, show nr F x = -(tr F x + mid F x) by linear_combination h]
  simp only [add_smul, neg_smul, smul_add, two_smul, mul_smul, h3, sq]
  noncomm_ring

/-- `x` has denominator at most `m^b`. -/
def Bn (m b : ℕ) (x : F) : Prop := Sm m 0 ((m : F) ^ b * x)

theorem Bn.mul {i : ℕ} {x y : F} (hx : Bn m i x) (hy : Bn m j y) : Bn m (i + j) (x * y) := by
  have := Sm.mul hx hy
  unfold Bn; convert this using 1; ring
theorem Bn.add {x y : F} (hx : Bn m b x) (hy : Bn m b y) : Bn m b (x + y) := by
  unfold Bn; rw [mul_add]; exact Sm.add hx hy
theorem Bn.sub {x y : F} (hx : Bn m b x) (hy : Bn m b y) : Bn m b (x - y) := by
  unfold Bn; rw [mul_sub]; exact Sm.sub hx hy
theorem Bn.neg {x : F} (hx : Bn m b x) : Bn m b (-x) := by
  unfold Bn; rw [mul_neg]; exact Sm.neg hx
theorem Bn.mono {x : F} (hx : Bn m j x) (h : j ≤ k) : Bn m k x := BN.bd_mono hx h
theorem Bn.smul {x y : F} (hx : Sm m 0 x) (hy : Bn m b y) : Bn m b (x * y) := by
  unfold Bn; rw [mul_left_comm]; exact hx.mul hy
theorem Bn.of_sm {x : F} (hx : Sm m 0 x) : Bn m b x :=
  ((sm_natCast m).pow b).mul hx

/-- `x` has denominator at most `m^b`. -/
def Bc (F : Type) [Field F] [NumberField F] {A : Type} [DivisionRing A] [Algebra F A]
    [IsCub F A] (m b : ℕ) (x : A) : Prop := Co F m 0 ((m : F) ^ b • x)

theorem Bc.mono {x : A} (hx : Bc F m j x) (h : j ≤ k) : Bc F m k x := Co.bd_mono hx h
theorem Bc.smul {i : ℕ} {c : F} {x : A} (hc : Bn m i c) (hx : Bc F m j x) :
    Bc F m (i + j) (c • x) := by
  unfold Bc
  rw [show (m : F) ^ (i + j) • c • x = ((m : F) ^ i * c) • (m : F) ^ j • x by
    rw [smul_smul, smul_smul]; congr 1; ring]
  exact Co.smul0 hc hx
theorem Bc.of_co {x : A} (hx : Co F m 0 x) : Bc F m b x := hx.smul0 ((sm_natCast m).pow b)
theorem Bc.smul0 {c : F} {x : A} (hc : Sm m 0 c) (hx : Bc F m b x) : Bc F m b (c • x) := by
  unfold Bc; rw [smul_comm]; exact Co.smul0 hc hx

namespace Bd
variable (Q : Bd F A m)

/-- The exponent of one step. -/
def B : ℕ := 8 * Q.b + 1

/-- One step. -/
def M : ℕ := m ^ Q.B

theorem M_ne : Q.M ≠ 0 := pow_ne_zero _ Q.hm
theorem M_ne' : (Q.M : F) ≠ 0 := Nat.cast_ne_zero.2 Q.M_ne
theorem sm_M (t : ℕ) : Sm m (Q.B * t) ((Q.M : F) ^ t) := by
  rw [M, Nat.cast_pow, ← pow_mul]; exact sm_pow_self m _

theorem le_B : 8 * Q.b ≤ Q.B := Nat.le_succ _

theorem sm_M1 : Sm m (8 * Q.b) (Q.M : F) := by
  simpa using (Q.sm_M 1).mono (by simpa using Q.le_B)

theorem third : Sm m 0 ((m : F) ^ Q.b * (3 : F)⁻¹) := by
  convert Q.six.mul_left (sm_ofNat 2) using 1; ring

theorem half : Sm m 0 ((m : F) ^ Q.b * (2 : F)⁻¹) := by
  convert Q.six.mul_left (sm_ofNat 3) using 1; ring

/-- `mid` and `nr` are bounded on the lattice. -/
theorem quad {w : A} (hw : Co F m 0 w) :
    Bn m (4 * Q.b) (mid F w) ∧ Bn m (4 * Q.b) (nr F w) := by
  have t1 : Bn m Q.b (tr F w) := Q.trb w hw
  have h2 := Q.mul w w hw hw
  have t2 : Bn m (Q.b + Q.b) (tr F (w * w)) := by
    have := Q.trb _ h2
    rwa [map_smul, smul_eq_mul, ← mul_assoc, ← pow_add] at this
  have t3 : Bn m (Q.b + Q.b + Q.b) (tr F (w * w * w)) := by
    have := Q.trb _ (Q.mul _ _ h2 hw)
    rw [smul_mul_assoc, smul_smul, map_smul, smul_eq_mul, ← mul_assoc, ← pow_add,
      ← pow_add] at this
    rw [add_assoc]; exact this
  have t11 := t1.mul t1
  constructor
  · have := (Bn.mul (Q.half : Bn m Q.b _) (t11.sub t2)).mono (k := 4 * Q.b) (by omega)
    rwa [mid, sq, sq]
  · have a := t11.mul t1
    have c : Bn m (Q.b + Q.b + Q.b) (3 * tr F w * tr F (w * w)) := by
      rw [_root_.mul_assoc, add_assoc]; exact Bn.smul (sm_ofNat 3) (t1.mul t2)
    have d := Bn.smul (sm_ofNat 2) t3
    have := (Bn.mul (Q.six : Bn m Q.b _) ((a.sub c).add d)).mono (k := 4 * Q.b) (by omega)
    rw [nr_apply, pow_three' (tr F w), pow_three' w, sq, ← one_div]
    exact this

/-- The trace of `c w` is of order `c²` when `1 + c w` has norm one. -/
theorem tr_sq {c : F} {w : A} (hc : Sm m 0 c) (hw : Co F m 0 w) (h : nr F (c • w + 1) = 1) :
    ∃ τ : F, Bn m (4 * Q.b) τ ∧ tr F (c • w) = c * c * τ := by
  rw [nr_add_one, mid_smul, nr_smul] at h
  obtain ⟨h1, h2⟩ := Q.quad hw
  exact ⟨-(mid F w + c * nr F w), (h1.add (h2.smul hc)).neg, by linear_combination h⟩

end Bd

end

end LatticeDecay.Ei
end
