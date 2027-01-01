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

public import FunctionFieldKernel.Poly.Detect
public import FunctionFieldKernel.Poly.Pell

/-!
# Elements `a + b√D` whose quotient `α/ᾱ` is an `{∞, P}`-unit
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.all false
set_option linter.style.openClassical false

namespace UnitDescent

open Finset Polynomial Polys UniqueFactorizationMonoid
open scoped Finset Classical

noncomputable section

variable {F : Type} [Field F] [Finite F]

/-! ### Multiplicities -/

lemma pow_dvd_iff {w f : F[X]} (hw : IsPl w) (hf : f ≠ 0) (n : ℕ) : w ^ n ∣ f ↔ n ≤ ord w f := by
  rw [pow_dvd_iff_le_emultiplicity, emultiplicity_eq_count_normalizedFactors hw.1 hf,
    hw.2.normalize_eq_self, ord]
  exact Nat.cast_le

lemma ord_le_of {w f g : F[X]} (hw : IsPl w) (hg : g ≠ 0) (h : f ∣ g) : ord w f ≤ ord w g :=
  (pow_dvd_iff hw hg _).1 (((pow_dvd_iff hw (ne_zero_of_dvd_ne_zero hg h) _).2 le_rfl).trans h)

lemma dvd_iff_ord {f g : F[X]} (hf : f ≠ 0) (hg : g ≠ 0) :
    f ∣ g ↔ ∀ w, IsPl w → ord w f ≤ ord w g := by
  refine ⟨fun h w hw => ord_le_of hw hg h, fun h => ?_⟩
  rw [dvd_iff_normalizedFactors_le_normalizedFactors hf hg, Multiset.le_iff_count]
  intro w
  by_cases hw : w ∈ normalizedFactors f
  · obtain ⟨h1, h2, -⟩ := (Polynomial.mem_normalizedFactors_iff hf).1 hw
    exact h w ⟨h1, h2⟩
  · simp [Multiset.count_eq_zero_of_notMem hw]

lemma ord_add_ge {w f g : F[X]} (hw : IsPl w) {n : ℕ} (hf : f = 0 ∨ n ≤ ord w f)
    (hg : g = 0 ∨ n ≤ ord w g) (h : f + g ≠ 0) : n ≤ ord w (f + g) := by
  have k : ∀ {f : F[X]}, f = 0 ∨ n ≤ ord w f → w ^ n ∣ f := fun {f} hf =>
    hf.elim (fun e => e ▸ dvd_zero _) fun h => by
      by_cases e : f = 0
      · exact e ▸ dvd_zero _
      · exact (pow_dvd_iff hw e n).2 h
  exact (pow_dvd_iff hw h n).1 (dvd_add (k hf) (k hg))

lemma ord_neg (w f : F[X]) : ord w (-f) = ord w f := by
  rw [ord, ord, (Associated.refl f).neg_right.normalizedFactors_eq]

lemma ord_C {w : F[X]} (hw : IsPl w) {c : F} (hc : c ≠ 0) : ord w (C c) = 0 :=
  ord_eq_zero (C_ne_zero.2 hc) (not_dvd_C hw hc)

lemma ord_of_dvd_pow {w f : F[X]} (hw : IsPl w) (hf : f ≠ 0) {n : ℕ} (h : ¬ w ^ (n + 1) ∣ f) :
    ord w f ≤ n := Nat.le_of_lt_succ (not_le.1 fun h' => h ((pow_dvd_iff hw hf _).2 h'))

lemma ord_pos_of {w f : F[X]} (hw : IsPl w) (hf : f ≠ 0) (h : w ∣ f) : 0 < ord w f :=
  (pow_dvd_iff hw hf 1).1 (by rwa [pow_one])

/-- If `n² ∣ D z²` with `D` squarefree then `n ∣ z`. -/
lemma dvd_of_sq_dvd {D n z : F[X]} (hD : Squarefree D) (hn : n ≠ 0) (h : n * n ∣ D * (z * z)) :
    n ∣ z := by
  by_cases hz : z = 0
  · exact hz ▸ dvd_zero _
  rw [dvd_iff_ord hn hz]
  intro w hw
  have h1 := ord_le_of hw (mul_ne_zero hD.ne_zero (mul_ne_zero hz hz)) h
  rw [ord_mul _ hn hn, ord_mul _ hD.ne_zero (mul_ne_zero hz hz), ord_mul _ hz hz] at h1
  have := ord_le_one (w := w) hD
  omega

lemma dvd_of_sq_dvd_sq {n z : F[X]} (hn : n ≠ 0) (h : n * n ∣ z * z) : n ∣ z :=
  dvd_of_sq_dvd squarefree_one hn (by rwa [one_mul])

/-! ### The setting -/

/-- A squarefree monic `D` of even degree and a place `P` not dividing it. -/
structure Ctx (F : Type) [Field F] where
  D : F[X]
  P : F[X]
  two : (2 : F) ≠ 0
  neg : IsSquare (-1 : F)
  sqf : Squarefree D
  mon : D.Monic
  even : Even D.natDegree
  ns : ¬ IsSquare D
  hP : IsPl P
  PD : ¬ P ∣ D

/-- The element `a + b√D`. -/
abbrev El (F : Type) [Field F] := F[X] × F[X]

namespace Ctx

variable (Z : Ctx F)

def nm (α : El F) : F[X] := α.1 * α.1 - Z.D * (α.2 * α.2)
def tr (α : El F) : F[X] := α.1 * α.1 + Z.D * (α.2 * α.2)
def mul (α β : El F) : El F := (α.1 * β.1 + Z.D * (α.2 * β.2), α.1 * β.2 + α.2 * β.1)

lemma nm_mul (α β : El F) : Z.nm (Z.mul α β) = Z.nm α * Z.nm β := by simp only [nm, mul]; ring

lemma nm_ne {α : El F} (h : α.1 ≠ 0 ∨ α.2 ≠ 0) : Z.nm α ≠ 0 := by
  by_cases hb : α.2 = 0
  · have := h.resolve_right (not_not.2 hb)
    simpa [nm, hb] using this
  · exact norm_ne_zero Z.ns hb

include Z in
lemma two_ne : (2 : F[X]) ≠ 0 := by
  rw [← C_ofNat]; exact C_ne_zero.2 Z.two

include Z in
lemma ord_two {w : F[X]} (hw : IsPl w) : ord w (2 : F[X]) = 0 := by
  rw [← C_ofNat]; exact ord_C hw Z.two

/-- `P^k · α/ᾱ` lies in `F[T][√D]`. -/
def Int (k : ℕ) (α : El F) : Prop :=
  Z.nm α ∣ Z.P ^ k * Z.tr α ∧ Z.nm α ∣ Z.P ^ k * (α.1 * α.2)

/-- `α/ᾱ` is an `{∞, P}`-unit. -/
def Good (α : El F) : Prop := Z.nm α ≠ 0 ∧ ∃ k, Z.Int k α

/-- The pole order of `α/ᾱ` at `P`. -/
def pP (α : El F) : ℕ := if h : ∃ k, Z.Int k α then Nat.find h else 0

/-- The pole order of `α/ᾱ` at `∞`. -/
def pI (α : El F) : ℕ := (Z.tr α).natDegree - (Z.nm α).natDegree

variable {Z} {α β : El F} {k l : ℕ}

lemma Int.mono (h : Z.Int k α) (hkl : k ≤ l) : Z.Int l α :=
  ⟨h.1.trans (mul_dvd_mul_right (pow_dvd_pow _ hkl) _),
   h.2.trans (mul_dvd_mul_right (pow_dvd_pow _ hkl) _)⟩

lemma Int.re (h : Z.Int k α) : Z.nm α ∣ Z.P ^ k * (α.1 * α.1) := by
  obtain ⟨u, hu⟩ := h.1
  refine ⟨C (2⁻¹) * (u + Z.P ^ k), ?_⟩
  have : (2 : F[X]) * C (2⁻¹ : F) = 1 := by rw [← C_ofNat, ← C_mul, mul_inv_cancel₀ Z.two, C_1]
  have e : Z.tr α + Z.nm α = 2 * (α.1 * α.1) := by rw [tr, nm]; ring
  linear_combination C (2⁻¹ : F) * hu - C (2⁻¹ : F) * Z.P ^ k * e -
    Z.P ^ k * (α.1 * α.1) * this

lemma Int.im (h : Z.Int k α) : Z.nm α ∣ Z.P ^ k * (Z.D * (α.2 * α.2)) := by
  convert dvd_sub h.re (dvd_mul_left (Z.nm α) (Z.P ^ k)) using 1; rw [nm]; ring

lemma int_of (h0 : Z.nm α ≠ 0) (h : Z.nm α ∣ Z.P ^ k * (α.1 * α.1)) : Z.Int k α := by
  have h' : Z.nm α ∣ Z.P ^ k * (Z.D * (α.2 * α.2)) := by
    convert dvd_sub h (dvd_mul_left (Z.nm α) (Z.P ^ k)) using 1; rw [nm]; ring
  refine ⟨by convert dvd_add h h' using 1; rw [tr]; ring, dvd_of_sq_dvd Z.sqf h0 ?_⟩
  convert mul_dvd_mul h h' using 1; ring

lemma int_of_tr (h0 : Z.nm α ≠ 0) (h : Z.nm α ∣ Z.P ^ k * Z.tr α) : Z.Int k α := by
  refine int_of h0 ?_
  obtain ⟨u, hu⟩ := h
  refine ⟨C (2⁻¹) * (u + Z.P ^ k), ?_⟩
  have : (2 : F[X]) * C (2⁻¹ : F) = 1 := by rw [← C_ofNat, ← C_mul, mul_inv_cancel₀ Z.two, C_1]
  have e : Z.tr α + Z.nm α = 2 * (α.1 * α.1) := by rw [tr, nm]; ring
  linear_combination C (2⁻¹ : F) * hu - C (2⁻¹ : F) * Z.P ^ k * e -
    Z.P ^ k * (α.1 * α.1) * this

lemma Good.int (h : Z.Good α) : Z.Int (Z.pP α) α := by
  rw [pP, dite_eq_left h.2]; exact Nat.find_spec h.2

lemma pP_le (h : Z.Int k α) : Z.pP α ≤ k := by
  rw [pP, dite_eq_left ⟨k, h⟩]; exact Nat.find_min' _ h

lemma int_iff (h : Z.Good α) : Z.Int k α ↔ Z.pP α ≤ k := ⟨pP_le, h.int.mono⟩

lemma tr_mul (α β : El F) :
    Z.tr (Z.mul α β) = Z.tr α * Z.tr β + 4 * Z.D * ((α.1 * α.2) * (β.1 * β.2)) := by
  simp only [tr, mul]; ring

lemma im_mul (α β : El F) :
    (Z.mul α β).1 * (Z.mul α β).2 = Z.tr α * (β.1 * β.2) + Z.tr β * (α.1 * α.2) := by
  simp only [tr, mul]; ring

lemma Int.mul (h : Z.Int k α) (h' : Z.Int l β) : Z.Int (k + l) (Z.mul α β) := by
  rw [Int, nm_mul, tr_mul, im_mul]
  constructor
  · convert dvd_add (mul_dvd_mul h.1 h'.1) ((mul_dvd_mul h.2 h'.2).mul_left (4 * Z.D)) using 1
    ring
  · convert dvd_add (mul_dvd_mul h.1 h'.2) (mul_dvd_mul h.2 h'.1) using 1; ring

lemma Good.mul (h : Z.Good α) (h' : Z.Good β) : Z.Good (Z.mul α β) :=
  ⟨by rw [nm_mul]; exact mul_ne_zero h.1 h'.1, _, h.int.mul h'.int⟩

/-! ### Scalars and `√D` -/

/-- Scaling by `c`. -/
def sc (c : F[X]) (α : El F) : El F := (c * α.1, c * α.2)

lemma nm_sc (c : F[X]) (α : El F) : Z.nm (sc c α) = c * c * Z.nm α := by simp only [nm, sc]; ring
lemma tr_sc (c : F[X]) (α : El F) : Z.tr (sc c α) = c * c * Z.tr α := by simp only [tr, sc]; ring

lemma int_congr {c : F[X]} (hc : c ≠ 0) (h1 : Z.nm β = c * Z.nm α) (h2 : Z.tr β = c * Z.tr α)
    (h3 : β.1 * β.2 = c * (α.1 * α.2)) : Z.Int k β ↔ Z.Int k α := by
  rw [Int, Int, h1, h2, h3, mul_left_comm, mul_dvd_mul_iff_left hc, mul_left_comm,
    mul_dvd_mul_iff_left hc]

lemma pP_congr (h : ∀ k, Z.Int k β ↔ Z.Int k α) : Z.pP β = Z.pP α := by
  have : (fun k => Z.Int k β) = fun k => Z.Int k α := funext fun k => propext (h k)
  unfold pP; congr!

lemma pI_congr {c : F[X]} (hc : c ≠ 0) (h0 : Z.nm α ≠ 0) (h1 : Z.nm β = c * Z.nm α)
    (h2 : Z.tr β = c * Z.tr α) : Z.pI β = Z.pI α := by
  rw [pI, pI, h1, h2, natDegree_mul hc h0]
  by_cases ht : Z.tr α = 0
  · simp [ht]
  · rw [natDegree_mul hc ht]; omega

lemma int_sc {c : F[X]} (hc : c ≠ 0) : Z.Int k (sc c α) ↔ Z.Int k α :=
  int_congr (mul_ne_zero hc hc) (nm_sc c α) (tr_sc c α) (by simp only [sc]; ring)

lemma nm_rt (α : El F) : Z.nm (Z.mul (0, 1) α) = -Z.D * Z.nm α := by
  rw [nm_mul]; congr 1; simp [nm]

lemma tr_rt (α : El F) : Z.tr (Z.mul (0, 1) α) = Z.D * Z.tr α := by
  rw [tr_mul]; congr 1; simp [tr]

lemma int_rt : Z.Int k (Z.mul (0, 1) α) ↔ Z.Int k α := by
  have h3 : (Z.mul (0, 1) α).1 * (Z.mul (0, 1) α).2 = Z.D * (α.1 * α.2) := by
    rw [im_mul]; simp [tr]
  rw [Int, Int, nm_rt, tr_rt, h3, neg_mul, neg_dvd, neg_dvd, mul_left_comm,
    mul_dvd_mul_iff_left Z.sqf.ne_zero, mul_left_comm, mul_dvd_mul_iff_left Z.sqf.ne_zero]

lemma pI_rt (h0 : Z.nm α ≠ 0) : Z.pI (Z.mul (0, 1) α) = Z.pI α := by
  rw [pI, pI, nm_rt, tr_rt, neg_mul, natDegree_neg, natDegree_mul Z.sqf.ne_zero h0]
  by_cases ht : Z.tr α = 0
  · simp [ht]
  · rw [natDegree_mul Z.sqf.ne_zero ht]; omega

lemma Good.rt (h : Z.Good α) : Z.Good (Z.mul (0, 1) α) :=
  ⟨by rw [nm_rt]; exact mul_ne_zero (neg_ne_zero.2 Z.sqf.ne_zero) h.1, _, int_rt.2 h.int⟩

lemma good_of_sc {c : F[X]} (h : Z.Good (sc c α)) : Z.Good α ∧ c ≠ 0 := by
  have := h.1; rw [nm_sc] at this
  have hc := left_ne_zero_of_mul (left_ne_zero_of_mul this)
  exact ⟨⟨right_ne_zero_of_mul this, _, (int_sc hc).1 h.int⟩, hc⟩

end Ctx

end

end UnitDescent
