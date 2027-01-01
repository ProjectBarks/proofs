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
public import DegreeSixKernel.LatticeDecay.Ei.Nrd
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Inner derivations are rational combinations of conjugations -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.deprecated false

namespace LatticeDecay.Ei

open NumberField TensorProduct Module

noncomputable section
section Sat

variable {E : Type} [AddCommGroup E]

/-- The saturation of a `ℤ`-submodule. -/
def sat (S : Submodule ℤ E) : Submodule ℤ E where
  carrier := {x | ∃ d : ℕ, d ≠ 0 ∧ d • x ∈ S}
  zero_mem' := ⟨1, one_ne_zero, by simp⟩
  add_mem' := by
    rintro x y ⟨d, hd, hx⟩ ⟨e, he, hy⟩
    refine ⟨d * e, mul_ne_zero hd he, ?_⟩
    rw [smul_add]
    exact add_mem (by rw [mul_comm, mul_smul]; exact nsmul_mem hx _)
      (by rw [mul_smul]; exact nsmul_mem hy _)
  smul_mem' := by
    rintro a x ⟨d, hd, hx⟩
    exact ⟨d, hd, by rw [smul_comm]; exact zsmul_mem hx _⟩

theorem le_sat (S : Submodule ℤ E) : S ≤ sat S := fun x hx ↦ ⟨1, one_ne_zero, by simpa using hx⟩

theorem mem_sat_of_nsmul {S : Submodule ℤ E} {x : E} {d : ℕ} (hd : d ≠ 0) (h : d • x ∈ sat S) :
    x ∈ sat S :=
  let ⟨e, he, h⟩ := h; ⟨e * d, mul_ne_zero he hd, by rwa [mul_smul]⟩

theorem mem_sat_of_zsmul {S : Submodule ℤ E} {x : E} {d : ℤ} (hd : d ≠ 0) (h : d • x ∈ sat S) :
    x ∈ sat S := by
  refine mem_sat_of_nsmul (Int.natAbs_ne_zero.2 hd) ?_
  rcases Int.natAbs_eq d with e | e
  · rwa [e, natCast_zsmul] at h
  · rwa [e, neg_smul, natCast_zsmul, neg_mem_iff] at h

/-- A common multiple for finitely many elements. -/
theorem exists_common_nsmul {ι : Type} [Fintype ι] {S : Submodule ℤ E} (x : ι → E)
    (h : ∀ i, x i ∈ sat S) : ∃ d : ℕ, d ≠ 0 ∧ ∀ i, d • x i ∈ S := by
  choose d hd hx using h
  refine ⟨∏ i, d i, Finset.prod_ne_zero_iff.2 fun i _ ↦ hd i, fun i ↦ ?_⟩
  obtain ⟨e, he⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
  rw [he, mul_comm, mul_smul]; exact nsmul_mem (hx i) _

/-- Interpolation: the coefficients of a polynomial map with values in a saturated submodule
lie in it. -/
theorem mem_sat_of_poly {S : Submodule ℤ E} {m : ℕ} (e : ℕ → E) (t0 : ℕ)
    (h : ∀ t : ℕ, t0 ≤ t → ∑ i ∈ Finset.range m, t ^ i • e i ∈ sat S) {i : ℕ} (hi : i < m) :
    e i ∈ sat S := by
  let V : Matrix (Fin m) (Fin m) ℤ := Matrix.vandermonde fun j ↦ ((t0 + j : ℕ) : ℤ)
  have hV : V.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.2 fun a b hab ↦
    Fin.ext (by simpa using hab)
  refine mem_sat_of_zsmul hV ?_
  have key : ∑ j : Fin m, V.adjugate ⟨i, hi⟩ j • ∑ l ∈ Finset.range m, (t0 + j) ^ l • e l =
      V.det • e i := by
    simp only [← Fin.sum_univ_eq_sum_range (fun l ↦ (t0 + (_ : ℕ)) ^ l • e l), Finset.smul_sum]
    rw [Finset.sum_comm]
    have : ∀ l : Fin m, ∑ j : Fin m, V.adjugate ⟨i, hi⟩ j • (t0 + j) ^ (l : ℕ) • e l =
        (V.det • (1 : Matrix (Fin m) (Fin m) ℤ)) ⟨i, hi⟩ l • e l := fun l ↦ by
      rw [← Matrix.adjugate_mul, Matrix.mul_apply, Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_smul, ← natCast_zsmul]
      simp [V]
    simp only [this, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← key]
  exact sum_mem fun j _ ↦ zsmul_mem (h _ (Nat.le_add_right _ _)) _

end Sat

section Ad

variable {k D : Type} [Field k] [CharZero k] [DivisionRing D] [Algebra k D]

/-- `x ↦ c x c⁻¹`. -/
def cj (c : D) : Module.End k D := LinearMap.mulLeftRight k (c, c⁻¹)

theorem cj_apply (c x : D) : (cj c : Module.End k D) x = c * x * c⁻¹ := rfl

/-- `x ↦ y x - x y`. -/
def adL {R A : Type} [CommRing R] [Ring A] [Algebra R A] : A →ₗ[R] Module.End R A where
  toFun y := LinearMap.mulLeft R y - LinearMap.mulRight R y
  map_add' y z := LinearMap.ext fun x ↦ by
    simp only [LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      LinearMap.add_apply]; noncomm_ring
  map_smul' r y := LinearMap.ext fun x ↦ by simp [smul_sub]

theorem adL_apply {R A : Type} [CommRing R] [Ring A] [Algebra R A] (y x : A) :
    (adL y : Module.End R A) x = y * x - x * y := rfl

variable (k D) in
/-- The set of conjugations. -/
def cjs : Set (Module.End k D) := {f | ∃ c : D, c ≠ 0 ∧ cj c = f}

variable (k D) in
/-- The rational span of the conjugations. -/
def cjQ : Submodule ℤ (Module.End k D) := sat (Submodule.span ℤ (cjs k D))

theorem cj_mem {c : D} (hc : c ≠ 0) : (cj c : Module.End k D) ∈ cjQ k D :=
  le_sat _ (Submodule.subset_span ⟨c, hc, rfl⟩)

theorem one_mem_cjQ : (1 : Module.End k D) ∈ cjQ k D := by
  convert cj_mem (k := k) (one_ne_zero (α := D)) using 1
  exact LinearMap.ext fun x ↦ by simp [cj_apply]

theorem mul_mem_cjQ {f g : Module.End k D} (hf : f ∈ cjQ k D) (hg : g ∈ cjQ k D) :
    f * g ∈ cjQ k D := by
  obtain ⟨d, hd, hf⟩ := hf
  obtain ⟨e, he, hg⟩ := hg
  refine ⟨d * e, mul_ne_zero hd he, ?_⟩
  rw [← smul_mul_smul_comm]
  have : Submodule.span ℤ (cjs k D) * Submodule.span ℤ (cjs k D) ≤
      Submodule.span ℤ (cjs k D) := by
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨c, hc, rfl⟩, _, ⟨c', hc', rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨c * c', mul_ne_zero hc hc', LinearMap.ext fun x ↦ ?_⟩
    simp [cj_apply, mul_assoc]
  exact this (Submodule.mul_mem_mul hf hg)

/-- Horner's scheme. -/
def hor (c : ℕ → k) (y : D) : ℕ → D
  | 0 => c 0 • 1
  | i + 1 => c (i + 1) • 1 + y * hor c y i

theorem hor_eq (c : ℕ → k) (y : D) (m : ℕ) :
    hor c y m = ∑ i ∈ Finset.range (m + 1), c i • y ^ (m - i) := by
  induction m with
  | zero => simp [hor]
  | succ m ih =>
    rw [hor, ih, Finset.sum_range_succ _ (m + 1), Finset.mul_sum, add_comm]
    simp only [Nat.sub_self, pow_zero]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [mul_smul_comm, ← pow_succ', Nat.sub_add_comm (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]

theorem hor_mul (c : ℕ → k) (y : D) (t : k) (m : ℕ) :
    (1 - t • y) * ∑ i ∈ Finset.range (m + 1), t ^ i • hor c y i =
      (∑ i ∈ Finset.range (m + 1), t ^ i * c i) • (1 : D) - t ^ (m + 1) • (y * hor c y m) := by
  induction m with
  | zero => simp [hor, sub_mul, smul_sub, smul_comm (c 0) t]
  | succ m ih =>
    rw [Finset.sum_range_succ _ (m + 1), mul_add, ih, Finset.sum_range_succ _ (m + 1), add_smul]
    have : (1 - t • y) * t ^ (m + 1) • hor c y (m + 1) = (t ^ (m + 1) * c (m + 1)) • (1 : D) +
        t ^ (m + 1) • (y * hor c y m) - t ^ (m + 1 + 1) • (y * hor c y (m + 1)) := by
      rw [sub_mul, one_mul, smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_succ', mul_smul]
      nth_rw 1 [hor]
      rw [smul_add]
    rw [this]; abel

/-- `x ↦ a x b`. -/
abbrev lr (a b : D) : Module.End k D := LinearMap.mulLeftRight k (a, b)

theorem exists_bound_poly (q : Polynomial ℚ) (hq : q ≠ 0) : ∃ t0 : ℕ, ∀ t : ℕ, t0 ≤ t → q.eval (t : ℚ) ≠ 0 := by
  obtain ⟨b, hb⟩ := Polynomial.exists_max_root q hq
  obtain ⟨t0, ht0⟩ := exists_nat_gt b
  exact ⟨t0, fun t ht h ↦ by
    have := (hb _ h).trans_lt ht0
    exact absurd (Nat.cast_lt.1 this) (not_lt.2 ht)⟩

theorem ratCast_smul [CharZero D] (q : ℚ) (x : D) : (q : k) • x = q • x := by
  rw [← eq_ratCast (algebraMap ℚ k), algebraMap_smul]

theorem rat_smul_mem {q : ℚ} {f : Module.End k D} (hf : f ∈ cjQ k D) : (q : k) • f ∈ cjQ k D := by
  refine mem_sat_of_nsmul q.den_nz ?_
  have : q.den • (q : k) • f = q.num • f := by
    rw [← Nat.cast_smul_eq_nsmul k, ← Int.cast_smul_eq_zsmul k, smul_smul]
    congr 1
    exact_mod_cast Rat.den_mul_eq_num q
  rw [this]; exact zsmul_mem hf _

theorem adL_mem [CharZero D] [FiniteDimensional ℚ D] (y : D) : (adL y : Module.End k D) ∈ cjQ k D := by
  obtain ⟨p, hp, hy⟩ := (Algebra.IsIntegral.isIntegral (R := ℚ) y)
  replace hy : Polynomial.aeval y p = 0 := hy
  have hd : p.natDegree ≠ 0 := fun h ↦ by
    rw [Polynomial.eq_one_of_monic_natDegree_zero hp h] at hy; simp at hy
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hd
  rw [Nat.succ_eq_add_one] at hm
  let r : ℕ → ℚ := fun i ↦ p.coeff (m + 1 - i)
  let c : ℕ → k := fun i ↦ r i
  have hr0 : r 0 = 1 := by simpa [r, ← hm] using hp.leadingCoeff
  have hc0 : c 0 = 1 := by simp [c, hr0]
  have h0 : hor c y 0 = 1 := by simp [hor, hc0]
  have hz : y * hor c y m = -(c (m + 1) • 1) := by
    rw [eq_neg_iff_add_eq_zero, add_comm, ← hor, hor_eq, ← hy, Polynomial.aeval_eq_sum_range,
      hm, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have := Finset.mem_range.1 hi
    simp only [c, r, ratCast_smul, Nat.add_sub_cancel]
    rw [Nat.sub_sub_self (by omega)]
  -- padded coefficients
  let A : ℕ → D := fun i ↦ if i ≤ m then hor c y i else 0
  let A' : ℕ → D := fun i ↦ if i = 0 then 0 else A (i - 1)
  have hA0 : A 0 = 1 := by simp [A, h0]
  have hAm : A (m + 1) = 0 := by simp [A]
  have hsum : ∀ t : k, ∑ i ∈ Finset.range (m + 2), t ^ i • A i =
      ∑ i ∈ Finset.range (m + 1), t ^ i • hor c y i := fun t ↦ by
    rw [Finset.sum_range_succ, hAm, smul_zero, add_zero]
    exact Finset.sum_congr rfl fun i hi ↦ by simp [A, Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)]
  have hsum' : ∀ t : k, ∑ i ∈ Finset.range (m + 2), t ^ i • A' i =
      t • ∑ i ∈ Finset.range (m + 2), t ^ i • A i := fun t ↦ by
    conv_rhs => rw [Finset.sum_range_succ, hAm, smul_zero, add_zero]
    rw [Finset.sum_range_succ', Finset.smul_sum]
    simp [A', pow_succ', mul_smul]
  have hA : ∀ t : k, (1 - t • y) * ∑ i ∈ Finset.range (m + 2), t ^ i • A i =
      (∑ i ∈ Finset.range (m + 2), t ^ i * c i) • (1 : D) := fun t ↦ by
    rw [hsum, hor_mul, Finset.sum_range_succ _ (m + 1), add_smul, hz, smul_neg,
      sub_neg_eq_add, mul_smul]
  have hA1 : A 1 - y = c 1 • 1 := by
    rcases m with _ | m
    · rw [h0, mul_one] at hz
      rw [hAm, zero_sub, hz, neg_neg]
    · simp [A, hor, hc0]
  let e : ℕ → Module.End k D := fun i ↦
    lr 1 (A i) - lr y (A' i) - c i • (1 : Module.End k D)
  have he : ∀ i x, e i x = x * A i - y * x * A' i - c i • x := fun i x ↦ by simp [e]
  let q : Polynomial ℚ := ∑ i ∈ Finset.range (m + 2), Polynomial.C (r i) * Polynomial.X ^ i
  have hq : ∀ t : ℚ, q.eval t = ∑ i ∈ Finset.range (m + 2), t ^ i * r i := fun t ↦ by
    simp only [q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
  have hq0 : q ≠ 0 := fun h ↦ by
    have := hq 0
    rw [h, Finset.sum_range_succ'] at this
    simp [hr0] at this
  obtain ⟨t0, ht0⟩ := exists_bound_poly q hq0
  have key : ∀ t : ℕ, t0 ≤ t → ∑ i ∈ Finset.range (m + 2), t ^ i • e i ∈ cjQ k D := by
    intro t ht
    have hN0 := ht0 t ht
    rw [hq] at hN0
    have hNc : ((∑ i ∈ Finset.range (m + 2), (t : ℚ) ^ i * r i : ℚ) : k) =
        ∑ i ∈ Finset.range (m + 2), (t : k) ^ i * c i := by simp [c]
    have hmul := hA t
    rw [← hNc] at hmul
    set a := ∑ i ∈ Finset.range (m + 2), (t : k) ^ i • A i
    set N := ∑ i ∈ Finset.range (m + 2), (t : ℚ) ^ i * r i
    have hne : (1 - (t : k) • y) ≠ 0 := fun h ↦ by
      rw [h, zero_mul] at hmul
      exact hN0 (by exact_mod_cast (smul_eq_zero.1 hmul.symm).resolve_right one_ne_zero)
    have ha : a = (N : k) • (1 - (t : k) • y)⁻¹ := by
      rw [← mul_one ((N : k) • (1 - (t : k) • y)⁻¹), smul_mul_assoc, ← mul_smul_comm, ← hmul,
        inv_mul_cancel_left₀ hne]
    have : ∑ i ∈ Finset.range (m + 2), t ^ i • e i =
        (N : k) • (cj (1 - (t : k) • y) - 1 : Module.End k D) := by
      refine LinearMap.ext fun x ↦ ?_
      change _ = (N : k) • ((1 - (t : k) • y) * x * (1 - (t : k) • y)⁻¹ - x)
      rw [smul_sub, ← mul_smul_comm, ← ha, hNc, Finset.sum_smul, sub_mul, sub_mul, one_mul,
        smul_mul_assoc, smul_mul_assoc, ← mul_smul_comm, ← hsum']
      simp only [a, Finset.mul_sum, ← Finset.sum_sub_distrib, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [LinearMap.smul_apply, he, ← Nat.cast_smul_eq_nsmul k, Nat.cast_pow]
      simp [smul_sub, mul_smul]
    rw [this]
    exact rat_smul_mem (sub_mem (cj_mem hne) one_mem_cjQ)
  have h1 := mem_sat_of_poly e t0 key (i := 1) (by omega)
  suffices (adL y : Module.End k D) = -e 1 from this ▸ neg_mem h1
  refine LinearMap.ext fun x ↦ ?_
  have : A 1 = c 1 • 1 + y := sub_eq_iff_eq_add.1 hA1
  rw [LinearMap.neg_apply, he, adL_apply, this]
  simp only [A', one_ne_zero, ite_false, Nat.sub_self, hA0, mul_one, mul_add, mul_smul_comm]
  abel

end Ad

end

end LatticeDecay.Ei
end
