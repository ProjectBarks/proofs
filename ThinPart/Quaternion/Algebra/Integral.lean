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

-- Copied from an earlier Lean development on quaternion groups from the same proof search.

public import ThinPart.Quaternion.Algebra.Split
public import ThinPart.Quaternion.Algebra.Sqrt

@[expose] public section

set_option linter.all false

/-!
# Integrality of norm and trace over an ultrametric field; the valuation ring of a division algebra
-/

set_option linter.unusedSectionVars false

namespace GapTheory.QF.Algebra

variable {F : Type} [NormedField F] [IsUltrametricDist F] {a b : F}

/-- All coordinates have norm at most `C`. -/
def Bd (C : ℝ) (x : Q F a b) : Prop := ∀ i, ‖coord x i‖ ≤ C

theorem Bd.mono {C D : ℝ} {x : Q F a b} (h : Bd C x) (hCD : C ≤ D) : Bd D x :=
  fun i => (h i).trans hCD
theorem Bd.add {C : ℝ} {x y : Q F a b} (hx : Bd C x) (hy : Bd C y) : Bd C (x + y) :=
  fun i => by rw [coord_add]; exact nadd_le_of (hx i) (hy i)
theorem Bd.sub {C : ℝ} {x y : Q F a b} (hx : Bd C x) (hy : Bd C y) : Bd C (x - y) :=
  fun i => by rw [coord_sub]; exact nsub_le_of (hx i) (hy i)
theorem Bd.neg {C : ℝ} {x : Q F a b} (hx : Bd C x) : Bd C (-x) :=
  fun i => by rw [coord_neg, norm_neg]; exact hx i
theorem bd_zero {C : ℝ} (hC : 0 ≤ C) : Bd C (0 : Q F a b) := fun i => by simpa using hC
theorem Bd.smul {C : ℝ} {x : Q F a b} (hx : Bd C x) (c : F) : Bd (‖c‖ * C) (c • x) :=
  fun i => by rw [coord_smul, norm_mul]; exact mul_le_mul_of_nonneg_left (hx i) (norm_nonneg _)
theorem bd_smul_iff {C : ℝ} {c : F} {x : Q F a b} (hc : c ≠ 0) : Bd (‖c‖ * C) (c • x) ↔ Bd C x := by
  refine ⟨fun h => ?_, fun h => h.smul c⟩
  have := h.smul c⁻¹
  rwa [inv_smul_smul₀ hc, norm_inv, inv_mul_cancel_left₀ (norm_ne_zero_iff.2 hc)] at this

theorem exists_bd (x : Q F a b) : ∃ C, 0 ≤ C ∧ Bd C x :=
  ⟨‖coord x‖, norm_nonneg _, fun i => norm_le_pi_norm (coord x) i⟩

theorem bd_iff {C : ℝ} {x : Q F a b} :
    Bd C x ↔ ‖x.re‖ ≤ C ∧ ‖x.imI‖ ≤ C ∧ ‖x.imJ‖ ≤ C ∧ ‖x.imK‖ ≤ C := forall_coord (P := (‖·‖ ≤ C))

theorem nmul_le {x y : F} {C D : ℝ} (hx : ‖x‖ ≤ C) (hy : ‖y‖ ≤ D) : ‖x * y‖ ≤ C * D := by
  rw [norm_mul]; exact mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)

theorem mle1 {x y : F} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x‖ * ‖y‖ ≤ 1 :=
  (mul_le_of_le_one_left (norm_nonneg _) hx).trans hy

/-- A constant controlling products. -/
def mulC (a b : F) : ℝ := max 1 (max ‖a‖ (max ‖b‖ ‖a * b‖))

theorem one_le_mulC : 1 ≤ mulC a b := le_max_left _ _

theorem Bd.mul {C D : ℝ} {x y : Q F a b} (hx : Bd C x) (hy : Bd D y) :
    Bd (mulC a b * C * D) (x * y) := by
  obtain ⟨x0, x1, x2, x3⟩ := bd_iff.1 hx
  obtain ⟨y0, y1, y2, y3⟩ := bd_iff.1 hy
  have ha : ‖a‖ ≤ mulC a b := le_max_of_le_right (le_max_left _ _)
  have hb : ‖b‖ ≤ mulC a b := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hab : ‖a * b‖ ≤ mulC a b := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have p : ∀ {u v : F}, ‖u‖ ≤ C → ‖v‖ ≤ D → ‖u * v‖ ≤ mulC a b * C * D := fun hu hv => by
    simpa using nmul_le (nmul_le (x := 1) (by simpa using (one_le_mulC (a := a) (b := b))) hu) hv
  refine bd_iff.2 ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
      QuaternionAlgebra.imK_mul, zero_mul, add_zero]
  · exact nsub_le_of (nadd_le_of (nadd_le_of (p x0 y0) (nmul_le (nmul_le ha x1) y1))
      (nmul_le (nmul_le hb x2) y2)) (nmul_le (nmul_le hab x3) y3)
  · exact nadd_le_of (nsub_le_of (nadd_le_of (p x0 y1) (p x1 y0)) (nmul_le (nmul_le hb x2) y3))
      (nmul_le (nmul_le hb x3) y2)
  · exact nsub_le_of (nadd_le_of (nadd_le_of (p x0 y2) (nmul_le (nmul_le ha x1) y3)) (p x2 y0))
      (nmul_le (nmul_le ha x3) y1)
  · exact nadd_le_of (nsub_le_of (nadd_le_of (p x0 y3) (p x1 y2)) (p x2 y1)) (p x3 y0)

theorem Bd.nrd {C : ℝ} {x : Q F a b} (hx : Bd C x) : ‖nrd x‖ ≤ mulC a b * C * C := by
  obtain ⟨x0, x1, x2, x3⟩ := bd_iff.1 hx
  have ha : ‖a‖ ≤ mulC a b := le_max_of_le_right (le_max_left _ _)
  have hb : ‖b‖ ≤ mulC a b := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hab : ‖a * b‖ ≤ mulC a b := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have h0 : ‖x.re * x.re‖ ≤ mulC a b * C * C := by
    simpa using nmul_le (nmul_le (x := 1) (by simpa using (one_le_mulC (a := a) (b := b))) x0) x0
  simp only [GapTheory.QF.nrd, sq, ← mul_assoc]
  exact nadd_le_of (nsub_le_of (nsub_le_of h0 (nmul_le (nmul_le ha x1) x1))
    (nmul_le (nmul_le hb x2) x2)) (nmul_le (nmul_le hab x3) x3)

theorem Bd.trd {C : ℝ} {x : Q F a b} (hx : Bd C x) : ‖trd x‖ ≤ C :=
  (norm_mul (2 : F) x.re).trans_le
    ((mul_le_of_le_one_left (norm_nonneg _) norm_two_le).trans (hx 0))

theorem le_one_of_pow_le {t C : ℝ} (h : ∀ n : ℕ, t ^ n ≤ C) : t ≤ 1 := by
  by_contra ht
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C (not_le.1 ht)
  exact (h n).not_gt hn

theorem trd_sq (x : Q F a b) : trd (x * x) = trd x ^ 2 - 2 * nrd x := by
  rw [sq_eq, trd_sub, trd_smul, trd_sc]; ring

/-- Elements of a bounded multiplicatively closed set have integral norm and trace. -/
theorem integral_of_bounded {S : Set (Q F a b)} {C : ℝ} (hC : ∀ x ∈ S, Bd C x)
    (hmul : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) {x : Q F a b} (hx : x ∈ S) :
    ‖nrd x‖ ≤ 1 ∧ ‖trd x‖ ≤ 1 := by
  have hpow : ∀ n : ℕ, x ^ (n + 1) ∈ S := fun n => by
    induction n with
    | zero => simpa using hx
    | succ n ih => rw [pow_succ]; exact hmul _ ih _ hx
  have hn : ‖nrd x‖ ≤ 1 := le_one_of_pow_le (C := max 1 (mulC a b * C * C)) fun n => by
    cases n with
    | zero => simp
    | succ n =>
      have := (hC _ (hpow n)).nrd
      rw [nrd_pow, norm_pow] at this
      exact le_max_of_le_right this
  refine ⟨hn, ?_⟩
  by_contra ht
  rw [not_le] at ht
  have key : ∀ n : ℕ, ∃ y ∈ S, ‖trd y‖ = ‖trd x‖ ^ (2 ^ n) ∧ ‖nrd y‖ ≤ 1 := fun n => by
    induction n with
    | zero => exact ⟨x, hx, by simp, hn⟩
    | succ n ih =>
      obtain ⟨y, hy, hty, hny⟩ := ih
      have h1 : 1 < ‖trd y‖ := hty ▸ one_lt_pow₀ ht (by positivity)
      refine ⟨y * y, hmul _ hy _ hy, ?_, by
        rw [nrd_mul, norm_mul]; exact mle1 hny hny⟩
      rw [trd_sq, nsub_eq_left, norm_pow, hty, ← pow_mul, pow_succ]
      rw [norm_mul, norm_pow]
      calc ‖(2 : F)‖ * ‖nrd y‖ ≤ 1 := mle1 norm_two_le hny
        _ < ‖trd y‖ ^ 2 := one_lt_pow₀ h1 two_ne_zero
  obtain ⟨n, hn'⟩ := pow_unbounded_of_one_lt C ht
  obtain ⟨y, hy, hty, -⟩ := key n
  have := (hC y hy).trd
  rw [hty] at this
  exact hn'.not_ge ((pow_le_pow_right₀ ht.le (Nat.lt_two_pow_self).le).trans this)

/-! ### Division algebras -/

section Div

variable [CompleteSpace F] [CharZero F] (ha : a ≠ 0) (hb : b ≠ 0) (h : ¬ Splits a b)
include ha hb h

/-- In a division algebra `‖trd x‖² ≤ ‖nrd x‖`. -/
theorem trd_sq_le_nrd (x : Q F a b) : ‖trd x‖ ^ 2 ≤ ‖nrd x‖ := by
  by_contra hlt
  obtain ⟨z, hz⟩ := exists_root_quadratic (not_le.1 hlt)
  have h1 : nrd (sc (-z) + x) = 0 := by rw [nrd_sc_add]; linear_combination hz
  have h2 : sc (-z) + x = 0 := by_contra fun e => nrd_ne_zero_of_not_splits ha hb h e h1
  have h3 : x = sc z := by
    rw [add_comm, add_eq_zero_iff_eq_neg] at h2
    rw [h2]; ext <;> simp
  rw [h3, nrd_sc, trd_sc, norm_mul, norm_pow] at hlt
  exact hlt (pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_left (norm_nonneg _) norm_two_le) 2)

theorem trd_le_one_of_nrd {x : Q F a b} (hx : ‖nrd x‖ ≤ 1) : ‖trd x‖ ≤ 1 :=
  (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ((trd_sq_le_nrd ha hb h x).trans hx)

theorem nrd_add_le_one {x y : Q F a b} (hx : ‖nrd x‖ ≤ 1) (hy : ‖nrd y‖ ≤ 1) :
    ‖nrd (x + y)‖ ≤ 1 := by
  rw [nrd_add]
  refine nadd_le_of (nadd_le_of hx hy) (trd_le_one_of_nrd ha hb h ?_)
  rw [nrd_mul, nrd_star, norm_mul]; exact mle1 hx hy

/-- The ultrametric inequality for the reduced norm. -/
theorem nrd_add_le (x y : Q F a b) : ‖nrd (x + y)‖ ≤ max ‖nrd x‖ ‖nrd y‖ := by
  have key : ∀ x y : Q F a b, ‖nrd x‖ ≤ ‖nrd y‖ → ‖nrd (x + y)‖ ≤ ‖nrd y‖ := fun x y hxy => by
    by_cases hy : y = 0
    · subst hy
      have : x = 0 := by_contra fun e => nrd_ne_zero_of_not_splits ha hb h e (by simpa using hxy)
      simp [this]
    have hn := nrd_ne_zero_of_not_splits ha hb h hy
    have hpos : 0 < ‖nrd y‖ := norm_pos_iff.2 hn
    have h1 : ‖nrd (x * qinv y + 1)‖ ≤ 1 := nrd_add_le_one ha hb h
      (by rw [nrd_mul, nrd_qinv, norm_mul, norm_inv, ← div_eq_mul_inv]; exact (div_le_one hpos).2 hxy)
      (by simp)
    have h2 : x + y = (x * qinv y + 1) * y := by rw [add_mul, mul_assoc, qinv_mul hn, mul_one, one_mul]
    rw [h2, nrd_mul, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) h1
  rcases le_total ‖nrd x‖ ‖nrd y‖ with hxy | hxy
  · exact le_max_of_le_right (key x y hxy)
  · rw [add_comm]; exact le_max_of_le_left (key y x hxy)

/-- The valuation ring of a division algebra. -/
def valRing : Subring (Q F a b) where
  carrier := {x | ‖nrd x‖ ≤ 1}
  mul_mem' hx hy := by
    simp only [Set.mem_ofPred_eq, nrd_mul, norm_mul] at *
    exact mle1 hx hy
  one_mem' := by simp
  add_mem' := nrd_add_le_one ha hb h
  zero_mem' := by simp
  neg_mem' hx := by simpa using hx

theorem mem_valRing {x : Q F a b} : x ∈ valRing ha hb h ↔ ‖nrd x‖ ≤ 1 := Iff.rfl

end Div

end GapTheory.QF.Algebra
