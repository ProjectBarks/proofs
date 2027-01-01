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

public import Mathlib

/-! # Newton's method in a complete discretely valued field -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.all false

namespace ClassField.Nw

open Polynomial
open scoped WithZero

noncomputable section

variable {K : Type*} [Field K] (v : Valuation K ℤᵐ⁰)

/-- `x` has order at least `a`. -/
def Deep (a : ℤ) (x : K) : Prop := v x ≤ WithZero.exp (-a)

/-- All coefficients of `f` have order at least `a`. -/
def DeepP (a : ℤ) (f : K[X]) : Prop := ∀ i, Deep v a (f.coeff i)

variable {v}

namespace Deep

theorem mono {a b : ℤ} {x : K} (h : Deep v a x) (hab : b ≤ a) : Deep v b x :=
  le_trans h (WithZero.exp_le_exp.2 (neg_le_neg hab))

theorem zero (a : ℤ) : Deep v a 0 := by simp [Deep]

theorem one : Deep v 0 1 := by simp [Deep]

theorem add {a : ℤ} {x y : K} (hx : Deep v a x) (hy : Deep v a y) : Deep v a (x + y) :=
  v.map_add_le hx hy

theorem sub {a : ℤ} {x y : K} (hx : Deep v a x) (hy : Deep v a y) : Deep v a (x - y) :=
  v.map_sub_le hx hy

theorem neg {a : ℤ} {x : K} (hx : Deep v a x) : Deep v a (-x) := by
  unfold Deep at *; rwa [v.map_neg]

theorem mul {a b : ℤ} {x y : K} (hx : Deep v a x) (hy : Deep v b y) : Deep v (a + b) (x * y) := by
  unfold Deep at *
  rw [map_mul, neg_add, WithZero.exp_add]
  exact mul_le_mul' hx hy

theorem pow {a : ℤ} {x : K} (hx : Deep v a x) (m : ℕ) : Deep v (m * a) (x ^ m) := by
  unfold Deep at *
  rw [map_pow, show -((m : ℤ) * a) = m • (-a) by simp, WithZero.exp_nsmul]
  exact pow_le_pow_left' hx m

theorem sum {ι : Type*} {s : Finset ι} {f : ι → K} {a : ℤ} (h : ∀ i ∈ s, Deep v a (f i)) :
    Deep v a (∑ i ∈ s, f i) := v.map_sum_le h

theorem prod {ι : Type*} {s : Finset ι} {f : ι → K} {a : ℤ} (h : ∀ i ∈ s, Deep v a (f i)) :
    Deep v (s.card * a) (∏ i ∈ s, f i) := by
  unfold Deep at *
  rw [map_prod, show -((s.card : ℤ) * a) = s.card • (-a) by simp, WithZero.exp_nsmul,
    ← Finset.prod_const]
  exact Finset.prod_le_prod' h

theorem of_le_one {x : K} (h : v x ≤ 1) : Deep v 0 x := by simpa [Deep] using h

theorem le_one {x : K} (h : Deep v 0 x) : v x ≤ 1 := by simpa [Deep] using h

theorem lt_one {x : K} (h : Deep v 1 x) : v x < 1 :=
  lt_of_le_of_lt h (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega)

theorem of_lt_one {x : K} (h : v x < 1) : Deep v 1 x := by
  unfold Deep
  rcases eq_or_ne (v x) 0 with h0 | h0
  · rw [h0]; exact zero_le'
  rw [← WithZero.exp_log h0] at h ⊢
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h
  rw [WithZero.exp_le_exp]; omega

theorem eq_zero {x : K} (h : ∀ m : ℕ, Deep v m x) : x = 0 := by
  by_contra hx
  have h0 : v x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  obtain ⟨a, ha⟩ : ∃ a : ℤ, v x = WithZero.exp (-a) :=
    ⟨-WithZero.log (v x), by rw [neg_neg, WithZero.exp_log h0]⟩
  have := h (a.toNat + 1)
  unfold Deep at this
  rw [ha, WithZero.exp_le_exp] at this
  omega

theorem not_of_eq {a b : ℤ} {x : K} (hx : v x = WithZero.exp (-a)) (h : a < b) : ¬ Deep v b x := by
  unfold Deep; rw [hx, WithZero.exp_le_exp]; omega

theorem of_eq {a : ℤ} {x : K} (hx : v x = WithZero.exp (-a)) : Deep v a x := hx.le

/-- Perturbing by a deeper element keeps the valuation. -/
theorem val_eq {a b : ℤ} {x y : K} (hx : v x = WithZero.exp (-a)) (h : a < b)
    (hy : Deep v b (y - x)) : v y = WithZero.exp (-a) := by
  rw [← hx]
  refine v.map_eq_of_sub_lt ?_
  rw [hx]
  exact lt_of_le_of_lt hy (WithZero.exp_lt_exp.2 (by omega))

theorem div {a b : ℤ} {x y : K} (hx : Deep v a x) (hy : v y = WithZero.exp (-b)) :
    Deep v (a - b) (x / y) := by
  unfold Deep at *
  rw [map_div₀, hy, div_le_iff₀ (zero_lt_iff.2 WithZero.exp_ne_zero), ← WithZero.exp_add]
  convert hx using 2; ring

end Deep

theorem exists_ord {x : K} (hx : x ≠ 0) : ∃ a : ℤ, v x = WithZero.exp (-a) :=
  ⟨-WithZero.log (v x), by rw [neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).2 hx)]⟩

theorem ne_zero_of_val {a : ℤ} {x : K} (hx : v x = WithZero.exp a) : x ≠ 0 := by
  rintro rfl; exact WithZero.exp_ne_zero (hx.symm.trans (map_zero _))

namespace DeepP

theorem eval {a : ℤ} {f : K[X]} (hf : DeepP v a f) {x : K} (hx : Deep v 0 x) :
    Deep v a (f.eval x) := by
  rw [eval_eq_sum_range]
  refine Deep.sum fun i _ => ?_
  simpa using (hf i).mul (hx.pow i)

theorem add {a : ℤ} {f g : K[X]} (hf : DeepP v a f) (hg : DeepP v a g) : DeepP v a (f + g) :=
  fun i => by rw [coeff_add]; exact (hf i).add (hg i)

theorem sub {a : ℤ} {f g : K[X]} (hf : DeepP v a f) (hg : DeepP v a g) : DeepP v a (f - g) :=
  fun i => by rw [coeff_sub]; exact (hf i).sub (hg i)

theorem mul {a b : ℤ} {f g : K[X]} (hf : DeepP v a f) (hg : DeepP v b g) :
    DeepP v (a + b) (f * g) := fun i => by
  rw [coeff_mul]; exact Deep.sum fun p _ => (hf _).mul (hg _)

theorem C {a : ℤ} {x : K} (hx : Deep v a x) : DeepP v a (Polynomial.C x) := fun i => by
  rw [coeff_C]; split_ifs
  exacts [hx, Deep.zero a]

theorem one : DeepP v 0 1 := by simpa using C (Deep.one (v := v))

theorem X_sub_C {x : K} (hx : Deep v 0 x) : DeepP v 0 (X - Polynomial.C x) := fun i => by
  refine sub (fun i => ?_) (C hx) i
  rw [coeff_X]; split_ifs
  exacts [Deep.one, Deep.zero 0]

theorem prod {ι : Type*} (s : Finset ι) {f : ι → K[X]} (h : ∀ i ∈ s, DeepP v 0 (f i)) :
    DeepP v 0 (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    simpa using (h i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem derivative {a : ℤ} {f : K[X]} (hf : DeepP v a f) : DeepP v a f.derivative := fun i => by
  rw [coeff_derivative]
  have : Deep v 0 ((i : K) + 1) := Deep.of_le_one (by
    have := (natCast_mem v.valuationSubring (i + 1) : ((i + 1 : ℕ) : K) ∈ v.valuationSubring)
    rw [Valuation.mem_valuationSubring_iff] at this
    exact_mod_cast this)
  simpa using (hf (i + 1)).mul this

theorem exists_lift {f : K[X]} (hf : DeepP v 0 f) :
    ∃ F : v.valuationSubring[X], F.map (algebraMap v.valuationSubring K) = f :=
  (lifts_iff_coeff_lifts f).2 fun i => ⟨⟨f.coeff i, (hf i).le_one⟩, rfl⟩

end DeepP

theorem eval_lift (G : v.valuationSubring[X]) (z : v.valuationSubring) :
    (G.map (algebraMap v.valuationSubring K)).eval (z : K) = ((G.eval z : _) : K) :=
  eval_map_apply (algebraMap v.valuationSubring K) z

/-- `f(x) - f(y)` is at least as deep as `x - y`. -/
theorem DeepP.eval_sub {f : K[X]} (hf : DeepP v 0 f) {x y : K} (hx : Deep v 0 x)
    (hy : Deep v 0 y) {a : ℤ} (h : Deep v a (x - y)) : Deep v a (f.eval x - f.eval y) := by
  obtain ⟨F, rfl⟩ := hf.exists_lift
  obtain ⟨c, hc⟩ := sub_dvd_eval_sub (⟨x, hx.le_one⟩ : v.valuationSubring) ⟨y, hy.le_one⟩ F
  have hc' : (F.map (algebraMap v.valuationSubring K)).eval x -
      (F.map (algebraMap v.valuationSubring K)).eval y = (x - y) * c := by
    rw [eval_lift F ⟨x, hx.le_one⟩, eval_lift F ⟨y, hy.le_one⟩]
    exact congrArg (fun z : v.valuationSubring => (z : K)) hc
  rw [hc']
  simpa using h.mul (Deep.of_le_one (v := v) c.2)

theorem DeepP.taylor {f : K[X]} (hf : DeepP v 0 f) {x y : K} (hx : Deep v 0 x)
    (hy : Deep v 0 y) {a : ℤ} (h : Deep v a y) :
    Deep v (2 * a) (f.eval (x + y) - f.eval x - f.derivative.eval x * y) := by
  obtain ⟨F, rfl⟩ := hf.exists_lift
  obtain ⟨c, hc⟩ := binomExpansion F (⟨x, hx.le_one⟩ : v.valuationSubring) ⟨y, hy.le_one⟩
  have h1 : (F.map (algebraMap v.valuationSubring K)).eval (x + y) =
      ((F.eval (⟨x, hx.le_one⟩ + ⟨y, hy.le_one⟩) : _) : K) :=
    eval_lift F (⟨x, hx.le_one⟩ + ⟨y, hy.le_one⟩)
  rw [h1, eval_lift F ⟨x, hx.le_one⟩, derivative_map, eval_lift F.derivative ⟨x, hx.le_one⟩, hc]
  have : (((F.eval ⟨x, hx.le_one⟩ + F.derivative.eval ⟨x, hx.le_one⟩ * ⟨y, hy.le_one⟩ +
      c * ⟨y, hy.le_one⟩ ^ 2 : v.valuationSubring)) : K) - (F.eval ⟨x, hx.le_one⟩ : _) -
      (F.derivative.eval ⟨x, hx.le_one⟩ : _) * y = c * y ^ 2 := by push_cast; ring
  rw [this]
  simpa using (Deep.of_le_one (v := v) c.2).mul (h.pow 2)

/-- Newton's method. If `f'(x₀)` has order `d` and `f(x₀)` has order at least `d + e` with
`e > d`, then `f` has a root congruent to `x₀` to order `e`. -/
theorem newton
    (hcomp : ∀ g : ℕ → K, (∀ m n : ℕ, m ≤ n → Deep v m (g n - g m)) →
      ∃ x : K, ∀ n : ℕ, Deep v n (x - g n))
    {f : K[X]} (hf : DeepP v 0 f) {x₀ : K} (hx₀ : Deep v 0 x₀) {d e : ℤ} (hd0 : 0 ≤ d)
    (hde : d < e) (hd : v (f.derivative.eval x₀) = WithZero.exp (-d))
    (he : Deep v (d + e) (f.eval x₀)) : ∃ x : K, f.eval x = 0 ∧ Deep v e (x - x₀) := by
  set D := f.derivative.eval x₀ with hD
  have hD0 : D ≠ 0 := ne_zero_of_val hd
  let step : K → K := fun x => x + -(f.eval x / D)
  let g : ℕ → K := fun m => step^[m] x₀
  have hg : ∀ m, g (m + 1) = g m + -(f.eval (g m) / D) := fun m =>
    Function.iterate_succ_apply' step m x₀
  have key : ∀ m : ℕ, Deep v e (g m - x₀) ∧ Deep v (d + e + m) (f.eval (g m)) ∧
      Deep v (e + m) (g (m + 1) - g m) := by
    have aux : ∀ m : ℕ, Deep v e (g m - x₀) → Deep v (d + e + m) (f.eval (g m)) →
        Deep v (e + m) (g (m + 1) - g m) ∧ Deep v (d + e + (m + 1 : ℕ)) (f.eval (g (m + 1))) := by
      intro m h1 h2
      have hx : Deep v 0 (g m) := by simpa using (h1.mono (by omega)).add hx₀
      have hy : Deep v (e + m) (-(f.eval (g m) / D)) := ((h2.div hd).neg).mono (by omega)
      rw [hg]
      refine ⟨by rwa [add_sub_cancel_left], ?_⟩
      have ht := hf.taylor hx (hy.mono (by omega)) hy
      have hder : Deep v e (f.derivative.eval (g m) - D) := hf.derivative.eval_sub hx hx₀ h1
      have h3 := hder.mul hy
      have h4 : D * -(f.eval (g m) / D) = -f.eval (g m) := by field_simp
      have := ((ht.mono (b := e + (e + m)) (by omega)).add h3)
      rw [show f.eval (g m + -(f.eval (g m) / D)) - f.eval (g m) -
          f.derivative.eval (g m) * -(f.eval (g m) / D) +
          (f.derivative.eval (g m) - D) * -(f.eval (g m) / D) =
          f.eval (g m + -(f.eval (g m) / D)) - (f.eval (g m) + D * -(f.eval (g m) / D)) by ring,
        h4, add_neg_cancel, sub_zero] at this
      exact this.mono (by push_cast; omega)
    intro m
    induction m with
    | zero =>
      have h1 : Deep v e (g 0 - x₀) := by simpa [g] using Deep.zero (v := v) e
      have h2 : Deep v (d + e + (0 : ℕ)) (f.eval (g 0)) := by simpa [g] using he
      exact ⟨h1, h2, (aux 0 h1 h2).1⟩
    | succ m ih =>
      have h1 : Deep v e (g (m + 1) - x₀) := by
        simpa using (ih.2.2.mono (by omega)).add ih.1
      have h2 := (aux m ih.1 ih.2.1).2
      exact ⟨h1, h2, (aux _ h1 h2).1⟩
  obtain ⟨x, hx⟩ := hcomp g fun m n hmn => by
    induction n, hmn using Nat.le_induction with
    | base => simpa using Deep.zero (v := v) m
    | succ n hn ih => simpa using ((key n).2.2.mono (by omega)).add ih
  have hxe : Deep v e (x - x₀) := by
    have := ((hx e.toNat).mono (show e ≤ e.toNat by omega)).add (key e.toNat).1
    simpa using this
  refine ⟨x, Deep.eq_zero (v := v) fun m => ?_, hxe⟩
  have hxi : Deep v 0 x := by simpa using (hxe.mono (by omega)).add hx₀
  have hgi : Deep v 0 (g m) := by simpa using ((key m).1.mono (by omega)).add hx₀
  simpa using (hf.eval_sub hxi hgi (hx m)).add ((key m).2.1.mono (by omega))

end

end ClassField.Nw
