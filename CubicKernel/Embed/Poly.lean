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

public import CubicKernel.Base
public import CubicKernel.Algebra.Place

@[expose] public section

/-! # Cubic polynomials with integer coefficients -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace CubicKernel.Layers.EM

open Polynomial CubicKernel.Core CubicKernel.Defs

noncomputable section

variable (a b c : ℤ)

/-- `X³ + a X² + b X + c`. -/
def pol {R : Type} [CommRing R] : R[X] := X ^ 3 + C (a : R) * X ^ 2 + C (b : R) * X + C (c : R)

/-- `z³ + a z² + b z + c`. -/
def ev {R : Type} [Ring R] (z : R) : R := z ^ 3 + a * z ^ 2 + b * z + c

theorem pol_natDegree {R : Type} [CommRing R] [Nontrivial R] : (pol a b c : R[X]).natDegree = 3 := by
  unfold pol; compute_degree!

theorem pol_monic {R : Type} [CommRing R] : (pol a b c : R[X]).Monic := by
  unfold pol; monicity!

theorem map_pol {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
    (pol a b c).map f = (pol a b c : S[X]) := by simp [pol]

theorem eval_pol {R : Type} [CommRing R] (z : R) : (pol a b c).eval z = ev a b c z := by
  simp [pol, ev]

theorem aeval_pol {R S : Type} [CommRing R] [Ring S] [Algebra R S] (z : S) :
    aeval z (pol a b c : R[X]) = ev a b c z := by simp [pol, ev]

variable {a b c}

theorem map_ev {R S : Type} [Ring R] [Ring S] (f : R →+* S) (z : R) :
    f (ev a b c z) = ev a b c (f z) := by simp [ev]

theorem pol_irr {F : Type} [Field F] (h : ∀ z : F, ev a b c z ≠ 0) :
    Irreducible (pol a b c : F[X]) :=
  irreducible_of_degree_le_three_of_not_isRoot (by rw [pol_natDegree]; decide)
    fun x hx ↦ h x ((eval_pol a b c x).symm.trans hx)

/-- A field containing a root of an irreducible cubic has degree divisible by `3`. -/
theorem three_dvd {F M : Type} [Field F] [Field M] [Algebra F M]
    (h : ∀ z : F, ev a b c z ≠ 0) {θ : M} (hθ : ev a b c θ = 0) : 3 ∣ Module.finrank F M := by
  have h0 : aeval θ (pol a b c : F[X]) = 0 := (aeval_pol a b c θ).trans hθ
  have hm := minpoly.eq_of_irreducible_of_monic (pol_irr h) h0 (pol_monic a b c)
  have := minpoly.degree_dvd (K := F) (x := θ) ⟨_, pol_monic a b c, h0⟩
  rwa [← hm, pol_natDegree] at this

theorem val_le_one {F : Type} [Field F] (w : Valuation F (WithZero (Multiplicative ℤ)))
    {z : F} (hz : ev a b c z = 0) : w z ≤ 1 := by
  by_contra hlt
  rw [not_le] at hlt
  have hint : ∀ n : ℤ, w (n : F) ≤ 1 := fun n ↦ (w.mem_integer_iff _).1 (intCast_mem w.integer n)
  have hle : ∀ (n : ℤ) (k : ℕ), k < 3 → w ((n : F) * z ^ k) < w (z ^ 3) := by
    intro n k hk
    rw [map_mul, map_pow, map_pow]
    exact (mul_le_of_le_one_left' (hint n)).trans_lt (pow_lt_pow_right₀ hlt hk)
  have h3 : z ^ 3 = -((a : F) * z ^ 2 + b * z ^ 1 + c * z ^ 0) := by
    unfold ev at hz; linear_combination hz
  have : w (z ^ 3) < w (z ^ 3) := by
    conv_lhs => rw [h3, Valuation.map_neg]
    exact Valuation.map_add_lt _ (Valuation.map_add_lt _ (hle a 2 (by omega))
      (hle b 1 (by omega))) (hle c 0 (by omega))
  exact lt_irrefl _ this

theorem val_ev_lt_one {F : Type} [Field F] (w : Valuation F (WithZero (Multiplicative ℤ)))
    {z : F} (hz : ev a b c z = 0) (n : ℤ) (hn : w (z - n) < 1) : w ((ev a b c n : ℤ) : F) < 1 := by
  have hint : ∀ n : ℤ, w (n : F) ≤ 1 := fun n ↦ (w.mem_integer_iff _).1 (intCast_mem w.integer n)
  have hz0 := val_le_one w hz
  have hmul : ∀ {x y : F}, w x ≤ 1 → w y ≤ 1 → w (x * y) ≤ 1 := fun hx hy ↦ by
    rw [map_mul]; exact mul_le_one' hx hy
  have hpow : ∀ {x : F}, w x ≤ 1 → w (x ^ 2) ≤ 1 := fun hx ↦ by
    rw [map_pow]; exact pow_le_one' hx 2
  have hc : ev a b c (n : F) = ((ev a b c n : ℤ) : F) := (map_ev (a := a) (b := b) (c := c) (Int.castRingHom F) n).symm
  have : ((ev a b c n : ℤ) : F) =
      -((z - n) * (z ^ 2 + z * n + (n : F) ^ 2 + a * (z + n) + b)) := by
    rw [← hc]; unfold ev at *; linear_combination hz
  rw [this, Valuation.map_neg, map_mul]
  refine (mul_le_of_le_one_right' ?_).trans_lt hn
  exact w.map_add_le (w.map_add_le (w.map_add_le (w.map_add_le (hpow hz0)
    (hmul hz0 (hint n))) (hpow (hint n))) (hmul (hint a) (w.map_add_le hz0 (hint n)))) (hint b)

/-- An inert cubic has no root in `ℚ_v`. -/
theorem no_root {v : Place} (h : InertMod v.prime a b c) (z : Kv v) : ev a b c z ≠ 0 := by
  intro hz
  obtain ⟨n, hn⟩ := CubicKernel.Arith.exists_int_near (CubicKernel.Arith.vdeep_zero_iff.2 (val_le_one Valued.v hz)) 1
  have hd' : VDeep v (1 : ℕ) ((ev a b c n : ℤ) : Kv v) :=
    CubicKernel.Arith.vdeep_one_iff.2 (val_ev_lt_one Valued.v hz n (CubicKernel.Arith.vdeep_one_iff.1 hn))
  rw [CubicKernel.Arith.vdeep_intCast_iff, pow_one] at hd'
  exact h n ((map_ev (Int.castRingHom (ZMod v.prime)) n).symm.trans
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hd'))

end

end CubicKernel.Layers.EM
