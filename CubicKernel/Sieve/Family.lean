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

@[expose] public section

/-!
# The family of cubic polynomials

`g(z) = z³ + N P z² + (P + N Q) z + Q` and `f(x) = N³ g((x-1)/N) = x³ + b x² + c x - 1`,
the residue classes of `(P, Q)` modulo the primes dividing `N`, and the location of the
real roots of `f` when `b, c ∈ [X/2, 3X/4]` (Section 3 and Lemma 3(c)).
-/

namespace CubicKernel.Arith

open Polynomial

/-! ## Coefficients -/

section Coeff

variable {R : Type*} [CommRing R]

/-- The coefficient `b = -3 + N² P` of `f`. -/
def coefB (N P : R) : R := -3 + N ^ 2 * P

/-- The coefficient `c = 3 - N² P + N³ Q` of `f`. -/
def coefC (N P Q : R) : R := 3 - N ^ 2 * P + N ^ 3 * Q

/-- Evaluation of `g`. -/
def evalG (N P Q z : R) : R := z ^ 3 + N * P * z ^ 2 + (P + N * Q) * z + Q

/-- Evaluation of `f`. -/
def evalF (b c x : R) : R := x ^ 3 + b * x ^ 2 + c * x - 1

/-- The discriminant of `x³ + a x² + b x + c`. -/
def disc3 (a b c : R) : R := 18 * a * b * c - 4 * a ^ 3 * c + a ^ 2 * b ^ 2 - 4 * b ^ 3 - 27 * c ^ 2

/-- The discriminant of `f`. -/
def discF (b c : R) : R := disc3 b c (-1)

/-- The discriminant of `g`. -/
def discG (N P Q : R) : R := disc3 (N * P) (P + N * Q) Q

theorem evalF_eq (N P Q z : R) :
    evalF (coefB N P) (coefC N P Q) (1 + N * z) = N ^ 3 * evalG N P Q z := by
  unfold evalF evalG coefB coefC; ring

theorem discF_eq (N P Q : R) : discF (coefB N P) (coefC N P Q) = N ^ 6 * discG N P Q := by
  unfold discF discG disc3 coefB coefC; ring

theorem disc3_roots (r s t : R) :
    disc3 (-(r + s + t)) (r * s + r * t + s * t) (-(r * s * t)) =
      ((r - s) * (r - t) * (s - t)) ^ 2 := by
  unfold disc3; ring

theorem evalG_zero (P Q z : R) : evalG 0 P Q z = z ^ 3 + P * z + Q := by
  unfold evalG; ring

theorem map_coefB {S : Type*} [CommRing S] (φ : R →+* S) (N P : R) :
    φ (coefB N P) = coefB (φ N) (φ P) := by simp [coefB, map_ofNat]

theorem map_coefC {S : Type*} [CommRing S] (φ : R →+* S) (N P Q : R) :
    φ (coefC N P Q) = coefC (φ N) (φ P) (φ Q) := by simp [coefC, map_ofNat]

theorem map_evalG {S : Type*} [CommRing S] (φ : R →+* S) (N P Q z : R) :
    φ (evalG N P Q z) = evalG (φ N) (φ P) (φ Q) (φ z) := by simp [evalG]

theorem map_evalF {S : Type*} [CommRing S] (φ : R →+* S) (b c x : R) :
    φ (evalF b c x) = evalF (φ b) (φ c) (φ x) := by simp [evalF]

theorem map_disc3 {S : Type*} [CommRing S] (φ : R →+* S) (a b c : R) :
    φ (disc3 a b c) = disc3 (φ a) (φ b) (φ c) := by simp [disc3, map_ofNat]

/-- The monic cubic `X³ + a X² + b X + c`. -/
noncomputable def cubicP (a b c : R) : R[X] := X ^ 3 + C a * X ^ 2 + C b * X + C c

/-- The polynomial `g`. -/
noncomputable def polyG (N P Q : R) : R[X] := cubicP (N * P) (P + N * Q) Q

/-- The polynomial `f`. -/
noncomputable def polyF (b c : R) : R[X] := cubicP b c (-1)

theorem cubic_map {S : Type*} [CommRing S] (φ : R →+* S) (a b c : R) :
    (cubicP a b c).map φ = cubicP (φ a) (φ b) (φ c) := by simp [cubicP]

@[simp] theorem eval_cubicP (a b c x : R) :
    (cubicP a b c).eval x = x ^ 3 + a * x ^ 2 + b * x + c := by simp [cubicP]

theorem eval_polyG (N P Q z : R) : (polyG N P Q).eval z = evalG N P Q z := by
  simp [polyG, evalG]

theorem eval_polyF (b c x : R) : (polyF b c).eval x = evalF b c x := by
  simp [polyF, evalF, sub_eq_add_neg]

theorem aeval_cubicP {S : Type*} [CommRing S] [Algebra R S] (a b c : R) (x : S) :
    aeval x (cubicP a b c) =
      x ^ 3 + algebraMap R S a * x ^ 2 + algebraMap R S b * x + algebraMap R S c := by
  simp [cubicP]

theorem cubicP_monic (a b c : R) : (cubicP a b c).Monic := by
  unfold cubicP; monicity!

theorem cubicP_natDegree [Nontrivial R] (a b c : R) : (cubicP a b c).natDegree = 3 := by
  unfold cubicP; compute_degree!

theorem cubicP_eq_mul (r s t : R) :
    cubicP (-(r + s + t)) (r * s + r * t + s * t) (-(r * s * t)) =
      (X - C r) * (X - C s) * (X - C t) := by
  simp only [cubicP, map_neg, map_add, map_mul]; ring

end Coeff

/-- Over a domain and for `N ≠ 0`, `(b, c)` determines `(P, Q)`. -/
theorem coef_injective {R : Type*} [CommRing R] [IsDomain R] {N : R} (hN : N ≠ 0)
    {P Q P' Q' : R} (hb : coefB N P = coefB N P') (hc : coefC N P Q = coefC N P' Q') :
    P = P' ∧ Q = Q' := by
  unfold coefB at hb
  obtain rfl : P = P' := mul_left_cancel₀ (pow_ne_zero 2 hN) (add_left_cancel hb)
  unfold coefC at hc
  exact ⟨rfl, mul_left_cancel₀ (pow_ne_zero 3 hN) (add_left_cancel hc)⟩

/-- A cubic over a field without roots is irreducible. -/
theorem cubicP_irreducible {K : Type*} [Field K] {a b c : K}
    (h : ∀ x : K, x ^ 3 + a * x ^ 2 + b * x + c ≠ 0) : Irreducible (cubicP a b c) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [cubicP_natDegree]; decide
  · intro x hx; exact h x (by simpa [IsRoot] using hx)

/-! ## Real roots -/

/-- The window `X/2 ≤ b, c ≤ 3X/4` with `X ≥ 100`. -/
structure InBox (X b c : ℝ) : Prop where
  large : 100 ≤ X
  b_ge : X / 2 ≤ b
  b_le : b ≤ 3 * X / 4
  c_ge : X / 2 ≤ c
  c_le : c ≤ 3 * X / 4

/-- The three real roots of `f` in the intervals of Lemma 3(c). -/
structure Roots (X b c r₁ r₂ r₃ : ℝ) : Prop where
  r₁_gt : -X < r₁
  r₁_lt : r₁ < -X / 4
  r₂_gt : -2 < r₂
  r₂_lt : r₂ < -1 / 2
  r₃_gt : 1 / X < r₃
  r₃_lt : r₃ < 3 / X
  sum : r₁ + r₂ + r₃ = -b
  sum₂ : r₁ * r₂ + r₁ * r₃ + r₂ * r₃ = c
  prod : r₁ * r₂ * r₃ = 1

theorem exists_root_between {b c u v : ℝ} (huv : u ≤ v)
    (h : evalF b c u * evalF b c v < 0) : ∃ r, u < r ∧ r < v ∧ evalF b c r = 0 := by
  have hcont : ContinuousOn (evalF b c) (Set.Icc u v) := by
    unfold evalF; fun_prop
  have key : ∃ r ∈ Set.Icc u v, evalF b c r = 0 := by
    rcases mul_neg_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact intermediate_value_Icc' huv hcont ⟨h2.le, h1.le⟩
    · exact intermediate_value_Icc huv hcont ⟨h1.le, h2.le⟩
  obtain ⟨r, ⟨h1, h2⟩, hr⟩ := key
  refine ⟨r, h1.lt_of_ne ?_, h2.lt_of_ne ?_, hr⟩ <;> rintro rfl <;> simp [hr] at h

namespace InBox

variable {X b c : ℝ} (h : InBox X b c)
include h

theorem pos : 0 < X := by linarith [h.large]

theorem at_neg : evalF b c (-X) < 0 := by
  obtain ⟨hX, -, hb, hc, -⟩ := h
  unfold evalF
  nlinarith [mul_nonneg (sub_nonneg.2 hb) (sq_nonneg X), mul_nonneg (sub_nonneg.2 hc) (show 0 ≤ X by linarith),
    mul_nonneg (sq_nonneg X) (show 0 ≤ X by linarith)]

theorem at_neg_quarter : 0 < evalF b c (-X / 4) := by
  obtain ⟨hX, hb, -, -, hc⟩ := h
  unfold evalF
  have h1 := mul_nonneg (sub_nonneg.2 hb) (sq_nonneg X)
  have h2 := mul_nonneg (sub_nonneg.2 hc) (show 0 ≤ X by linarith)
  have h3 := mul_nonneg (sub_nonneg.2 hX) (sq_nonneg X)
  nlinarith

theorem at_neg_two : 0 < evalF b c (-2) := by
  obtain ⟨hX, hb, -, -, hc⟩ := h
  unfold evalF; linarith

theorem at_neg_half : evalF b c (-1 / 2) < 0 := by
  obtain ⟨hX, -, hb, hc, -⟩ := h
  unfold evalF; linarith

theorem at_inv : evalF b c (1 / X) < 0 := by
  obtain ⟨hX, -, hb, -, hc⟩ := h
  have hX0 : 0 < X := by linarith
  have e : evalF b c (1 / X) * X ^ 3 = 1 + b * X + c * X ^ 2 - X ^ 3 := by
    unfold evalF; field_simp
  have : evalF b c (1 / X) * X ^ 3 < 0 := by
    rw [e]
    have h1 := mul_nonneg (sub_nonneg.2 hb) hX0.le
    have h2 := mul_nonneg (sub_nonneg.2 hc) (sq_nonneg X)
    have h3 := mul_nonneg (sub_nonneg.2 hX) (sq_nonneg X)
    nlinarith
  exact neg_of_mul_neg_left this (by positivity)

theorem at_three_inv : 0 < evalF b c (3 / X) := by
  obtain ⟨hX, hb, -, hc, -⟩ := h
  have hX0 : 0 < X := by linarith
  have hb0 : 0 ≤ b := by linarith
  have : 3 / 2 ≤ c * (3 / X) := by
    rw [mul_div_assoc', le_div_iff₀ hX0]; linarith
  unfold evalF
  have : 0 ≤ (3 / X) ^ 3 + b * (3 / X) ^ 2 := by positivity
  linarith

/-- Lemma 3(c): `f` has three real roots in the stated intervals. -/
theorem exists_rootsF : ∃ r₁ r₂ r₃, Roots X b c r₁ r₂ r₃ := by
  have hX := h.large
  have hX0 := h.pos
  obtain ⟨r₁, a1, a2, e1⟩ := exists_root_between (show -X ≤ -X / 4 by linarith)
    (mul_neg_of_neg_of_pos h.at_neg h.at_neg_quarter)
  obtain ⟨r₂, b1, b2, e2⟩ := exists_root_between (show (-2 : ℝ) ≤ -1 / 2 by norm_num)
    (mul_neg_of_pos_of_neg h.at_neg_two h.at_neg_half)
  obtain ⟨r₃, c1, c2, e3⟩ := exists_root_between
    (show 1 / X ≤ 3 / X from div_le_div_of_nonneg_right (by norm_num) hX0.le)
    (mul_neg_of_neg_of_pos h.at_inv h.at_three_inv)
  have c0 : 0 < r₃ := lt_trans (by positivity) c1
  have d12 : r₂ - r₁ ≠ 0 := by intro e; linarith
  have d13 : r₃ - r₁ ≠ 0 := by intro e; linarith
  have d23 : r₃ - r₂ ≠ 0 := by intro e; linarith
  unfold evalF at e1 e2 e3
  have q12 : r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2 + b * (r₁ + r₂) + c = 0 :=
    (mul_eq_zero.1 (by linear_combination e2 - e1)).resolve_left d12
  have q13 : r₁ ^ 2 + r₁ * r₃ + r₃ ^ 2 + b * (r₁ + r₃) + c = 0 :=
    (mul_eq_zero.1 (by linear_combination e3 - e1)).resolve_left d13
  have s : r₁ + r₂ + r₃ = -b := by
    have : r₁ + r₂ + r₃ + b = 0 :=
      (mul_eq_zero.1 (by linear_combination q13 - q12)).resolve_left d23
    linarith
  have s2 : r₁ * r₂ + r₁ * r₃ + r₂ * r₃ = c := by linear_combination -q12 + (r₁ + r₂) * s
  have p : r₁ * r₂ * r₃ = 1 := by linear_combination e1 - r₁ ^ 2 * s + r₁ * s2
  exact ⟨r₁, r₂, r₃, a1, a2, b1, b2, c1, c2, s, s2, p⟩

end InBox

namespace Roots

variable {X b c r₁ r₂ r₃ : ℝ} (R : Roots X b c r₁ r₂ r₃)
include R

theorem evalF_eq (x : ℝ) : evalF b c x = (x - r₁) * (x - r₂) * (x - r₃) := by
  unfold evalF; linear_combination x ^ 2 * R.sum - x * R.sum₂ + R.prod

theorem root_cases {x : ℝ} (hx : evalF b c x = 0) : x = r₁ ∨ x = r₂ ∨ x = r₃ := by
  rw [R.evalF_eq] at hx
  simpa [sub_eq_zero, or_assoc] using hx

theorem discF_eq : discF b c = ((r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃)) ^ 2 := by
  rw [← disc3_roots, R.sum, R.sum₂, R.prod, neg_neg]; rfl

theorem r₃_bounds (hX : 100 ≤ X) : 0 < r₃ ∧ r₃ < 1 := by
  have hX0 : 0 < X := by linarith
  refine ⟨lt_trans (by positivity) R.r₃_gt, lt_trans R.r₃_lt ?_⟩
  rw [div_lt_one hX0]; linarith

/-- Lemma 3(c): the discriminant of `f` is comparable to `X⁴`. -/
theorem discF_bounds (hX : 100 ≤ X) : X ^ 4 / 10 ^ 4 ≤ discF b c ∧ discF b c ≤ 36 * X ^ 4 := by
  obtain ⟨c0, c1⟩ := R.r₃_bounds hX
  have := R.r₁_gt; have := R.r₁_lt; have := R.r₂_gt; have := R.r₂_lt
  have e : discF b c = ((r₂ - r₁) * (r₃ - r₁) * (r₃ - r₂)) ^ 2 := by rw [R.discF_eq]; ring
  rw [e]
  have lo : X / 5 * (X / 4) * (1 / 2) ≤ (r₂ - r₁) * (r₃ - r₁) * (r₃ - r₂) := by
    have : 0 ≤ (r₂ - r₁) * (r₃ - r₁) := mul_nonneg (by linarith) (by linarith)
    gcongr <;> linarith
  have hi : (r₂ - r₁) * (r₃ - r₁) * (r₃ - r₂) ≤ X * (2 * X) * 3 := by
    have : 0 ≤ r₂ - r₁ := by linarith
    have : 0 ≤ r₃ - r₁ := by linarith
    have : 0 ≤ r₃ - r₂ := by linarith
    gcongr <;> linarith
  have h0 : 0 ≤ X / 5 * (X / 4) * (1 / 2) := by
    have : 0 ≤ X := by linarith
    positivity
  constructor
  · have := pow_le_pow_left₀ h0 lo 2
    nlinarith [pow_nonneg (show 0 ≤ X by linarith) 4]
  · have := pow_le_pow_left₀ (h0.trans lo) hi 2
    nlinarith

/-- The logarithms of the absolute values of the roots lie within `log 4` of
`(log X, 0, -log X)`. -/
theorem log_bounds (hX : 100 ≤ X) :
    |Real.log (|r₁|) - Real.log X| < Real.log 4 ∧ |Real.log (|r₂|)| < Real.log 4 ∧
      |Real.log (|r₃|) + Real.log X| < Real.log 4 := by
  have hX0 : 0 < X := by linarith
  obtain ⟨c0, -⟩ := R.r₃_bounds hX
  have a1 := R.r₁_gt; have a2 := R.r₁_lt; have b1 := R.r₂_gt; have b2 := R.r₂_lt
  have c1 := R.r₃_gt; have c2 := R.r₃_lt
  rw [abs_of_neg (show r₁ < 0 by linarith), abs_of_neg (show r₂ < 0 by linarith),
    abs_of_pos c0]
  have l4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  refine ⟨abs_lt.2 ⟨?_, ?_⟩, abs_lt.2 ⟨?_, ?_⟩, abs_lt.2 ⟨?_, ?_⟩⟩
  · have : Real.log (X / 4) < Real.log (-r₁) := Real.log_lt_log (by positivity) (by linarith)
    rw [Real.log_div hX0.ne' (by norm_num)] at this; linarith
  · have := Real.log_lt_log (show 0 < -r₁ by linarith) (show -r₁ < X by linarith); linarith
  · have : Real.log (1 / 4) < Real.log (-r₂) := Real.log_lt_log (by norm_num) (by linarith)
    rw [one_div, Real.log_inv] at this; exact this
  · exact Real.log_lt_log (by linarith) (by linarith)
  · have : Real.log (1 / X) < Real.log r₃ := Real.log_lt_log (by positivity) c1
    rw [one_div, Real.log_inv] at this; linarith
  · have : Real.log r₃ < Real.log (4 / X) :=
      Real.log_lt_log c0 (c2.trans (div_lt_div_of_pos_right (by norm_num) hX0))
    rw [Real.log_div (by norm_num) hX0.ne'] at this; linarith

end Roots

/-! ## Residue classes modulo a prime -/

section Residue

variable {p : ℕ} [hp : Fact p.Prime]

/-- The depressed cubic `z³ + P z + Q` over `ZMod p`. -/
def dep {K : Type*} [CommRing K] (P Q z : K) : K := z ^ 3 + P * z + Q

/-- The discriminant of the depressed cubic. -/
def depDisc {K : Type*} [CommRing K] (P Q : K) : K := -4 * P ^ 3 - 27 * Q ^ 2

theorem discG_of_dvd {N P Q : ℤ} (hN : (p : ℤ) ∣ N) :
    ((discG N P Q : ℤ) : ZMod p) = depDisc (P : ZMod p) (Q : ZMod p) := by
  have : (N : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd N p).2 hN
  simp only [discG, disc3, depDisc]
  push_cast
  rw [this]; ring

theorem evalG_of_dvd {N P Q z : ℤ} (hN : (p : ℤ) ∣ N) :
    ((evalG N P Q z : ℤ) : ZMod p) = dep (P : ZMod p) (Q : ZMod p) (z : ZMod p) := by
  have : (N : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd N p).2 hN
  simp only [evalG, dep]
  push_cast
  rw [this]; ring

theorem depDisc_factor {K : Type*} [CommRing K] (r e : K) :
    depDisc (e - r ^ 2) (-(r * e)) = (r ^ 2 - 4 * e) * (2 * r ^ 2 + e) ^ 2 := by
  unfold depDisc; ring

theorem dep_factor {K : Type*} [CommRing K] (r e z : K) :
    dep (e - r ^ 2) (-(r * e)) z = (z - r) * (z ^ 2 + r * z + e) := by
  unfold dep; ring

theorem small_ne_zero {k : ℕ} (hk : 0 < k) (hkp : k < p) : (k : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt hk hkp

/-- The class used at the primes of `Qv`: `z³ - 7z + 6 = (z-1)(z-2)(z+3)`. -/
theorem split_class (h7 : 7 ≤ p) :
    (∀ z : ZMod p, dep (-7) 6 z = (z - 1) * (z - 2) * (z + 3)) ∧
      depDisc (-7 : ZMod p) 6 ≠ 0 ∧
      (1 : ZMod p) ≠ 2 ∧ (1 : ZMod p) ≠ -3 ∧ (2 : ZMod p) ≠ -3 := by
  have h4 : (4 : ZMod p) ≠ 0 := by exact_mod_cast small_ne_zero (p := p) (k := 4) (by norm_num) (by omega)
  have h5 : (5 : ZMod p) ≠ 0 := by exact_mod_cast small_ne_zero (p := p) (k := 5) (by norm_num) (by omega)
  have h1 : (1 : ZMod p) ≠ 2 := by
    intro e; exact one_ne_zero (show (1 : ZMod p) = 0 by linear_combination -e)
  refine ⟨fun z => by unfold dep; ring, ?_, h1, fun e => h4 (by linear_combination e),
    fun e => h5 (by linear_combination e)⟩
  have : depDisc (-7 : ZMod p) 6 = 4 * 4 * 5 * 5 := by unfold depDisc; ring
  rw [this]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h4 h4) h5) h5

/-- Every depressed cubic with a root factors as `(z - r)(z² + r z + e)`. -/
theorem exists_factor {K : Type*} [CommRing K] {P Q r : K} (h : dep P Q r = 0) :
    ∃ e, P = e - r ^ 2 ∧ Q = -(r * e) :=
  ⟨P + r ^ 2, by ring, by unfold dep at h; linear_combination h⟩

/-- Over every prime field some depressed cubic has no root. -/
theorem exists_rootless : ∃ P Q : ZMod p, ∀ z, dep P Q z ≠ 0 := by
  by_contra hno
  push Not at hno
  let φ : ZMod p × ZMod p → ZMod p × ZMod p := fun re => (re.2 - re.1 ^ 2, -(re.1 * re.2))
  have hsurj : Function.Surjective φ := by
    rintro ⟨P, Q⟩
    obtain ⟨r, hr⟩ := hno P Q
    obtain ⟨e, rfl, rfl⟩ := exists_factor hr
    exact ⟨(r, e), rfl⟩
  have hinj := Finite.injective_iff_surjective.2 hsurj
  have := @hinj (0, -1) (1, 0) (by simp [φ])
  simp at this

/-- A depressed cubic without roots has nonzero discriminant. -/
theorem depDisc_ne_zero {P Q : ZMod p} (h : ∀ z, dep P Q z ≠ 0) : depDisc P Q ≠ 0 := by
  intro hd
  unfold depDisc at hd
  by_cases h2 : p = 2
  · subst h2
    have key : ∀ P Q : ZMod 2, (∀ z, z ^ 3 + P * z + Q ≠ 0) → -4 * P ^ 3 - 27 * Q ^ 2 ≠ 0 := by
      decide +revert
    exact key P Q h hd
  by_cases h3 : p = 3
  · subst h3
    have key : ∀ P Q : ZMod 3, (∀ z, z ^ 3 + P * z + Q ≠ 0) → -4 * P ^ 3 - 27 * Q ^ 2 ≠ 0 := by
      decide +revert
    exact key P Q h hd
  have n2 : (2 : ZMod p) ≠ 0 := fun e => h2 ((Nat.prime_dvd_prime_iff_eq hp.out
    Nat.prime_two).1 ((ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast e)))
  have n3 : (3 : ZMod p) ≠ 0 := fun e => h3 ((Nat.prime_dvd_prime_iff_eq hp.out
    Nat.prime_three).1 ((ZMod.natCast_eq_zero_iff 3 p).1 (by exact_mod_cast e)))
  by_cases hP : P = 0
  · subst hP
    have : (3 : ZMod p) ^ 3 * Q ^ 2 = 0 := by linear_combination -hd
    have hQ : Q = 0 := by
      simpa [n3] using this
    exact h 0 (by simp [dep, hQ])
  · apply h (-3 * Q / (2 * P))
    have e : dep P Q (-3 * Q / (2 * P)) * (2 * P) ^ 3 = Q * (-4 * P ^ 3 - 27 * Q ^ 2) := by
      unfold dep; field_simp; ring
    rw [hd, mul_zero] at e
    exact (mul_eq_zero.1 e).resolve_right (pow_ne_zero _ (mul_ne_zero n2 hP))

/-- The class used at the primes where `g` is to be irreducible. -/
theorem exists_irreducible_class :
    ∃ P Q : ZMod p, (∀ z, dep P Q z ≠ 0) ∧ depDisc P Q ≠ 0 := by
  obtain ⟨P, Q, h⟩ := exists_rootless (p := p)
  exact ⟨P, Q, h, depDisc_ne_zero h⟩

theorem two_ne_zero_of_five_le (h5 : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  exact_mod_cast small_ne_zero (p := p) (k := 2) (by norm_num) (by omega)

/-- The class used at `q₀`: `g = (z-1)(z² + z + e)` with an irreducible quadratic factor. -/
theorem exists_mixed_class (h5 : 5 ≤ p) :
    ∃ P Q e : ZMod p, (∀ z, dep P Q z = (z - 1) * (z ^ 2 + z + e)) ∧
      (∀ z, z ^ 2 + z + e ≠ 0) ∧ depDisc P Q ≠ 0 := by
  have n2 := two_ne_zero_of_five_le h5
  have n4 : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by norm_num]; exact mul_ne_zero n2 n2
  obtain ⟨d, hd⟩ := FiniteField.exists_nonsquare (F := ZMod p)
    (by rw [ZMod.ringChar_zmod_n]; omega)
  obtain ⟨e, he⟩ : ∃ e : ZMod p, e = (1 - d) / 4 := ⟨_, rfl⟩
  have hde : (1 : ZMod p) ^ 2 - 4 * e = d := by rw [he]; field_simp; ring
  have hq : ∀ z, z ^ 2 + z + e ≠ 0 := fun z hz =>
    hd ⟨2 * z + 1, by linear_combination -hde - 4 * hz⟩
  refine ⟨e - 1 ^ 2, -(1 * e), e, fun z => by rw [dep_factor]; ring, hq, ?_⟩
  rw [depDisc_factor, hde]
  refine mul_ne_zero ?_ (pow_ne_zero _ fun h => hq 1 (by linear_combination h))
  rintro rfl
  exact hd ⟨0, by simp⟩

end Residue

end CubicKernel.Arith
