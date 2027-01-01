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

public import QuaternionKernel.Orbital.Units

/-!
# The element `t` of the family

`t = (x₀ + 2 c √F)/A` with `x₀ = A + 2c²z`, `F = z (A + c²z)`. Integrality, congruence and
valuations at finite places, dyadic places included.
-/

@[expose] public section

open NumberField NumberField.InfinitePlace Module IsDedekindDomain

namespace QuaternionKernel.Orbital

noncomputable section

open Polynomial in
/-- A root of `X² - a X + b` with integral coefficients is integral. -/
theorem isIntegral_of_quad {L : Type} [Field L] {y a b : L} (ha : IsIntegral ℤ a)
    (hb : IsIntegral ℤ b) (h : y ^ 2 - a * y + b = 0) : IsIntegral ℤ y := by
  let a' : integralClosure ℤ L := ⟨a, ha⟩
  let b' : integralClosure ℤ L := ⟨b, hb⟩
  have hm : (X ^ 2 - C a' * X + C b' : (integralClosure ℤ L)[X]).Monic := by monicity!
  have : IsIntegral (integralClosure ℤ L) y := ⟨_, hm, by
    simp only [eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
    exact h⟩
  exact isIntegral_trans y this

/-- The integer of `L` with a given value. -/
def mkInt {L : Type} [Field L] (y : L) (h : IsIntegral ℤ y) : 𝓞 L := ⟨y, h⟩

@[simp] theorem coe_mkInt {L : Type} [Field L] (y : L) (h : IsIntegral ℤ y) :
    (mkInt y h : L) = y := rfl

variable {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L] [_root_.Algebra k L]

/-- The image in `L` of an integer of `k`. -/
abbrev toL (k L : Type) [Field k] [Field L] [_root_.Algebra k L] : 𝓞 k →+* L :=
  (algebraMap k L).comp (algebraMap (𝓞 k) k)

omit [NumberField k] [NumberField L] in
theorem toL_apply (a : 𝓞 k) : toL k L a = algebraMap k L a := rfl

omit [NumberField k] [NumberField L] in
theorem isIntegral_toL (a : 𝓞 k) : IsIntegral ℤ (toL k L a) :=
  (algebraMap (𝓞 k) (𝓞 L) a).isIntegral_coe

namespace Quad

variable (Q : Quad k L)

theorem exists_of_fixed {x : L} (h : Q.σ x = x) : ∃ a : k, algebraMap k L a = x := by
  have := Q.isGalois
  exact (IsGalois.mem_range_algebraMap_iff_fixed x).2 fun τ =>
    (Q.eq_or_eq τ).elim (fun e => by rw [e]; rfl) fun e => e ▸ h

theorem exists_add_σ (x : L) : ∃ a : k, algebraMap k L a = x + Q.σ x :=
  Q.exists_of_fixed (by rw [map_add, σ_σ, add_comm])

/-- The trace `x + σ x`. -/
def tr (x : L) : k := (Q.exists_add_σ x).choose

theorem algebraMap_tr (x : L) : algebraMap k L (Q.tr x) = x + Q.σ x :=
  (Q.exists_add_σ x).choose_spec

theorem tr_eq {x : L} {a : k} (h : algebraMap k L a = x + Q.σ x) : Q.tr x = a :=
  (algebraMap k L).injective ((Q.algebraMap_tr x).trans h.symm)

theorem sq_eq {x : L} (hx : x * Q.σ x = 1) : x ^ 2 - algebraMap k L (Q.tr x) * x + 1 = 0 := by
  rw [algebraMap_tr]; linear_combination -hx

theorem σ_eq_inv {x : L} (hx : x * Q.σ x = 1) : Q.σ x = x⁻¹ := eq_inv_of_mul_eq_one_right hx

/-- `σ` negates square roots of nonsquares. -/
theorem σ_root {F : k} (hF : ¬ IsSquare F) {r : L} (hr : r ^ 2 = algebraMap k L F) :
    Q.σ r = -r := by
  have h : Q.σ r ^ 2 = r ^ 2 := by rw [← map_pow, hr, AlgEquiv.commutes]
  refine (sq_eq_sq_iff_eq_or_eq_neg.1 h).resolve_left fun e => hF ?_
  obtain ⟨a, rfl⟩ := Q.exists_of_fixed e
  exact ⟨a, (algebraMap k L).injective (by rw [← hr, map_mul, sq])⟩

/-- Coordinates with respect to any element moved by `σ`. -/
theorem exists_coords {r : L} (hr : Q.σ r ≠ r) (x : L) :
    ∃ a b : k, x = algebraMap k L a + algebraMap k L b * r := by
  have hd : r - Q.σ r ≠ 0 := sub_ne_zero.2 hr.symm
  obtain ⟨b, hb⟩ := Q.exists_of_fixed (x := (x - Q.σ x) / (r - Q.σ r)) (by
    rw [map_div₀, map_sub, map_sub, σ_σ, σ_σ, ← neg_sub x, ← neg_sub r, neg_div_neg_eq])
  obtain ⟨a, ha⟩ := Q.exists_of_fixed (x := x - algebraMap k L b * r) (by
    rw [map_sub, map_mul, AlgEquiv.commutes, hb]
    field_simp; ring)
  exact ⟨a, b, by rw [ha]; ring⟩

/-- Two embeddings agreeing on an element moved by `σ` agree. -/
theorem algHom_ext {D : Type} [Ring D] [_root_.Algebra k D] {r : L} (hr : Q.σ r ≠ r)
    {ψ ψ' : L →ₐ[k] D} (h : ψ r = ψ' r) : ψ = ψ' := by
  ext x
  obtain ⟨a, b, rfl⟩ := Q.exists_coords hr x
  simp only [map_add, map_mul, AlgHom.commutes, h]

/-- An integral element of norm one is a unit of `U^1`. -/
theorem exists_U1 {x : L} (hx : x * Q.σ x = 1) (hi : IsIntegral ℤ x) :
    ∃ u ∈ Q.U1, ((u : (𝓞 L)ˣ) : L) = x := by
  have hi' : IsIntegral ℤ (Q.σ x) := hi.map (Q.σ.toAlgHom.restrictScalars ℤ)
  let u : (𝓞 L)ˣ := ⟨mkInt x hi, mkInt _ hi', RingOfIntegers.ext hx,
    RingOfIntegers.ext ((mul_comm _ _).trans hx)⟩
  exact ⟨u, Units.ext (RingOfIntegers.ext hx), rfl⟩

/-- A norm-one element has reciprocal absolute values at conjugate places. -/
theorem conj_apply_of_norm {x : L} (hx : x * Q.σ x = 1) (v : InfinitePlace L) :
    Q.conj v x = (v x)⁻¹ := by
  rw [conj_apply, Q.σ_eq_inv hx, map_inv₀]

end Quad

theorem ne_zero_of_norm {Q : Quad k L} {x : L} (hx : x * Q.σ x = 1) : x ≠ 0 := by
  rintro rfl; simp at hx

theorem Split.lg_mul {Q : Quad k L} {ι : Type} (S : Split Q ι) {x y : L} (hx : x ≠ 0)
    (hy : y ≠ 0) : S.lg (x * y) = S.lg x + S.lg y := by
  funext i
  simp only [Split.lg, map_mul, Pi.add_apply]
  rw [Real.log_mul (pos_iff.2 hx).ne' (pos_iff.2 hy).ne', mul_add]

/-! ## The family -/

/-- A member `(A, c, z)` of the family together with a root `r` of `F` in `L`. -/
structure Fam (Q : Quad k L) where
  A : 𝓞 k
  c : 𝓞 k
  z : 𝓞 k
  r : L
  A_ne : A ≠ 0
  c_ne : c ≠ 0
  nonsq : ¬ IsSquare ((z * (A + c ^ 2 * z) : 𝓞 k) : k)
  r_sq : r ^ 2 = toL k L (z * (A + c ^ 2 * z))

/-- The trace `2 + 4c²z/A` of `t`. -/
def trT (A c z : 𝓞 k) : k := 2 + 4 * (c : k) ^ 2 * z / A

omit [NumberField k] in
theorem trT_eq {A : 𝓞 k} (hA : A ≠ 0) (c z : 𝓞 k) :
    trT A c z = 2 * ((A : k) + 2 * c ^ 2 * z) / A := by
  have : (A : k) ≠ 0 := by exact_mod_cast hA
  rw [trT]; field_simp; ring

namespace Fam

variable {Q : Quad k L} (f : Fam Q)

/-- `A t = x₀ + 2c√F`. -/
def At : L := toL k L (f.A + 2 * f.c ^ 2 * f.z) + toL k L (2 * f.c) * f.r

/-- The element `t`. -/
def t : L := f.At / toL k L f.A

theorem A_ne' : toL k L f.A ≠ 0 := by
  rw [toL_apply, map_ne_zero]; exact_mod_cast f.A_ne

theorem _root_.QuaternionKernel.Orbital.Quad.σ_toL (Q : Quad k L) (a : 𝓞 k) : Q.σ (toL k L a) = toL k L a := Q.σ.commutes _

theorem σ_r : Q.σ f.r = -f.r := Q.σ_root f.nonsq f.r_sq

theorem r_ne : f.r ≠ 0 := by
  intro h
  have := f.r_sq
  rw [h, zero_pow two_ne_zero, toL_apply, eq_comm, map_eq_zero] at this
  exact f.nonsq ⟨0, by rw [this, mul_zero]⟩

theorem A_mul_t : toL k L f.A * f.t = f.At := mul_div_cancel₀ _ f.A_ne'

theorem t_mul_σ : f.t * Q.σ f.t = 1 := by
  have hA := f.A_ne'
  have h := f.r_sq
  simp only [t, At, map_div₀, map_add, map_mul, Quad.σ_toL, f.σ_r]
  simp only [map_add, map_mul, map_pow, map_ofNat] at h ⊢
  field_simp
  linear_combination (-4 * toL k L f.c ^ 2) * h

theorem t_ne : f.t ≠ 0 := ne_zero_of_norm f.t_mul_σ

theorem σ_t_ne : Q.σ f.t ≠ f.t := by
  intro h
  have hA := f.A_ne'
  have hc : toL k L f.c ≠ 0 := by
    rw [toL_apply, map_ne_zero]; exact_mod_cast f.c_ne
  have hr := f.r_ne
  simp only [t, At, map_div₀, map_add, map_mul, Quad.σ_toL, f.σ_r, div_left_inj₀ hA] at h
  simp only [map_ofNat] at h
  have : (4 : L) * toL k L f.c * f.r = 0 := by linear_combination -h
  exact mul_ne_zero (mul_ne_zero (by norm_num) hc) hr this

theorem algebraMap_trT : algebraMap k L (trT f.A f.c f.z) = f.t + Q.σ f.t := by
  have hA := f.A_ne'
  simp only [t, At, map_div₀, map_add, map_mul, Quad.σ_toL, f.σ_r]
  simp only [trT, map_div₀, map_add, map_mul, map_pow, map_ofNat]
  rw [toL_apply] at hA
  simp only [toL_apply]
  field_simp; ring

theorem tr_t : Q.tr f.t = trT f.A f.c f.z := Q.tr_eq f.algebraMap_trT

theorem t_sq : f.t ^ 2 - algebraMap k L (trT f.A f.c f.z) * f.t + 1 = 0 :=
  f.tr_t ▸ Q.sq_eq f.t_mul_σ

theorem isIntegral_r : IsIntegral ℤ f.r :=
  IsIntegral.of_pow two_pos (f.r_sq ▸ isIntegral_toL _)

theorem isIntegral_At : IsIntegral ℤ (toL k L f.A * f.t) := by
  rw [A_mul_t]
  exact (isIntegral_toL _).add ((isIntegral_toL _).mul f.isIntegral_r)

/-- `A (t - 1) ∈ c O_L`. -/
theorem exists_sub_one : ∃ y : 𝓞 L, toL k L f.A * (f.t - 1) = toL k L f.c * y := by
  refine ⟨mkInt (toL k L (2 * f.c * f.z) + toL k L 2 * f.r)
    ((isIntegral_toL _).add ((isIntegral_toL _).mul f.isIntegral_r)), ?_⟩
  rw [mul_sub, A_mul_t, coe_mkInt, At]
  simp only [map_add, map_mul, map_pow, map_ofNat]; ring

/-- The same with a divisor of `c`. -/
theorem exists_sub_one_of_dvd {d : 𝓞 k} (hd : d ∣ f.c) :
    ∃ y : 𝓞 L, toL k L f.A * (f.t - 1) = toL k L d * y := by
  obtain ⟨e, he⟩ := hd
  obtain ⟨y, hy⟩ := f.exists_sub_one
  refine ⟨algebraMap (𝓞 k) (𝓞 L) e * y, ?_⟩
  rw [hy, he, map_mul, mul_assoc]; rfl

/-- If `4 ∣ b A`, then `(b A/4) t` is integral. -/
theorem isIntegral_quarter {b n : 𝓞 k} (h : b * f.A = 4 * n) :
    IsIntegral ℤ (toL k L n * f.t) := by
  refine isIntegral_of_quad (isIntegral_toL (2 * n + b * f.c ^ 2 * f.z))
    (isIntegral_toL (L := L) (n ^ 2)) ?_
  have hA := f.A_ne'
  have h' := congrArg (toL k L) h
  have ht := f.t_sq
  rw [f.algebraMap_trT] at ht
  have htr : toL k L f.A * (f.t + Q.σ f.t) = 2 * toL k L f.A + 4 * toL k L f.c ^ 2 *
      toL k L f.z := by
    rw [← f.algebraMap_trT, trT]
    rw [toL_apply] at hA
    simp only [toL_apply, map_div₀, map_add, map_mul, map_pow, map_ofNat]
    field_simp
  simp only [map_add, map_mul, map_pow, map_ofNat] at h' ⊢
  linear_combination toL k L n ^ 2 * ht +
    (toL k L n * f.t * toL k L b / 4) * htr -
    (toL k L n * f.t * (f.t + Q.σ f.t - 2) / 4) * h'

end Fam

/-! ## Valuations -/

section Val

variable (v : HeightOneSpectrum (𝓞 k))

theorem val_int (a : 𝓞 k) : v.valuation k (a : k) = v.intValuation a :=
  v.valuation_of_algebraMap _

theorem val_two_le : v.valuation k 2 ≤ 1 := by
  rw [← one_add_one_eq_two]
  exact Valuation.map_add_le _ (by simp) (by simp)

theorem val_four_ne : v.valuation k 4 ≠ 0 := (Valuation.ne_zero_iff _).2 (by norm_num)

variable {v} {A c z : 𝓞 k}

/-- At a place where `c`, `z` are units and `ord A > ord 4`, `ord (tr t) = ord 4 - ord A`. -/
theorem val_trT (hc : c ∉ v.asIdeal) (hz : z ∉ v.asIdeal)
    (hA : v.valuation k A < v.valuation k 4) (hA0 : A ≠ 0) :
    v.valuation k (trT A c z) = v.valuation k 4 / v.valuation k A := by
  have h1 : v.valuation k (4 * (c : k) ^ 2 * z / A) = v.valuation k 4 / v.valuation k A := by
    simp only [map_div₀, map_mul, map_pow, val_int, v.intValuation_eq_one_iff.2 hc,
      v.intValuation_eq_one_iff.2 hz, one_pow, mul_one]
  have hA' : v.valuation k A ≠ 0 := by rw [val_int]; exact v.intValuation_ne_zero _ hA0
  rw [trT, Valuation.map_add_eq_of_lt_right, h1]
  rw [h1]
  exact (val_two_le v).trans_lt ((one_lt_div₀ (zero_lt_iff.2 hA')).2 hA)

/-- The same in additive form: `ord A = j + ord 4` gives `ord (tr t) = -j`. -/
theorem val_trT_exp {j : ℕ} (hj : 1 ≤ j) (hc : c ∉ v.asIdeal) (hz : z ∉ v.asIdeal)
    (hA : v.valuation k A = WithZero.exp (-(j : ℤ)) * v.valuation k 4) :
    v.valuation k (trT A c z) = WithZero.exp (j : ℤ) := by
  have h4 := val_four_ne v
  have hA0 : A ≠ 0 := by
    rintro rfl
    rw [val_int, map_zero] at hA
    exact mul_ne_zero WithZero.exp_ne_zero h4 hA.symm
  have hlt : v.valuation k A < v.valuation k 4 := by
    rw [hA]
    exact mul_lt_of_lt_one_left (zero_lt_iff.2 h4) (WithZero.exp_lt_one_iff.2 (by omega))
  rw [val_trT hc hz hlt hA0, hA, WithZero.exp_neg, mul_comm, div_mul_cancel_left₀ h4, inv_inv]

/-- A denominator `b` prime to `v` with `4 ∣ b A`. -/
theorem exists_quarter (hA : v.valuation k A ≤ v.valuation k 4) :
    ∃ b n : 𝓞 k, b ∉ v.asIdeal ∧ b * A = 4 * n := by
  obtain ⟨n, b, h⟩ := v.exists_primeCompl_mul_eq_of_integer (K := k) ((A : k) / 4)
    (by rw [map_div₀]; exact div_le_one_of_le₀ hA zero_le)
  refine ⟨b, n, b.2, RingOfIntegers.ext ?_⟩
  change algebraMap (𝓞 k) k _ = algebraMap (𝓞 k) k _
  simp only [map_mul, map_ofNat]
  rw [← h]; ring

/-- For each place of `S_f`, a scalar `s` with `ord s = -ord (tr t)` and `s t` integral. -/
theorem Fam.exists_scalar {Q : Quad k L} (f : Fam Q) (hc : f.c ∉ v.asIdeal)
    (hz : f.z ∉ v.asIdeal) (hA : v.valuation k f.A < v.valuation k 4) :
    ∃ s : 𝓞 k, v.valuation k s * v.valuation k (trT f.A f.c f.z) = 1 ∧
      IsIntegral ℤ (toL k L s * f.t) := by
  obtain ⟨b, n, hb, h⟩ := exists_quarter hA.le
  refine ⟨n, ?_, f.isIntegral_quarter h⟩
  have h' := congrArg (fun a : 𝓞 k => v.valuation k a) h
  simp only [map_mul, map_ofNat] at h'
  rw [val_int v b, v.intValuation_eq_one_iff.2 hb, one_mul] at h'
  have hn : v.valuation k n ≠ 0 := fun h0 =>
    v.intValuation_ne_zero _ f.A_ne (by rw [← val_int, h', h0, mul_zero])
  rw [val_trT hc hz hA f.A_ne, h', ← mul_div_assoc, mul_comm, div_self
    (mul_ne_zero (val_four_ne v) hn)]

end Val

end

end QuaternionKernel.Orbital
