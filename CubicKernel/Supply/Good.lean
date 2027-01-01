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
public import CubicKernel.Supply.Field

@[expose] public section

/-! # Good elements -/

set_option linter.all false

namespace CubicKernel.Arith.Sup

open NumberField Module Finset Real Filter CubicKernel.Defs CubicKernel.Core CubicKernel.Arith

noncomputable section

variable {Z : Setup}

/-! ## Coefficients under affine changes -/

theorem mat_affine {K : Type} [CommRing K] (r q : K) (A : M3 K) :
    (r • (1 : M3 K) + q • A).trace = 3 * r + q * A.trace ∧
    (r • (1 : M3 K) + q • A).adjugate.trace =
      3 * r ^ 2 + 2 * r * q * A.trace + q ^ 2 * A.adjugate.trace ∧
    (r • (1 : M3 K) + q • A).det =
      r ^ 3 + r ^ 2 * q * A.trace + r * q ^ 2 * A.adjugate.trace + q ^ 3 * A.det := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [Matrix.det_fin_three, Matrix.trace_fin_three, Matrix.adjugate_fin_three] <;> ring

theorem coeffs_affine (r q : ℚ) (u : Z.D) :
    trd (r • (1 : Z.D) + q • u) = 3 * r + q * trd u ∧
    mid (r • (1 : Z.D) + q • u) = 3 * r ^ 2 + 2 * r * q * trd u + q ^ 2 * mid u ∧
    nrdQ (r • (1 : Z.D) + q • u) =
      r ^ 3 + r ^ 2 * q * trd u + r * q ^ 2 * mid u + q ^ 3 * nrdQ u := by
  obtain ⟨h1, h2, h3⟩ := mat_affine (algebraMap ℚ (AlgebraicClosure ℚ) r) (algebraMap ℚ _ q) (Z.φ u)
  simp only [algebraMap_smul, ← map_smul, ← map_one Z.φ, ← map_add, trace_rep,
    trace_adjugate_rep, det_rep'] at h1 h2 h3
  refine ⟨?_, ?_, ?_⟩ <;> apply (algebraMap ℚ (AlgebraicClosure ℚ)).injective
  · rw [h1]; simp only [map_add, map_mul, map_ofNat]
  · rw [h2]; simp only [map_add, map_mul, map_pow, map_ofNat]
  · rw [h3]; simp only [map_add, map_mul, map_pow, map_ofNat]

theorem zsmul_eq (z : ℤ) (u : Z.D) : z • u = (z : ℚ) • u := (Int.cast_smul_eq_zsmul ℚ z u).symm

/-! ## Conjugation -/

theorem elt_conj (k t : Z.Gamma) : Z.elt (k * t * k⁻¹) = Z.elt k * Z.elt t * (Z.elt k)⁻¹ := by
  simp [Setup.elt]

theorem elt_ne (k : Z.Gamma) : Z.elt k ≠ 0 := Units.ne_zero _

theorem elt_mul_inv (k : Z.Gamma) : Z.elt k * (Z.elt k)⁻¹ = 1 := mul_inv_cancel₀ (elt_ne k)

theorem elt_inv_mul (k : Z.Gamma) : (Z.elt k)⁻¹ * Z.elt k = 1 := inv_mul_cancel₀ (elt_ne k)

/-- Conjugation by `k` on `D`. -/
def cj (k : Z.Gamma) (x : Z.D) : Z.D := Z.elt k * x * (Z.elt k)⁻¹

theorem cj_mem (k : Z.Gamma) {x : Z.D} (hx : x ∈ Z.O) : cj k x ∈ Z.O := by
  have : (Z.elt k)⁻¹ ∈ Z.O := by simpa [Setup.elt] using elt_mem k⁻¹
  exact (ord Z).mul_mem _ ((ord Z).mul_mem _ (elt_mem k) _ hx) _ this

theorem cj_sub (k : Z.Gamma) (x y : Z.D) : cj k (x - y) = cj k x - cj k y := by
  simp [cj, mul_sub, sub_mul]

theorem cj_zsmul (k : Z.Gamma) (z : ℤ) (x : Z.D) : cj k (z • x) = z • cj k x := by
  rw [cj, cj, mul_smul_comm, smul_mul_assoc]

theorem cj_one (k : Z.Gamma) : cj k 1 = 1 := by rw [cj, mul_one, elt_mul_inv]

theorem cj_int (k : Z.Gamma) (r : ℤ) : cj k r = r := by
  rw [cj, (Int.commute_cast _ r).eq, mul_assoc, elt_mul_inv, mul_one]

theorem cj_inv_cj (k : Z.Gamma) (x : Z.D) : cj k⁻¹ (cj k x) = x := by
  have e : Z.elt k⁻¹ = (Z.elt k)⁻¹ := by simp [Setup.elt]
  simp only [cj, e, inv_inv, ← mul_assoc, elt_inv_mul, one_mul]
  rw [mul_assoc, elt_inv_mul, mul_one]

theorem cj_inNO (k : Z.Gamma) {n : ℕ} {x : Z.D} (h : Z.InNO n x) : Z.InNO n (cj k x) := by
  obtain ⟨y, hy, rfl⟩ := h
  exact ⟨_, cj_mem k hy, cj_zsmul ..⟩

theorem cj_char (k : Z.Gamma) {x : Z.D} {a b c : ℚ} (h : Z.HasChar x a b c) :
    Z.HasChar (cj k x) a b c := by
  rw [Setup.HasChar, cj, map_mul, Matrix.charpoly_mul_comm, ← map_mul, ← mul_assoc,
    elt_inv_mul, one_mul]
  exact h

theorem good_conj {d : Datum Z} {v : Place} (k : Z.Gamma) {t : Z.Gamma} (h : t ∈ d.Good v) :
    k * t * k⁻¹ ∈ d.Good v := by
  obtain ⟨h1, u, hu, htu, a, b, c, hch, hsp, s, hs, hns⟩ := h
  have e : Z.elt (k * t * k⁻¹) - 1 = cj k (Z.elt t - 1) := by
    rw [cj_sub, cj_one, elt_conj]; rfl
  refine ⟨e ▸ cj_inNO k h1, cj k u, cj_mem k hu, by rw [e, htu, cj_zsmul], a, b, c,
    cj_char k hch, hsp, k * s * k⁻¹, ?_, fun r hr => hns r ?_⟩
  · exact hs.map (MulAut.conj k)
  · have := cj_inNO k⁻¹ hr
    rwa [elt_conj, cj_sub, cj_int, ← cj, cj_inv_cj] at this

/-! ## Scaling -/

theorem splitMod_scale {p : ℕ} [Fact p.Prime] {n a b c : ℤ} (hn : (n : ZMod p) ≠ 0)
    (h : SplitMod p a b c) : SplitMod p (n * a) (n ^ 2 * b) (n ^ 3 * c) := by
  obtain ⟨r, s, t, h1, h2, h3, hr, hs, ht⟩ := h
  have key : ∀ z : ZMod p, cub (a : ZMod p) b c z = 0 →
      cub ((n * a : ℤ) : ZMod p) (n ^ 2 * b : ℤ) (n ^ 3 * c : ℤ) (n * z) = 0 := fun z hz => by
    push_cast; simp only [cub] at *; linear_combination (n : ZMod p) ^ 3 * hz
  exact ⟨_, _, _, fun h => h1 (mul_left_cancel₀ hn h), fun h => h2 (mul_left_cancel₀ hn h),
    fun h => h3 (mul_left_cancel₀ hn h), key r hr, key s hs, key t ht⟩

/-- The characteristic polynomial of `(t - 1)/q`. -/
theorem char_scaled {q n : ℕ} (hq : q ≠ 0) {P Q : ℤ} {t u : Z.D}
    (ht : Z.HasChar t (fB (q * n) P) (fC (q * n) P Q) (-1)) (hu : t - 1 = ((q : ℕ) : ℤ) • u) :
    Z.HasChar u ((n * gA (q * n) P Q : ℤ) : ℚ) ((n ^ 2 * gB (q * n) P Q : ℤ) : ℚ)
      ((n ^ 3 * Q : ℤ) : ℚ) := by
  obtain rfl : t = (1 : ℚ) • (1 : Z.D) + (q : ℚ) • u := by
    rw [one_smul, ← sub_eq_iff_eq_add', hu, zsmul_eq, Int.cast_natCast]
  obtain ⟨e1, e2, e3⟩ := coeffs_affine 1 q u
  obtain ⟨h1, h2, h3⟩ := hasChar_iff.1 ht
  rw [e1] at h1; rw [e2] at h2; rw [e3] at h3
  simp only [fB, fC, gA, gB] at *
  push_cast at *
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  have f1 : trd u = -(n * (q * n * P)) := mul_left_cancel₀ hq' (by linear_combination h1)
  have f2 : mid u = n ^ 2 * (P + q * n * Q) :=
    mul_left_cancel₀ (pow_ne_zero 2 hq') (by linear_combination -h2 - 2 * q * f1)
  have f3 : nrdQ u = -(n ^ 3 * Q) :=
    mul_left_cancel₀ (pow_ne_zero 3 hq') (by linear_combination h3 - q * f1 - q ^ 2 * f2)
  exact hasChar_iff.2 ⟨by rw [f1]; ring, f2.symm, by rw [f3]; ring⟩

/-! ## Nonscalarity -/

theorem isSquare_of_odd_pow {F : Type*} [Field F] {x : F} {e : ℕ} (he : Odd e)
    (h : IsSquare (x ^ e)) : IsSquare x := by
  obtain ⟨m, rfl⟩ := he
  obtain ⟨y, hy⟩ := h
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  refine ⟨y / x ^ m, ?_⟩
  rw [div_mul_div_comm, ← hy, eq_div_iff (by positivity)]; ring

/-- If `s ∈ Γ` is congruent to an integer modulo `p`, its characteristic polynomial is
`(X - r)³` modulo `p` and `r³ ≡ 1`. -/
theorem char_of_scalar {p : ℕ} {s : Z.Gamma} {r : ℤ} (h : Z.InNO p (Z.elt s - r)) :
    ∃ a b α β γ : ℤ, Z.HasChar (Z.elt s) a b (-1) ∧ a = -3 * r + p * α ∧
      b = 3 * r ^ 2 + p * β ∧ 1 = r ^ 3 + p * γ := by
  obtain ⟨w, hw, hs⟩ := h
  obtain ⟨A, B, C, hA, hB, hC⟩ := coeffs_int hw
  have hs' : Z.elt s = (r : ℚ) • (1 : Z.D) + (p : ℚ) • w := by
    rw [show (r : ℚ) • (1 : Z.D) = r by rw [Algebra.smul_def, mul_one, map_intCast], ← sub_eq_iff_eq_add', hs, zsmul_eq, Int.cast_natCast]
  obtain ⟨e1, e2, e3⟩ := coeffs_affine r p w
  rw [← hs'] at e1 e2 e3
  rw [← hA] at e1 e2 e3
  rw [← hB] at e2 e3
  rw [← hC, nrdQ_val] at e3
  refine ⟨-3 * r + p * -A, 3 * r ^ 2 + p * (2 * r * A + p * B), _, _,
    r ^ 2 * A + r * p * B + p ^ 2 * C, hasChar_iff.2 ⟨?_, ?_, ?_⟩, rfl, rfl, ?_⟩
  · rw [e1]; push_cast; ring
  · rw [e2]; push_cast; ring
  · rw [nrdQ_val]
  · exact_mod_cast (show (1 : ℚ) = _ by rw [e3]; push_cast; ring :
      (1 : ℚ) = ((r ^ 3 + p * (r ^ 2 * A + r * p * B + p ^ 2 * C) : ℤ) : ℚ))

theorem hasChar_unique {x : Z.D} {a b c a' b' c' : ℚ} (h : Z.HasChar x a b c)
    (h' : Z.HasChar x a' b' c') : a = a' ∧ b = b' ∧ c = c' := by
  obtain ⟨rfl, rfl, rfl⟩ := hasChar_iff.1 h
  obtain ⟨rfl, rfl, rfl⟩ := hasChar_iff.1 h'
  exact ⟨rfl, rfl, rfl⟩

theorem nonscalar {L : Type} [Field L] [NumberField L] {p e : ℕ} [Fact p.Prime] (he : Odd e)
    {s : (𝓞 L)ˣ} (ρ : 𝓞 L →+* ZMod p) (hρ : ¬ IsSquare (ρ (s : 𝓞 L))) {s' : Z.Gamma}
    {a b c : ℚ} (hch : Z.HasChar (Z.elt s') a b c)
    (hl : (Algebra.lmul ℚ L (((s ^ e : (𝓞 L)ˣ) : 𝓞 L) : L)).charpoly = cubPoly a b c) (r : ℤ) :
    ¬ Z.InNO p (Z.elt s' - r) := fun h => by
  obtain ⟨a', b', α, β, γ, hch', ha, hb, hc⟩ := char_of_scalar h
  obtain ⟨rfl, rfl, rfl⟩ := hasChar_unique hch hch'
  have hy := Algebra.aeval_self_charpoly_lmul (R := ℚ) (((s ^ e : (𝓞 L)ˣ) : 𝓞 L) : L)
  rw [hl] at hy
  have hy' : cub (a' : 𝓞 L) b' (-1) ((s ^ e : (𝓞 L)ˣ) : 𝓞 L) = 0 := by
    apply RingOfIntegers.coe_injective
    rw [map_cub]
    simpa [cubPoly, cub] using hy
  have hz := congrArg ρ hy'
  rw [map_cub] at hz
  simp only [map_intCast, map_neg, map_one, map_zero, Units.val_pow_eq_pow_val, map_pow] at hz
  have ha' := congrArg (Int.cast : ℤ → ZMod p) ha
  have hb' := congrArg (Int.cast : ℤ → ZMod p) hb
  have hc' := congrArg (Int.cast : ℤ → ZMod p) hc
  push_cast at ha' hb' hc'
  simp only [ZMod.natCast_self, zero_mul, add_zero] at ha' hb' hc'
  rw [ha', hb'] at hz
  apply hρ
  refine isSquare_of_odd_pow he ?_
  generalize ρ (s : 𝓞 L) ^ e = z at *
  have hz3 : (z - r) ^ 3 = 0 := by simp only [cub] at hz; linear_combination hz + hc'
  obtain rfl : z = r := sub_eq_zero.1 (pow_eq_zero_iff (by norm_num) |>.1 hz3)
  exact ⟨(r : ZMod p) ^ 2, by linear_combination (r : ZMod p) * hc'⟩

/-! ## Membership in `Good` -/

theorem exists_cofactor {d : Datum Z} {v : Place} (hv : v ∈ d.Qv) {N : ℕ} (hN : N ≠ 0)
    (hfac : N.factorization v.prime = d.k0) :
    ∃ n : ℕ, N = v.prime ^ d.k0 * n ∧ ¬ v.prime ∣ n := by
  have hdvd : v.prime ^ d.k0 ∣ N := (prime_prime v).pow_dvd_iff_le_factorization hN |>.2 hfac.ge
  obtain ⟨n, rfl⟩ := hdvd
  refine ⟨n, rfl, fun h => ?_⟩
  have := ((prime_prime v).pow_dvd_iff_le_factorization hN).1
    (show v.prime ^ (d.k0 + 1) ∣ _ by rw [pow_succ]; exact mul_dvd_mul_left _ h)
  omega

theorem mem_good {d : Datum Z} {v : Place} (hv : v ∈ d.Qv) {N e : ℕ} (hN : N ≠ 0)
    (hfac : N.factorization v.prime = d.k0) (he : Odd e) {P Q : ℤ}
    (hsp : SplitMod v.prime (gA N P Q) (gB N P Q) Q)
    {L : Type} [Field L] [NumberField L] {s : (𝓞 L)ˣ} (ρ : 𝓞 L →+* ZMod v.prime)
    (hρ : ¬ IsSquare (ρ (s : 𝓞 L))) {t s' : Z.Gamma}
    (ht : Z.HasChar (Z.elt t) (fB N P) (fC N P Q) (-1)) (hlev : Z.InNO d.level (Z.elt t - 1))
    (hcomm : Commute t s') {a b c : ℚ} (hch : Z.HasChar (Z.elt s') a b c)
    (hl : (Algebra.lmul ℚ L (((s ^ e : (𝓞 L)ˣ) : 𝓞 L) : L)).charpoly = cubPoly a b c) :
    t ∈ d.Good v := by
  have := Fact.mk (prime_prime v)
  obtain ⟨n, rfl, hn⟩ := exists_cofactor hv hN hfac
  obtain ⟨m, hm⟩ : v.prime ^ d.k0 ∣ d.level :=
    Dvd.dvd.mul_left (dvd_prod_of_mem (fun v : Place => v.prime ^ d.k0) hv) _
  obtain ⟨y, hy, hty⟩ := id hlev
  have hu : Z.elt t - 1 = ((v.prime ^ d.k0 : ℕ) : ℤ) • ((m : ℤ) • y) := by
    rw [hty, smul_smul, hm]; push_cast; rfl
  have hn' : ((n : ℤ) : ZMod v.prime) ≠ 0 := by
    rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]; exact hn
  exact ⟨hlev, _, Z.O.smul_mem _ hy, hu, _, _, _,
    char_scaled (pow_ne_zero _ (prime_prime v).ne_zero) ht hu, splitMod_scale hn' hsp, s', hcomm,
    nonscalar he ρ hρ hch hl⟩

end

end CubicKernel.Arith.Sup
