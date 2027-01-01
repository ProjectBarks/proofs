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

public import OddDegreeKernel.Supply.Fld
public import OddDegreeKernel.Orders.Level
import all OddDegreeKernel.Supply.Fld
import all OddDegreeKernel.Orders.Level

/-! # Good elements -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace LayerPart.Sup

noncomputable section

open NumberField Module Finset Filter Polynomial OddDegreeKernel Inputs LayerPart.Ord

open LayerPart.Gen

variable {Z : Setup}

theorem zsmul_eq (z : ℤ) (u : Z.D) : z • u = (z : ℚ) • u := (Int.cast_smul_eq_zsmul ℚ z u).symm

theorem elt_inj : Function.Injective (Z.elt) := fun _ _ e ↦
  Subtype.ext (Subtype.ext (Units.ext e))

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
  exact Z.maxO.1.mul_mem _ (Z.maxO.1.mul_mem _ (elt_mem k) _ hx) _ this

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

theorem elt_inv (k : Z.Gamma) : Z.elt k⁻¹ = (Z.elt k)⁻¹ := by simp [Setup.elt]

theorem cj_char (k : Z.Gamma) {x : Z.D} {f : ℚ[X]} (h : Z.HasChar x f) :
    Z.HasChar (cj k x) f := by
  rw [Setup.HasChar, cj, map_mul, Matrix.charpoly_mul_comm, ← map_mul, ← mul_assoc,
    elt_inv_mul, one_mul]
  exact h

theorem chr_conj (k t : Z.Gamma) : chr (Z.elt (k * t * k⁻¹)) = chr (Z.elt t) := by
  rw [elt_conj]; exact (hasChar_iff.1 (cj_char k (hasChar _))).symm

theorem good_conj {d : Datum Z} {v : Place} (k : Z.Gamma) {t : Z.Gamma} (h : t ∈ d.Good v) :
    k * t * k⁻¹ ∈ d.Good v := by
  obtain ⟨h1, u, hu, htu, f, hf, hch, hsp, s, hs, hns⟩ := h
  have e : Z.elt (k * t * k⁻¹) - 1 = cj k (Z.elt t - 1) := by
    rw [cj_sub, cj_one, elt_conj]; rfl
  refine ⟨e ▸ cj_inNO k h1, cj k u, cj_mem k hu, by rw [e, htu, cj_zsmul], f, hf,
    cj_char k hch, hsp, k * s * k⁻¹, ?_, fun r hr => hns r ?_⟩
  · exact hs.map (MulAut.conj k)
  · have := cj_inNO k⁻¹ hr
    rwa [elt_conj, cj_sub, cj_int, ← cj, cj_inv_cj] at this

/-! ## Characteristic polynomials under affine changes -/

theorem chr_of_irr {x : Z.D} {f : ℚ[X]} (hf : f.Monic) (hi : Irreducible f)
    (hd : f.natDegree = Z.n) (hx : aeval x f = 0) : chr x = f :=
  eq_of_monic_of_dvd_of_natDegree_le hf (chr_monic x)
    (minpoly.eq_of_irreducible_of_monic hi hx hf ▸ minpoly.dvd ℚ x (aeval_chr x))
    (by rw [chr_natDegree, hd])

theorem chr_smul {x : Z.D} {q : ℚ} (hq : q ≠ 0) : chr (q • x) = (chr x).scaleRoots q := by
  refine chr_eq_of_nrd ((monic_scaleRoots_iff _).2 (chr_monic x)) fun t => ?_
  obtain ⟨t, rfl⟩ : ∃ t', t = q * t' := ⟨t / q, by field_simp⟩
  rw [scaleRoots_eval_mul, eval_chr, chr_natDegree, ← nrdQ_smul, smul_sub, map_mul,
    ← Algebra.smul_def]

theorem chr_scale {x : Z.D} {f : ℤ[X]} (hf : f.Monic) (hx : chr x = castP ℚ f) {q : ℕ}
    (hq : q ≠ 0) : chr ((q : ℚ) • x) = castP ℚ (f.scaleRoots q) := by
  rw [chr_smul (Nat.cast_ne_zero.2 hq), hx, castP, castP,
    map_scaleRoots _ _ _ (by simp [hf.leadingCoeff])]
  simp

theorem chr_one_add (x : Z.D) : chr (1 + x) = (chr x).comp (X - 1) := by
  refine chr_eq_of_nrd (by simpa using (chr_monic x).comp_X_sub_C 1) fun t => ?_
  rw [eval_comp, eval_sub, eval_X, eval_one, eval_chr, map_sub (algebraMap ℚ Z.D), map_one (algebraMap ℚ Z.D)]
  congr 2; abel

theorem chr_fPoly {x : Z.D} {f : ℤ[X]} (hf : f.Monic) (hx : chr x = castP ℚ f) {N : ℕ}
    (hN : N ≠ 0) : chr (1 + (N : ℚ) • x) = castP ℚ (fPoly N f) := by
  rw [chr_one_add, chr_scale hf hx hN, fPoly, castP, castP, map_comp]
  simp

theorem splitMod_scale {n p : ℕ} [Fact p.Prime] {q : ℤ} (hq : (q : ZMod p) ≠ 0) {g : ℤ[X]}
    (hg : g.Monic) (h : SplitMod n p g) : SplitMod n p (g.scaleRoots q) := by
  obtain ⟨ρ, hρ, e⟩ := h
  refine ⟨fun i => ρ i * q, fun i j h => hρ (mul_right_cancel₀ hq h), ?_⟩
  rw [castP, map_scaleRoots _ _ _ (by simp [hg.leadingCoeff]), ← castP, e]
  induction (univ : Finset (Fin n)) using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [prod_cons, prod_cons, mul_scaleRoots_of_noZeroDivisors, ih, X_sub_C_scaleRoots]; rfl

/-! ## Nonscalarity -/

theorem isSquare_of_odd_pow {F : Type*} [Field F] {x : F} {e : ℕ} (he : Odd e)
    (h : IsSquare (x ^ e)) : IsSquare x := by
  obtain ⟨m, rfl⟩ := he
  obtain ⟨y, hy⟩ := h
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  refine ⟨y / x ^ m, ?_⟩
  rw [div_mul_div_comm, ← hy, eq_div_iff (by positivity)]; ring

variable {L : Type} [Field L] [NumberField L]

/-- If `y ≡ r mod p` in `O_L`, then `N(y) ≡ r ^ n mod p`. -/
theorem norm_mod (p : ℕ) (r : ℤ) (z : 𝓞 L) :
    ((Algebra.norm ℤ ((r : 𝓞 L) + p * z) : ℤ) : ZMod p) = (r : ZMod p) ^ finrank ℚ L := by
  let B := Module.Free.chooseBasis ℤ (𝓞 L)
  let ι := Module.Free.ChooseBasisIndex ℤ (𝓞 L)
  rw [Algebra.norm_eq_matrix_det B, ← eq_intCast (Int.castRingHom (ZMod p)), RingHom.map_det,
    ← RingOfIntegers.rank, finrank_eq_card_chooseBasisIndex]
  have : (Int.castRingHom (ZMod p)).mapMatrix (Algebra.leftMulMatrix B ((r : 𝓞 L) + p * z)) =
      (r : ZMod p) • (1 : Matrix ι ι (ZMod p)) := by
    rw [map_add, map_mul, map_intCast, map_natCast, map_add, map_mul, map_intCast, map_natCast,
      show ((p : ℕ) : Matrix ι ι (ZMod p)) = 0 by
        rw [← map_natCast (Matrix.scalar ι), ZMod.natCast_self, map_zero],
      zero_mul, add_zero, ← map_intCast (Matrix.scalar ι : ZMod p →+* _), Matrix.smul_one_eq_diagonal]; rfl
  rw [this, Matrix.det_smul, Matrix.det_one, mul_one]

theorem nonscalar (hL : finrank ℚ L = Z.n) {p e : ℕ} [hp : Fact p.Prime] (he : Odd e)
    {s : (𝓞 L)ˣ} (hs : NormOne s) (ρ : 𝓞 L →+* ZMod p) (hρ : ¬ IsSquare (ρ (s : 𝓞 L)))
    (ψ : L →ₐ[ℚ] Z.D) {s' : Z.Gamma} (hs' : Z.elt s' = ψ (((s ^ e : (𝓞 L)ˣ) : 𝓞 L) : L))
    (r : ℤ) : ¬ Z.InNO p (Z.elt s' - r) := by
  rintro ⟨w, hw, h⟩
  set y : 𝓞 L := ((s ^ e : (𝓞 L)ˣ) : 𝓞 L)
  have hp0 : (p : L) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  let z : L := ((y : L) - r) / p
  have hz : (y : L) = r + p * z := by simp only [z]; field_simp; ring
  have hzw : ψ z = w := by
    apply smul_right_injective Z.D (show (p : ℚ) ≠ 0 from Nat.cast_ne_zero.2 hp.out.ne_zero)
    simp only
    rw [← Int.cast_natCast (R := ℚ), ← zsmul_eq ((p : ℕ) : ℤ) w, ← h, hs', hz, Algebra.smul_def]
    simp
  have hzi : IsIntegral ℤ z := by
    obtain ⟨f, hf, hfz⟩ := isIntegral_of_mem Z.maxO.1 hw
    refine ⟨f, hf, ψ.toRingHom.injective ?_⟩
    change ψ (aeval z f) = ψ 0
    rw [map_zero, ← aeval_map_algebraMap ℚ, ← aeval_algHom_apply, hzw, aeval_map_algebraMap]
    exact hfz
  let z' : 𝓞 L := ⟨z, hzi⟩
  have hy : y = r + p * z' := RingOfIntegers.ext (by push_cast; exact hz)
  have hn : Algebra.norm ℤ y = 1 := by
    have : ((Algebra.norm ℤ y : ℤ) : ℚ) = 1 := by
      rw [Algebra.coe_norm_int]
      simp only [y, Units.val_pow_eq_pow_val, map_pow]
      rw [show Algebra.norm ℚ ((s : 𝓞 L) : L) = 1 from hs, one_pow]
    exact_mod_cast this
  have h1 := norm_mod p r z'
  rw [← hy, hn, Int.cast_one, hL] at h1
  have h2 := congrArg ρ hy
  simp only [y, Units.val_pow_eq_pow_val, map_pow, map_add, map_mul, map_intCast, map_natCast,
    ZMod.natCast_self, zero_mul, add_zero] at h2
  exact hρ (isSquare_of_odd_pow he (isSquare_of_odd_pow Z.odd (by rw [h2, ← h1]; exact ⟨1, by simp⟩)))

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

theorem chr_gen {g : ℤ[X]} (E : Fld Z.n g L) (ψ : L →ₐ[ℚ] Z.D) : chr (ψ E.x) = castP ℚ g :=
  chr_of_irr E.monicQ E.irrQ E.degQ (by rw [aeval_algHom_apply, aeval_castP, E.rootQ, map_zero])

theorem elt_tOf {N : ℕ} {u : 𝓞 L} {ψ : L →ₐ[ℚ] Z.D} {t : Z.Gamma} (ht : Z.elt t = ψ (tOf N u)) :
    Z.elt t = 1 + (N : ℚ) • ψ (u : L) := by
  rw [ht, tOf, map_add, map_one, map_mul, map_natCast, Algebra.smul_def, map_natCast]

theorem commute_of_emb {ψ : L →ₐ[ℚ] Z.D} {a b : L} {t s : Z.Gamma} (ht : Z.elt t = ψ a)
    (hs : Z.elt s = ψ b) : Commute t s :=
  elt_inj (show Z.elt t * Z.elt s = Z.elt s * Z.elt t by rw [ht, hs, ← map_mul, ← map_mul, mul_comm])

theorem mem_good {d : Datum Z} {v : Place} (hv : v ∈ d.Qv) {N e : ℕ} (hN : N ≠ 0)
    (hfac : N.factorization v.prime = d.k0) (he : Odd e) {g : ℤ[X]}
    (hsp : SplitMod Z.n v.prime g) (E : Fld Z.n g L) {s : (𝓞 L)ˣ} (hs : NormOne s)
    (ρ : 𝓞 L →+* ZMod v.prime) (hρ : ¬ IsSquare (ρ (s : 𝓞 L))) {ψ : L →ₐ[ℚ] Z.D}
    {t s' : Z.Gamma} (ht : Z.elt t = ψ (tOf N E.u)) (hlev : Z.InNO d.level (Z.elt t - 1))
    (hs' : Z.elt s' = ψ (((s ^ e : (𝓞 L)ˣ) : 𝓞 L) : L)) : t ∈ d.Good v := by
  have := Fact.mk (prime_prime v)
  obtain ⟨n, rfl, hn⟩ := exists_cofactor hv hN hfac
  have hq : v.prime ^ d.k0 ≠ 0 := left_ne_zero_of_mul hN
  have hn0 : n ≠ 0 := right_ne_zero_of_mul hN
  obtain ⟨m, hm⟩ : v.prime ^ d.k0 ∣ d.level :=
    Dvd.dvd.mul_left (dvd_prod_of_mem (fun v : Place => v.prime ^ d.k0) hv) _
  obtain ⟨y, hy, hty⟩ := id hlev
  have hu : Z.elt t - 1 = ((v.prime ^ d.k0 : ℕ) : ℤ) • ((m : ℤ) • y) := by
    rw [hty, smul_smul, hm]; push_cast; rfl
  have hu' : (m : ℤ) • y = (n : ℚ) • ψ (E.u : L) := by
    apply smul_right_injective Z.D (show ((v.prime ^ d.k0 : ℕ) : ℚ) ≠ 0 from Nat.cast_ne_zero.2 hq)
    have := hu
    rw [elt_tOf ht, add_sub_cancel_left, zsmul_eq, Int.cast_natCast] at this
    simp only
    rw [← this, smul_smul, Nat.cast_mul]
  have hn' : ((n : ℤ) : ZMod v.prime) ≠ 0 := by
    rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]; exact hn
  exact ⟨hlev, _, Z.O.smul_mem _ hy, hu, _, (monic_scaleRoots_iff _).2 E.monic,
    hasChar_iff.2 (by rw [hu', chr_scale E.monic (show chr (ψ (E.u : L)) = _ from chr_gen E ψ) hn0]), splitMod_scale hn' E.monic hsp,
    s', commute_of_emb ht hs', nonscalar E.rank he hs ρ hρ ψ hs'⟩

end

end LayerPart.Sup
