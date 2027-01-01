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

public import FunctionFieldKernel.Squares.Quad
public import FunctionFieldKernel.Descent.PUnit
public import FunctionFieldKernel.Defs.InfNorm
public import FunctionFieldKernel.Iface.Arith

/-!
# Polynomials, places and squares at `∞`
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.all false
set_option linter.style.openClassical false

namespace SquareClasses

open KernelCore IsDedekindDomain Polynomial UniqueFactorizationMonoid
open scoped WithZero Classical

noncomputable section

variable {K : Type} [Field K] [FFld K] [RatF K]

/-- Polynomials over the constant field. -/
abbrev Pol (K : Type) [Field K] [FFld K] := Polynomial (Fq K)

/-- A polynomial as an element of `K`. -/
def pk : Pol K →+* K := (algebraMap (OInt K) K).comp (RatF.poly (k := K)).toRingHom

theorem pk_apply (f : Pol K) : pk f = up (ofPoly f) := rfl

theorem pk_toPoly (a : OInt K) : pk (toPoly a) = up a := by rw [pk_apply, ofPoly_toPoly]

theorem pk_inj : Function.Injective (pk (K := K)) :=
  OInt.coe_injective.comp (RatF.poly (k := K)).injective

@[simp] theorem pk_ne {f : Pol K} : pk f ≠ 0 ↔ f ≠ 0 := map_ne_zero_iff _ pk_inj
@[simp] theorem pk_eq_zero {f : Pol K} : pk f = 0 ↔ f = 0 := map_eq_zero_iff _ pk_inj

theorem ofPoly_mul (f g : Pol K) : (ofPoly (f * g) : OInt K) = ofPoly f * ofPoly g := map_mul _ _ _
theorem ofPoly_add (f g : Pol K) : (ofPoly (f + g) : OInt K) = ofPoly f + ofPoly g := map_add _ _ _
theorem ofPoly_sub (f g : Pol K) : (ofPoly (f - g) : OInt K) = ofPoly f - ofPoly g := map_sub _ _ _
theorem ofPoly_pow (f : Pol K) (n : ℕ) : (ofPoly (f ^ n) : OInt K) = ofPoly f ^ n := map_pow _ _ _
theorem ofPoly_dvd {f g : Pol K} : (ofPoly f : OInt K) ∣ ofPoly g ↔ f ∣ g :=
  map_dvd_iff (RatF.poly (k := K))

theorem two_ne_fq : (2 : Fq K) ≠ 0 := Ring.two_ne_zero FFld.odd

theorem exists_frac_pk (x : K) : ∃ a b : Pol K, b ≠ 0 ∧ x * pk b = pk a := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := OInt K) x
  have hb' := nonZeroDivisors.ne_zero hb
  exact ⟨toPoly a, toPoly b, by simpa using hb', by
    rw [pk_toPoly, pk_toPoly, div_mul_cancel₀ _ (coe_ne_zero' hb')]⟩

theorem isSquare_pk {f : Pol K} : IsSquare (pk f) ↔ IsSquare f := by
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (R := OInt K)
      (K := K) (x := r) two_pos (by rw [pow_two, ← hr]; exact isIntegral_algebraMap)
    refine ⟨toPoly z, pk_inj ?_⟩
    rw [map_mul, pk_toPoly, hr]; exact congrArg₂ _ hz.symm hz.symm
  · rintro ⟨r, rfl⟩; exact ⟨pk r, map_mul _ _ _⟩

/-! ### Places -/

/-- The monic generator of a place. -/
def gen (v : Pl K) : Pol K := normalize (toPoly (Submodule.IsPrincipal.generator v.asIdeal))

theorem gen_spec (v : Pl K) : v.asIdeal = Ideal.span {ofPoly (gen v)} := by
  have h0 : toPoly (Submodule.IsPrincipal.generator v.asIdeal) ≠ 0 := by
    intro e; apply v.ne_bot
    rw [← Ideal.span_singleton_generator v.asIdeal, toPoly_eq_zero.1 e]; simp
  conv_lhs => rw [← Ideal.span_singleton_generator v.asIdeal]
  rw [Ideal.span_singleton_eq_span_singleton, gen]
  have := (normalize_associated (toPoly (Submodule.IsPrincipal.generator v.asIdeal))).symm.map
    (RatF.poly (k := K))
  rwa [show RatF.poly (toPoly (Submodule.IsPrincipal.generator v.asIdeal)) = _ from
    ofPoly_toPoly _] at this

theorem isPl_gen (v : Pl K) : Polys.IsPl (gen v) := by
  have h := v.isPrime
  rw [gen_spec] at h
  have h0 : (ofPoly (gen v) : OInt K) ≠ 0 := fun e => v.ne_bot (by rw [gen_spec, e]; simp)
  have hp := (Ideal.span_singleton_prime h0).1 h
  exact ⟨((MulEquiv.prime_iff (RatF.poly (k := K))).1 hp).irreducible, monic_normalize fun e =>
    h0 (by rw [gen, e]; simp)⟩

theorem mem_iff_dvd (v : Pl K) (f : Pol K) : (ofPoly f : OInt K) ∈ v.asIdeal ↔ gen v ∣ f := by
  rw [gen_spec, Ideal.mem_span_singleton, ofPoly_dvd]

theorem mem_iff_dvd' (v : Pl K) (a : OInt K) : a ∈ v.asIdeal ↔ gen v ∣ toPoly a := by
  rw [← mem_iff_dvd, ofPoly_toPoly]

theorem gen_inj : Function.Injective (gen (K := K)) := fun v w h =>
  HeightOneSpectrum.ext (by rw [gen_spec v, gen_spec w, h])

/-- The place of a monic irreducible. -/
def plOf {w : Pol K} (hw : Polys.IsPl w) : Pl K :=
  ⟨Ideal.span {ofPoly w}, (Ideal.span_singleton_prime (by simpa using hw.2.ne_zero)).2
    ((MulEquiv.prime_iff (RatF.poly (k := K))).2 hw.1.prime), by simpa using hw.2.ne_zero⟩

theorem gen_plOf {w : Pol K} (hw : Polys.IsPl w) : gen (plOf hw) = w := by
  have h : w ∣ gen (plOf hw) := ofPoly_dvd.1 (Ideal.mem_span_singleton.1 (show
    (ofPoly (gen (plOf hw)) : OInt K) ∈ Ideal.span {ofPoly w} from by
      change _ ∈ (plOf hw).asIdeal
      rw [gen_spec]; exact Ideal.mem_span_singleton_self _))
  exact (eq_of_monic_of_associated hw.2 (isPl_gen _).2 (hw.1.associated_of_dvd (isPl_gen _).1 h)).symm

theorem ord_pk (v : Pl K) {f : Pol K} (hf : f ≠ 0) : ord v (pk f) = Polys.ord (gen v) f := by
  have hf' : (ofPoly f : OInt K) ≠ 0 := by simpa using hf
  have key : ∀ n : ℕ, (n : ℤ) ≤ ord v (pk f) ↔ n ≤ Polys.ord (gen v) f := fun n => by
    rw [pk_apply, le_ord_coe_iff v hf', ← UnitDescent.pow_dvd_iff (isPl_gen v) hf, gen_spec,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton, ← ofPoly_pow, ofPoly_dvd]
  have h3 : 0 ≤ ord v (pk f) := ord_coe_nonneg v _
  have h1 := (key _).1 (Int.toNat_of_nonneg h3).le
  have h2 := (key _).2 le_rfl
  omega

theorem ord_pk_zero (v : Pl K) {f : Pol K} (h : ¬ gen v ∣ f) : ord v (pk f) = 0 := by
  have hf : f ≠ 0 := fun e => h (e ▸ dvd_zero _)
  rw [ord_pk v hf, Polys.ord_eq_zero hf h]; rfl

theorem resSq_pk (v : Pl K) (f : Pol K) : ResSq v (ofPoly f) ↔ Polys.ResSq (gen v) f :=
  ⟨fun ⟨x, hx⟩ => ⟨toPoly x, by rwa [← mem_iff_dvd, ofPoly_sub, ofPoly_mul, ofPoly_toPoly]⟩,
   fun ⟨x, hx⟩ => ⟨ofPoly x, by rwa [← ofPoly_mul, ← ofPoly_sub, mem_iff_dvd]⟩⟩

/-! ### The valuation at `∞` -/

theorem vinf_pk {f : Pol K} (hf : f ≠ 0) : vinf K (pk f) = WithZero.exp (f.natDegree : ℤ) :=
  vinf_ofPoly hf

theorem vinf_pk_lt {f g : Pol K} (hg : g ≠ 0) : vinf K (pk f) < vinf K (pk g) ↔
    f.degree < g.degree := by
  by_cases hf : f = 0
  · rw [hf, map_zero, map_zero, vinf_pk hg, degree_zero, zero_lt_iff, bot_lt_iff_ne_bot]
    simpa using hg
  · rw [vinf_pk hf, vinf_pk hg, WithZero.exp_lt_exp, Nat.cast_lt, natDegree_lt_natDegree_iff hf]

theorem vinf_two : vinf K (2 : K) = 1 := by
  rw [← map_ofNat (pk (K := K)) 2, vinf_pk (by rw [← C_ofNat]; exact C_ne_zero.2 two_ne_fq)]
  simp

theorem deg_lc_of_lt {f g : Pol K} (hg : g ≠ 0) (h : (f - g).degree < g.degree) :
    f.natDegree = g.natDegree ∧ f.leadingCoeff = g.leadingCoeff := by
  have h1 : f.degree = g.degree := by
    rw [← sub_add_cancel f g, degree_add_eq_right_of_degree_lt h]
  have h2 := natDegree_eq_of_degree_eq h1
  refine ⟨h2, ?_⟩
  have := coeff_eq_zero_of_degree_lt (show (f - g).degree < g.natDegree by
    rwa [← degree_eq_natDegree hg])
  rw [coeff_sub, sub_eq_zero] at this
  rw [leadingCoeff, h2, this]; rfl

/-- A polynomial that is a square at `∞` has even degree and square leading coefficient. -/
theorem of_infSq {f : Pol K} (hf : f ≠ 0) (h : InfSq (pk f)) :
    Even f.natDegree ∧ IsSquare f.leadingCoeff := by
  obtain ⟨s, hs⟩ := h
  have hf' := pk_ne.2 hf
  have hs0 : s ≠ 0 := by
    rintro rfl; rw [mul_zero, map_eq_zero] at hs; exact hf' hs
  obtain ⟨z, hz⟩ := exists_near_inf s (norm_pos_iff.2 hs0)
  have hz' : (Valued.v (toInf K z - s) : ℤᵐ⁰) < Valued.v s :=
    Valued.toNormedField.norm_lt_iff.1 hz
  have hzs : (Valued.v (toInf K z) : ℤᵐ⁰) = Valued.v s := Valuation.map_eq_of_sub_lt _ hz'
  have hlt : vinf K (z * z - pk f) < vinf K (pk f) := by
    rw [← valued_toInf, ← valued_toInf, map_sub, map_mul, hs,
      show toInf K z * toInf K z - s * s = (toInf K z - s) * (toInf K z + s) by ring, map_mul,
      map_mul]
    exact (mul_le_mul_right ((Valuation.map_add _ _ _).trans (max_le hzs.le le_rfl)) _).trans_lt
      (mul_lt_mul_of_pos_right hz' (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hs0)))
  obtain ⟨a, b, hb, e⟩ := exists_frac_pk z
  have hbb : b * b ≠ 0 := mul_ne_zero hb hb
  have hg : f * (b * b) ≠ 0 := mul_ne_zero hf hbb
  have hlt' : (a * a - f * (b * b)).degree < (f * (b * b)).degree := by
    rw [← vinf_pk_lt hg, map_sub, map_mul pk a, ← e, map_mul pk f,
      show z * pk b * (z * pk b) - pk f * pk (b * b) = (z * z - pk f) * pk (b * b) by
        rw [map_mul]; ring, map_mul (vinf K), map_mul (vinf K)]
    exact mul_lt_mul_of_pos_right hlt (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (pk_ne.2 hbb)))
  obtain ⟨h1, h2⟩ := deg_lc_of_lt hg hlt'
  have ha : a ≠ 0 := by
    rintro rfl; rw [zero_mul, zero_sub, degree_neg] at hlt'; exact lt_irrefl _ hlt'
  rw [natDegree_mul ha ha, natDegree_mul hf hbb, natDegree_mul hb hb] at h1
  rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_mul] at h2
  have hl := leadingCoeff_ne_zero.2 hb
  exact ⟨⟨a.natDegree - b.natDegree, by omega⟩, a.leadingCoeff / b.leadingCoeff, by
    field_simp; linear_combination -h2⟩

/-! ### Newton's method at `∞` -/

/-- One Newton step for a square root of `d ≡ 1`. -/
def nstep {L : Type} [Field L] (d a : L) : L := (a + d / a) / 2

def nseq {L : Type} [Field L] (d : L) : ℕ → L
  | 0 => 1
  | n + 1 => nstep d (nseq d n)

section Newton

variable {L : Type} [Field L] (w : Valuation L ℤᵐ⁰) (h2 : w 2 = 1) {d : L}
include h2

theorem w_two_ne : (2 : L) ≠ 0 := fun e => by rw [e, map_zero] at h2; exact zero_ne_one h2

omit h2 in
theorem exp_neg_lt_one {n : ℕ} : WithZero.exp (-((n : ℤ) + 1)) < 1 := by
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega

theorem nseq_inv (hd : w (d - 1) ≤ WithZero.exp (-1)) (n : ℕ) :
    w (nseq d n) = 1 ∧ w (nseq d n * nseq d n - d) ≤ WithZero.exp (-((n : ℤ) + 1)) := by
  induction n with
  | zero => exact ⟨map_one _, by simpa [nseq, Valuation.map_sub_swap w 1 d] using hd⟩
  | succ n ih =>
    obtain ⟨ha, he⟩ := ih
    set a := nseq d n with ha'
    have ha0 : a ≠ 0 := fun e => by rw [e, map_zero] at ha; exact zero_ne_one ha
    have h20 := w_two_ne w h2
    have hs : nstep d a - a = -((a * a - d) / (2 * a)) := by rw [nstep]; field_simp; ring
    have hlt : w (nstep d a - a) < w a := by
      rw [hs, Valuation.map_neg, map_div₀, map_mul, h2, ha, one_mul, div_one]
      exact he.trans_lt exp_neg_lt_one
    have e2 : nstep d a * nstep d a - d = (a * a - d) * (a * a - d) / (2 * 2 * (a * a)) := by
      rw [nstep]; field_simp; ring
    change w (nstep d a) = 1 ∧ w (nstep d a * nstep d a - d) ≤ _
    refine ⟨(Valuation.map_eq_of_sub_lt _ hlt).trans ha, ?_⟩
    rw [e2, map_div₀, map_mul, map_mul, map_mul, map_mul, h2, ha]
    simp only [mul_one, div_one]
    refine (mul_le_mul' he he).trans ?_
    rw [← WithZero.exp_add, WithZero.exp_le_exp]; push_cast; omega

theorem nseq_step (hd : w (d - 1) ≤ WithZero.exp (-1)) (n : ℕ) :
    w (nseq d (n + 1) - nseq d n) ≤ WithZero.exp (-(n : ℤ)) := by
  obtain ⟨ha, he⟩ := nseq_inv w h2 hd n
  set a := nseq d n with ha'
  have ha0 : a ≠ 0 := fun e => by rw [e, map_zero] at ha; exact zero_ne_one ha
  have h20 := w_two_ne w h2
  change w (nstep d a - a) ≤ _
  rw [show nstep d a - a = -((a * a - d) / (2 * a)) by rw [nstep]; field_simp; ring,
    Valuation.map_neg, map_div₀, map_mul, h2, ha, one_mul, div_one]
  exact he.trans (WithZero.exp_le_exp.2 (by omega))

end Newton

theorem norm_le_of_le {x y : Kinf K} (h : (Valued.v x : ℤᵐ⁰) ≤ Valued.v y) : ‖x‖ ≤ ‖y‖ :=
  Valued.toNormedField.norm_le_iff.2 h

theorem norm_le_pow {x : Kinf K} {n : ℕ} (h : (Valued.v x : ℤᵐ⁰) ≤ WithZero.exp (-(n : ℤ))) :
    ‖x‖ ≤ ‖(toInf K (tvar K))⁻¹‖ ^ n := by
  rw [← norm_pow]
  apply norm_le_of_le
  rw [map_pow, map_inv₀, valued_toInf, vinf_tvar, ← WithZero.exp_neg, ← WithZero.exp_nsmul]
  simpa using h

/-- Elements of `k_∞` congruent to `1` are squares. -/
theorem isSquare_of_near_one {d : Kinf K}
    (hd : (Valued.v (d - 1) : ℤᵐ⁰) ≤ WithZero.exp (-1)) : IsSquare d := by
  have h2 : (Valued.v (2 : Kinf K) : ℤᵐ⁰) = 1 := by
    rw [← map_ofNat (toInf K) 2, valued_toInf, vinf_two]
  have hr : ‖(toInf K (tvar K))⁻¹‖ < 1 := by
    rw [norm_inv]; exact inv_lt_one_of_one_lt₀ one_lt_norm_tvar
  have hc : CauchySeq (nseq d) := cauchySeq_of_le_geometric _ 1 hr fun n => by
    rw [one_mul, dist_comm, dist_eq_norm]; exact norm_le_pow (nseq_step _ h2 hd n)
  obtain ⟨s, hs⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨s, (sub_eq_zero.1 ?_).symm⟩
  have h1 := (hs.mul hs).sub_const d
  refine tendsto_nhds_unique h1 (squeeze_zero_norm (fun n => norm_le_pow (n := n)
    ((nseq_inv _ h2 hd n).2.trans (WithZero.exp_le_exp.2 (by omega)))) ?_)
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hr

theorem le_exp_neg_one {γ : ℤᵐ⁰} (h : γ < 1) : γ ≤ WithZero.exp (-1) := by
  by_cases h0 : γ = 0
  · simp [h0]
  rw [← WithZero.exp_log h0] at h ⊢
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h
  rw [WithZero.exp_le_exp]; omega

/-- An element close to a nonzero square at `∞` is a square at `∞`. -/
theorem infSq_of_near {x y : K} (hy : y ≠ 0) (h : vinf K (x - y * y) < vinf K (y * y)) :
    InfSq x := by
  have hyy := mul_ne_zero hy hy
  have hd : vinf K (x / (y * y) - 1) < 1 := by
    rw [div_sub_one hyy, map_div₀, div_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hyy))]
    exact h
  obtain ⟨s, hs⟩ := isSquare_of_near_one (d := toInf K (x / (y * y))) (by
    rw [← map_one (toInf K), ← map_sub, valued_toInf]; exact le_exp_neg_one hd)
  refine ⟨s * toInf K y, ?_⟩
  rw [show x = x / (y * y) * (y * y) by field_simp, map_mul, hs, map_mul]; ring

/-- A polynomial of even degree with square leading coefficient is a square at `∞`. -/
theorem infSq_of {f : Pol K} (hf : f ≠ 0) (he : Even f.natDegree) (hl : IsSquare f.leadingCoeff) :
    InfSq (pk f) := by
  obtain ⟨m, hm⟩ := he
  obtain ⟨c, hc⟩ := hl
  have hc0 : c ≠ 0 := fun e => leadingCoeff_ne_zero.2 hf (by rw [hc, e, mul_zero])
  set g : Pol K := C c * X ^ m with hg
  have hg0 : g ≠ 0 := mul_ne_zero (C_ne_zero.2 hc0) (pow_ne_zero _ X_ne_zero)
  refine infSq_of_near (pk_ne.2 hg0) ?_
  have hgg : g * g = C f.leadingCoeff * X ^ f.natDegree := by rw [hg, hc, hm, C_mul]; ring
  rw [← map_mul, ← map_sub, vinf_pk_lt (mul_ne_zero hg0 hg0), hgg,
    degree_C_mul_X_pow _ (leadingCoeff_ne_zero.2 hf), degree_lt_iff_coeff_zero]
  intro i hi
  rw [coeff_sub, coeff_C_mul_X_pow]
  rcases hi.eq_or_lt with h | h
  · rw [ite_eq_left h.symm, ← h]; exact sub_self _
  · rw [ite_eq_right h.ne', coeff_eq_zero_of_natDegree_lt h, sub_zero]

end

end SquareClasses
