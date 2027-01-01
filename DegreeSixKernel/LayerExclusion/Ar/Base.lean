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
public import DegreeSixKernel.KernelCore.Ob.ArApi
public import DegreeSixKernel.CubicSupply.Ob.Dual
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Inert cubics and their fields

Uses the cubic algebra of `CubicSupply.Ar` and `CubicSupply.Ob.Dual`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false

namespace LayerExclusion.Ar

noncomputable section
open NumberField IsDedekindDomain WithZero DegreeSixKernel KernelCore KernelCore.MN KernelCore.AM KernelCore.Ob

open CubicSupply.Ar Polynomial

/-! ## Cubics -/

theorem ev_eqA {R : Type*} [CommRing R] (g : Cub) (z : R) :
    ev g z = CubicSupply.Ar.cub ((-g.a : ℤ) : R) g.b ((-g.c : ℤ) : R) z := by
  unfold ev CubicSupply.Ar.cub; push_cast; ring

theorem ev_int (g : Cub) (z : ℤ) : ev g z = CubicSupply.Ar.cub (-g.a) g.b (-g.c) z := by
  rw [ev_eqA]; rfl

theorem map_ev {R S F : Type*} [Ring R] [Ring S] [FunLike F R S] [RingHomClass F R S] (φ : F)
    (g : Cub) (z : R) : φ (ev g z) = ev g (φ z) := by
  simp [ev]

theorem cast_ev {R : Type*} [Ring R] (g : Cub) (z : ℤ) : ((ev g z : ℤ) : R) = ev g (z : R) :=
  map_ev (Int.castRingHom R) g z

theorem aeval_ev {R : Type*} [CommRing R] (g : Cub) (z : R) : aeval z (g.poly ℤ) = ev g z := by
  rw [aeval_poly, ev_eqA]

/-- `g` has no root modulo `p`. -/
def Irr (p : ℕ) (g : Cub) : Prop := ∀ x : ℤ, ¬ (p : ℤ) ∣ ev g x

theorem irr_of {m p : ℕ} {g : Cub} (h : Inert m g) (hp : p.Prime) (hd : p ∣ m) : Irr p g :=
  h p hp hd

theorem Irr.ne {p : ℕ} [NeZero p] {g : Cub} (h : Irr p g) (x : ZMod p) : ev g x ≠ 0 := by
  intro hx
  refine h x.val ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ?_)
  rw [cast_ev]; simpa using hx

theorem irr_iff {p : ℕ} {g : Cub} (h : ∀ x : ZMod p, ev g x ≠ 0) : Irr p g := fun x hx ↦
  h x (by rw [← cast_ev]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hx)

theorem Irr.ne' {p : ℕ} [NeZero p] {g : Cub} (h : Irr p g) (x : ZMod p) :
    CubicSupply.Ar.cub ((-g.a : ℤ) : ZMod p) g.b ((-g.c : ℤ) : ZMod p) x ≠ 0 := ev_eqA g x ▸ h.ne x

theorem Irr.noRoot {p : ℕ} {g : Cub} (h : Irr p g) : NoRoot (-g.a) g.b (-g.c) := fun x hx ↦ by
  have hi : IsIntegral ℤ x := isIntegral_of_cub hx
  obtain ⟨n, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi
  refine h n ?_
  have : ((ev g n : ℤ) : ℚ) = 0 := (cast_ev g n).trans ((ev_eqA g _).trans hx)
  rw [Int.cast_eq_zero.1 this]; exact dvd_zero _

theorem exists_irr (S : Md) {g : Cub} (h : Inert S.m g) : ∃ p, Irr p g := by
  obtain ⟨v, hv⟩ := S.ne
  exact ⟨_, irr_of h (Ord.prime_prime v) (Ap.dvd_modV.2 hv)⟩

theorem noRoot_of (S : Md) {g : Cub} (h : Inert S.m g) : NoRoot (-g.a) g.b (-g.c) :=
  (exists_irr S h).choose_spec.noRoot

theorem dvd_ev_sub {m : ℕ} {f g : Cub} (h : f.Cong m g) (z : ℤ) : (m : ℤ) ∣ ev f z - ev g z := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ := h
  exact ⟨-a * z ^ 2 + b * z - c, by unfold ev; linear_combination -z ^ 2 * ha + z * hb - hc⟩

theorem Irr.congr {p : ℕ} {f g : Cub} (h : Irr p g) (hc : f.Cong p g) : Irr p f := fun x hx ↦
  h x (by simpa using dvd_sub hx (dvd_ev_sub hc x))

theorem crtZ {m n : ℤ} (h : IsCoprime m n) (x y : ℤ) : ∃ z : ℤ, m ∣ z - x ∧ n ∣ z - y := by
  obtain ⟨s, t, hst⟩ := h
  exact ⟨x * t * n + y * s * m, ⟨s * (y - x), by linear_combination x * hst⟩,
    ⟨t * (x - y), by linear_combination y * hst⟩⟩

theorem crtC {m n : ℕ} (h : Nat.Coprime m n) (f g : Cub) :
    ∃ r : Cub, r.Cong m f ∧ r.Cong n g := by
  have h' : IsCoprime (m : ℤ) n := Nat.isCoprime_iff_coprime.2 h
  obtain ⟨a, ha⟩ := crtZ h' f.a g.a
  obtain ⟨b, hb⟩ := crtZ h' f.b g.b
  obtain ⟨c, hc⟩ := crtZ h' f.c g.c
  exact ⟨⟨a, b, c⟩, ⟨ha.1, hb.1, hc.1⟩, ⟨ha.2, hb.2, hc.2⟩⟩

/-- The monic cubic of an element of degree three. -/
theorem exists_ev_of_minpoly {F E : Type} [Field F] [Field E] [Algebra F E] {θ : E}
    (hθ : IsIntegral F θ) (hd : (minpoly F θ).natDegree = 3) :
    ∃ a b c : F, θ ^ 3 - algebraMap F E a * θ ^ 2 + algebraMap F E b * θ - algebraMap F E c = 0 ∧
      ∀ x : F, x ^ 3 - a * x ^ 2 + b * x - c ≠ 0 := by
  set f := minpoly F θ
  have hf : f = C (-f.coeff 0) * 0 + (X ^ 3 - C (-f.coeff 2) * X ^ 2 + C (f.coeff 1) * X -
      C (-f.coeff 0)) := by
    have h3 : f.coeff 3 = 1 := by rw [← hd]; exact minpoly.monic hθ
    conv_lhs => rw [f.as_sum_range_C_mul_X_pow, hd]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, h3, map_neg, map_one]; ring
  rw [mul_zero, zero_add] at hf
  refine ⟨-f.coeff 2, f.coeff 1, -f.coeff 0, ?_, fun x hx ↦ ?_⟩
  · have := minpoly.aeval F θ
    change aeval θ f = 0 at this
    rw [hf] at this; simpa using this
  · have hr : f.IsRoot x := by rw [hf]; simpa using hx
    have := natDegree_eq_of_degree_eq_some
      (degree_eq_one_of_irreducible_of_root (minpoly.irreducible hθ) hr)
    change f.natDegree = 1 at this; omega

theorem exists_irr_prime (p : ℕ) [hp : Fact p.Prime] : ∃ g : Cub, Irr p g := by
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element (ZMod p) (GaloisField p 3)
  have hi : IsIntegral (ZMod p) θ := .of_finite _ _
  have hd : (minpoly (ZMod p) θ).natDegree = 3 := by
    rw [← IntermediateField.adjoin.finrank hi, hθ, IntermediateField.finrank_top',
      GaloisField.finrank p (by norm_num)]
  obtain ⟨a, b, c, -, h⟩ := exists_ev_of_minpoly hi hd
  exact ⟨⟨a.val, b.val, c.val⟩, irr_iff fun x ↦ by simpa [ev] using h x⟩

theorem exists_inert (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) :
    ∃ g : Cub, ∀ p ∈ T, Irr p g := by
  induction T using Finset.induction_on with
  | empty => exact ⟨⟨0, 0, 0⟩, by simp⟩
  | insert p T hpT ih =>
    have hT' : ∀ q ∈ T, q.Prime := fun q hq ↦ hT q (Finset.mem_insert_of_mem hq)
    obtain ⟨g, hg⟩ := ih hT'
    have hp := hT p (Finset.mem_insert_self _ _)
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨f, hf⟩ := exists_irr_prime p
    have hcop : Nat.Coprime p (∏ q ∈ T, q) := Nat.Coprime.prod_right fun q hq ↦
      (Nat.coprime_primes hp (hT' q hq)).2 fun e ↦ hpT (e ▸ hq)
    obtain ⟨r, h1, h2⟩ := crtC hcop f g
    refine ⟨r, fun q hq ↦ ?_⟩
    rcases Finset.mem_insert.1 hq with rfl | hq
    · exact hf.congr h1
    · have hd : (q : ℤ) ∣ ((∏ q ∈ T, q : ℕ) : ℤ) :=
        Int.natCast_dvd_natCast.2 (Finset.dvd_prod_of_mem (fun q ↦ q) hq)
      exact (hg q hq).congr ⟨hd.trans h2.1, hd.trans h2.2.1, hd.trans h2.2.2⟩

theorem exists_cub (m M : ℕ) (g₀ : Cub) (hm : m ≠ 0) (_ : M ≠ 0) (hc : Nat.Coprime m M) :
    ∃ g : Cub, Inert m g ∧ g.Cong M g₀ := by
  obtain ⟨g, hg⟩ := exists_inert m.primeFactors fun p hp ↦ Nat.prime_of_mem_primeFactors hp
  obtain ⟨r, h1, h2⟩ := crtC hc g g₀
  refine ⟨r, fun p hp hd ↦ ?_, h2⟩
  have hd' : (p : ℤ) ∣ m := Int.natCast_dvd_natCast.2 hd
  exact (hg p (Nat.mem_primeFactors.2 ⟨hp, hd, hm⟩)).congr
    ⟨hd'.trans h1.1, hd'.trans h1.2.1, hd'.trans h1.2.2⟩

/-! ## Fields -/

/-- A cubic field generated by a root of `g`. -/
structure CF (g : Cub) (L : Type) [Field L] [NumberField L] (u : 𝓞 L) : Prop where
  deg : Module.finrank ℚ L = 3
  nr : NoRoot (-g.a) g.b (-g.c)
  rt : CubicSupply.Ar.cub ((-g.a : ℤ) : 𝓞 L) g.b ((-g.c : ℤ) : 𝓞 L) u = 0

theorem cf_of {g : Cub} {L : Type} [Field L] [NumberField L] {u : 𝓞 L}
    (hn : NoRoot (-g.a) g.b (-g.c)) (h : IsField L g u) : CF g L u :=
  ⟨h.1, hn, (aeval_poly g u).symm.trans h.2⟩

theorem isField_of {g : Cub} {L : Type} [Field L] [NumberField L] {u : 𝓞 L}
    (h3 : Module.finrank ℚ L = 3) (hu : ev g u = 0) : IsField L g u :=
  ⟨h3, (aeval_ev g u).trans hu⟩

theorem exists_fld (S : Md) (g : Cub) (hg : Inert S.m g) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (u : 𝓞 L), IsField L g u := by
  set f := pol (-g.a) g.b (-g.c)
  have : Fact (Irreducible f) := ⟨(noRoot_of S hg).irreducible⟩
  have h0 : f ≠ 0 := (pol_monic _ _ _).ne_zero
  have := (AdjoinRoot.powerBasis h0).finite
  have : NumberField (AdjoinRoot f) := .of_module_finite ℚ _
  have h3 : Module.finrank ℚ (AdjoinRoot f) = 3 := by
    rw [(AdjoinRoot.powerBasis h0).finrank, AdjoinRoot.powerBasis_dim]
    exact pol_natDegree _ _ _
  have hr : CubicSupply.Ar.cub ((-g.a : ℤ) : AdjoinRoot f) g.b ((-g.c : ℤ) : AdjoinRoot f)
      (AdjoinRoot.root f) = 0 := by
    rw [← aeval_pol]
    exact (AdjoinRoot.aeval_eq (f := f) f).trans AdjoinRoot.mk_self
  exact ⟨AdjoinRoot f, inferInstance, inferInstance, ⟨_, isIntegral_of_cub hr⟩, h3,
    (aeval_poly g _).trans (cub_of_coe hr)⟩

/-! ## Places -/

section Pl
variable {K : Type} [Field K] [NumberField K]

/-- The rational prime below `w`. -/
abbrev prm (w : Pl K) : ℕ := Place.prime (w.under (𝓞 ℚ))

theorem prm_prime (w : Pl K) : (prm w).Prime := Ord.prime_prime _

theorem memQ (v : Place) (n : ℤ) : (n : 𝓞 ℚ) ∈ v.asIdeal ↔ (v.prime : ℤ) ∣ n := by
  rw [Ord.asIdeal_eq, Ideal.mem_span_singleton]
  have := map_dvd_iff Rat.ringOfIntegersEquiv (a := (v.prime : 𝓞 ℚ)) (b := (n : 𝓞 ℚ))
  simpa using this.symm

theorem memW (w : Pl K) (n : ℤ) : (n : 𝓞 K) ∈ w.asIdeal ↔ (prm w : ℤ) ∣ n := by
  rw [← memQ, HeightOneSpectrum.under_asIdeal, Ideal.under_def, Ideal.mem_comap, map_intCast]

theorem memWn (w : Pl K) (n : ℕ) : (n : 𝓞 K) ∈ w.asIdeal ↔ prm w ∣ n := by
  rw [← Int.natCast_dvd_natCast, ← memW, Int.cast_natCast]

theorem abvW {m : ℕ} {w : Pl K} : Abv m w ↔ prm w ∣ m := abv_iff.trans (memWn w m)

theorem abvQ {m : ℕ} {v : Place} : Abv m v ↔ v.prime ∣ m := by
  rw [abv_iff, ← Int.natCast_dvd_natCast, ← memQ, Int.cast_natCast]

theorem vl_lt {w : Pl K} {x : 𝓞 K} : vl w (x : K) < 1 ↔ x ∈ w.asIdeal :=
  w.valuation_lt_one_iff_mem x

theorem vl_le (w : Pl K) (x : 𝓞 K) : vl w (x : K) ≤ 1 := w.valuation_le_one x

theorem vl_one {w : Pl K} {x : 𝓞 K} : vl w (x : K) = 1 ↔ x ∉ w.asIdeal :=
  w.valuation_eq_one_iff_notMem

theorem vlz_lt {w : Pl K} {n : ℤ} : vl w (n : K) < 1 ↔ (prm w : ℤ) ∣ n := by
  have := vl_lt (w := w) (x := (n : 𝓞 K))
  rw [memW] at this; simpa using this

theorem vlz_one {w : Pl K} {n : ℤ} (h : ¬ (prm w : ℤ) ∣ n) : vl w (n : K) = 1 :=
  le_antisymm (vl_intCast_le w n) (not_lt.1 (mt vlz_lt.1 h))

theorem vln_one {w : Pl K} {n : ℕ} (h : ¬ prm w ∣ n) : vl w (n : K) = 1 := by
  simpa using vlz_one (w := w) (n := n) (mt Int.natCast_dvd_natCast.1 h)

theorem vlQ_prime (v : Place) : vl v (v.prime : ℚ) = exp (-1) := by
  rw [← Ord.valued_ratCast (v := v), Rat.cast_natCast, Ord.valued_prime]

/-- An integer divisible exactly once by `p` has the valuation of `p`. -/
theorem vl_exact {w : Pl K} {n : ℤ} (h1 : (prm w : ℤ) ∣ n) (h2 : ¬ (prm w : ℤ) ^ 2 ∣ n) :
    vl w (n : K) = vl w (prm w : K) := by
  obtain ⟨k, rfl⟩ := h1
  have hk : ¬ (prm w : ℤ) ∣ k := fun h ↦ h2 (by rw [pow_two]; exact mul_dvd_mul_left _ h)
  rw [Int.cast_mul, map_mul, vlz_one hk, mul_one, Int.cast_natCast]

theorem vlQ_exact {v : Place} {n : ℤ} (h1 : (v.prime : ℤ) ∣ n) (h2 : ¬ (v.prime : ℤ) ^ 2 ∣ n) :
    vl v (n : ℚ) = exp (-1) := by
  obtain ⟨k, rfl⟩ := h1
  have hk : ¬ (v.prime : ℤ) ∣ k := fun h ↦ h2 (by rw [pow_two]; exact mul_dvd_mul_left _ h)
  have : vl v (k : ℚ) = 1 := by
    have := (v.valuation_eq_one_iff_notMem (K := ℚ) (r := (k : 𝓞 ℚ))).2 (mt (memQ v k).1 hk)
    simpa using this
  rw [Int.cast_mul, map_mul, this, mul_one, Int.cast_natCast, vlQ_prime]

theorem vlW_rat (w : Pl K) (q : ℚ) :
    vl w (q : K) = vl (w.under (𝓞 ℚ)) q ^ w.asIdeal.ramificationIdx (𝓞 ℚ) := by
  rw [← vl_algebraMap]; rfl

theorem vlW_prm (w : Pl K) :
    vl w (prm w : K) = exp (-(w.asIdeal.ramificationIdx (𝓞 ℚ) : ℤ)) := by
  have := vlW_rat w (prm w)
  rw [Rat.cast_natCast, vlQ_prime, ← exp_nsmul] at this
  simpa using this

theorem exists_nat_int (y : K) : ∃ d : ℕ, d ≠ 0 ∧ IsIntegral ℤ ((d : K) * y) := by
  obtain ⟨z, hz, h⟩ := IsAlgebraic.exists_integral_multiple (R := ℤ)
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ K).2 (Algebra.IsAlgebraic.isAlgebraic y))
  refine ⟨z.natAbs, Int.natAbs_ne_zero.2 hz, ?_⟩
  rw [zsmul_eq_mul] at h
  rcases Int.natAbs_eq z with e | e
  · rwa [e, Int.cast_natCast] at h
  · rw [e, Int.cast_neg, Int.cast_natCast, neg_mul] at h
    simpa using h.neg

/-- Clearing denominators prime to `m`. -/
theorem exists_clear' {m : ℕ} {y : K} (h : Sm m 0 y) :
    ∃ s : ℕ, s ≠ 0 ∧ s.Coprime m ∧ ∃ z : 𝓞 K, (z : K) = s * y := by
  obtain ⟨d, hd, hy⟩ := exists_nat_int y
  obtain ⟨s, t, rfl, hs, c, hc⟩ := Ap.exists_split_coprime m d (Nat.pos_of_ne_zero hd)
  obtain ⟨a, ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K ((s : K) * y)
    fun (w : Pl K) ↦ by
    by_cases hw : Abv m w
    · exact ((sm_natCast s).mul h).le_one hw
    · have ht1 : vl w (t : K) = 1 := vln_one fun h' ↦ hw (abvW.2 ((prm_prime w).dvd_of_dvd_pow
        (h'.trans ⟨c, hc⟩)))
      have := vl_le w (⟨_, hy⟩ : 𝓞 K)
      change vl w (((s * t : ℕ) : K) * y) ≤ 1 at this
      rwa [Nat.cast_mul, mul_right_comm, map_mul, ht1, mul_one] at this
  exact ⟨s, left_ne_zero_of_mul hd, hs, a, ha⟩

theorem sm_inv_coprime {s m : ℕ} (hs : s.Coprime m) : Sm m 0 ((s : K)⁻¹) :=
  sm_inv_of_unit fun _ hv ↦ vl_coprime hs hv

end Pl

/-! ## The residue field -/

section Res
variable {K : Type} [Field K] [NumberField K]

/-- The residue field at `w`. -/
def RF (w : Pl K) : Type := 𝓞 K ⧸ w.asIdeal

instance (w : Pl K) : Field (RF w) := Ideal.Quotient.field w.asIdeal
instance (w : Pl K) : Finite (RF w) :=
  (Ring.HasFiniteQuotients.finiteQuotient w.ne_bot : Finite (𝓞 K ⧸ w.asIdeal))
instance (w : Pl K) : Fact (prm w).Prime := ⟨prm_prime w⟩

/-- Reduction modulo `w`. -/
def red (w : Pl K) : 𝓞 K →+* RF w := Ideal.Quotient.mk w.asIdeal

theorem red_zero {w : Pl K} {x : 𝓞 K} : red w x = 0 ↔ x ∈ w.asIdeal :=
  Ideal.Quotient.eq_zero_iff_mem

theorem red_surj (w : Pl K) : Function.Surjective (red w) := Ideal.Quotient.mk_surjective

theorem red_eq {w : Pl K} {x y : 𝓞 K} : red w x = red w y ↔ vl w ((x : K) - y) < 1 := by
  rw [← sub_eq_zero, ← map_sub, red_zero, ← vl_lt]; simp

theorem red_z {w : Pl K} {n : ℤ} : (n : RF w) = 0 ↔ (prm w : ℤ) ∣ n := by
  rw [← map_intCast (red w), red_zero, memW]

instance (w : Pl K) : CharP (RF w) (prm w) :=
  (CharP.charP_iff_prime_eq_zero (prm_prime w)).2 (by
    rw [← map_natCast (red w), red_zero, memWn])

instance (w : Pl K) : Algebra (ZMod (prm w)) (RF w) := ZMod.algebra _ _

theorem red_unit {w : Pl K} {x : 𝓞 K} (h : red w x ≠ 0) : vl w (x : K) = 1 :=
  vl_one.2 (mt red_zero.2 h)

theorem red_ne {w : Pl K} {x : 𝓞 K} (h : vl w (x : K) = 1) : red w x ≠ 0 :=
  mt red_zero.1 (vl_one.1 h)

theorem card_of_zmod (p : ℕ) [Fact p.Prime] (E : Type) [Field E] [Finite E]
    [Algebra (ZMod p) E] : Nat.card E = p ^ Module.finrank (ZMod p) E := by
  have := Module.natCard_eq_pow_finrank (K := ZMod p) (V := E)
  rwa [Nat.card_zmod] at this

theorem card_RF_finrank (w : Pl K) :
    Nat.card (RF w) = prm w ^ Module.finrank (ZMod (prm w)) (RF w) :=
  card_of_zmod (prm w) (RF w)

theorem alg_z (w : Pl K) (n : ℤ) : algebraMap (ZMod (prm w)) (RF w) n = n := map_intCast _ n

theorem red_z3 (w : Pl K) (u : 𝓞 K) (i j k : ℤ) : red w (z3 u i j k) = el (red w u) i j k := by
  rw [z3, map_el, map_intCast, map_intCast, map_intCast]

theorem red_cub (w : Pl K) {a b c : ℤ} {u : 𝓞 K} (h : CubicSupply.Ar.cub (a : 𝓞 K) b c u = 0) :
    CubicSupply.Ar.cub (algebraMap (ZMod (prm w)) (RF w) a) (algebraMap (ZMod (prm w)) (RF w) b)
      (algebraMap (ZMod (prm w)) (RF w) c) (red w u) = 0 := by
  rw [alg_z, alg_z, alg_z]; exact map_cub_int (red w) h

/-- Independence of `1, u, u²` modulo an inert place. -/
theorem indep_red {w : Pl K} {g : Cub} {u : 𝓞 K} (hw : Irr (prm w) g)
    (hu : CubicSupply.Ar.cub ((-g.a : ℤ) : 𝓞 K) g.b ((-g.c : ℤ) : 𝓞 K) u = 0) {i j k : ℤ}
    (h : red w (z3 u i j k) = 0) :
    (prm w : ℤ) ∣ i ∧ (prm w : ℤ) ∣ j ∧ (prm w : ℤ) ∣ k := by
  obtain ⟨h1, h2, h3⟩ := el_eq_zero (algebraMap (ZMod (prm w)) (RF w)) hw.ne' (red_cub w hu)
    (i := i) (j := j) (k := k) (by rwa [alg_z, alg_z, alg_z, ← red_z3])
  exact ⟨zmod_zero.1 h1, zmod_zero.1 h2, zmod_zero.1 h3⟩

end Res

/-! ## Coordinates -/

namespace CF
variable {g : Cub} {L : Type} [Field L] [NumberField L] {u : 𝓞 L} (F : CF g L u)
include F

theorem rtL : CubicSupply.Ar.cub ((-g.a : ℤ) : L) g.b ((-g.c : ℤ) : L) (u : L) = 0 := cub_coe F.rt

theorem evL : ev g (u : L) = 0 := (ev_eqA g _).trans F.rtL

theorem coprime_idx {m : ℕ} (hg : Inert m g) : (ord u).index.Coprime m := by
  by_contra h
  obtain ⟨p, hp, h1, h2⟩ := Nat.Prime.not_coprime_iff_dvd.1 h
  have := (crit_of_dvd (Emb.any F.deg) F.nr F.rt (Nat.mem_primeFactors.2
    ⟨hp, h1, ((Emb.any F.deg).idx_pos F.nr F.rt).ne'⟩)).1
  exact CubicSupply.Ob.not_def_of_noRoot (fun r ↦ ev_int g r ▸ hg p hp h2 r) this

/-- A multiple of every integer lies in `ℤ[u]`, with multiplier prime to `m`. -/
theorem ex_z3 {m : ℕ} (hg : Inert m g) (y : 𝓞 L) :
    ∃ s : ℕ, s ≠ 0 ∧ s.Coprime m ∧ ∃ i j k : ℤ, (s : 𝓞 L) * y = z3 u i j k :=
  ⟨_, ((Emb.any F.deg).idx_pos F.nr F.rt).ne', F.coprime_idx hg,
    exists_z3 F.rt (by rw [← nsmul_eq_mul]; exact AddSubgroup.nsmul_index_mem _ y)⟩

theorem coord {m : ℕ} (hg : Inert m g) {y : L} (hy : Sm m 0 y) :
    ∃ x₀ x₁ x₂ : ℚ, Sm m 0 x₀ ∧ Sm m 0 x₁ ∧ Sm m 0 x₂ ∧ y = lin3 (u : L) x₀ x₁ x₂ := by
  obtain ⟨s, hs0, hs, z, hz⟩ := exists_clear' hy
  obtain ⟨t, ht0, ht, i, j, k, e⟩ := F.ex_z3 hg z
  have hc : (t * s).Coprime m := ht.mul_left hs
  have key : ∀ i : ℤ, Sm m 0 ((i : ℚ) * ((t * s : ℕ) : ℚ)⁻¹) := fun i ↦
    (sm_intCast i).mul (sm_inv_coprime hc)
  refine ⟨_, _, _, key i, key j, key k, ?_⟩
  have e' := congrArg (fun x : 𝓞 L ↦ (x : L)) e
  simp only [coe_z3] at e'
  rw [show (((t : 𝓞 L) * z : 𝓞 L) : L) = t * z by simp, hz] at e'
  have h0 : ((t * s : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.2 (mul_ne_zero ht0 hs0)
  apply mul_left_cancel₀ h0
  unfold el at e'; unfold lin3
  push_cast at h0 ⊢
  field_simp
  linear_combination e'

/-- Independence of `1, u, u²` modulo an inert place. -/
theorem indep {w : Pl L} (hw : Irr (prm w) g) {i j k : ℤ} (h : red w (z3 u i j k) = 0) :
    (prm w : ℤ) ∣ i ∧ (prm w : ℤ) ∣ j ∧ (prm w : ℤ) ∣ k :=
  indep_red hw F.rt h

/-- Every residue at an inert place is a combination of `1, u, u²`. -/
theorem span {w : Pl L} (hw : Irr (prm w) g) (x : RF w) :
    ∃ i j k : ℤ, x = red w (z3 u i j k) := by
  obtain ⟨y, rfl⟩ := red_surj w x
  have hg : Inert (prm w) g := fun p hp hd ↦
    (Nat.prime_dvd_prime_iff_eq hp (prm_prime w)).1 hd ▸ hw
  obtain ⟨s, -, hs, i, j, k, e⟩ := F.ex_z3 hg y
  have hs' : ¬ (prm w : ℤ) ∣ (s : ℤ) := fun h ↦ (prm_prime w).ne_one
    (Nat.eq_one_of_dvd_coprimes hs (Int.natCast_dvd_natCast.1 h) dvd_rfl)
  obtain ⟨n, hn⟩ := exists_inv hs'
  refine ⟨n * i, n * j, n * k, ?_⟩
  have hn' : (n : RF w) * s - 1 = 0 := by simpa using red_z.2 hn
  have e' := congrArg (red w) e
  rw [map_mul, map_natCast, red_z3] at e'
  rw [red_z3]
  unfold el at e' ⊢
  push_cast
  linear_combination (n : RF w) * e' - red w y * hn'

/-- `p` is a uniformizer at an inert place. -/
theorem vl_prm {w : Pl L} (hw : Irr (prm w) g) : vl w (prm w : L) = exp (-1) := by
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer' L
  change vl w (π : L) = _ at hπ
  have hg : Inert (prm w) g := fun p hp hd ↦
    (Nat.prime_dvd_prime_iff_eq hp (prm_prime w)).1 hd ▸ hw
  obtain ⟨s, -, hs, i, j, k, e⟩ := F.ex_z3 hg π
  have hab : Abv (prm w) w := abvW.2 dvd_rfl
  have e' : (s : L) * π = z3 u i j k := by rw [← e]; simp
  have hv : vl w (z3 u i j k : L) = exp (-1) := by rw [← e', map_mul, vl_coprime hs hab, one_mul, hπ]
  obtain ⟨h1, h2, h3⟩ := F.indep hw (red_zero.2 (vl_lt.1 (by rw [hv]; simp)))
  obtain ⟨y, hy⟩ := dvd_z3 u h1 h2 h3
  rw [hy, show ((((prm w : ℤ) : 𝓞 L) * y : 𝓞 L) : L) = prm w * y by simp, map_mul] at hv
  exact le_antisymm (le_exp_neg_one hab) (hv ▸ mul_le_of_le_one_right' (vl_le w y))

end CF

theorem exists_coord (S : Md) (g : Cub) (L : Type) [Field L] [NumberField L] (u : 𝓞 L)
    (hg : Inert S.m g) (hu : IsField L g u) (y : L) (hy : Sm S.m 0 y) :
    ∃ x₀ x₁ x₂ : ℚ, Sm S.m 0 x₀ ∧ Sm S.m 0 x₁ ∧ Sm S.m 0 x₂ ∧ y = lin3 (u : L) x₀ x₁ x₂ :=
  (cf_of (noRoot_of S hg) hu).coord hg hy

end

end LayerExclusion.Ar
end
