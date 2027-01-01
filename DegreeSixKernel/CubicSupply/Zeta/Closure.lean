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
public import DegreeSixKernel.CubicSupply.Zeta.Cubic
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # The splitting field of a non-Galois cubic field -/

set_option linter.all false

namespace CubicSupply.Zeta

open NumberField Module Finset Ideal Real

noncomputable section
open Polynomial

/-- The splitting field `K` of a cubic field `L = ℚ(θ)`, `θ³ + b θ + c = 0`. -/
structure Clo (L K : Type) [Field L] [NumberField L] [Field K] [NumberField K] where
  degL : finrank ℚ L = 3
  degK : finrank ℚ K = 6
  b : ℤ
  c : ℤ
  θ : 𝓞 L
  t : 𝓞 K
  s : 𝓞 K
  root : cub (b : 𝓞 L) c θ = 0
  root_t : cub (b : 𝓞 K) c t = 0
  cof : s ^ 2 + t * s + t ^ 2 + b = 0
  τ : 𝓞 K →+* 𝓞 K
  τ_t : τ t = t
  τ_s : τ s = -t - s
  noroot : ∀ x : ℚ, cub (b : ℚ) c x ≠ 0
  bad : ∀ (p : ℕ) (l : Bool) (i j k : ℤ), (if l then k else j) = 1 →
    (p : 𝓞 L) ∣ el θ i j k → (p : ℤ) ∣ dsc3 b c
  H : ℝ
  one_le_H : 1 ≤ H
  bound_t : ∀ w, ab w t ≤ H
  bound_s : ∀ w, ab w s ≤ H

variable {L : Type} [Field L] [NumberField L]

theorem norm_algHom_le {θ : 𝓞 L} {H : ℝ} (h : ∀ w, ab w θ ≤ H) (φ : L →ₐ[ℚ] ℂ) :
    ‖φ (θ : L)‖ ≤ H := h (InfinitePlace.mk φ.toRingHom)

theorem exists_int_trace (y : 𝓞 L) : ∃ n : ℤ, (n : ℚ) = Algebra.trace ℚ L (y : L) := by
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1
    (Algebra.isIntegral_trace (L := ℚ) y.isIntegral_coe)
  exact ⟨n, hn⟩

/-- A small traceless generator. -/
theorem exists_traceless (h3 : finrank ℚ L = 3) : ∃ (θ : 𝓞 L) (b c : ℤ),
    IntermediateField.adjoin ℚ {(θ : L)} = ⊤ ∧ cub (b : 𝓞 L) c θ = 0 ∧
      ∀ w, ab w θ ≤ 6 * primB 3 (dsc L) := by
  obtain ⟨θ, hθ, hb⟩ := exists_prim (L := L)
  rw [h3] at hb
  change ∀ w, ab w θ ≤ primB 3 (dsc L) at hb
  let pb := PowerBasis.ofAdjoinSimpleEqTop (K := ℚ) (IsIntegral.of_finite ℚ (θ : L)) hθ
  have hgen : pb.gen = θ := PowerBasis.ofAdjoinSimpleEqTop_gen _ _
  have hdim : pb.dim = 3 := pb.finrank.symm.trans h3
  have hint : IsIntegral ℤ (θ : L) := θ.isIntegral_coe
  have hmap := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
  set m := minpoly ℤ (θ : L) with hm
  have hmon : m.Monic := minpoly.monic hint
  have hdeg : m.natDegree = 3 := by
    rw [← hdim, ← pb.natDegree_minpoly, hgen, hmap, hmon.natDegree_map]
  have h0 : aeval (θ : L) m = 0 := minpoly.aeval ℤ _
  have h3c : m.coeff 3 = 1 := by rw [← hdeg]; exact hmon
  rw [aeval_eq_sum_range, hdeg] at h0
  simp only [sum_range_succ, range_zero, sum_empty, h3c, zsmul_eq_mul] at h0
  obtain ⟨a, ha⟩ := exists_int_trace θ
  have htr := pb.trace_gen_eq_nextCoeff_minpoly
  rw [hgen, hmap, nextCoeff_of_natDegree_pos (by rw [hmon.natDegree_map, hdeg]; norm_num),
    hmon.natDegree_map, hdeg, coeff_map, ← ha] at htr
  have ha' : a = -m.coeff 2 := by
    have : (a : ℚ) = ((-m.coeff 2 : ℤ) : ℚ) := by simpa using htr
    exact_mod_cast this
  have hab : |(a : ℝ)| ≤ 3 * primB 3 (dsc L) := by
    have e := trace_eq_sum_embeddings (K := ℚ) (L := L) ℂ (x := (θ : L))
    rw [← ha] at e
    have : ‖((a : ℚ) : ℂ)‖ ≤ ∑ _φ : L →ₐ[ℚ] ℂ, primB 3 (dsc L) := by
      rw [show ((a : ℚ) : ℂ) = algebraMap ℚ ℂ a from rfl, e]
      exact (norm_sum_le _ _).trans (sum_le_sum fun φ _ => norm_algHom_le hb φ)
    rw [sum_const, card_univ, AlgHom.card, h3] at this
    simpa using this
  refine ⟨3 * θ + m.coeff 2, 9 * m.coeff 1 - 3 * m.coeff 2 ^ 2,
    2 * m.coeff 2 ^ 3 - 9 * m.coeff 2 * m.coeff 1 + 27 * m.coeff 0, ?_, ?_, fun w => ?_⟩
  · rw [eq_top_iff, ← hθ, IntermediateField.adjoin_simple_le_iff]
    set E := IntermediateField.adjoin ℚ {((3 * θ + m.coeff 2 : 𝓞 L) : L)}
    have h1 : ((3 * θ + m.coeff 2 : 𝓞 L) : L) ∈ E := IntermediateField.mem_adjoin_simple_self ℚ _
    have h2 := E.div_mem (E.sub_mem h1 (intCast_mem E (m.coeff 2))) (ofNat_mem E 3)
    convert h2 using 1
    simp only [map_add, map_mul, map_intCast, map_ofNat]
    ring
  · apply RingOfIntegers.coe_injective
    simp only [cub, map_add, map_mul, map_pow, map_intCast, map_ofNat, map_zero]
    push_cast at h0 ⊢
    linear_combination 27 * h0
  · rw [← norm_emb]
    simp only [map_add, map_mul, map_ofNat, map_intCast]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_emb, Complex.norm_intCast, show ‖(3 : ℂ)‖ = 3 by simp]
    rw [ha', Int.cast_neg, abs_neg] at hab
    linarith [hb w]

theorem int_dvd_of_dvd {K : Type} [Field K] [NumberField K] {p : ℕ} (hp : p ≠ 0) {n : ℤ}
    {z : K} (hz : IsIntegral ℤ z) (h : (n : K) = p * z) : (p : ℤ) ∣ n := by
  have hp' : (p : K) ≠ 0 := Nat.cast_ne_zero.2 hp
  have h1 : IsIntegral ℤ ((n : ℚ) / p) := by
    rw [← isIntegral_algebraMap_iff (B := K)]
    convert hz
    simp only [map_div₀, map_intCast, map_natCast]
    rw [h]; field_simp
  obtain ⟨q, hq⟩ := IsIntegrallyClosed.isIntegral_iff.1 h1
  refine ⟨q, ?_⟩
  have : (n : ℚ) = p * q := by
    rw [show (q : ℚ) = algebraMap ℤ ℚ q from rfl, hq]; field_simp
  exact_mod_cast this

theorem isIntegral_of_cub {K : Type} [Field K] {b c : ℤ} {x : K} (h : cub (b : K) c x = 0) :
    IsIntegral ℤ x :=
  ⟨cubP b c, cubP_monic b c, by
    rw [← aeval_def, aeval_cubP]; simpa using h⟩

/-- Data attached to a traceless generator. -/
structure Gen3 (L : Type) [Field L] [NumberField L] where
  deg : finrank ℚ L = 3
  θ : 𝓞 L
  b : ℤ
  c : ℤ
  root : cub (b : L) c (θ : L) = 0
  pb : PowerBasis ℚ L
  gen : pb.gen = θ
  minp : minpoly ℚ pb.gen = cubP (b : ℚ) c

theorem exists_gen3 (h3 : finrank ℚ L = 3) :
    ∃ g : Gen3 L, ∀ w, ab w g.θ ≤ 6 * primB 3 (dsc L) := by
  obtain ⟨θ, b, c, hθ, hr, hb⟩ := exists_traceless h3
  have hr' : cub (b : L) c (θ : L) = 0 := by
    simpa [map_cub] using congrArg (algebraMap (𝓞 L) L) hr
  let pb := PowerBasis.ofAdjoinSimpleEqTop (K := ℚ) (IsIntegral.of_finite ℚ (θ : L)) hθ
  have hgen : pb.gen = θ := PowerBasis.ofAdjoinSimpleEqTop_gen _ _
  refine ⟨⟨h3, θ, b, c, hr', pb, hgen, ?_⟩, hb⟩
  refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic pb.isIntegral_gen)
    (cubP_monic _ _) (minpoly.dvd ℚ _ ?_) ?_).symm
  · rw [aeval_cubP_int, hgen, hr']
  · rw [cubP_natDegree, pb.natDegree_minpoly, ← pb.finrank, h3]

namespace Gen3

variable (g : Gen3 L)

theorem exists_hom {K : Type} [Field K] [Algebra ℚ K] {x : K} (h : cub (g.b : K) g.c x = 0) :
    ∃ φ : L →ₐ[ℚ] K, φ g.θ = x :=
  ⟨g.pb.lift x (by rw [g.minp, aeval_cubP_int, h]), by rw [← g.gen, PowerBasis.lift_gen]⟩

theorem noroot (x : ℚ) : cub (g.b : ℚ) g.c x ≠ 0 := fun h => by
  have hi := minpoly.irreducible g.pb.isIntegral_gen
  have := natDegree_eq_of_degree_eq_some (degree_eq_one_of_irreducible_of_root hi
    (x := x) (by rw [g.minp]; simpa [cubP, cub, IsRoot] using h))
  rw [g.minp, cubP_natDegree] at this; exact absurd this (by decide)

theorem dsc_ne : dsc3 g.b g.c ≠ 0 := fun h => dsc3_ne_zero g.noroot (by
  have := congrArg (Int.castRingHom ℚ) h
  rwa [map_dsc3, map_zero] at this)

theorem dsc_ne' {K : Type} [Field K] [CharZero K] : dsc3 (g.b : K) g.c ≠ 0 := by
  have := (Int.cast_ne_zero (α := K)).2 g.dsc_ne
  rwa [← eq_intCast (Int.castRingHom K), map_dsc3] at this

theorem root_s {K : Type} [CommRing K] {t s : K} (ht : cub (g.b : K) g.c t = 0)
    (hs : s ^ 2 + t * s + t ^ 2 + g.b = 0) :
    cub (g.b : K) g.c s = 0 ∧ cub (g.b : K) g.c (-t - s) = 0 := by
  simp [cub_split ht hs]

theorem no_second (hG : ¬ IsGalois ℚ L) (s : L) : s ^ 2 + g.θ * s + g.θ ^ 2 + g.b ≠ 0 := by
  intro hs
  obtain ⟨h1, h2⟩ := g.root_s g.root hs
  obtain ⟨n1, n2, n3⟩ := roots_ne g.root hs g.dsc_ne'
  obtain ⟨φ1, e1⟩ := g.exists_hom g.root
  obtain ⟨φ2, e2⟩ := g.exists_hom h1
  obtain ⟨φ3, e3⟩ := g.exists_hom h2
  classical
  let F : Finset (L →ₐ[ℚ] L) := {φ1, φ2, φ3}
  have hF : F.card = 3 := by
    refine card_eq_three.2 ⟨φ1, φ2, φ3, ?_, ?_, ?_, rfl⟩ <;> rintro rfl
    · exact n1 (e1.symm.trans e2)
    · exact n2 (e1.symm.trans e3)
    · exact n3 (e2.symm.trans e3)
  apply hG
  apply IsGalois.of_card_aut_eq_finrank
  rw [Nat.card_eq_fintype_card]
  refine le_antisymm AlgEquiv.card_le ?_
  rw [Fintype.card_congr (algEquivEquivAlgHom ℚ L).toEquiv, g.deg, ← hF]
  exact card_le_univ F

theorem norm_root_le {H : ℝ} (hH : ∀ w, ab w g.θ ≤ H) {x : ℂ} (h : cub (g.b : ℂ) g.c x = 0) :
    ‖x‖ ≤ H := by
  obtain ⟨φ, rfl⟩ := g.exists_hom h
  exact norm_algHom_le hH φ

theorem bad {K : Type} [Field K] [NumberField K] {t s : K} (ht : cub (g.b : K) g.c t = 0)
    (hs : s ^ 2 + t * s + t ^ 2 + g.b = 0) (p : ℕ) (l : Bool) (i j k : ℤ)
    (hl : (if l then k else j) = 1) (h : (p : 𝓞 L) ∣ el g.θ i j k) :
    (p : ℤ) ∣ dsc3 g.b g.c := by
  obtain ⟨h1, h2⟩ := g.root_s ht hs
  obtain ⟨φ1, e1⟩ := g.exists_hom ht
  obtain ⟨φ2, e2⟩ := g.exists_hom h1
  obtain ⟨φ3, e3⟩ := g.exists_hom h2
  let y : 𝓞 L := el g.θ i j k * dual l (g.b : 𝓞 L) g.c g.θ
  have key : ∀ φ : L →ₐ[ℚ] K, φ y = el (φ g.θ) i j k * dual l (g.b : K) g.c (φ g.θ) := fun φ => by
    change (φ.toRingHom.comp (algebraMap (𝓞 L) L)) y = _
    simp only [y, map_mul, map_el, map_dual, map_intCast]; rfl
  have hsum : ((dsc3 g.b g.c : ℤ) : K) = φ1 y + φ2 y + φ3 y := by
    rw [key, key, key, e1, e2, e3, trace_dual ht hs, ← eq_intCast (Int.castRingHom K), map_dsc3]
    cases l <;> simp only [Bool.false_eq_true, ↓reduceIte] at hl ⊢ <;> simp [hl]
  obtain ⟨z, hz⟩ := h
  have hy : (y : L) = p * ((z * dual l (g.b : 𝓞 L) g.c g.θ : 𝓞 L) : L) := by
    simp only [y, hz, mul_assoc, map_mul, map_natCast]
  set z' := z * dual l (g.b : 𝓞 L) g.c g.θ
  have hi : ∀ φ : L →ₐ[ℚ] K, IsIntegral ℤ (φ z') := fun φ =>
    z'.isIntegral_coe.map (φ.restrictScalars ℤ)
  rcases eq_or_ne p 0 with rfl | hp
  · rw [hy] at hsum; simpa using hsum
  refine int_dvd_of_dvd hp (((hi φ1).add (hi φ2)).add (hi φ3)) ?_
  rw [hsum, hy]; simp only [map_mul, map_natCast]; ring

/-- The closure from abstract data. -/
def clo {K : Type} [Field K] [NumberField K] (h6 : finrank ℚ K = 6) {H : ℝ} (hH1 : 1 ≤ H)
    (hH : ∀ w, ab w g.θ ≤ H) (t s : 𝓞 K) (ht : cub (g.b : K) g.c t = 0)
    (hs : (s : K) ^ 2 + t * s + (t : K) ^ 2 + g.b = 0) (τ : K →+* K) (hτt : τ t = t)
    (hτs : τ s = -t - s) : Clo L K :=
  have hb : ∀ (x : 𝓞 K), cub (g.b : K) g.c x = 0 → ∀ w, ab w x ≤ H := fun x hx w => by
    rw [← norm_emb]
    apply g.norm_root_le hH
    have := congrArg w.embedding hx
    rwa [map_cub, map_intCast, map_intCast, map_zero] at this
  { degL := g.deg, degK := h6, b := g.b, c := g.c, θ := g.θ
    t := t
    s := s
    root := RingOfIntegers.coe_injective (by simpa [map_cub] using g.root)
    root_t := RingOfIntegers.coe_injective (by simpa [map_cub] using ht)
    cof := RingOfIntegers.coe_injective (by simpa using hs)
    τ := RingOfIntegers.mapRingHom τ
    τ_t := RingOfIntegers.ext hτt
    τ_s := RingOfIntegers.coe_injective (by
      rw [map_sub, map_neg]; exact hτs)
    noroot := g.noroot
    bad := g.bad ht hs
    H := H, one_le_H := hH1
    bound_t := hb _ ht
    bound_s := hb _ (g.root_s ht hs).1 }

end Gen3

/-- Existence of the closure, in continuation form. -/
theorem with_clo (h3 : finrank ℚ L = 3) (hG : ¬ IsGalois ℚ L) {P : Prop}
    (h : ∀ (K : Type) [Field K] [NumberField K] (g : Clo L K), g.H = 6 * primB 3 (dsc L) → P) :
    P := by
  obtain ⟨g, hg⟩ := exists_gen3 h3
  let A : L := -((g.θ : L) ^ 2 + g.b)
  let B : L := -(g.θ : L)
  have : Fact (∀ r : L, r ^ 2 ≠ A + B * r) := ⟨fun r hr => g.no_second hG r (by
    simp only [A, B] at hr; linear_combination hr)⟩
  have : NumberField (QuadraticAlgebra L A B) := NumberField.of_module_finite L _
  let ι := algebraMap L (QuadraticAlgebra L A B)
  have h6 : finrank ℚ (QuadraticAlgebra L A B) = 6 := by
    rw [← finrank_mul_finrank ℚ L (QuadraticAlgebra L A B), h3, QuadraticAlgebra.finrank_eq_two]
  have ht : cub (g.b : QuadraticAlgebra L A B) g.c (ι g.θ) = 0 := by
    simpa [map_cub] using congrArg ι g.root
  have hs : (QuadraticAlgebra.omega : QuadraticAlgebra L A B) ^ 2 + ι g.θ *
      QuadraticAlgebra.omega + ι g.θ ^ 2 + (g.b : QuadraticAlgebra L A B) = 0 := by
    rw [QuadraticAlgebra.omega_pow_two_eq_add, Algebra.smul_def, Algebra.smul_def]
    have e1 : algebraMap L (QuadraticAlgebra L A B) A = -(ι g.θ ^ 2 + g.b) := by simp [A, ι]
    have e2 : algebraMap L (QuadraticAlgebra L A B) B = -ι g.θ := by simp [B, ι]
    rw [e1, e2]
    ring
  have hH1 : 1 ≤ 6 * primB 3 (dsc L) := by
    have := one_le_dsc (L := L); unfold primB; norm_num; linarith
  refine h _ (g.clo h6 hH1 hg ⟨_, isIntegral_of_cub ht⟩
    ⟨_, isIntegral_of_cub (g.root_s ht hs).1⟩ ht hs (starRingEnd _) ?_ ?_) rfl
  · change star (ι g.θ) = ι g.θ
    ext <;> simp [ι]
  · change star (QuadraticAlgebra.omega : QuadraticAlgebra L A B) = -ι g.θ - QuadraticAlgebra.omega
    ext <;> simp [ι, B]

end

end CubicSupply.Zeta
end
