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
public import CubicKernel.Orbits.Core
public import CubicKernel.Orbits.Base
public import CubicKernel.Orbits.Power

@[expose] public section

/-! # Monogenic cubic fields inside `D` -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace CubicKernel.Layers.OR

open CubicKernel.Defs CubicKernel.Core CubicKernel.Arith NumberField Polynomial Module

noncomputable section

variable {Z : Setup}

variable (Z) in
/-- The order of `Z` with integer coordinates. -/
def mkOrd : Ord Z.D where
  O := Z.O.toAddSubgroup
  one_mem := (ord Z).one_mem
  mul_mem := (ord Z).mul_mem
  isUnit _ h := (Ne.isUnit h)
  n := 9
  n_pos := by norm_num
  e := AddEquiv.ofBijective ((lat Z).codRestrict Z.O.toAddSubgroup lat_mem)
    ⟨fun _ _ h ↦ lat_inj (congrArg Subtype.val h), fun x ↦
      let ⟨w, hw⟩ := exists_lat x.2; ⟨w, Subtype.ext hw⟩⟩

/-- The conjugate embedding `g⁻¹ ψ g`. -/
def cjHom {L : Type} [Field L] [Algebra ℚ L] (ψ : L →ₐ[ℚ] Z.D) (g : Z.Dˣ) : L →ₐ[ℚ] Z.D where
  toFun x := cj g (ψ x)
  map_one' := by simp [cj]
  map_mul' x y := by simp [cj, mul_assoc]
  map_zero' := by simp [cj]
  map_add' x y := by simp [cj, mul_add, add_mul]
  commutes' r := by
    rw [AlgHom.commutes, cj, ← _root_.Algebra.commutes, mul_assoc, Units.inv_mul, mul_one]

theorem cjHom_apply {L : Type} [Field L] [Algebra ℚ L] (ψ : L →ₐ[ℚ] Z.D) (g : Z.Dˣ) (x : L) :
    cjHom ψ g x = cj g (ψ x) := rfl

theorem ev_coe {L : Type} [Field L] [NumberField L] {a b c : ℤ} {u : 𝓞 L}
    (h : EM.ev a b c u = 0) : EM.ev a b c (u : L) = 0 := by
  have := EM.map_ev (a := a) (b := b) (c := c) (algebraMap (𝓞 L) L) u
  rw [h, map_zero] at this; exact this.symm

theorem ev_map {L : Type} [Field L] [Algebra ℚ L] (ψ : L →ₐ[ℚ] Z.D) {a b c : ℤ} {u : L}
    (h : EM.ev a b c u = 0) : EM.ev a b c (ψ u) = 0 := by
  have := EM.map_ev (a := a) (b := b) (c := c) ψ.toRingHom u
  rw [h, map_zero] at this; exact this.symm

section Fld

variable {L : Type} [Field L] [NumberField L] {a b c : ℤ} {u : 𝓞 L}

theorem coe_comb (i j k : ℤ) (u : 𝓞 L) :
    (((i : 𝓞 L) + j * u + k * u ^ 2 : 𝓞 L) : L) = i + j * (u : L) + k * (u : L) ^ 2 := by
  push_cast; rfl

theorem exists_mult (y : L) : ∃ (n : ℤ) (z : 𝓞 L), n ≠ 0 ∧ (z : L) = n * y := by
  obtain ⟨n, hn, hz⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ L).2
    (Algebra.IsAlgebraic.isAlgebraic y)).exists_integral_multiple
  exact ⟨n, ⟨_, hz⟩, hn, zsmul_eq_mul y n⟩

/-- Every element of `L` is a rational combination of `1, u, u²`. -/
theorem exists_comb (hgen : ∀ y : 𝓞 L, ∃ i j k : ℤ, y = i + j * u + k * u ^ 2) (y : L) :
    ∃ i j k : ℚ, y = i + j * (u : L) + k * (u : L) ^ 2 := by
  obtain ⟨n, z, hn, hz⟩ := exists_mult y
  obtain ⟨i, j, k, rfl⟩ := hgen z
  rw [coe_comb] at hz
  have hn' : (n : L) ≠ 0 := Int.cast_ne_zero.2 hn
  refine ⟨i / n, j / n, k / n, ?_⟩
  push_cast
  field_simp
  linear_combination -hz

theorem not_rat (hL : finrank ℚ L = 3)
    (hgen : ∀ y : 𝓞 L, ∃ i j k : ℤ, y = i + j * u + k * u ^ 2) :
    (u : L) ∉ Set.range (algebraMap ℚ L) := by
  rintro ⟨q, hq⟩
  have : finrank ℚ L = 1 := Algebra.finrank_eq_one_iff_bijective_algebraMap.2
    ⟨(algebraMap ℚ L).injective, fun y ↦ by
      obtain ⟨i, j, k, rfl⟩ := exists_comb hgen y
      exact ⟨i + j * q + k * q ^ 2, by rw [← hq]; simp⟩⟩
  omega

theorem minpoly_eq (hL : finrank ℚ L = 3) (hu : EM.ev a b c u = 0)
    (hgen : ∀ y : 𝓞 L, ∃ i j k : ℤ, y = i + j * u + k * u ^ 2) :
    minpoly ℚ (u : L) = EM.pol a b c := by
  have hi : IsIntegral ℚ (u : L) := .of_finite ℚ _
  have hd : (minpoly ℚ (u : L)).natDegree ∣ 3 := hL ▸ minpoly.degree_dvd hi
  have h3 : (minpoly ℚ (u : L)).natDegree = 3 :=
    ((Nat.dvd_prime Nat.prime_three).1 hd).resolve_left fun h ↦
      not_rat hL hgen (minpoly.natDegree_eq_one_iff.1 h)
  exact (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi) (EM.pol_monic a b c)
    (minpoly.dvd ℚ _ ((EM.aeval_pol a b c _).trans (ev_coe hu)))
    (by rw [h3, EM.pol_natDegree])).symm

theorem no_rat_root (h : minpoly ℚ (u : L) = EM.pol a b c) (z : ℚ) : EM.ev a b c z ≠ 0 := by
  intro hz
  have hirr := minpoly.irreducible (IsIntegral.of_finite ℚ (u : L))
  rw [h] at hirr
  have := degree_eq_one_of_irreducible_of_root hirr
    (show (EM.pol a b c : ℚ[X]).IsRoot z from (EM.eval_pol a b c z).trans hz)
  rw [degree_eq_natDegree (EM.pol_monic a b c).ne_zero, EM.pol_natDegree] at this
  exact absurd this (by decide)

/-- An embedding of `L` sending `u` to a given root. -/
theorem exists_emb_poly (hL : finrank ℚ L = 3) {p : ℚ[X]} (hp : Irreducible p)
    (hm : p.Monic) (hd : p.natDegree = 3) {θ : L} (hθ : aeval θ p = 0)
    {x : Z.D} (hx : aeval x p = 0) : ∃ ψ : L →ₐ[ℚ] Z.D, ψ θ = x := by
  have : Fact (Irreducible p) := ⟨hp⟩
  let f : AdjoinRoot p →ₐ[ℚ] L := Ideal.Quotient.liftₐ _ (aeval θ) fun q hq ↦ by
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.1 hq
    rw [map_mul, hθ, zero_mul]
  have hinj : Function.Injective f := f.toRingHom.injective
  have hsurj : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.toLinearMap) (by
      rw [(AdjoinRoot.powerBasis hm.ne_zero).finrank, AdjoinRoot.powerBasis_dim, hd, hL])).1 hinj
  let e := AlgEquiv.ofBijective f ⟨hinj, hsurj⟩
  refine ⟨(liftD _ x hx).comp e.symm.toAlgHom, ?_⟩
  have : e (AdjoinRoot.root _) = θ := aeval_X θ
  rw [← this]
  change liftD _ x hx (e.symm (e _)) = x
  rw [AlgEquiv.symm_apply_apply]
  exact liftD_root ..

theorem exists_emb_root (hL : finrank ℚ L = 3) (hu : EM.ev a b c u = 0)
    (h : minpoly ℚ (u : L) = EM.pol a b c)
    {x : Z.D} (hx : EM.ev a b c x = 0) : ∃ ψ : L →ₐ[ℚ] Z.D, ψ u = x :=
  exists_emb_poly hL (EM.pol_irr (no_rat_root h)) (EM.pol_monic a b c) (EM.pol_natDegree a b c)
    ((EM.aeval_pol a b c _).trans (ev_coe hu)) ((EM.aeval_pol a b c x).trans hx)

theorem charpoly_lmul (hL : finrank ℚ L = 3) (ψ : L →ₐ[ℚ] Z.D) (y : L) :
    (Algebra.lmul ℚ L y).charpoly = cubPoly (-trd (ψ y)) (mid (ψ y)) (-nrdQ (ψ y)) := by
  let b := finBasisOfFinrankEq ℚ L hL
  let ρ : L →ₐ[ℚ] M3 ℚ := Algebra.leftMulMatrix b
  have ht : ∀ z, (ρ z).trace = trd (ψ z) := fun z ↦ by
    rw [trd_emb ψ hL, Algebra.trace_eq_matrix_trace b]
  have hn : (ρ y).det = nrdQ (ψ y) := by rw [nrdQ_emb ψ hL, Algebra.norm_eq_matrix_det b y]
  have hm : (ρ y).adjugate.trace = mid (ψ y) := by
    have := two_mul_trace_adjugate (ρ y)
    rw [← map_pow, ht, ht] at this
    rw [mid, ← map_pow ψ, ← this]; ring

  rw [← LinearMap.charpoly_toMatrix _ b, cubPoly_eq, neg_neg, neg_neg, ← ht, ← hn, ← hm]
  exact charpoly_M3 _

theorem not_dvd_one {p : ℕ} (hp : p.Prime) : ¬ (p : 𝓞 L) ∣ 1 := fun h ↦ by
  have h1 : IsUnit (p : 𝓞 L) := isUnit_of_dvd_one h
  have h2 := h1.map (Algebra.norm ℤ (S := 𝓞 L))
  rw [show (p : 𝓞 L) = algebraMap ℤ (𝓞 L) p by simp, Algebra.norm_algebraMap,
    isUnit_pow_iff Module.finrank_pos.ne'] at h2
  exact (Nat.prime_iff_prime_int.1 hp).not_isUnit h2

end Fld

end

end CubicKernel.Layers.OR
