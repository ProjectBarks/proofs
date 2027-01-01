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
public import DegreeSixKernel.CubicSupply.Sup.Rts
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # The local conditions at a detecting prime -/

set_option autoImplicit false
set_option linter.all false

namespace CubicSupply.Sup

open NumberField Finset Polynomial DegreeSixKernel KernelCore KernelCore.Ord CubicSupply.Ar CubicSupply.Dg

noncomputable section
theorem map_sx {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a b c x : R) :
    φ (sx a b c x) = sx (φ a) (φ b) (φ c) (φ x) := by simp [sx, map_ofNat]

/-- Two monic polynomials whose 12th powers agree on the rationals agree. -/
theorem eq_of_pow12 {K : Type} [Field K] [Algebra ℚ K] {P Q : K[X]} (hP : P.Monic)
    (hQ : Q.Monic) (h : ∀ x : ℚ, P.eval (algebraMap ℚ K x) ^ 12 = Q.eval (algebraMap ℚ K x) ^ 12) :
    P = Q := by
  refine eq_of_pow_eq (n := 12) hP hQ (by norm_num)
    (eq_of_infinite_eval_eq _ _ ((Set.infinite_range_of_injective
      (algebraMap ℚ K).injective).mono ?_))
  rintro _ ⟨x, rfl⟩
  simp only [Set.mem_setOf_eq, eval_pow, h]

theorem prod_six {K : Type} [Field K] {f : Cub} {r l m : Fin 3 → K}
    (hr : Function.Injective r) (h : ∀ i, cv f (r i) = 0) (hlm : ∀ i, l i * m i = 1)
    (hs : ∀ i, l i + m i = 2 + 4 * r i) (x : K) :
    ∏ p, (x - pr l m p) = sx ((-f.a : ℤ) : K) f.b ((-f.c : ℤ) : K) x := by
  obtain ⟨ha, hb, hc⟩ := vieta3 (hr.ne (by decide)) (hr.ne (by decide)) (hr.ne (by decide))
    (h 0) (h 1) (h 2)
  have key : ∀ i, (x - l i) * (x - m i) = x ^ 2 - (2 + 4 * r i) * x + 1 := fun i => by
    linear_combination hlm i - x * hs i
  rw [ha, hb, hc, sx_roots, prod_pr]
  simp only [pr_zero, pr_one, key]

theorem el_div {K : Type} [Field K] [CharZero K] (x : K) (n : ℕ) (hn : (n : K) ≠ 0) (i j k : ℤ) :
    (n : K) * el x (((i : ℚ) / n : ℚ) : K) (((j : ℚ) / n : ℚ) : K) (((k : ℚ) / n : ℚ) : K) =
      el x i j k := by
  unfold el; rw [Rat.cast_div, Rat.cast_div, Rat.cast_div]
  simp only [Rat.cast_intCast, Rat.cast_natCast]; field_simp

variable {Z : Setup} {I : Invol Z} {v : Place} {f : Cub} {L : Type} [Field L] [NumberField L]
  {ψ : L →ₐ[ℚ] Z.D} {w : 𝓞 L}

/-- The representation of `D` in a model. -/
def rep (M : MatModel Z v) : Z.D →+* Mat Z.n (Kv v) :=
  (M.ψ.toRingEquiv.toRingHom).comp (Z.loc v).toRingHom

theorem rep_apply (M : MatModel Z v) (x : Z.D) : rep M x = M.ψ (Z.loc v x) := rfl

theorem rep_rat (M : MatModel Z v) (q : ℚ) :
    rep M (q : Z.D) = (q : Kv v) • (1 : Mat Z.n (Kv v)) := by
  rw [← eq_ratCast (algebraMap ℚ Z.D), rep_apply, AlgHom.commutes,
    IsScalarTower.algebraMap_apply ℚ (Kv v) (Z.Dv v), AlgEquiv.commutes,
    Algebra.algebraMap_eq_smul_one, eq_ratCast]

theorem coe_e (M : MatModel Z v) (k : SLn Z.n (Kv v)) (g : Z.Gamma) :
    ((k⁻¹ * M.e (Z.toLoc v g) * k : SLn Z.n (Kv v)) : Mat Z.n (Kv v)) =
      cj (k : Mat Z.n (Kv v)) ((k⁻¹ : SLn Z.n (Kv v)) : Mat Z.n (Kv v)) (rep M (Z.elt g)) := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, M.e_eq]; rfl

/-- An indexing of the six lines. -/
def six (Z : Setup) : Fin 3 × Fin 2 ≃ Fin Z.n :=
  Fintype.equivFinOfCardEq (by rw [Z.six]; rfl)

section
variable [Fact v.prime.Prime]

theorem charpoly_eq (R : Rts v f) (F : Cf f L w) {t : Z.D} (C : Cfg I ψ w t)
    (M : MatModel Z v) :
    (rep M t).charpoly = (prodX univ fun j => pr R.a R.b ((six Z).symm j)).map (Ov v).subtype := by
  rw [rep_apply, M.charpoly t _ (hasChar t)]
  refine eq_of_pow12 ((chr_monic t).map _) ((monic_prodX _ _).map _) fun x => ?_
  rw [castQ, eval_map_apply, ← map_pow, C.chr_eval F, map_pow, map_sx, map_prodX, eval_prodX]
  simp only [map_intCast]
  rw [← prod_six R.rk_inj R.rk_root R.ak_mul R.ak_add, ← (six Z).symm.prod_comp]
  congr 1
  exact prod_congr rfl fun p _ => by rw [← R.coe_pr]; rfl

/-- The values of a unit at the three roots. -/
theorem exists_vals (R : Rts v f) (F : Cf f L w) (hn : ¬ v.prime ∣ idx w) {ε : (𝓞 L)ˣ}
    (hε : NormOne ε) (hns : NonSqAt v.prime ε) :
    ∃ (i j k : ℚ) (e : Fin 3 → Kv v), ((ε : 𝓞 L) : L) = el (w : L) (i : L) j k ∧
      (∀ a, e a = el (R.rk a) (i : Kv v) j k) ∧ e 0 * e 1 * e 2 = 1 ∧
      ∃ a, NonSqMod v (e a) := by
  obtain ⟨i, j, k, hz⟩ := F.ex_z3 (ε : 𝓞 L)
  rw [← idx_eq] at hz
  set n := idx w
  have hn0 : (n : ZMod v.prime) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).1 hn
  obtain ⟨u, hu⟩ := (unit_of_red (v := v) (x := n) (by rwa [map_natCast])).exists_right_inv
  have hne : n ≠ 0 := fun h => hn (h ▸ dvd_zero _)
  have hy : ((ε : 𝓞 L) : L) = el (w : L) (((i : ℚ) / n : ℚ) : L) (((j : ℚ) / n : ℚ) : L)
      (((k : ℚ) / n : ℚ) : L) := by
    apply mul_left_cancel₀ (Nat.cast_ne_zero.2 hne : (n : L) ≠ 0)
    rw [el_div _ _ (Nat.cast_ne_zero.2 hne), ← coe_z3, ← hz]; simp
  let e : Fin 3 → Zv v := fun a => u * el (R.r a) i j k
  have he : ∀ a, (e a : Kv v) = el (R.rk a) (((i : ℚ) / n : ℚ) : Kv v) (((j : ℚ) / n : ℚ) : Kv v)
      (((k : ℚ) / n : ℚ) : Kv v) := fun a => by
    apply mul_left_cancel₀ (Nat.cast_ne_zero.2 hne : (n : Kv v) ≠ 0)
    rw [el_div _ _ (Nat.cast_ne_zero.2 hne)]
    have : (n : Zv v) * e a = el (R.r a) i j k := by simp only [e]; rw [← mul_assoc, hu, one_mul]
    have := congrArg (Ov v).subtype this
    rw [map_mul, map_natCast, map_el] at this
    simp only [map_intCast] at this; exact this
  refine ⟨_, _, _, fun a => e a, hy, he, ?_, ?_⟩
  · simp only [he]
    rw [← F.norm_el' (R.rk_inj.ne (by decide)) (R.rk_inj.ne (by decide))
      (R.rk_inj.ne (by decide)) (R.rk_root 0) (R.rk_root 1) (R.rk_root 2), ← hy, hε, map_one]
  · obtain ⟨ρ, hρ⟩ := hns
    obtain ⟨a, ha⟩ := (three_roots (rt_inj R.gen) fun a => R.rr a ▸ cv_map0 (red v) (R.root a)).1
      _ (cv_map0 ρ (show cv f w = 0 from F.rt))
    refine ⟨a, nonSqMod ?_⟩
    have h1 := congrArg ρ hz
    have h2 := congrArg (red v) hu
    rw [map_mul, map_natCast, z3, map_el] at h1
    rw [map_mul, map_natCast, map_one] at h2
    simp only [map_intCast] at h1
    have : red v (e a) = ρ ε := by
      apply mul_left_cancel₀ hn0
      rw [h1, ← ha, ← R.rr]
      simp only [e, map_mul, map_el, map_intCast]
      rw [← mul_assoc, h2, one_mul]
    rwa [this]

theorem goodAt (R : Rts v f) (F : Cf f L w) (hn : ¬ v.prime ∣ idx w) {t e : Z.Gamma}
    (C : Cfg I ψ w (Z.elt t)) {ε : (𝓞 L)ˣ} (hε : NormOne ε) (hns : NonSqAt v.prime ε)
    (he : Z.elt e = ψ ((ε : 𝓞 L) : L)) (M : MatModel Z v) :
    ∃ σ k l e', GoodAt I M t e σ k l e' := by
  obtain ⟨k, hk, hT⟩ := exists_diag_basis ((mdp_model M).2 (dp_loc (elt_mem t)))
    (charpoly_eq R F C M) (fun i j h => unit_of_red (R.ne_pr ((six Z).symm.injective.ne h)))
    (six Z (0, 0))
  simp only [R.coe_pr] at hT
  obtain ⟨i, j, l, ev, hy, hev, hp, hsq⟩ := exists_vals R F hn hε hns
  have hT' : rep M (Z.elt t) * rep M (Z.elt t)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ C.ne, map_one]
  have hW : rep M (Z.elt t) + rep M (Z.elt t)⁻¹ =
      (2 : Kv v) • 1 + (4 : Kv v) • rep M (ψ w) := by
    rw [← map_add, C.rel, map_add, map_mul, map_ofNat, map_ofNat, map_add, map_mul, map_ofNat,
      map_ofNat, Algebra.smul_def, Algebra.smul_def, mul_one, map_ofNat, map_ofNat]
  have hS : rep M (Z.elt t) * rep M I.s * rep M (Z.elt t) = rep M I.s := by
    rw [← map_mul, ← map_mul, C.sw]
  have hE : rep M (Z.elt e) = (i : Kv v) • 1 + (j : Kv v) • rep M (ψ w) +
      (l : Kv v) • (rep M (ψ w) * rep M (ψ w)) := by
    rw [he, hy]
    simp only [el, map_add, map_mul, map_ratCast ψ, rep_rat, sq, smul_mul_assoc, one_mul]
  obtain ⟨h1, h2⟩ := shape (six Z) (sl_mul_inv k) (sl_inv_mul k) R.ak_mul R.ak_add R.k_inj hT
    hT' hW hS hE
  refine ⟨six Z, k, R.ak, ev, hk, ?_, ?_, h2, R.distinct, R.no_neg, hp, hsq⟩
  · rw [IsDiag, coe_e]; simp only [R.eig6_eq]; exact hT
  · rw [IsDiag, coe_e]; simp only [hev]; exact h1

end

theorem exists_goodAt (hv : TestPrime v.prime) (hg : Generic v.prime f) (F : Cf f L w)
    (hn : ¬ v.prime ∣ idx w) {t e : Z.Gamma} (C : Cfg I ψ w (Z.elt t)) {ε : (𝓞 L)ˣ}
    (hε : NormOne ε) (hns : NonSqAt v.prime ε) (he : Z.elt e = ψ ((ε : 𝓞 L) : L))
    (M : MatModel Z v) : ∃ σ k l e', GoodAt I M t e σ k l e' := by
  have : Fact v.prime.Prime := ⟨hv.1⟩
  obtain ⟨R⟩ := rts_of hv.2.2 hg
  exact goodAt R F hn C hε hns he M

end

end CubicSupply.Sup
end
