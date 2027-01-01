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
public import DegreeSixKernel.LayerExclusion.Ar.Base
public import DegreeSixKernel.KernelCore.Loc.Sub
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Embedding `L(√r)` in `D`

The embedding through a root of the minimal polynomial follows `KernelCore.Loc.nonempty_emb_of_root`. -/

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
open scoped AdicCompletionExtension TensorProduct

/-- A field containing a square root of a negative integer is totally complex. -/
theorem complex_of_sq {E : Type} [Field E] {r : ℤ} (hr : r < 0) {s : E} (hs : s * s = r) :
    IsTotallyComplex E := ⟨fun w ↦ InfinitePlace.not_isReal_iff_isComplex.1 fun hw ↦ by
  have := congrArg (InfinitePlace.embedding_of_isReal hw) hs
  rw [map_mul, map_intCast] at this
  have hr' : (r : ℝ) < 0 := by exact_mod_cast hr
  linarith [mul_self_nonneg (InfinitePlace.embedding_of_isReal hw s)]⟩

/-- The extension `L(√r)`. -/
theorem with_quad (L : Type) [Field L] [NumberField L] {r : ℤ} (hns : ¬ IsSquare (r : L))
    {P : Prop} (H : ∀ (E : Type) [Field E] [NumberField E] [Algebra L E] (s : E),
      Module.finrank L E = 2 → s * s = r → P) : P := by
  have : Fact (¬ IsSquare (r : L)) := ⟨hns⟩
  have : NumberField (QuadraticAlgebra L (r : L) 0) := NumberField.of_module_finite L _
  refine H (QuadraticAlgebra L (r : L) 0) QuadraticAlgebra.omega
    (QuadraticAlgebra.finrank_eq_two _ _) ?_
  rw [QuadraticAlgebra.omega_mul_omega_eq_algebraMap, map_zero, zero_mul, add_zero, map_intCast]

section
variable {E : Type} [Field E] [NumberField E]

theorem card_RF (w : Pl E) : Nat.card (RF w) = prm w ^ w.asIdeal.inertiaDeg (𝓞 ℚ) := by
  have : w.asIdeal.LiesOver (w.under (𝓞 ℚ)).asIdeal := ⟨rfl⟩
  have h : Nat.card (RF w) = Ideal.absNorm w.asIdeal := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]; rfl
  rw [h, ← Ideal.absNorm_pow_inertiaDeg (w.under (𝓞 ℚ)).asIdeal w.asIdeal]
  congr 1
  change Ideal.absNorm (w.under (𝓞 ℚ)).asIdeal = Place.prime (w.under (𝓞 ℚ))
  rw [Ord.asIdeal_eq, Ideal.absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self,
    pow_one]

theorem three_dvd_inertia {w : Pl E} {g : Cub} (hg : Irr (prm w) g) {t : 𝓞 E}
    (ht : CubicSupply.Ar.cub ((-g.a : ℤ) : 𝓞 E) g.b ((-g.c : ℤ) : 𝓞 E) t = 0) :
    3 ∣ w.asIdeal.inertiaDeg (𝓞 ℚ) := by
  have h3 : 3 ∣ Module.finrank (ZMod (prm w)) (RF w) := by
    have := EM.dvd_finrank (M := RF w) (cubicP_monic _ _ _) (cubicP_irreducible hg.ne')
      (θ := red w t) (by rw [aeval_cubicP]; exact red_cub w ht)
    rwa [cubicP_natDegree] at this
  have hc := card_RF_finrank w
  rw [card_RF] at hc
  rwa [Nat.pow_right_injective (prm_prime w).two_le hc]

theorem two_dvd_ram {w : Pl E} {r : ℤ} (h1 : (prm w : ℤ) ∣ r) (h2 : ¬ (prm w : ℤ) ^ 2 ∣ r)
    {s : E} (hs : s * s = r) : 2 ∣ w.asIdeal.ramificationIdx (𝓞 ℚ) := by
  have h := vl_exact h1 h2
  rw [vlW_prm, ← hs, map_mul] at h
  generalize vl w s = a at h
  induction a using WithZero.expRecOn with
  | zero => exact absurd (h.symm.trans (mul_zero _)) exp_ne_zero
  | exp n =>
    rw [← exp_add, exp_inj] at h
    omega

end

/-- A field embeds in `D` when a primitive element has a conjugate in `D`. -/
theorem emb_of_root {E D : Type} [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E] [Ring D]
    [Algebra ℚ D] {θ : E} (hθ : (minpoly ℚ θ).natDegree = Module.finrank ℚ E) {x : D}
    (hx : aeval x (minpoly ℚ θ) = 0) : Nonempty (E →ₐ[ℚ] D) := by
  have hi := IsIntegral.of_finite ℚ θ
  have : Fact (Irreducible (minpoly ℚ θ)) := ⟨minpoly.irreducible hi⟩
  have := (AdjoinRoot.powerBasis (minpoly.ne_zero hi)).finite
  let e := Loc.liftD (minpoly ℚ θ) θ (minpoly.aeval ℚ θ)
  have hb : Function.Bijective e := ⟨e.injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := e.toLinearMap) (by rw [Loc.finrank_adjoinRoot (minpoly.ne_zero hi), hθ])).1 e.injective⟩
  exact ⟨(Loc.liftD _ x hx).comp (AlgEquiv.ofBijective e hb).symm.toAlgHom⟩

theorem exists_emb_gen {n : ℕ} [NeZero n] (hn : n = 6) {D : Type} [DivisionRing D]
    [Algebra ℚ D] [Algebra.IsCentral ℚ D] [FiniteDimensional ℚ D]
    (hD : Module.finrank ℚ D = n ^ 2) {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
    (hE : Module.finrank ℚ E = 6)
    (h : ∀ w : Pl E, IsEmpty ((w.under (𝓞 ℚ)).adicCompletion ℚ ⊗[ℚ] D ≃ₐ[
      (w.under (𝓞 ℚ)).adicCompletion ℚ] Matrix (Fin n) (Fin n) ((w.under (𝓞 ℚ)).adicCompletion ℚ)) →
      6 ∣ w.asIdeal.ramificationIdx (𝓞 ℚ) * w.asIdeal.inertiaDeg (𝓞 ℚ)) :
    Nonempty (E →ₐ[ℚ] D) := by
  subst hn
  obtain ⟨ψ⟩ := split_of_dvd (K := E) hD fun w hw ↦ by
    rw [(w.under (𝓞 ℚ)).finrank_adicCompletion_of_finite (K := ℚ) (L := E) w]
    exact h w ((EM.finite_not_split hD).mem_toFinset.1 hw)
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element ℚ E
  have hdeg : (minpoly ℚ θ).natDegree = Module.finrank ℚ E := by
    rw [← IntermediateField.adjoin.finrank (IsIntegral.of_finite ℚ θ), hθ,
      IntermediateField.finrank_top']
  obtain ⟨x, hx⟩ := EM.exists_root hD hE (Ord.restrictHom ψ) (minpoly.aeval ℚ θ)
  exact emb_of_root hdeg hx

theorem exists_embA (Z : Setup) (S : Md) (r : ℤ) (hr : r < 0) (hS : ∀ v, Z.Ram v → v ∈ S.V)
    (hR : RamR S.m r) (g : Cub) (L : Type) [Field L] [NumberField L] (u : 𝓞 L)
    (hg : Inert S.m g) (hu : IsField L g u) :
    ∃ (ψ : L →ₐ[ℚ] Z.D) (s : Z.D), s * s = (r : Z.D) ∧ Commute (ψ u) s := by
  have F := cf_of (noRoot_of S hg) hu
  have : NeZero Z.n := Ord.neZero_of_finrank Z.rank
  have hns : ¬ IsSquare (r : L) := by
    rintro ⟨t, ht⟩
    obtain ⟨w, hw⟩ := S.ex (K := L)
    have hd := abvW.1 hw
    obtain ⟨h1, h2⟩ := hR _ (prm_prime w) hd
    have h := vl_exact h1 h2
    rw [F.vl_prm (irr_of hg (prm_prime w) hd), ht, map_mul] at h
    generalize vl w t = a at h
    induction a using WithZero.expRecOn with
    | zero => exact absurd (h.symm.trans (mul_zero _)) exp_ne_zero
    | exp n => rw [← exp_add, exp_inj] at h; omega
  refine with_quad L hns fun E _ _ _ s h2 hs ↦ ?_
  have := complex_of_sq hr hs
  have h6 : Module.finrank ℚ E = 6 := by
    rw [← Module.finrank_mul_finrank ℚ L E, F.deg, h2]
  have ht := map_cub_int (algebraMap L E) F.rtL
  obtain ⟨φ⟩ := exists_emb_gen Z.six Z.rank h6 fun w hw ↦ by
    have hd : prm w ∣ S.m := Ap.dvd_modV.2 (hS _ hw)
    obtain ⟨h1, h2⟩ := hR _ (prm_prime w) hd
    exact Nat.mul_dvd_mul (two_dvd_ram h1 h2 hs)
      (three_dvd_inertia (irr_of hg (prm_prime w) hd) (t := ⟨_, isIntegral_of_cub ht⟩)
        (cub_of_coe ht))
  exact ⟨φ.comp (IsScalarTower.toAlgHom ℚ L E), φ s, by rw [← map_mul, hs, map_intCast],
    (Commute.all _ _).map φ⟩

end

end LayerExclusion.Ar
end
