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
public import DegreeSixKernel.CountCover.Mt.Kill
public import DegreeSixKernel.CountCover.Mt.Shape
public import DegreeSixKernel.KernelCore.Diag
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-!
# The torus attached to an irreducible polynomial

`M` is the splitting field of `f Φ_k`, where `Φ_k` is the `k`-th cyclotomic polynomial, and `θ`
is a root of `f`. Elements of `ℚ(θ)` are written as values of rational polynomials at `θ`.
-/

set_option autoImplicit false
set_option linter.all false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
set_option linter.style.haveILetI false
set_option linter.style.openClassical false

noncomputable section

namespace CountCover.Mt

open Polynomial IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open DegreeSixKernel KernelCore KernelCore.Ord
open KernelCore.MN (Pl vl Abv Sm Nr Spl)
open KernelCore.Dg (prodX monic_prodX natDegree_prodX)
open KernelCore.Loc (Unr)
open scoped Pointwise AdicCompletionExtension IntermediateField
open Classical

variable {n : ℕ}

/-! ### Roots -/

theorem eval_castQ {F : Type} [Field F] [Algebra ℚ F] (f : ℚ[X]) (x : F) :
    (castQ F f).eval x = aeval x f := eval_map _ _

theorem eq_prodX {F : Type} [Field F] {f : F[X]} (hm : f.Monic) (hd : f.natDegree = n)
    {r : Fin n → F} (hr : Function.Injective r) (h : ∀ i, f.eval (r i) = 0) :
    f = prodX Finset.univ r :=
  eq_of_monic_of_dvd_of_natDegree_le (monic_prodX _ r) hm
    (Finset.prod_dvd_of_coprime ((pairwise_coprime_X_sub_C hr).set_pairwise _)
      fun i _ => dvd_iff_isRoot.2 (h i))
    (by rw [natDegree_prodX, hd, Finset.card_univ, Fintype.card_fin])

theorem aeval_cyc {F : Type} [Field F] [Algebra ℚ F] [CharZero F] {k : ℕ} (hk : 0 < k) (x : F) :
    aeval x (cyclotomic k ℚ) = 0 ↔ IsPrimitiveRoot x k := by
  rw [← isRoot_cyclotomic_iff_charZero hk, ← eval_castQ, castQ, map_cyclotomic, IsRoot.def]

theorem cyc_splits {F : Type} [Field F] [Algebra ℚ F] {k : ℕ} (hk : 0 < k) {ζ : F}
    (h : IsPrimitiveRoot ζ k) : ((cyclotomic k ℚ).map (algebraMap ℚ F)).Splits := by
  rw [map_cyclotomic]
  exact (X_pow_sub_one_splits h).of_dvd (X_pow_sub_C_ne_zero hk 1)
    (by simpa using cyclotomic.dvd_X_pow_sub_one k F)

/-! ### Construction of the torus -/

section Build

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M] {f : ℚ[X]}

theorem exists_aut (hm : f.Monic) (hi : Irreducible f) {x y : M} (hx : aeval x f = 0)
    (hy : aeval y f = 0) : ∃ g : M ≃ₐ[ℚ] M, g x = y :=
  minpoly.exists_algEquiv_of_root' (IsAlgebraic.of_finite ℚ x)
    (by rwa [← minpoly.eq_of_irreducible_of_monic hi hx hm])

theorem aeval_aut {x : M} (hx : aeval x f = 0) (g : M ≃ₐ[ℚ] M) : aeval (g x) f = 0 := by
  rw [aeval_algHom_apply, hx, map_zero]

/-- The data of the torus of a root of `f` in `M`. -/
theorem exists_reps (hn : n ≠ 0) (hm : f.Monic) (hi : Irreducible f) (hd : f.natDegree = n)
    (hs : (f.map (algebraMap ℚ M)).Splits) :
    ∃ (θ : M) (rep : Fin n → M ≃ₐ[ℚ] M), aeval θ f = 0 ∧
      (Function.Injective fun i => rep i θ) ∧ (∀ g : M ≃ₐ[ℚ] M, ∃ i, rep i θ = g θ) := by
  let e : Fin n ≃ f.rootSet M :=
    (Fintype.equivFinOfCardEq ((card_rootSet_eq_natDegree hi.separable hs).trans hd)).symm
  let r : Fin n → M := fun i => e i
  have hr : ∀ i, aeval (r i) f = 0 := fun i => (mem_rootSet.1 (e i).2).2
  have hinj : Function.Injective r := Subtype.val_injective.comp e.injective
  let i0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  choose rep hrep using fun i => exists_aut hm hi (hr i0) (hr i)
  refine ⟨r i0, rep, hr i0, by simpa [hrep] using hinj, fun g => ?_⟩
  obtain ⟨i, hi⟩ := e.surjective ⟨g (r i0), mem_rootSet.2 ⟨hm.ne_zero, aeval_aut (hr i0) g⟩⟩
  exact ⟨i, (hrep i).trans (congrArg Subtype.val hi)⟩

/-- Automorphisms fixing the roots of `f` are determined by the image of `ζ`. -/
def Det (f : ℚ[X]) (ζ : M) : Prop :=
  ∀ g h : M ≃ₐ[ℚ] M, (∀ x, aeval x f = 0 → g x = h x) → g ζ = h ζ → g = h

theorem card_lt_of_det {k : ℕ} (hk : 1 < k) {ζ : M} (hζ : IsPrimitiveRoot ζ k) (hD : Det f ζ)
    (S : Finset (M ≃ₐ[ℚ] M)) (hW : ∀ g ∈ S, ∀ x, aeval x f = 0 → g x = x) : S.card < k := by
  have : NeZero k := ⟨by omega⟩
  choose e he he' using fun g : M ≃ₐ[ℚ] M => hζ.eq_pow_of_pow_eq_one (ξ := g ζ)
    (by rw [← map_pow, hζ.pow_eq_one, map_one])
  have : S.card ≤ (Finset.Ico 1 k).card := by
    refine Finset.card_le_card_of_injOn e (fun g _ => Finset.mem_Ico.2 ⟨?_, he g⟩)
      fun g hg h hh eq => hD g h (fun x hx => (hW g hg x hx).trans
        (hW h hh x hx).symm) (by rw [← he' g, ← he' h, eq])
    refine Nat.pos_of_ne_zero fun h0 => hζ.ne_one hk (g.injective ?_)
    rw [← he' g, h0, pow_zero]; exact (map_one g).symm
  rw [Nat.card_Ico] at this; omega

/-- At a place where every root of `f` generates the unramified extension of degree `d < n`,
a decomposition element fixing one root fixes all of them, and the orbit of a root is proper. -/
theorem dec_of_shape {θ : M} {rep : Fin n → M ≃ₐ[ℚ] M} (hθ : aeval θ f = 0)
    (hinj : Function.Injective fun i => rep i θ) {v : Place} {d : ℕ} (hd : d ≠ 0) (hdn : d < n)
    (hS : ShAt v d f) (W : Pl M) [W.asIdeal.LiesOver v.asIdeal] :
    (∀ g, InDec W g → g θ = θ → ∀ x, aeval x f = 0 → g x = x) ∧
      ∃ i, ∀ g, InDec W g → g θ ≠ rep i θ := by
  let ι : M →ₐ[ℚ] W.adicCompletion M := IsScalarTower.toAlgHom ℚ M _
  have hroot : ∀ x : M, aeval x f = 0 → aeval (ι x) (castQ (Kv v) f) = 0 := fun x hx => by
    rw [castQ, aeval_map_algebraMap, aeval_algHom_apply, hx, map_zero]
  have hS : Shape (Unr (Kv v) d) (castQ (Kv v) f) := hS
  obtain ⟨ψ, ⟨y, hy⟩, hψ⟩ := hS.exists_emb (hroot θ hθ)
  change ψ y = ι θ at hy
  let D := MulAction.stabilizer (M ≃ₐ[ℚ] M) W.asIdeal
  have hact : ∀ (g : D) (x : M), decompositionHom v W g (ι x) = ι ((g : M ≃ₐ[ℚ] M) x) :=
    fun g x => decompositionHom_algebraMap (v := v) g x
  constructor
  · intro g hg hgθ x hx
    let g' : D := ⟨g, (inDec_iff W g).1 hg⟩
    obtain ⟨z, hz⟩ := exists_eq_of_splits hS.monic.ne_zero hS.splits ψ (hroot x hx)
    have hfix : ψ.range ≤ AlgHom.equalizer (decompositionHom v W g').toAlgHom (AlgHom.id _ _) :=
      hψ.trans (Algebra.adjoin_le (Set.singleton_subset_iff.2 (by
        change decompositionHom v W g' (ι θ) = ι θ
        rw [hact, hgθ])))
    exact ι.toRingHom.injective ((hact g' x).symm.trans (hfix ⟨z, hz⟩))
  · have hyg : aeval y (castQ (Kv v) f) = 0 := ψ.toRingHom.injective (by
      change ψ _ = ψ _
      rw [← aeval_algHom_apply, hy, hroot θ hθ, map_zero])
    have hi := IsIntegral.of_finite (Kv v) y
    have hdeg : (minpoly (Kv v) y).natDegree = d :=
      (PowerBasis.ofAdjoinEqTop hi (hS.gen y hyg)).finrank.symm.trans (finrank_unr v hd)
    let m := (minpoly (Kv v) y).map (algebraMap (Kv v) (W.adicCompletion M))
    by_contra! H
    have hsub : Finset.univ.image (fun i => ι (rep i θ)) ⊆ m.roots.toFinset := by
      intro z hz
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨g, hg, e⟩ := H i
      rw [Multiset.mem_toFinset, mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero hi)),
        IsRoot.def, eval_map, ← aeval_def, ← e, ← hact ⟨g, (inDec_iff W g).1 hg⟩, ← hy,
        aeval_algHom_apply, aeval_algHom_apply, minpoly.aeval, map_zero, map_zero]
    have := (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans
      (card_roots' m))
    rw [Finset.card_image_of_injective (f := fun i => ι (rep i θ)) _
      (ι.toRingHom.injective.comp hinj), Finset.card_univ, Fintype.card_fin, natDegree_map,
      hdeg] at this
    omega

end Build

namespace Tor

variable (E : Tor n)

/-- `θ` is a root of the monic irreducible polynomial `f` of degree `n`. -/
structure Gen (f : ℚ[X]) : Prop where
  monic : f.Monic
  irr : Irreducible f
  deg : f.natDegree = n
  root : aeval E.θ f = 0

variable {E} {f : ℚ[X]}

theorem Gen.root' (G : E.Gen f) (g : E.M ≃ₐ[ℚ] E.M) : aeval (g E.θ) f = 0 := aeval_aut G.root g

theorem Gen.castQ_eq {F : Type} [Field F] [Algebra ℚ F] (G : E.Gen f) {r : Fin n → F}
    (hr : Function.Injective r) (h : ∀ i, aeval (r i) f = 0) :
    castQ F f = prodX Finset.univ r :=
  eq_prodX (G.monic.map _) ((natDegree_map _).trans G.deg) hr fun i => (eval_castQ f _).trans (h i)

/-- Elements fixed by the stabilizer of `θ` are polynomials in `θ`. -/
theorem exists_poly_of_fix {x : E.M} (hx : E.Fix x) : ∃ p : ℚ[X], aeval E.θ p = x := by
  have h : x ∈ ℚ⟮E.θ⟯ := by
    rw [← IsGalois.fixedField_fixingSubgroup ℚ⟮E.θ⟯, IntermediateField.mem_fixedField_iff]
    exact fun g hg => hx g (E.mem_H.2 ((IntermediateField.mem_fixingSubgroup_iff _ _).1 hg _
      (IntermediateField.mem_adjoin_simple_self ℚ E.θ)))
  have h' : x ∈ ℚ⟮E.θ⟯.toSubalgebra := h
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    (IsAlgebraic.of_finite ℚ E.θ), Algebra.adjoin_singleton_eq_range_aeval] at h'
  exact h'

end Tor

/-! ### The splitting field -/

/-- The torus in the splitting field of `f Φ_q`, with an absorbing place above `w`. -/
theorem exists_tor {f : ℚ[X]} (hF : f.Monic) (hFd : f.natDegree = n) (hi : Irreducible f)
    {q : ℕ} (hq : q.Prime) {w : Place} {d : ℕ} (hd : d ≠ 0) (hdn : d < n) (hS : ShAt w d f) :
    ∃ E : Tor n, E.Gen f ∧ HasZeta q E ∧
      (∀ v, ShAt v 1 f → (∃ ζ : Kv v, IsPrimitiveRoot ζ q) → Spl ℚ E.M v) ∧
      ∃ W : Pl E.M, und ℚ W = w ∧ E.Sink q W := by
  have hk := hq.pos
  set G := f * cyclotomic q ℚ with hG
  have hG0 : G ≠ 0 := mul_ne_zero hF.ne_zero (cyclotomic_ne_zero q ℚ)
  let M := G.SplittingField
  have : IsGalois ℚ M := MN.isGalois_sf G
  have hsplit : ∀ {A : Type} [Field A] [Algebra ℚ A], (f.map (algebraMap ℚ A)).Splits →
      ∀ ζ : A, IsPrimitiveRoot ζ q → (G.map (algebraMap ℚ A)).Splits := fun h ζ hζ => by
    rw [hG, Polynomial.map_mul]; exact h.mul (cyc_splits hk hζ)
  have hs : (G.map (algebraMap ℚ M)).Splits := SplittingField.splits G
  have hs0 : G.map (algebraMap ℚ M) ≠ 0 := Polynomial.map_ne_zero hG0
  obtain ⟨ζ, hζ⟩ := MN.exists_root (A := M)
    (hs.of_dvd hs0 (Polynomial.map_dvd _ (dvd_mul_left _ f)))
    (by rw [natDegree_cyclotomic]; exact (Nat.totient_pos.2 hk).ne')
  have hζ := (aeval_cyc hk ζ).1 hζ
  have : NeZero q := ⟨hk.ne'⟩
  have hD : Det f ζ := fun g h h1 h2 => AlgEquiv.coe_toAlgHom_injective
    (AlgHom.ext_of_adjoin_eq_top (SplittingField.adjoin_rootSet G) fun x hx => by
      have hx := (mem_rootSet.1 hx).2
      have hx : aeval x (f * cyclotomic q ℚ) = 0 := hx
      rw [map_mul, mul_eq_zero] at hx
      rcases hx with hx | hx
      · exact h1 x hx
      · obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one ((aeval_cyc hk x).1 hx).pow_eq_one
        change g _ = h _
        rw [map_pow, map_pow, h2])
  obtain ⟨θ, rep, hθ, h1, h2⟩ := exists_reps (M := M) (by omega) hF hi hFd
    (hs.of_dvd hs0 (Polynomial.map_dvd _ (dvd_mul_right f _)))
  obtain ⟨W, hW⟩ := MN.exists_above M w
  obtain ⟨hfix, i, hout⟩ := dec_of_shape (v := w) hθ h1 hd hdn hS W
  have hout' : ∀ g, InDec W g → g θ ≠ ((rep i)⁻¹)⁻¹ θ := by rwa [inv_inv]
  have hne : (rep i)⁻¹ θ ≠ θ := fun h => hout 1 (fun _ => rfl) ((rep i).symm_apply_eq.1 h)
  let E : Tor n := ⟨M, θ, rep, h1, h2, (rep i)⁻¹, hne⟩
  refine ⟨E, ⟨hF, hi, hFd, hθ⟩, ⟨ζ, hζ⟩, fun v hv ⟨ξ, hξ⟩ => ⟨SplittingField.lift G
    (hsplit hv.splits ξ hξ)⟩, W, und_eq hW, sink_of_lt hq hout' ?_⟩
  exact card_lt_of_det hq.one_lt hζ hD _ fun g hg =>
    hfix g (mem_dec.1 (Finset.mem_filter.1 hg).1) (E.mem_H.1 (Finset.mem_filter.1 hg).2)

end CountCover.Mt

end
end
