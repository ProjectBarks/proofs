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

public import OddDegreeKernel.Metaplectic.Poly
import all OddDegreeKernel.Metaplectic.Poly

/-!
# The torus attached to an irreducible polynomial

`M` is the splitting field of `f Φ_k`, where `Φ_k` is the `k`-th cyclotomic polynomial, and `θ`
is a root of `f`. Elements of `ℚ(θ)` are written as values of rational polynomials at `θ`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

noncomputable section

namespace CoverPart

open Polynomial IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open OddDegreeKernel Inputs LayerPart.Ord
open Inputs.MN (Pl vl Abv Sm Nr Spl)
open LayerPart.Dg (prodX monic_prodX natDegree_prodX eval_prodX map_prodX prodX_eq)
open scoped Pointwise AdicCompletionExtension IntermediateField
open Classical

variable {n : ℕ}

/-! ### Roots -/

theorem eval_castQ {F : Type} [Field F] [Algebra ℚ F] (f : ℚ[X]) (x : F) :
    (castQ F f).eval x = aeval x f := eval_map _ _

theorem eval_prodX_eq_zero {F : Type} [Field F] {r : Fin n → F} {x : F} :
    (prodX Finset.univ r).eval x = 0 ↔ ∃ i, r i = x := by
  simp [eval_prodX, Finset.prod_eq_zero_iff, sub_eq_zero, eq_comm (a := x)]

theorem castQ_splits {F : Type} [Field F] [Algebra ℚ F] {f : ℤ[X]} (h : HasRoots n F f) :
    (castQ F (castP ℚ f)).Splits := by rw [castQ_castP']; exact h.splits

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
theorem exists_reps (hn : 3 ≤ n) (hm : f.Monic) (hi : Irreducible f) (hd : f.natDegree = n)
    (hs : (f.map (algebraMap ℚ M)).Splits) :
    ∃ (θ : M) (rep : Fin n → M ≃ₐ[ℚ] M) (σ τ : M ≃ₐ[ℚ] M), aeval θ f = 0 ∧
      (Function.Injective fun i => rep i θ) ∧ (∀ g : M ≃ₐ[ℚ] M, ∃ i, rep i θ = g θ) ∧
      σ θ ≠ θ ∧ τ θ ≠ θ ∧ σ⁻¹ θ ≠ τ⁻¹ θ := by
  let e : Fin n ≃ f.rootSet M :=
    (Fintype.equivFinOfCardEq ((card_rootSet_eq_natDegree hi.separable hs).trans hd)).symm
  let r : Fin n → M := fun i => e i
  have hr : ∀ i, aeval (r i) f = 0 := fun i => (mem_rootSet.1 (e i).2).2
  have hinj : Function.Injective r := Subtype.val_injective.comp e.injective
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  choose rep hrep using fun i => exists_aut hm hi (hr i0) (hr i)
  have ne : ∀ i j : Fin n, i.1 ≠ j.1 → r i ≠ r j := fun i j h => hinj.ne fun e => h (congrArg _ e)
  refine ⟨r i0, rep, (rep i1)⁻¹, (rep i2)⁻¹, hr i0, by simpa [hrep] using hinj, fun g => ?_,
    fun h => ne i1 i0 (by simp [i0, i1]) ?_, fun h => ne i2 i0 (by simp [i0, i2]) ?_, ?_⟩
  · obtain ⟨i, hi⟩ := e.surjective ⟨g (r i0), mem_rootSet.2 ⟨hm.ne_zero, aeval_aut (hr i0) g⟩⟩
    exact ⟨i, (hrep i).trans (congrArg Subtype.val hi)⟩
  · rw [← hrep]; exact ((rep i1).symm_apply_eq.1 h).symm
  · rw [← hrep]; exact ((rep i2).symm_apply_eq.1 h).symm
  · rw [inv_inv, inv_inv, hrep, hrep]; exact ne i1 i2 (by simp [i1, i2])

/-- An element of `M` whose image in `M_W` comes from `ℚ_v`. -/
theorem fix_of_splits {v : Place} (hs : (f.map (algebraMap ℚ (Kv v))).Splits) (hf : f ≠ 0)
    {W : Pl M} (hW : und ℚ W = v) {g : M ≃ₐ[ℚ] M} (hg : InDec W g) {x : M}
    (hx : aeval x f = 0) : g x = x := by
  subst hW
  refine apply_eq_self_of_algebraMap_mem_range (v := und ℚ W) ⟨g, (inDec_iff W g).1 hg⟩ ?_
  refine hs.mem_range_of_isRoot ((Polynomial.map_ne_zero_iff (algebraMap ℚ _).injective).2 hf) ?_
  rw [IsRoot.def, Polynomial.map_map, ← IsScalarTower.algebraMap_eq, eval_map, ← aeval_def,
    aeval_algebraMap_apply, hx, map_zero]

/-- An element of `M` fixed by the decomposition group of `W` comes from `ℚ_v` in `M_W`. -/
theorem mem_range_of_fix {v : Place} (W : Pl M) [W.asIdeal.LiesOver v.asIdeal] {x : M}
    (hx : ∀ g, InDec W g → g x = x) :
    ∃ c : Kv v, algebraMap (Kv v) (W.adicCompletion M) c = algebraMap M _ x := by
  refine IntermediateField.mem_bot.1 ((IsGalois.mem_bot_iff_fixed _).2 fun h => ?_)
  obtain ⟨τ, rfl⟩ := decompositionHom_surjective v W h
  rw [decompositionHom_algebraMap, hx τ ((inDec_iff W _).2 τ.2)]

/-- Automorphisms fixing the roots of `f` are determined by the image of `ζ`. -/
def Det (f : ℚ[X]) (ζ : M) : Prop :=
  ∀ g h : M ≃ₐ[ℚ] M, (∀ x, aeval x f = 0 → g x = h x) → g ζ = h ζ → g = h

theorem card_dec_lt {k : ℕ} (hk : 1 < k) {ζ : M} (hζ : IsPrimitiveRoot ζ k) (hD : Det f ζ)
    (W : Pl M) (hW : ∀ g, InDec W g → ∀ x, aeval x f = 0 → g x = x) : (dec W).card < k := by
  have : NeZero k := ⟨by omega⟩
  choose e he he' using fun g : M ≃ₐ[ℚ] M => hζ.eq_pow_of_pow_eq_one (ξ := g ζ)
    (by rw [← map_pow, hζ.pow_eq_one, map_one])
  have : (dec W).card ≤ (Finset.Ico 1 k).card := by
    refine Finset.card_le_card_of_injOn e (fun g _ => Finset.mem_Ico.2 ⟨?_, he g⟩)
      fun g hg h hh eq => hD g h (fun x hx => (hW g (mem_dec.1 hg) x hx).trans
        (hW h (mem_dec.1 hh) x hx).symm) (by rw [← he' g, ← he' h, eq])
    refine Nat.pos_of_ne_zero fun h0 => hζ.ne_one hk (g.injective ?_)
    rw [← he' g, h0, pow_zero]; exact (map_one g).symm
  rw [Nat.card_Ico] at this; omega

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

theorem Gen.half (G : E.Gen f) {v : Place} (hs : (castQ (Kv v) f).Splits) : E.Half v :=
  fun _ hW _ hg ρ => fix_of_splits hs G.monic.ne_zero hW hg (G.root' ρ)

/-- At a place where `ℚ(θ)` splits, `f` has `n` distinct roots. -/
theorem Gen.exists_roots (G : E.Gen f) {v : Place} (hv : E.Half v) :
    ∃ r : Fin n → Kv v, Function.Injective r ∧ ∀ i, aeval (r i) f = 0 := by
  obtain ⟨W, hW⟩ := MN.exists_above E.M v
  choose r hr using fun i => mem_range_of_fix (v := v) W (x := E.rep i E.θ)
    fun g hg => hv W (und_eq hW) g hg _
  refine ⟨r, fun i j h => E.inj ((algebraMap E.M (W.adicCompletion E.M)).injective ?_),
    fun i => (algebraMap (Kv v) (W.adicCompletion E.M)).injective ?_⟩
  · change algebraMap _ _ (E.rep i E.θ) = algebraMap _ _ (E.rep j E.θ)
    rw [← hr, ← hr, h]
  · rw [← aeval_algebraMap_apply, hr, aeval_algebraMap_apply, G.root', map_zero, map_zero]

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

/-- The torus in the splitting field of `f Φ_k`, with its local properties. -/
theorem exists_tor (hn : 3 ≤ n) {f : ℤ[X]} (hm : f.Monic) (hd : f.natDegree = n)
    (hi : Irreducible (castP ℚ f)) (hR : HasRoots n ℝ f) {k : ℕ} (hk : 0 < k) :
    ∃ E : Tor n, E.Gen (castP ℚ f) ∧ HasZeta k E ∧
      (∀ v, HasRoots n (Kv v) f → (∃ ζ : Kv v, IsPrimitiveRoot ζ k) → Spl ℚ E.M v) ∧
      (∀ v, HasRoots n (Kv v) f → E.Half v ∧
        ∃ W : Pl E.M, und ℚ W = v ∧ (1 < k → (dec W).card < k)) ∧
      ((∃ ζ : ℝ, IsPrimitiveRoot ζ k) → ∃ w : InfinitePlace E.M, w.IsReal) := by
  set F := castP ℚ f
  have hF : F.Monic := hm.map _
  have hFd : F.natDegree = n := (deg_castP hm).trans hd
  set G := F * cyclotomic k ℚ with hG
  have hG0 : G ≠ 0 := mul_ne_zero hF.ne_zero (cyclotomic_ne_zero k ℚ)
  let M := G.SplittingField
  have : IsGalois ℚ M := MN.isGalois_sf G
  have hsplit : ∀ {A : Type} [Field A] [Algebra ℚ A], (F.map (algebraMap ℚ A)).Splits →
      ∀ ζ : A, IsPrimitiveRoot ζ k → (G.map (algebraMap ℚ A)).Splits := fun h ζ hζ => by
    rw [hG, Polynomial.map_mul]; exact h.mul (cyc_splits hk hζ)
  have hs : (G.map (algebraMap ℚ M)).Splits := SplittingField.splits G
  have hs0 : G.map (algebraMap ℚ M) ≠ 0 := Polynomial.map_ne_zero hG0
  obtain ⟨ζ, hζ⟩ := MN.exists_root (A := M)
    (hs.of_dvd hs0 (Polynomial.map_dvd _ (dvd_mul_left _ F)))
    (by rw [natDegree_cyclotomic]; exact (Nat.totient_pos.2 hk).ne')
  have hζ := (aeval_cyc hk ζ).1 hζ
  have : NeZero k := ⟨hk.ne'⟩
  have hD : Det F ζ := fun g h h1 h2 => AlgEquiv.coe_toAlgHom_injective
    (AlgHom.ext_of_adjoin_eq_top (SplittingField.adjoin_rootSet G) fun x hx => by
      have hx := (mem_rootSet.1 hx).2
      have hx : aeval x (F * cyclotomic k ℚ) = 0 := hx
      rw [map_mul, mul_eq_zero] at hx
      rcases hx with hx | hx
      · exact h1 x hx
      · obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one ((aeval_cyc hk x).1 hx).pow_eq_one
        change g _ = h _
        rw [map_pow, map_pow, h2])
  obtain ⟨θ, rep, σ, τ, hθ, h1, h2, h3, h4, h5⟩ := exists_reps (M := M) hn hF hi hFd
    (hs.of_dvd hs0 (Polynomial.map_dvd _ (dvd_mul_right F _)))
  let E : Tor n := ⟨M, θ, rep, h1, h2, σ, τ, h3, h4, h5⟩
  have gen : E.Gen F := ⟨hF, hi, hFd, hθ⟩
  refine ⟨E, gen, ⟨ζ, hζ⟩, fun v hv ⟨ξ, hξ⟩ => ⟨SplittingField.lift G
    (hsplit (castQ_splits hv) ξ hξ)⟩, fun v hv => ⟨gen.half (castQ_splits hv), ?_⟩,
    fun ⟨ξ, hξ⟩ => ?_⟩
  · obtain ⟨W, hW⟩ := MN.exists_above M v
    exact ⟨W, und_eq hW, fun hk' => card_dec_lt hk' hζ hD W fun g hg x hx =>
      fix_of_splits (castQ_splits hv) hF.ne_zero (und_eq hW) hg hx⟩
  · let φ : M →+* ℂ := Complex.ofRealHom.comp
      (SplittingField.lift G (hsplit (castQ_splits hR) ξ hξ)).toRingHom
    have hφ : ComplexEmbedding.IsReal φ := ComplexEmbedding.isReal_iff.2 (RingHom.ext fun x => by
      simp [φ, ComplexEmbedding.conjugate_coe_eq])
    exact ⟨InfinitePlace.mk φ, InfinitePlace.isReal_mk_iff.2 hφ⟩

end CoverPart

end
