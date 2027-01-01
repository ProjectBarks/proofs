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
public import CubicKernel.Metaplectic.Ind

@[expose] public section

/-!
# Descent of `kummerPair` along `L(ζ_q)/L`

Adapted from the Lean development for quaternion division algebras cited in README.md.
-/

set_option autoImplicit false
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

namespace CubicKernel.Layers.NC

open WithZero IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField CubicKernel.Core
open CubicKernel.Core.BN (Pl vl Abv Sm Nr)
open Kum (ordv LocPow OrdGe)

/-! ### The cyclotomic extension -/

section Cyc

variable (q : ℕ) [NeZero q] (L F : Type) [Field L] [NumberField L] [Field F] [NumberField F]
  [Algebra L F] [IsCyclotomicExtension {q} L F]

theorem cyc_finrank_lt (hq : q.Prime) : Module.finrank L F < q := by
  have hζ := IsCyclotomicExtension.zeta_spec q L F
  have : NeZero (q : F) := ⟨by exact_mod_cast hq.ne_zero⟩
  rw [(hζ.powerBasis L).finrank, IsPrimitiveRoot.powerBasis_dim]
  have hd : minpoly L (IsCyclotomicExtension.zeta q L F) ∣ Polynomial.cyclotomic q L :=
    minpoly.dvd L _ (IsCyclotomicExtension.aeval_zeta q L F)
  refine (Polynomial.natDegree_le_of_dvd hd (Polynomial.cyclotomic_ne_zero q L)).trans_lt ?_
  rw [Polynomial.natDegree_cyclotomic]
  exact Nat.totient_lt q hq.one_lt

variable {q L F}

theorem cyc_nonempty_hom {M : Type} [Field M] [Algebra L M] {r : M}
    (hr : IsPrimitiveRoot r q) : Nonempty (F →ₐ[L] M) := by
  obtain ⟨e⟩ := IsCyclotomicExtension.nonempty_algEquiv_adjoin_of_exists_isPrimitiveRoot {q} L F M
    (by rintro n rfl -; exact ⟨r, hr⟩)
  exact ⟨(IntermediateField.val _).comp e.toAlgHom⟩

end Cyc

/-! ### Local conditions -/

section Loc

variable {L : Type} [Field L] [NumberField L] {q : ℕ} {w : Pl L}

/-- `L_w` contains the `q`-th roots of unity. -/
def HasMu (q : ℕ) (w : Pl L) : Prop := ∃ ζ : w.adicCompletion L, IsPrimitiveRoot ζ q

/-- `a` and `y` pair to zero under every tame symbol at `w`. -/
def Orth (q : ℕ) (w : Pl L) (a y : L) : Prop :=
  LocPow q w a ∨ LocPow q w y ∨ ((q : ℤ) ∣ ordv w a ∧ (q : ℤ) ∣ ordv w y)

/-- The same for elements of `L_w`. -/
def OrthL (q : ℕ) (w : Pl L) (a y : (w.adicCompletion L)ˣ) : Prop :=
  Pw q a ∨ Pw q y ∨ ((q : ℤ) ∣ (Kum.lg w a).toAdd ∧ (q : ℤ) ∣ (Kum.lg w y).toAdd)

theorem dvd_lg (hq : q ≠ 0) {x : (w.adicCompletion L)ˣ} (h : Pw q x) :
    (q : ℤ) ∣ (Kum.lg w x).toAdd := by
  obtain ⟨y, rfl⟩ := h; rw [map_pow, toAdd_pow]; simp

theorem lg_mul (x y : (w.adicCompletion L)ˣ) :
    (Kum.lg w (x * y)).toAdd = (Kum.lg w x).toAdd + (Kum.lg w y).toAdd := by
  rw [map_mul, toAdd_mul]

theorem OrthL.mul (hq : q ≠ 0) {a x y : (w.adicCompletion L)ˣ} (h : OrthL q w a x)
    (h' : OrthL q w a y) : OrthL q w a (x * y) := by
  rcases h with h | h | ⟨h1, h2⟩
  · exact .inl h
  · rcases h' with h' | h' | ⟨h1, h2⟩
    · exact .inl h'
    · exact .inr (.inl (h.mul h'))
    · exact .inr (.inr ⟨h1, by rw [lg_mul]; exact dvd_add (dvd_lg hq h) h2⟩)
  · rcases h' with h' | h' | ⟨-, h3⟩
    · exact .inl h'
    · exact .inr (.inr ⟨h1, by rw [lg_mul]; exact dvd_add h2 (dvd_lg hq h')⟩)
    · exact .inr (.inr ⟨h1, by rw [lg_mul]; exact dvd_add h2 h3⟩)

theorem orthL_prod (hq : q ≠ 0) {ι : Type} {a : (w.adicCompletion L)ˣ} (s : Finset ι)
    (f : ι → (w.adicCompletion L)ˣ) (h : ∀ i ∈ s, OrthL q w a (f i)) :
    OrthL q w a (∏ i ∈ s, f i) :=
  Finset.prod_induction f _ (fun _ _ h h' => h.mul hq h') (.inr (.inl pw_one)) h

theorem orth_iff (hq : q ≠ 0) (a y : Lˣ) :
    Orth q w a y ↔ OrthL q w (Kum.loc w a) (Kum.loc w y) := by
  rw [Orth, OrthL, Kum.locPow_iff q hq, Kum.locPow_iff q hq, Kum.lg_loc, Kum.lg_loc, dvd_neg,
    dvd_neg]; rfl

/-- `x ≡ 1` modulo the maximal ideal. -/
def Prin (w : Pl L) (x : L) : Prop := vl w (x - 1) < 1

theorem prin_one : Prin w (1 : L) := by simp [Prin]

theorem Prin.mul {x y : L} (hx : Prin w x) (hy : Prin w y) : Prin w (x * y) := by
  rw [Prin, show x * y - 1 = x * (y - 1) + (x - 1) by ring]
  refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ hx)
  rwa [map_mul, BN.vl_eq_one_of_lt hx, one_mul]

/-- The condition on the second place. -/
def Second (q m : ℕ) (a : L) (w₀ : Pl L) (Z : Finset (Pl L)) : Pl L ⊕ (L →+* ℝ) → Prop
  | .inl r => r ≠ w₀ ∧ ¬ Abv m r ∧ r ∉ Z ∧ ¬ (q : ℤ) ∣ ordv r a
  | .inr f => q = 2 ∧ f a < 0

end Loc

/-! ### Descent -/

section Desc

variable {L F : Type} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra L F]
  [IsGalois L F] {q : ℕ} [NeZero q] [IsCyclotomicExtension {q} L F]

/-- The condition on the second place in `kummerPair`. -/
def SecondF (q : ℕ) (a : F) (p : Pl F) (V : Finset (Pl F)) : Pl F ⊕ InfinitePlace F → Prop
  | .inl r => r ≠ p ∧ r ∉ V ∧ ¬ (q : ℤ) ∣ ordv r a
  | .inr w => q = 2 ∧ w.IsReal ∧ (w.embedding a).re < 0

theorem map_norm_eq {M : Type} [Field M] [Algebra L M] (φ : F →ₐ[L] M) (b : F) :
    algebraMap L M (Algebra.norm L b) = ∏ g : F ≃ₐ[L] F, φ (g b) := by
  rw [← φ.commutes, Algebra.norm_eq_prod_automorphisms, map_prod]

/-- A property of `b` at all places above `w`, stable under products, passes to the norm. -/
theorem norm_of_prin {w : Pl L} {b : F} (h : ∀ W : Pl F, und L W = w → Prin W b) :
    Prin w (Algebra.norm L b) := by
  obtain ⟨W, rfl⟩ := under_surjective (𝓞 L) (𝓞 F) w
  have key : Prin W (algebraMap L F (Algebra.norm L b)) := by
    rw [Algebra.norm_eq_prod_automorphisms]
    refine Finset.prod_induction _ (Prin W) (fun _ _ => Prin.mul) prin_one fun g _ => ?_
    obtain ⟨W', h1, h2⟩ := exists_conjPl g W
    have := h W' h2
    rwa [Prin, h1, map_sub, map_one] at this
  rwa [Prin, ← map_one (algebraMap L F), ← map_sub, vl_ext_lt_one] at key

theorem exists_secondF (hq : q.Prime) {m : ℕ} {a : L} {w₀ : Pl L} {Z V : Finset (Pl L)}
    (hV : ∀ w, w ∈ V ↔ Abv m w ∨ w ∈ Z) {r : Pl L ⊕ (L →+* ℝ)} (hr : Second q m a w₀ Z r) :
    ∃ r' : Pl F ⊕ InfinitePlace F,
      (∀ p : Pl F, und L p = w₀ → SecondF q (algebraMap L F a) p (above F V) r') ∧
      ∀ W, r' = .inl W → r = .inl (und L W) := by
  rcases r with r | f
  · obtain ⟨h1, h2, h3, h4⟩ := hr
    obtain ⟨W, rfl⟩ := under_surjective (𝓞 L) (𝓞 F) r
    refine ⟨.inl W, fun p hp => ⟨?_, ?_, not_dvd_ordv_ext hq (cyc_finrank_lt q L F hq) W h4⟩,
      fun _ e => by cases e; rfl⟩
    · rintro rfl; exact h1 hp
    · rw [mem_above, hV]; exact not_or.2 ⟨h2, h3⟩
  · obtain ⟨rfl, hf⟩ := hr
    letI : Algebra L ℝ := f.toAlgebra
    obtain ⟨g⟩ := cyc_nonempty_hom (L := L) (F := F) (IsPrimitiveRoot.neg_one (R := ℝ) 0 (by norm_num))
    let φ : F →+* ℂ := Complex.ofRealHom.comp g.toRingHom
    have hφ : ComplexEmbedding.IsReal φ := ComplexEmbedding.isReal_iff.2 (RingHom.ext fun x => by
      simp [φ, ComplexEmbedding.conjugate_coe_eq])
    refine ⟨.inr (InfinitePlace.mk φ), fun _ _ => ⟨rfl, InfinitePlace.isReal_mk_iff.2 hφ, ?_⟩,
      by simp⟩
    rw [InfinitePlace.embedding_mk_eq_of_isReal hφ]
    change g (algebraMap L F a) < 0
    rwa [g.commutes]

include F
theorem descent_aux (hq : q.Prime) {m : ℕ} (hm : m ≠ 0) (k : ℕ) {a : L} (ha : a ≠ 0)
    {w₀ : Pl L} (hw₀ : ¬ Abv m w₀) (ht₀ : (q : 𝓞 L) ∉ w₀.asIdeal) (hmu : HasMu q w₀) (ha₀ : ¬ (q : ℤ) ∣ ordv w₀ a)
    (Z : Finset (Pl L)) (hZ : w₀ ∉ Z) (r : Pl L ⊕ (L →+* ℝ)) (hr : Second q m a w₀ Z r) :
    ∃ y : L, y ≠ 0 ∧ Nr m k y ∧ vl w₀ y = 1 ∧ ¬ LocPow q w₀ y ∧ (∀ w ∈ Z, Prin w y) ∧
      ∀ w : Pl L, w ≠ w₀ → r ≠ .inl w → ¬ Abv m w → w ∉ Z → (q : 𝓞 L) ∉ w.asIdeal →
        HasMu q w → Orth q w a y := by
  classical
  set V := BN.abvSet L m ∪ Z with hVdef
  have hV : ∀ w, w ∈ V ↔ Abv m w ∨ w ∈ Z := fun w => by
    rw [hVdef, Finset.mem_union, BN.mem_abvSet hm]
  set a' := algebraMap L F a
  obtain ⟨ζ, hζ⟩ := hmu
  obtain ⟨φ⟩ := cyc_nonempty_hom (L := L) (F := F) hζ
  choose W hW using fun g : F ≃ₐ[L] F => exists_ind (φ.comp g.toAlgHom)
  have hval : ∀ g x, vl (W g) x = Valued.v (φ (g x)) := fun g => (hW g).val
  have hpow : ∀ g x, LocPow q (W g) x ↔ ∃ y, y ^ q = φ (g x) := fun g => (hW g).pow q
  have haW : ∀ g, ¬ (q : ℤ) ∣ ordv (W g) a' := fun g => by
    rw [ordv, show (W g).valuation F a' = _ from hval g a', g.commutes, φ.commutes,
      Kum.valued_alg]; exact ha₀
  have nV : ∀ g, W g ∉ above F V := fun g h => by
    rw [mem_above, (hW g).und_eq, hV] at h; exact h.elim hw₀ hZ
  obtain ⟨r', hr', hrW⟩ := exists_secondF (F := F) hq hV hr
  have hrp := hr' (W 1) (hW 1).und_eq
  have hr₀ : ∀ g, r' ≠ .inl (W g) := fun g e => by
    have := hrW _ e
    rw [(hW g).und_eq] at this; subst this; exact hr.1 rfl
  obtain ⟨n, hn⟩ := BN.exists_bound (above F V) (fun W (n : ℕ) => exp (-(n : ℤ)) ≤ vl W (m : F) ^ k)
    (fun W i j hij h => (exp_le_exp.2 (by omega)).trans h)
    fun W _ => BN.exists_exp_neg_le (pow_ne_zero _ (BN.vl_natCast_ne_zero W hm))
  obtain ⟨b, hb0, hbV, hbp, hbp', hbx, hbw⟩ := Kum.kummerPair hq
    (IsCyclotomicExtension.zeta_spec q L F) (a := a') ((map_ne_zero _).2 ha) (W 1) r'
    (above F V) (n + 1) (haW 1) (nV 1) (by rcases r' with r' | r' <;> exact hrp)
  have hbV' : ∀ W ∈ above F V, vl W (b - 1) ≤ exp (-((n + 1 : ℕ) : ℤ)) := hbV
  have hrest : ∀ g : F ≃ₐ[L] F, g ≠ 1 → Valued.v (φ (g b)) = 1 ∧ ∃ y, y ^ q = φ (g b) := fun g hg => by
    obtain ⟨h1, h2⟩ := hbw (W g) (fun e => hg ((hW 1).eq_one (e ▸ hW g))) (hr₀ g) (nV g)
      (by rwa [natCast_mem_ext (K := L), (hW g).und_eq]) (haW g)
    exact ⟨hval g b ▸ h1, (hpow g b).1 h2⟩
  have hrest' : Valued.v (∏ g ∈ (Finset.univ : Finset (F ≃ₐ[L] F)).erase 1, φ (g b)) = 1 ∧
      ∃ y, y ^ q = ∏ g ∈ (Finset.univ : Finset (F ≃ₐ[L] F)).erase 1, φ (g b) := by
    refine Finset.prod_induction _ (fun x : w₀.adicCompletion L => Valued.v x = 1 ∧ ∃ y, y ^ q = x)

      (fun _ _ ⟨h1, y, hy⟩ ⟨h2, z, hz⟩ => ⟨by rw [map_mul, h1, h2, one_mul], y * z,
        by rw [mul_pow, hy, hz]⟩) ⟨map_one _, 1, one_pow _⟩ fun g hg =>
      hrest g (Finset.ne_of_mem_erase hg)
  have hsplit := map_norm_eq φ b
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ 1)] at hsplit
  refine ⟨Algebra.norm L b, Algebra.norm_ne_zero_iff.2 hb0, ?_, ?_, ?_, fun w hw => ?_, ?_⟩
  · refine BN.Nr.norm F fun W hW' => ?_
    have hWV : W ∈ above F V := mem_above.2 ((hV _).2 (.inl ((BN.abv_under W).2 hW')))
    exact (hbV' W hWV).trans ((exp_le_exp.2 (by omega)).trans (hn W hWV))
  · rw [← Kum.valued_alg, hsplit, map_mul, hrest'.1, ← hval, mul_one]; exact hbp
  · rintro ⟨y, hy⟩
    obtain ⟨h1, z, hz⟩ := hrest'
    have hz0 : z ^ q ≠ 0 := by rw [hz]; exact (Valuation.ne_zero_iff _).1 (by rw [h1]; simp)
    exact hbp' ((hpow 1 b).2 ⟨y / z, by rw [div_pow, hy, hsplit, ← hz, mul_div_cancel_right₀ _ hz0]⟩)
  · refine norm_of_prin fun W hW' => (hbV' W (mem_above.2 ((hV _).2 (.inr (hW' ▸ hw))))).trans_lt ?_
    rw [← exp_zero, exp_lt_exp]; omega
  · intro w hne hrw hwm hwZ hwt ⟨ξ, hξ⟩
    obtain ⟨ψ⟩ := cyc_nonempty_hom (L := L) (F := F) hξ
    let A : Lˣ := Units.mk0 a ha
    let Y : Lˣ := Units.mk0 _ (Algebra.norm_ne_zero_iff.2 hb0)
    let B : (F ≃ₐ[L] F) → (w.adicCompletion L)ˣ := fun g =>
      Units.map ((ψ.comp g.toAlgHom : F →ₐ[L] _) : F →* _) (Units.mk0 b hb0)
    have hY : Kum.loc w Y = ∏ g, B g := Units.ext (by
      rw [Units.coe_prod]; exact map_norm_eq ψ b)
    refine (orth_iff hq.ne_zero A Y).2 ?_
    rw [hY]
    refine orthL_prod hq.ne_zero _ _ fun g _ => ?_
    obtain ⟨U, hU⟩ := exists_ind (ψ.comp g.toAlgHom)
    have hUa : (ψ.comp g.toAlgHom) a' = algebraMap L _ a := (ψ.comp g.toAlgHom).commutes a
    have o1 : (q : ℤ) ∣ (Kum.lg w (Kum.loc w A)).toAdd ↔ (q : ℤ) ∣ ordv U a' := by
      rw [hU.ordv_eq, hUa, dvd_neg]; rfl
    have o2 : (q : ℤ) ∣ (Kum.lg w (B g)).toAdd ↔ (q : ℤ) ∣ ordv U b := by
      rw [hU.ordv_eq, dvd_neg]; rfl
    have p1 : Pw q (Kum.loc w A) ↔ LocPow q U a' := by rw [hU.pow, hUa, pw_iff hq.ne_zero]; rfl
    have p2 : Pw q (B g) ↔ LocPow q U b := by rw [hU.pow, pw_iff hq.ne_zero]; rfl
    have c1 : U ≠ W 1 := fun e => hne (hU.und_eq.symm.trans (e ▸ (hW 1).und_eq))
    have c2 : r' ≠ .inl U := fun e => hrw (hU.und_eq ▸ hrW U e)
    have c3 : U ∉ above F V := by rw [mem_above, hU.und_eq, hV]; exact not_or.2 ⟨hwm, hwZ⟩
    have c4 : (q : 𝓞 F) ∉ U.asIdeal := by rwa [natCast_mem_ext (K := L), hU.und_eq]
    rw [OrthL, o1, o2, p1, p2]
    by_cases hd : (q : ℤ) ∣ ordv U a'
    · exact (hbx U c1 c2 c3 c4).symm.imp_right fun h => .inr ⟨hd, h⟩
    · exact .inr (.inl (hbw U c1 c2 c3 c4 hd).2)

end Desc

/-- **Descent of `kummerPair`** from `L(ζ_q)` to `L`. -/
theorem descent {L : Type} [Field L] [NumberField L] {q : ℕ} (hq : q.Prime) {m : ℕ}
    (hm : m ≠ 0) (k : ℕ) {a : L} (ha : a ≠ 0)
    {w₀ : Pl L} (hw₀ : ¬ Abv m w₀) (ht₀ : (q : 𝓞 L) ∉ w₀.asIdeal) (hmu : HasMu q w₀)
    (ha₀ : ¬ (q : ℤ) ∣ ordv w₀ a)
    (Z : Finset (Pl L)) (hZ : w₀ ∉ Z) (r : Pl L ⊕ (L →+* ℝ)) (hr : Second q m a w₀ Z r) :
    ∃ y : L, y ≠ 0 ∧ Nr m k y ∧ vl w₀ y = 1 ∧ ¬ LocPow q w₀ y ∧ (∀ w ∈ Z, Prin w y) ∧
      ∀ w : Pl L, w ≠ w₀ → r ≠ .inl w → ¬ Abv m w → w ∉ Z → (q : 𝓞 L) ∉ w.asIdeal →
        HasMu q w → Orth q w a y := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have : IsGalois L (CyclotomicField q L) :=
    IsCyclotomicExtension.isGalois {q} L (CyclotomicField q L)
  exact descent_aux (F := CyclotomicField q L) hq hm k ha hw₀ ht₀ hmu ha₀ Z hZ r hr

end CubicKernel.Layers.NC

end
