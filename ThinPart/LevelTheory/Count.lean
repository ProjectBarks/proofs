/-
Copyright 2026 Brandon Barker.
Two lemmas in this file (`ev_aeval`, `big_fibre`) are copied or adapted from
https://github.com/constantterm/gln, Functoriality/SmallRank/GroupTheory/LarsenPink/DimensionInequality.lean,
released under the Apache License 2.0, through an earlier Lean development on super-approximation
from the same proof search.
Modifications: namespace and variable names, and the last steps of the proof of `big_fibre`.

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

public import ThinPart.LevelTheory.Ultra
public import TauCeti.RingTheory.Derivation.FormallyEtale

@[expose] public section

set_option linter.all false

/-!
# Counting points along an ultraproduct of finite fields

An internal family of subsets of affine space whose limit lies in a variety of dimension at
most `d` has `O(q ^ d)` points, where `q` is the size of the field. The image of a dominant
polynomial self-map of `d`-space has `≫ q ^ d` points. The extension of derivations is adapted
from an earlier Lean development on super-approximation from the same proof search.
-/

set_option autoImplicit false
set_option linter.all false

namespace LevelTheory.Loc

open Filter Finset MvPolynomial
open scoped Classical

noncomputable section

section Alg
variable {K σ τ : Type} [Field K]

theorem ev_aeval (s : σ → K) (f : τ → MvPolynomial σ K) (Q : MvPolynomial τ K) :
    eval s (aeval f Q) = eval (fun i => eval s (f i)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, aeval_X, eval_X]

/-- The values of one variable at which a nonzero specialization vanishes form a finite set. -/
theorem finite_slice (Q : MvPolynomial (Option τ) K) (y : τ → K) {a₀ : K}
    (h : eval (fun o => o.elim a₀ y) Q ≠ 0) :
    {a : K | eval (fun o => o.elim a y) Q = 0}.Finite := by
  let R : MvPolynomial Unit K := aeval (fun o : Option τ => o.elim (X ()) fun j => C (y j)) Q
  have hR : ∀ a, eval (fun _ => a) R = eval (fun o => o.elim a y) Q := fun a => by
    rw [ev_aeval]; congr 2; ext (_ | j) <;> simp
  by_contra hinf
  have : R = 0 := funext_set (fun _ => {a : K | eval (fun o => o.elim a y) Q = 0})
    (fun _ => hinf) fun x hx => by
      rw [show x = fun _ => x () from rfl, hR, map_zero]; exact hx () trivial
  exact h (by rw [← hR, this, map_zero])

/-- A generic point of a prime ideal. -/
theorem exists_generic (I : Ideal (MvPolynomial σ K)) [I.IsPrime] :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (g : σ → L),
      ∀ P : MvPolynomial σ K, aeval g P = 0 ↔ P ∈ I := by
  let A := MvPolynomial σ K ⧸ I
  let L := FractionRing A
  let π : MvPolynomial σ K →ₐ[K] L :=
    (IsScalarTower.toAlgHom K A L).comp (Ideal.Quotient.mkₐ K _)
  refine ⟨L, inferInstance, inferInstance, fun i => π (X i), fun P => ?_⟩
  rw [← comp_aeval_apply, aeval_X_left_apply]
  change algebraMap A L (Ideal.Quotient.mk _ P) = 0 ↔ _
  rw [map_eq_zero_iff _ (IsFractionRing.injective A L), Ideal.Quotient.eq_zero_iff_mem]

/-- A maximal algebraically independent subfamily. -/
theorem exists_max_indep [Finite σ] {L : Type} [Field L] [Algebra K L] (g : σ → L) :
    ∃ (k : ℕ) (e : Fin k → σ), AlgebraicIndependent K (g ∘ e) ∧
      ∀ i, ¬ AlgebraicIndependent K fun o : Option (Fin k) => o.elim (g i) (g ∘ e) := by
  let S : Set ℕ := {k | ∃ e : Fin k → σ, AlgebraicIndependent K (g ∘ e)}
  have hb : BddAbove S := ⟨Nat.card σ, by
    rintro k ⟨e, he⟩; simpa using Nat.card_le_card_of_injective e he.injective.of_comp⟩
  have h0 : 0 ∈ S := ⟨Fin.elim0, algebraicIndependent_empty_type⟩
  obtain ⟨e, he⟩ := Nat.sSup_mem ⟨0, h0⟩ hb
  refine ⟨_, e, he, fun i hi => ?_⟩
  have : sSup S + 1 ∈ S := ⟨Fin.cons i e, (algebraicIndependent_equiv' (finSuccEquiv _).symm
    (by ext (_ | j) <;> simp)).1 hi⟩
  exact Nat.not_succ_le_self _ (le_csSup hb this)

variable [CharZero K]

open scoped IntermediateField.algebraAdjoinAdjoin in
/-- Derivations with prescribed values on a transcendence basis. -/
theorem exists_deriv {L ι : Type} [Field L] [Algebra K L] {v : ι → L}
    (hv : IsTranscendenceBasis K v) (c : ι → L) : ∃ δ : Derivation K L L, ∀ i, δ (v i) = c i := by
  let A := Algebra.adjoin K (Set.range v)
  let F := IntermediateField.adjoin K (Set.range v)
  have : Algebra.FormallyEtale A F := .of_isLocalization (nonZeroDivisors _)
  have : Algebra.IsAlgebraic F L := IntermediateField.isAlgebraic_adjoin_iff_top.2 hv.isAlgebraic
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : Algebra.IsSeparable F L := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.FormallyEtale F L := .of_isSeparable F L
  have : Algebra.FormallyEtale A L := .comp A F L
  letI : Algebra (MvPolynomial ι K) L := (aeval v).toRingHom.toAlgebra
  haveI : IsScalarTower K (MvPolynomial ι K) L :=
    .of_algebraMap_eq fun r => ((aeval v).commutes r).symm
  letI : Algebra A (MvPolynomial ι K) := hv.1.aevalEquiv.symm.toRingHom.toAlgebra
  haveI : IsScalarTower K A (MvPolynomial ι K) :=
    .of_algebraMap_eq fun r => (hv.1.aevalEquiv.symm.commutes r).symm
  haveI : IsScalarTower A (MvPolynomial ι K) L := .of_algebraMap_eq fun a => by
    change (a : L) = aeval v (hv.1.aevalEquiv.symm a)
    rw [← hv.1.algebraMap_aevalEquiv, AlgEquiv.apply_symm_apply]; rfl
  let D1 : Derivation K A L := (mkDerivation K c).compAlgebraMap A
  refine ⟨D1.extendOfFormallyEtale L, fun i => ?_⟩
  have := D1.extendOfFormallyEtale_algebraMap (T := L) (hv.1.aevalEquiv (X i))
  rw [hv.1.algebraMap_aevalEquiv, aeval_X] at this
  rw [this]
  change mkDerivation K c (hv.1.aevalEquiv.symm _) = _
  rw [AlgEquiv.symm_apply_apply, mkDerivation_X]

/-- If the derivations of `L` embed into `L ^ d`, at most `d` elements are independent. -/
theorem le_of_deriv {L : Type} [Field L] [Algebra K L] {d k : ℕ} {v : Fin k → L}
    (hv : AlgebraicIndependent K v) (Φ : Derivation K L L →ₗ[L] Fin d → L)
    (hΦ : ∀ δ, Φ δ = 0 → ∀ i, δ (v i) = 0) : k ≤ d := by
  obtain ⟨t, ht, hb⟩ := exists_isTranscendenceBasis_superset hv.coe_range
  let w : Fin k → t := fun i => ⟨_, ht ⟨i, rfl⟩⟩
  have hw : Function.Injective w := fun i j h => hv.injective (congrArg Subtype.val h)
  choose δ hδ using fun i => exists_deriv hb fun j => if j = w i then (1 : L) else 0
  have hli : LinearIndependent L fun i => Φ (δ i) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 : Φ (∑ j, c j • δ j) = 0 := by simpa [map_sum] using hc
    have := hΦ _ h0 i
    have e : ∀ (s : Finset (Fin k)), (∑ j ∈ s, c j • δ j) (v i) = ∑ j ∈ s, c j * δ j (v i) :=
      fun s => by
        induction s using Finset.induction_on with
        | empty => simp
        | insert j s hj ih => rw [sum_insert hj, sum_insert hj, Derivation.add_apply, ih]; rfl
    rw [e] at this
    have hδ' : ∀ j, δ j (v i) = if i = j then 1 else 0 := fun j => by
      simpa [hw.eq_iff] using hδ j (w i)
    simpa [hδ'] using this
  simpa using hli.fintype_card_le_finrank

end Alg

/-- At every point of `V(I)` in an extension field, the number `k` of algebraically
independent coordinates satisfies `k + e ≤ d`. -/
def DimLe {K σ : Type} [Field K] (I : Ideal (MvPolynomial σ K)) (d e : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [Algebra K L] (g : σ → L), (∀ P ∈ I, aeval g P = 0) →
    ∀ (k : ℕ) (f : Fin k → σ), AlgebraicIndependent K (g ∘ f) → k + e ≤ d

/-- Some fibre is at least as large as the average. -/
theorem big_fibre {A B : Type} [Nonempty B] {S : Set A} (hS : S.Finite) (f : A → B) :
    ∃ y, S.ncard ≤ (f '' S).ncard * {w ∈ S | f w = y}.ncard := by
  lift S to Finset A using hS
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨Classical.arbitrary B, by simp⟩
  obtain ⟨y, -, hy⟩ := exists_max_image (S.image f) (fun y => (S.filter fun w => f w = y).card)
    (hne.image f)
  refine ⟨y, ?_⟩
  have := card_le_mul_card_image S _ hy
  rw [← coe_image, Set.ncard_coe_finset, Set.ncard_coe_finset, mul_comm,
    show {w ∈ (S : Set A) | f w = y} = ↑(S.filter fun w => f w = y) by ext; simp,
    Set.ncard_coe_finset]
  exact this

namespace UP
variable {W : UP} {σ τ : Type}

/-- A representative of an element of the ultraproduct. -/
def rep (x : W.K) : ∀ n, W.F n := (surj x).choose

theorem π_rep (x : W.K) : W.π (rep x) = x := (surj x).choose_spec

/-- A lift of a polynomial to the product of the fields. -/
def liftP (P : MvPolynomial σ W.K) : MvPolynomial σ (∀ n, W.F n) :=
  ∑ m ∈ P.support, monomial m (rep (P.coeff m))

theorem map_liftP (P : MvPolynomial σ W.K) : map W.π (liftP P) = P := by
  simp only [liftP, map_sum, map_monomial, π_rep]
  exact P.support_sum_monomial_coeff

/-- Evaluation of a lift of `P`. -/
def lf (P : MvPolynomial σ W.K) (n : ℕ) (x : σ → W.F n) : W.F n :=
  eval x (map (Pi.evalRingHom W.F n) (liftP P))

theorem π_lf (P : MvPolynomial σ W.K) (a : ∀ n, σ → W.F n) :
    W.π (fun n => lf P n (a n)) = eval (W.v a) P := by
  have : (fun n => lf P n (a n)) = eval (fun i n => a n i) (liftP P) :=
    funext fun n => (map_eval (Pi.evalRingHom W.F n) (fun i n => a n i) _).symm
  rw [this, map_eval, map_liftP]; rfl

theorem lf_zero (P : MvPolynomial σ W.K) (a : ∀ n, σ → W.F n) :
    eval (W.v a) P = 0 ↔ W.Ev fun n => lf P n (a n) = 0 := by rw [← π_lf, zero_iff]

variable (W) in
/-- The polynomials vanishing on the limit of `A`. -/
def VI (A : ∀ n, Set (σ → W.F n)) : Ideal (MvPolynomial σ W.K) where
  carrier := {P | ∀ a, (W.Ev fun n => a n ∈ A n) → eval (W.v a) P = 0}
  zero_mem' _ _ := map_zero _
  add_mem' ha hb a h := by rw [map_add, ha a h, hb a h, add_zero]
  smul_mem' _ _ hb a h := by rw [smul_eq_mul, map_mul, hb a h, mul_zero]

theorem ev_VI {A : ∀ n, Set (σ → W.F n)} {P : MvPolynomial σ W.K} (h : P ∈ W.VI A) :
    W.Ev fun n => ∀ x ∈ A n, lf P n x = 0 :=
  ev_all fun a => ev_imp.1 fun ha => (lf_zero P a).1 (h a ha)

theorem VI_anti {A B : ∀ n, Set (σ → W.F n)} (h : ∀ n, B n ⊆ A n) : W.VI A ≤ W.VI B :=
  fun _ hP a ha => hP a (ha.mono fun n => @h n _)

variable (W) in
/-- The size of the `n`-th field. -/
abbrev q (n : ℕ) : ℕ := Nat.card (W.F n)

variable (W) in
/-- `q ^ e * a n = O(q ^ d)`. -/
def Bnd (a : ℕ → ℕ) (d e : ℕ) : Prop := ∃ C : ℕ, W.Ev fun n => W.q n ^ e * a n ≤ C * W.q n ^ d

theorem Bnd.union {A : ∀ n, Set (σ → W.F n)} {d e : ℕ} (p : ∀ n, (σ → W.F n) → Prop)
    (hfin : W.Ev fun n => Finite (W.F n)) [Finite σ]
    (h1 : W.Bnd (fun n => {x ∈ A n | p n x}.ncard) d e)
    (h2 : W.Bnd (fun n => {x ∈ A n | ¬ p n x}.ncard) d e) :
    W.Bnd (fun n => (A n).ncard) d e := by
  obtain ⟨C, h1⟩ := h1; obtain ⟨C', h2⟩ := h2
  refine ⟨C + C', ?_⟩
  filter_upwards [h1, h2, hfin] with n h1 h2 _
  have : (A n).ncard ≤ {x ∈ A n | p n x}.ncard + {x ∈ A n | ¬ p n x}.ncard :=
    (Set.ncard_le_ncard fun x hx => (em (p n x)).imp (⟨hx, ·⟩) (⟨hx, ·⟩)).trans
      (Set.ncard_union_le _ _)
  rw [add_mul]
  exact (Nat.mul_le_mul_left _ this).trans (by rw [mul_add]; exact Nat.add_le_add h1 h2)

/-- A family with finite limit has bounded size. -/
theorem bd_finite [Fintype σ] (hfin : W.Ev fun n => Finite (W.F n))
    {A : ∀ n, Set (σ → W.F n)}
    (h : ∀ i, ∃ t : Set W.K, t.Finite ∧ ∀ a, (W.Ev fun n => a n ∈ A n) → W.v a i ∈ t) :
    ∃ C : ℕ, W.Ev fun n => (A n).ncard ≤ C := by
  choose t ht h using h
  let T : Set (σ → W.K) := {x | ∀ i, x i ∈ t i}
  have hT : T.Finite := Set.Finite.pi' ht
  have hs : W.Ev fun n => A n ⊆ (fun x i => rep (x i) n) '' T := ev_all fun a => ev_imp.1 fun ha =>
    (v_eq.1 (funext fun i => (π_rep _).symm : W.v a = W.v fun n i => rep (W.v a i) n)).mono
      fun n e => ⟨W.v a, fun i => h i a ha, e.symm⟩
  refine ⟨T.ncard, ?_⟩
  filter_upwards [hs, hfin] with n hs _
  exact (Set.ncard_le_ncard hs).trans (Set.ncard_image_le hT)

/-- Outside a hypersurface, a generically finite map has bounded fibres. -/
theorem generic_fib [Fintype σ] [Fintype τ] (hfin : W.Ev fun n => Finite (W.F n))
    {I : Ideal (MvPolynomial σ W.K)} (φ : τ → MvPolynomial σ W.K)
    (hdep : ∀ i, ∃ Q : MvPolynomial (Option τ) W.K, Q ≠ 0 ∧
      aeval (fun o : Option τ => o.elim (X i) φ) Q ∈ I)
    {A : ∀ n, Set (σ → W.F n)} (hA : I ≤ W.VI A) :
    ∃ (c : MvPolynomial τ W.K) (C : ℕ), c ≠ 0 ∧
      W.Ev fun n => {x ∈ A n | lf (aeval φ c) n x ≠ 0}.ncard ≤
        C * ((fun x j => lf (φ j) n x) '' A n).ncard := by
  choose Q hQ hI using hdep
  have hz : ∀ i, ∃ z, eval z (Q i) ≠ 0 := fun i => by
    by_contra hc; push Not at hc
    exact hQ i (MvPolynomial.funext fun x => by simpa using hc x)
  choose z hz using hz
  let c : σ → MvPolynomial τ W.K := fun i =>
    aeval (fun o : Option τ => o.elim (C (z i none)) X) (Q i)
  have hc : ∀ i y, eval y (c i) = eval (fun o => o.elim (z i none) y) (Q i) := fun i y => by
    rw [ev_aeval]; congr 2; ext (_ | j) <;> simp
  have hc0 : ∀ i, c i ≠ 0 := fun i h => hz i (by
    have := hc i fun j => z i (some j)
    rw [h, map_zero] at this
    convert this.symm using 3; ext (_ | j) <;> rfl)
  let f : ∀ n, (σ → W.F n) → τ → W.F n := fun n x j => lf (φ j) n x
  have hf : ∀ a, W.v (fun n => f n (a n)) = fun j => eval (W.v a) (φ j) := fun a =>
    funext fun j => π_lf _ a
  let B : ∀ n, Set (σ → W.F n) := fun n => {x ∈ A n | lf (aeval φ (∏ i, c i)) n x ≠ 0}
  have hbig : ∀ n, ∃ y, Finite (W.F n) →
      (B n).ncard ≤ (f n '' B n).ncard * {w ∈ B n | f n w = y}.ncard := fun n => by
    by_cases h : Finite (W.F n)
    · exact (big_fibre (Set.toFinite _) (f n)).imp fun _ h _ => h
    · exact ⟨0, fun h' => (h h').elim⟩
  choose y hy using hbig
  obtain ⟨C, hC⟩ := bd_finite hfin (A := fun n => {w ∈ B n | f n w = y n}) fun i => by
    by_cases hy0 : eval (W.v y) (c i) = 0
    · refine ⟨∅, Set.finite_empty, fun a ha => ?_⟩
      have e : W.v (fun n => f n (a n)) = W.v y := v_eq.2 (ha.mono fun _ h => h.2)
      have h0 : eval (W.v a) (aeval φ (∏ i, c i)) = 0 := by
        rw [ev_aeval, ← hf, e, map_prod]; exact prod_eq_zero (mem_univ i) hy0
      obtain ⟨n, h1, h2⟩ := (ha.and ((lf_zero _ a).1 h0)).exists
      exact (h1.1.2 h2).elim
    · refine ⟨_, finite_slice (Q i) (W.v y) (hc i _ ▸ hy0), fun a ha => ?_⟩
      have e : W.v (fun n => f n (a n)) = W.v y := v_eq.2 (ha.mono fun _ h => h.2)
      have := hA (hI i) a (ha.mono fun _ h => h.1.1)
      rw [ev_aeval] at this
      rw [hf] at e
      rw [Set.mem_ofPred_eq, ← e, ← this]
      congr 2; ext (_ | j) <;> simp
  refine ⟨∏ i, c i, C, prod_ne_zero_iff.2 fun i _ => hc0 i, ?_⟩
  filter_upwards [hC, hfin] with n hC hfin
  rw [mul_comm]
  exact (hy n hfin).trans (Nat.mul_le_mul (Set.ncard_le_ncard
    (Set.image_mono fun x hx => hx.1)) hC)


theorem lt_sup {R : Type} [CommRing R] {I : Ideal R} {a : R} (h : a ∉ I) :
    I < I ⊔ Ideal.span {a} :=
  lt_of_le_not_ge le_sup_left fun h' => h (h' (Ideal.mem_sup_right (Ideal.mem_span_singleton_self a)))

theorem sup_le_VI {A : ∀ n, Set (σ → W.F n)} {I : Ideal (MvPolynomial σ W.K)}
    {a : MvPolynomial σ W.K} (hI : I ≤ W.VI A) (ha : a ∈ W.VI A) :
    I ⊔ Ideal.span {a} ≤ W.VI A := sup_le hI ((Ideal.span_singleton_le_iff_mem _).2 ha)

/-- **Upper bound.** -/
theorem bd_of_dimLe [Fintype σ] (hfin : W.Ev fun n => Finite (W.F n)) {d e : ℕ}
    (I : Ideal (MvPolynomial σ W.K)) (hI : DimLe I d e) :
    ∀ A : ∀ n, Set (σ → W.F n), I ≤ W.VI A → W.Bnd (fun n => (A n).ncard) d e := by
  induction I using WellFoundedGT.induction with
  | _ I ih =>
  intro A hA
  have ih' : ∀ a ∉ I, ∀ B : ∀ n, Set (σ → W.F n), (∀ n, B n ⊆ A n) → a ∈ W.VI B →
      W.Bnd (fun n => (B n).ncard) d e := fun a ha B hB haB =>
    ih _ (lt_sup ha) (fun L _ _ g hg => hI L g fun P hP => hg P (Ideal.mem_sup_left hP)) B
      (sup_le_VI (hA.trans (VI_anti hB)) haB)
  by_cases htop : I = ⊤
  · have : W.Ev fun n => ∀ x, x ∉ A n := ev_all fun a => Ultrafilter.eventually_not.2 fun ha =>
      one_ne_zero (α := W.K) (by simpa using hA (htop ▸ Submodule.mem_top : (1 : MvPolynomial σ W.K) ∈ I) a ha)
    exact ⟨0, this.mono fun n h => by simp [Set.eq_empty_of_forall_notMem h]⟩
  by_cases hp : I.IsPrime
  · obtain ⟨L, _, _, g, hg⟩ := exists_generic I
    obtain ⟨k, f, hf, hdep⟩ := exists_max_indep (K := W.K) g
    have hk : k + e ≤ d := hI L g (fun P hP => (hg P).2 hP) k f hf
    let φ : Fin k → MvPolynomial σ W.K := fun j => X (f j)
    have hφ : (fun j => aeval (R := W.K) g (φ j)) = g ∘ f := funext fun j => aeval_X g (f j)
    obtain ⟨c, C, hc, hC⟩ := generic_fib hfin φ (fun i => by
      have := hdep i
      rw [algebraicIndependent_iff] at this
      push Not at this
      obtain ⟨Q, h1, h2⟩ := this
      refine ⟨Q, h2, (hg _).1 ?_⟩
      rw [comp_aeval_apply, ← h1]; congr 2; ext (_ | j) <;> simp [φ]) hA
    have hcI : aeval φ c ∉ I := fun h => hc (algebraicIndependent_iff.1 hf c (by
      rwa [(hg _).symm, comp_aeval_apply, hφ] at h))
    refine Bnd.union (fun n x => lf (aeval φ c) n x = 0) hfin
      (ih' _ hcI _ (fun n x hx => hx.1) fun a ha => (lf_zero _ a).2 (ha.mono fun _ h => h.2))
      ⟨C, ?_⟩
    filter_upwards [hC, hfin] with n hC _
    have hq : 0 < W.q n := Nat.card_pos
    have h1 : ((fun x j => lf (φ j) n x) '' A n).ncard ≤ W.q n ^ k :=
      (Set.ncard_le_ncard (Set.subset_univ _)).trans (by simp [Set.ncard_univ, Nat.card_fun])
    calc W.q n ^ e * _ ≤ W.q n ^ e * (C * W.q n ^ k) :=
          Nat.mul_le_mul_left _ (hC.trans (Nat.mul_le_mul_left _ h1))
      _ = C * W.q n ^ (k + e) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq hk)
  · obtain ⟨a, b, hab, ha, hb⟩ : ∃ a b, a * b ∈ I ∧ a ∉ I ∧ b ∉ I := by
      by_contra h; push Not at h
      exact hp ⟨htop, fun {a b} hab => or_iff_not_imp_left.2 (h a b hab)⟩
    refine Bnd.union (fun n x => lf a n x = 0) hfin
      (ih' _ ha _ (fun n x hx => hx.1) fun x hx => (lf_zero _ x).2 (hx.mono fun _ h => h.2))
      (ih' _ hb _ (fun n x hx => hx.1) fun x hx => ?_)
    have := hA hab x (hx.mono fun _ h => h.1)
    rw [map_mul, mul_eq_zero] at this
    refine this.resolve_left fun h => ?_
    obtain ⟨n, h1, h2⟩ := (hx.and ((lf_zero _ x).1 h)).exists
    exact h1.2 h2

/-- **Lower bound.** -/
theorem ge_of_indep {d : ℕ} (hfin : W.Ev fun n => Finite (W.F n))
    {φ : Fin d → MvPolynomial (Fin d) W.K} (hφ : AlgebraicIndependent W.K φ)
    (F : ∀ n, (Fin d → W.F n) → Fin d → W.F n)
    (hF : ∀ a, W.v (fun n => F n (a n)) = fun j => eval (W.v a) (φ j)) :
    ∃ C : ℕ, W.Ev fun n => W.q n ^ d ≤ C * (Set.range (F n)).ncard := by
  obtain ⟨c, C, hc, hC⟩ := generic_fib hfin (I := ⊥) φ (A := fun _ => Set.univ) (fun i => by
    have : ¬ AlgebraicIndependent W.K fun o : Option (Fin d) => o.elim (X i) φ := fun h => by
      have := h.cardinalMk_le_trdeg
      rw [MvPolynomial.trdeg_of_isDomain] at this
      simp at this
    rw [algebraicIndependent_iff] at this
    push Not at this
    obtain ⟨Q, h1, h2⟩ := this
    exact ⟨Q, h2, h1⟩) bot_le
  have h0 : aeval φ c ≠ 0 := fun h => hc (algebraicIndependent_iff.1 hφ c h)
  obtain ⟨C', hC'⟩ := bd_of_dimLe hfin (d := d) (e := 1) (Ideal.span {aeval φ c})
    (fun L _ _ g hg k f hf => by
      have hle : k ≤ d := by
        simpa using Nat.card_le_card_of_injective f hf.injective.of_comp
      rcases hle.lt_or_eq with h | rfl
      · omega
      · have hs : Function.Surjective f := Finite.injective_iff_surjective.1 hf.injective.of_comp
        obtain ⟨f', hf'⟩ := hs.hasRightInverse
        refine (h0 ?_).elim
        have := algebraicIndependent_iff.1 hf (rename f' (aeval φ c)) (by
          rw [aeval_rename, show (g ∘ f) ∘ f' = g from funext fun i => congrArg g (hf' i)]
          exact hg _ (Ideal.mem_span_singleton_self _))
        exact rename_injective f' hf'.injective (by simpa using this))
    (fun n => {x | lf (aeval φ c) n x = 0})
    ((Ideal.span_singleton_le_iff_mem _).2 fun a ha => (lf_zero _ a).2 ha)
  have hsame : W.Ev fun n => ∀ x, (fun j => lf (φ j) n x) = F n x := ev_all fun a =>
    v_eq.1 ((funext fun j => π_lf _ a).trans (hF a).symm)
  refine ⟨2 * C, ?_⟩
  filter_upwards [hC, hC', hsame, hfin, W.ev_gt (2 * C')] with n hC hC' hsame _ hgt
  have hqp : W.p n ≤ W.q n := by
    have : Fact (W.p n).Prime := ⟨CharP.char_is_prime (W.F n) _⟩
    simpa using Nat.card_le_card_of_injective _ (ZMod.castHom (dvd_refl (W.p n)) (W.F n)).injective
  have hsum : {x | lf (aeval φ c) n x = 0}.ncard +
      {x ∈ (Set.univ : Set (Fin d → W.F n)) | lf (aeval φ c) n x ≠ 0}.ncard = W.q n ^ d := by
    rw [← Set.ncard_union_eq]
    · convert (show (Set.univ : Set (Fin d → W.F n)).ncard = W.q n ^ d by
        simp [Set.ncard_univ, Nat.card_fun])
      ext x; simp [em]
    · exact Set.disjoint_left.2 fun x h1 h2 => h2.2 h1
  have himg : ((fun x j => lf (φ j) n x) '' Set.univ).ncard = (Set.range (F n)).ncard := by
    rw [Set.image_univ, funext hsame]
  rw [himg] at hC
  rw [pow_one] at hC'
  have hq : 0 < W.q n := Nat.card_pos
  have hbad : 2 * {x | lf (aeval φ c) n x = 0}.ncard ≤ W.q n ^ d := by
    refine Nat.le_of_mul_le_mul_left ?_ hq
    calc W.q n * (2 * _) = 2 * (W.q n * {x | lf (aeval φ c) n x = 0}.ncard) := by ring
      _ ≤ 2 * (C' * W.q n ^ d) := Nat.mul_le_mul_left _ hC'
      _ = 2 * C' * W.q n ^ d := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  rw [mul_assoc]
  omega

end UP

end

end LevelTheory.Loc
