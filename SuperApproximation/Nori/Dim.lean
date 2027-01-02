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

public import SuperApproximation.Dimension.Geometry
public import TauCeti.Algebra.MvPolynomial.PDeriv
public import TauCeti.RingTheory.Derivation.FormallyEtale

/-!
# Dimension and derivations

Upper bound: the dimension of an irreducible set is at most the dimension of any space into
which the derivations of its function field embed. Lower bound: the Jacobian criterion.
-/

@[expose] public section

set_option linter.all false

namespace StrongApprox

open Finset MvPolynomial
open Shared.Dim

noncomputable section

variable {K : Type} [Field K] [CharZero K]

/-! ### Extending derivations -/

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

/-! ### Generic points -/

/-- A generic point of an irreducible set. -/
theorem exists_generic {σ : Type} {S : Set (σ → K)} (hS : Irr S) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (g : σ → L),
      (∀ P : MvPolynomial σ K, aeval g P = 0 ↔ ∀ s ∈ S, eval s P = 0) ∧
      ∀ δ : Derivation K L L, (∀ i, δ (g i) = 0) → ∀ x, δ x = 0 := by
  have := Geo'.isPrime_VI_of_irr hS
  let A := MvPolynomial σ K ⧸ Geo'.VanishingIdealOfSet S
  let L := FractionRing A
  let π : MvPolynomial σ K →ₐ[K] L :=
    (IsScalarTower.toAlgHom K A L).comp (Ideal.Quotient.mkₐ K _)
  have hπ : ∀ P, aeval (fun i => π (X i)) P = π P := fun P => by
    rw [← comp_aeval_apply, aeval_X_left_apply]
  refine ⟨L, inferInstance, inferInstance, fun i => π (X i), fun P => ?_, fun δ hδ x => ?_⟩
  · rw [hπ]
    change algebraMap A L (Ideal.Quotient.mk _ P) = 0 ↔ _
    rw [map_eq_zero_iff _ (IsFractionRing.injective A L), Ideal.Quotient.eq_zero_iff_mem]
    rfl
  · have hA : ∀ a : A, δ (algebraMap A L a) = 0 := fun a => by
      obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
      change δ (π P) = 0
      induction P using MvPolynomial.induction_on with
      | C a => rw [← algebraMap_eq, AlgHom.commutes, δ.map_algebraMap]
      | add p q hp hq => simp [hp, hq]
      | mul_X p i hp => simp [Derivation.leibniz, hp, hδ]
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := A) x
    simp [δ.leibniz_div, hA]

/-- Upper bound on dimension through derivations of the function field. -/
theorem dimLt_of_deriv {σ : Type} [Fintype σ] {S : Set (σ → K)} {d : ℕ}
    (H : ∀ (L : Type) [Field L] [Algebra K L] (g : σ → L),
      (∀ P : MvPolynomial σ K, (∀ s ∈ S, eval s P = 0) → aeval g P = 0) →
      ∃ (V : Submodule L (σ → L)), Module.finrank L V ≤ d ∧
        ∃ Φ : Derivation K L L →ₗ[L] (σ → L), (∀ δ, Φ δ ∈ V) ∧
          ∀ δ, Φ δ = 0 → ∀ i, δ (g i) = 0) : DimLt S (d + 1) := by
  classical
  refine Geo'.dim_of_irr fun T hT hI f => ?_
  obtain ⟨L, _, _, g, hg, hgen⟩ := exists_generic hI
  obtain ⟨V, hV, Φ, hΦ, hinj⟩ := H L g fun P hP => (hg P).2 fun s hs => hP s (hT hs)
  by_contra hne
  have hind : AlgebraicIndependent K fun i => aeval g (f i) :=
    algebraicIndependent_iff.2 fun Q hQ => by
      by_contra h0
      refine hne ⟨Q, h0, fun s hs => ?_⟩
      rw [← comp_aeval_apply, hg] at hQ
      rw [← Geo'.ev_aeval]; exact hQ s hs
  obtain ⟨t, ht, hb⟩ := exists_isTranscendenceBasis_superset hind.coe_range
  let w : Fin (d + 1) → t := fun i => ⟨_, ht ⟨i, rfl⟩⟩
  have hw : Function.Injective w := fun i j h => hind.injective (congrArg Subtype.val h)
  choose δ hδ using fun i => exists_deriv hb fun j => if j = w i then (1 : L) else 0
  have hli : LinearIndependent L fun i => (⟨Φ (δ i), hΦ _⟩ : V) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 : Φ (∑ j, c j • δ j) = 0 := by
      simpa [map_sum] using congrArg Subtype.val hc
    have := hgen _ (hinj _ h0) (w i)
    have e : ∀ (s : Finset (Fin (d + 1))), (∑ j ∈ s, c j • δ j) (w i) = ∑ j ∈ s, c j * δ j (w i) :=
      fun s => by
        induction s using Finset.induction_on with
        | empty => simp
        | insert j s hj ih => rw [sum_insert hj, sum_insert hj, Derivation.add_apply, ih]; rfl
    rw [e] at this
    simpa [hδ, hw.eq_iff] using this
  have := hli.fintype_card_le_finrank
  simp at this; omega

/-! ### The Jacobian criterion -/

theorem exists_pderiv_ne {σ : Type} {Q : MvPolynomial σ K} (h : Q.totalDegree ≠ 0) :
    ∃ i, pderiv i Q ≠ 0 := by
  classical
  by_contra hc
  push Not at hc
  refine h (totalDegree_eq_zero_iff_eq_C.2 ?_)
  ext m
  rw [coeff_C]
  split_ifs with hm
  · rw [hm]
  · obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 (Ne.symm hm)
    have hi' : m i ≠ 0 := by simpa using hi
    have := congrArg (fun P => P.coeff (m - Finsupp.single i 1)) (hc i)
    simp only [coeff_pderiv] at this
    rw [tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.pos_of_ne_zero hi'))] at this
    simpa [Nat.cast_add_one_ne_zero] using this

/-- The Jacobian criterion for algebraic independence. -/
theorem indep_of_jac {d : ℕ} (f : Fin d → MvPolynomial (Fin d) K) (x : Fin d → K)
    (h : (Matrix.of fun i j => eval x (pderiv j (f i))).det ≠ 0) : AlgebraicIndependent K f := by
  classical
  rw [algebraicIndependent_iff]
  intro Q hQ
  by_contra h0
  have hex : ∃ n, ∃ Q : MvPolynomial (Fin d) K, Q ≠ 0 ∧ aeval f Q = 0 ∧ Q.totalDegree = n :=
    ⟨_, Q, h0, hQ, rfl⟩
  obtain ⟨R, hR0, hR, hn⟩ := Nat.find_spec hex
  have hdeg : R.totalDegree ≠ 0 := fun e => by
    rw [totalDegree_eq_zero_iff_eq_C.1 e, aeval_C] at hR
    rw [totalDegree_eq_zero_iff_eq_C.1 e] at hR0
    simp at hR hR0; exact hR0 hR
  obtain ⟨i, hi⟩ := exists_pderiv_ne hdeg
  let J : Matrix (Fin d) (Fin d) (MvPolynomial (Fin d) K) := Matrix.of fun i j => pderiv j (f i)
  have hJ : J.det ≠ 0 := Geo'.ne_of_ev (x := x) (by
    rw [RingHom.map_det]; exact h)
  have hv : Matrix.vecMul (fun i => aeval f (pderiv i R)) J = 0 := by
    ext1 j
    have := pderiv_aeval f j R
    rw [hR, map_zero] at this
    exact this.symm
  have := Matrix.eq_zero_of_vecMul_eq_zero hJ hv
  have hlt := totalDegree_pderiv_le i R
  exact Nat.find_min hex (m := (pderiv i R).totalDegree) (by omega) ⟨_, hi, congrFun this i, rfl⟩

/-- Lower bound: a polynomial self-map of `d`-space with invertible Jacobian at some point
has `d`-dimensional image. -/
theorem not_dimLt_of_jac {d : ℕ} (f : Fin d → MvPolynomial (Fin d) K) (x : Fin d → K)
    (h : (Matrix.of fun i j => eval x (pderiv j (f i))).det ≠ 0) :
    ¬ DimLt (Set.range (Shared.Dim.pmap f)) d := fun H => by
  obtain ⟨Q, hQ, H⟩ := H X
  refine hQ (algebraicIndependent_iff.1 (indep_of_jac f x h) Q (MvPolynomial.funext fun y => ?_))
  rw [← Geo'.ev_pmap, map_zero]
  simpa using H _ ⟨y, rfl⟩

/-- The partial derivative at `0` read off from the restriction to an axis. -/
theorem pderiv_axis {d : ℕ} (P : MvPolynomial (Fin d) K) (j : Fin d) :
    eval 0 (pderiv j P) =
      (aeval (Pi.single j Polynomial.X : Fin d → Polynomial K) P).coeff 1 := by
  have : (aeval (Pi.single j Polynomial.X : Fin d → Polynomial K) (pderiv j P)) =
      Polynomial.derivative (aeval (Pi.single j Polynomial.X : Fin d → Polynomial K) P) := by
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp =>
      rw [pderiv_mul, map_mul (aeval _), Polynomial.derivative_mul, ← hp]
      by_cases e : i = j
      · subst e; simp
      · simp [pderiv_X_of_ne e, e]
  have e : ∀ Q : MvPolynomial (Fin d) K,
      (aeval (Pi.single j Polynomial.X : Fin d → Polynomial K) Q).eval 0 = eval 0 Q := fun Q => by
    induction Q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp =>
      rw [map_mul, Polynomial.eval_mul, hp]
      by_cases e : i = j
      · subst e; simp
      · simp [e]
  rw [← e, this, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]; simp

end

end StrongApprox
