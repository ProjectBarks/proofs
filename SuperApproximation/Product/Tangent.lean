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

public import SuperApproximation.Product.Matrices
public import TauCeti.RingTheory.Derivation.FormallyEtale

/-!
# Tangent spaces and the upper bound for the dimension

If every tangent space of a set `S` has dimension at most `d`, then `S` has dimension at most
`d`. The proof extends derivations of a polynomial ring to a field in characteristic zero.
-/

@[expose] public section

set_option linter.all false

open MvPolynomial Shared.Dim

namespace ProductTheory

noncomputable section

section DD
variable {σ τ K A : Type} [Field K] [CommRing A] [Fintype σ]

/-- Directional derivative of `P` in direction `w` at the point `φ`. -/
def dd (φ : MvPolynomial σ K →+* A) (w : σ → A) (P : MvPolynomial σ K) : A :=
  ∑ i, w i * φ (pderiv i P)

variable (φ : MvPolynomial σ K →+* A) (w : σ → A)

@[simp] theorem dd_C (a : K) : dd φ w (C a) = 0 := by simp [dd]

@[simp] theorem dd_X (j : σ) : dd φ w (X j) = w j := by
  classical
  simp [dd, pderiv_X, Pi.single_apply, apply_ite φ]

theorem dd_add (P Q : MvPolynomial σ K) : dd φ w (P + Q) = dd φ w P + dd φ w Q := by
  simp [dd, mul_add, Finset.sum_add_distrib]

theorem dd_mul (P Q : MvPolynomial σ K) :
    dd φ w (P * Q) = φ Q * dd φ w P + φ P * dd φ w Q := by
  simp only [dd, pderiv_mul, map_add, map_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring

theorem dd_smul (c : A) (P : MvPolynomial σ K) : dd φ (fun i => c * w i) P = c * dd φ w P := by
  simp [dd, Finset.mul_sum, mul_assoc]

theorem dd_map {B : Type} [CommRing B] (ψ : A →+* B) (P : MvPolynomial σ K) :
    ψ (dd φ w P) = dd (ψ.comp φ) (fun i => ψ (w i)) P := by
  simp [dd]

theorem dd_aeval [Fintype τ] (f : τ → MvPolynomial σ K) (Q : MvPolynomial τ K) :
    dd φ w (aeval f Q) = dd (φ.comp (aeval f).toRingHom) (fun j => dd φ w (f j)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, dd_add, dd_add, hp, hq]
  | mul_X p n hp => rw [map_mul, dd_mul, dd_mul, hp, dd_X, aeval_X]; simp

theorem dd_derivation [Algebra K A] (D : Derivation K A A) (x : σ → A) (P : MvPolynomial σ K) :
    D (aeval x P) = dd (aeval x).toRingHom (fun i => D (x i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, dd_add, hp, hq]
  | mul_X p n hp => rw [map_mul, D.leibniz, dd_mul, hp, dd_X, aeval_X]; simp [add_comm]

end DD

section Der
variable {K L : Type} [Field K] [CharZero K] [Field L] [Algebra K L]

open MvPolynomial
open scoped IntermediateField.algebraAdjoinAdjoin

/-- A derivation with prescribed values on algebraically independent elements. -/
theorem exists_der {κ : Type} {t : κ → L} (ht : AlgebraicIndependent K t) (v : κ → L) :
    ∃ D : Derivation K L L, ∀ i, D (t i) = v i := by
  obtain ⟨s, hts, hs⟩ := exists_isTranscendenceBasis_superset ht.to_subtype_range
  -- The polynomial ring `P` on a transcendence basis `s`, with fraction field `F`.
  let P := MvPolynomial s K
  let A := Algebra.adjoin K (Set.range ((↑) : s → L))
  let F := IntermediateField.adjoin K (Set.range ((↑) : s → L))
  let e : P ≃ₐ[K] A := hs.1.aevalEquiv
  let : Algebra P F := ((algebraMap A F).comp e.toRingHom).toAlgebra
  let : Algebra P L := (aeval (R := K) ((↑) : s → L)).toRingHom.toAlgebra
  have : IsScalarTower P F L := .of_algebraMap_eq' rfl
  have : IsScalarTower K P L := .of_algebraMap_eq fun r ↦ (aeval_C _ r).symm
  -- `L` is formally étale over `P`: a localization followed by a separable extension.
  have : IsFractionRing P F := .of_ringEquiv_left e.toRingEquiv fun _ ↦ rfl
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := F) (nonZeroDivisors P)
  have := hs.isAlgebraic_field
  have := Algebra.FormallyEtale.of_isSeparable F L
  have := Algebra.FormallyEtale.comp P F L
  let w : s → L := fun x ↦ Function.extend t v 0 x
  let D : Derivation K P L := mkDerivation K w
  refine ⟨D.extendOfFormallyEtale L, fun i ↦ ?_⟩
  let j : s := ⟨t i, hts ⟨i, rfl⟩⟩
  have hj : algebraMap P L (X j) = t i := aeval_X _ _
  rw [← hj, D.extendOfFormallyEtale_algebraMap]
  exact (mkDerivation_X K w j).trans (ht.injective.extend_apply v 0 i)

end Der

section Upper
variable {σ K : Type} [Field K] [Fintype σ]

/-- Directional derivative at a point. -/
def dir (s v : σ → K) (P : MvPolynomial σ K) : K := dd (eval s) v P

/-- `v` is tangent to `S` at `s`. -/
def IsTan (S : Set (σ → K)) (s v : σ → K) : Prop := ∀ P, Van S P → dir s v P = 0

theorem IsTan.mono {S T : Set (σ → K)} (h : S ⊆ T) {s v : σ → K} (hv : IsTan S s v) :
    IsTan T s v := fun P hP => hv P fun x hx => hP x (h hx)

theorem isTan_congr {S T : Set (σ → K)} (h : ∀ P, Van S P ↔ Van T P) {s v : σ → K} :
    IsTan S s v ↔ IsTan T s v :=
  ⟨fun H P hP => H P ((h P).2 hP), fun H P hP => H P ((h P).1 hP)⟩

theorem IsTan.map {τ : Type} [Fintype τ] {S : Set (σ → K)} {T : Set (τ → K)}
    (φ : τ → MvPolynomial σ K) (hφ : ∀ x ∈ S, pmap φ x ∈ zcl T) {s v : σ → K}
    (hv : IsTan S s v) : IsTan T (pmap φ s) fun j => dir s v (φ j) := fun P hP => by
  have := hv (aeval φ P) fun x hx => by rw [Geo'.ev_aeval]; exact hφ x hx P hP
  unfold dir at this
  rw [dd_aeval] at this
  have e : (eval s).comp (aeval φ).toRingHom = eval (pmap φ s) :=
    RingHom.ext fun Q => Geo'.ev_aeval s φ Q
  rwa [e] at this

/-- At some point of an irreducible set of dimension at least `d` there are `d` tangent
vectors with dual differentials. -/
theorem exists_tan [CharZero K] {S : Set (σ → K)} (hS : Irr S) {d : ℕ} (hd : ¬ DimLt S d) :
    ∃ s ∈ S, ∃ (v : Fin d → σ → K) (f : Fin d → MvPolynomial σ K) (c : K), c ≠ 0 ∧
      (∀ k, IsTan S s (v k)) ∧ ∀ k l, dir s (v k) (f l) = if k = l then c else 0 := by
  classical
  unfold DimLt at hd
  push Not at hd
  obtain ⟨f, hf⟩ := hd
  have := Geo'.isPrime_VI_of_irr hS
  let I := Geo'.VanishingIdealOfSet S
  let A := MvPolynomial σ K ⧸ I
  let F := FractionRing A
  let q : MvPolynomial σ K →ₐ[K] F := (IsScalarTower.toAlgHom K A F).comp (Ideal.Quotient.mkₐ K I)
  have hq : ∀ P, q P = 0 ↔ Van S P := fun P => by
    change algebraMap A F (Ideal.Quotient.mk I P) = 0 ↔ _
    rw [map_eq_zero_iff _ (IsFractionRing.injective A F), Ideal.Quotient.eq_zero_iff_mem]
    rfl
  have hqa : ∀ P, aeval (fun i => q (X i)) P = q P := fun P => by
    have : aeval (fun i => q (X i)) = q := MvPolynomial.algHom_ext fun i => aeval_X _ i
    rw [this]
  have hind : AlgebraicIndependent K fun i => q (f i) := by
    have h0 : AlgebraicIndependent K fun i => Ideal.Quotient.mkₐ K I (f i) := by
      by_contra h
      obtain ⟨Q, hQ, H⟩ := (Geo'.indep_iff S f).2 h
      obtain ⟨s, hs, hne⟩ := hf Q hQ
      exact hne (H s hs)
    exact h0.map' (f := IsScalarTower.toAlgHom K A F) (IsFractionRing.injective A F)
  choose D hD using fun k : Fin d =>
    exists_der hind fun l => if k = l then (1 : F) else 0
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors A)
    fun ki : Fin d × σ => D ki.1 (q (X ki.2))
  choose a ha using hb
  choose u hu using fun ki => Ideal.Quotient.mk_surjective (a ki)
  obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (b : A)
  have hqc : q c = algebraMap A F b := by
    change algebraMap A F (Ideal.Quotient.mk I c) = _; rw [hc]
  have hqu : ∀ k i, q (u (k, i)) = q c * D k (q (X i)) := fun k i => by
    change algebraMap A F (Ideal.Quotient.mk I (u (k, i))) = _
    rw [hu, ha, hqc, Algebra.smul_def]
  have hkey : ∀ k P, q (dd (RingHom.id _) (fun i => u (k, i)) P) = q c * D k (q P) := fun k P => by
    rw [← hqa P, dd_derivation, ← dd_smul]
    have := dd_map (RingHom.id _) (fun i => u (k, i)) q.toRingHom P
    refine this.trans ?_
    have e : (aeval fun i => q (X i)).toRingHom = q.toRingHom := RingHom.ext hqa
    rw [e]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hqu]
    rfl
  have hc0 : ¬ Van S c := fun h => nonZeroDivisors.coe_ne_zero b
    ((map_eq_zero_iff _ (IsFractionRing.injective A F)).1 (hqc ▸ (hq c).2 h))
  unfold Van at hc0
  push Not at hc0
  obtain ⟨s, hs, hcs⟩ := hc0
  have hdir' : ∀ k P, dir s (fun i => eval s (u (k, i))) P =
      eval s (dd (RingHom.id _) (fun i => u (k, i)) P) := fun k P =>
    (dd_map (RingHom.id _) (fun i => u (k, i)) (eval s) P).symm
  refine ⟨s, hs, fun k i => eval s (u (k, i)), f, eval s c, hcs, fun k P hP => ?_, fun k l => ?_⟩
  · rw [hdir']
    exact (hq _).1 (by rw [hkey, (hq P).2 hP, map_zero, mul_zero]) s hs
  · rw [hdir']
    split_ifs with h
    · have := (hq (dd (RingHom.id _) (fun i => u (k, i)) (f l) - c)).1
        (by rw [map_sub, hkey, hD, if_pos h, mul_one, sub_self]) s hs
      rwa [map_sub, sub_eq_zero] at this
    · exact (hq _).1 (by rw [hkey, hD, if_neg h, mul_zero]) s hs

/-- If no tangent space has `d` independent vectors, the dimension is less than `d`. -/
theorem dimLt_of_tan [CharZero K] {S : Set (σ → K)} {d : ℕ}
    (h : ∀ s ∈ S, ∀ v : Fin d → σ → K, (∀ k, IsTan S s (v k)) → ¬ LinearIndependent K v) :
    DimLt S d := by
  classical
  refine Geo'.dim_of_irr fun T hT hI => ?_
  by_contra hd
  obtain ⟨s, hs, v, f, c, hc, hv, hf⟩ := exists_tan hI hd
  refine h s (hT hs) v (fun k => (hv k).mono hT) (Fintype.linearIndependent_iff.2 fun g hg l => ?_)
  have : ∑ k, g k * dir s (v k) (f l) = dir s (∑ k, g k • v k) (f l) := by
    simp only [dir, dd, Finset.mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  simp only [hf, hg] at this
  simpa [dir, dd, hc] using this

end Upper

end

end ProductTheory
