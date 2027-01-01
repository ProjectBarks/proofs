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

public import Mathlib

/-!
# The congruence subgroup property for definite ternary special unitary groups over `ℚ`

Let `K` be an imaginary quadratic field with nontrivial automorphism `σ`, let `(W, h)` be a
definite hermitian space of dimension 3 over `K` with respect to `σ`, and let `G = SU(W, h)`
be the algebraic `ℚ`-group of `K`-linear isometries of determinant 1. For a finite set `S` of
places of `ℚ` containing the archimedean place and at least one prime `p` that splits in `K`,
the congruence kernel `C^S(G)` is trivial. In particular, for every `𝓞 K`-lattice `L` in `W`
and `Γ = {g ∈ G(ℚ) | g L[1/p] = L[1/p]}`, every finite-index subgroup of `Γ` contains
`{g ∈ Γ | (g - 1) L[1/p] ⊆ n L[1/p]}` for some integer `n ≥ 1` prime to `p`.

J.-P. Serre conjectured in 1970 that the congruence kernel of a simply connected simple group
is finite when the sum of the relative ranks at the places of `S` is at least two and the group
is isotropic at every finite place of `S`. For anisotropic special unitary groups of hermitian
forms over a quadratic extension this was proved in 1989 by A. S. Rapinchuk and G. Tomanov in
dimension at least four. G. Prasad and A. S. Rapinchuk record that centrality of the kernel is
not known for most anisotropic outer forms of type `A_n`.

*References:*
- J.-P. Serre, *Le problème des groupes de congruence pour SL₂*, Ann. of Math. 92 (1970),
  489–527. [JSTOR](https://www.jstor.org/stable/1970630)
- G. Prasad and A. S. Rapinchuk, *Developments on the congruence subgroup problem after the work
  of Bass, Milnor and Serre*, §5.1. [arXiv:0809.1622](https://arxiv.org/abs/0809.1622)
- V. Platonov and A. Rapinchuk, *Algebraic Groups and Number Theory*, Academic Press (1994),
  Theorem 9.23.

In Lean, `S` denotes the finite part of the set of places; the archimedean place always
belongs to it. The space `W` is `K³` and `h` is given by its Gram matrix `J`; every
hermitian space of dimension 3 over `K` has this form after a choice of basis.
-/

@[expose] public section

open NumberField IsDedekindDomain TensorProduct
open scoped RestrictedProduct Matrix

namespace TernaryKernel

noncomputable section

/-! ## Places and adeles -/

/-- The finite places of `ℚ`. -/
abbrev Place : Type := HeightOneSpectrum (𝓞 ℚ)

/-- The prime number generating the place `v`. -/
abbrev Place.prime (v : Place) : ℕ := Rat.HeightOneSpectrum.natGenerator v

/-- The completion `ℚ_v`. -/
abbrev Kv (v : Place) : Type := v.adicCompletion ℚ

/-- The finite places outside `S`. -/
abbrev Out (S : Finset Place) : Type := {v : Place // v ∉ S}

/-- `A_S`, the ring of adeles of `ℚ` outside `S` (and outside the archimedean place). -/
def Adeles (S : Finset Place) : Type :=
  Πʳ v : Out S, [Kv v.1, v.1.adicCompletionIntegers ℚ]

namespace Adeles

variable {S : Finset Place}

instance : CommRing (Adeles S) :=
  inferInstanceAs <| CommRing <| Πʳ v : Out S, [Kv v.1, v.1.adicCompletionIntegers ℚ]

instance : TopologicalSpace (Adeles S) :=
  inferInstanceAs <| TopologicalSpace <| Πʳ v : Out S, [Kv v.1, v.1.adicCompletionIntegers ℚ]

instance : IsTopologicalRing (Adeles S) :=
  haveI : Fact (∀ v : Out S, IsOpen (v.1.adicCompletionIntegers ℚ : Set (Kv v.1))) :=
    ⟨fun _ ↦ Valued.isOpen_valuationSubring _⟩
  RestrictedProduct.isTopologicalRing (fun v : Out S ↦ Kv v.1)

/-- Restriction of finite adeles to the places outside `S`. -/
def restrict : FiniteAdeleRing (𝓞 ℚ) ℚ →+* Adeles S :=
  RestrictedProduct.mapAlongRingHom (fun v : Place ↦ Kv v) (fun v : Out S ↦ Kv v.1)
    (B₁ := fun v : Place ↦ v.adicCompletionIntegers ℚ)
    (B₂ := fun v : Out S ↦ v.1.adicCompletionIntegers ℚ)
    Subtype.val Subtype.val_injective.tendsto_cofinite (fun _ ↦ RingHom.id _)
    (Filter.Eventually.of_forall fun _ _ h ↦ h)

instance : Algebra ℚ (Adeles S) :=
  ((restrict (S := S)).comp (algebraMap ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ))).toAlgebra

end Adeles

/-! ## Hermitian forms and `SU(W, h)` -/

/-- `3 × 3` matrices. -/
abbrev Mat (R : Type) : Type := Matrix (Fin 3) (Fin 3) R

/-- The group of matrices `g` of determinant 1 with `gᵀ J τ(g) = J`, that is, the isometries
of determinant 1 of the form `(x, y) ↦ xᵀ J τ(y)`. -/
def SU {R : Type} [CommRing R] (τ : R →+* R) (J : Mat R) :
    Subgroup (Matrix.SpecialLinearGroup (Fin 3) R) where
  carrier := {g | (g : Mat R)ᵀ * J * (g : Mat R).map τ = J}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh
    simp only [Set.mem_ofPred_eq, Matrix.SpecialLinearGroup.coe_mul, Matrix.transpose_mul,
      Matrix.map_mul] at *
    calc (h : Mat R)ᵀ * (g : Mat R)ᵀ * J * ((g : Mat R).map τ * (h : Mat R).map τ)
        = (h : Mat R)ᵀ * ((g : Mat R)ᵀ * J * (g : Mat R).map τ) * (h : Mat R).map τ := by
          simp only [Matrix.mul_assoc]
      _ = J := by rw [hg, hh]
  inv_mem' := by
    intro g hg
    simp only [Set.mem_ofPred_eq] at *
    have h1 : (g : Mat R) * ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 3) R) : Mat R) = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel]; rfl
    generalize ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 3) R) : Mat R) = k at *
    calc kᵀ * J * k.map τ = kᵀ * ((g : Mat R)ᵀ * J * (g : Mat R).map τ) * k.map τ := by rw [hg]
      _ = ((g : Mat R) * k)ᵀ * J * ((g : Mat R) * k).map τ := by
          simp only [Matrix.transpose_mul, Matrix.map_mul, Matrix.mul_assoc]
      _ = J := by rw [h1]; simp

variable {K : Type} [Field K] [NumberField K]

/-- `K` is an imaginary quadratic field. -/
def IsImagQuad (K : Type) [Field K] [NumberField K] : Prop :=
  Module.finrank ℚ K = 2 ∧ IsTotallyComplex K

/-- `σ` is the nontrivial automorphism of `K/ℚ`. -/
def IsConj (σ : K ≃ₐ[ℚ] K) : Prop := σ ≠ AlgEquiv.refl

/-- The prime `v` splits in `K`: `K` embeds in `ℚ_v`. For a quadratic field this means
`ℚ_v ⊗ K ≅ ℚ_v × ℚ_v`. -/
def Splits (K : Type) [Field K] (v : Place) : Prop := Nonempty (K →+* Kv v)

/-- The hermitian form `h(x, y) = xᵀ J σ(y)`, linear in the first variable. -/
def herm (σ : K ≃ₐ[ℚ] K) (J : Mat K) (x y : Fin 3 → K) : K := x ⬝ᵥ (J *ᵥ fun i ↦ σ (y i))

/-- `J` is the Gram matrix of a definite hermitian form on `K³`: `h(y, x) = σ(h(x, y))`, and
the rational numbers `h(x, x)` for `x ≠ 0` are all positive or all negative. -/
def IsDefinite (σ : K ≃ₐ[ℚ] K) (J : Mat K) : Prop :=
  (∀ i j, J j i = σ (J i j)) ∧
    ((∀ x : Fin 3 → K, x ≠ 0 → ∃ r : ℚ, 0 < r ∧ herm σ J x x = r) ∨
      ∀ x : Fin 3 → K, x ≠ 0 → ∃ r : ℚ, r < 0 ∧ herm σ J x x = r)

/-- `G(ℚ) = SU(W, h)`. -/
abbrev G (σ : K ≃ₐ[ℚ] K) (J : Mat K) : Subgroup (Matrix.SpecialLinearGroup (Fin 3) K) :=
  SU (σ : K →+* K) J

/-- The underlying matrix. -/
abbrev val {σ : K ≃ₐ[ℚ] K} {J : Mat K} (g : G σ J) : Mat K :=
  ((g : Matrix.SpecialLinearGroup (Fin 3) K) : Mat K)

/-! ## Lattices and `S`-arithmetic groups -/

/-- An `𝓞 K`-lattice in `W = K³`: a finitely generated `𝓞 K`-submodule spanning `W` over `K`. -/
structure IsLattice (L : Submodule (𝓞 K) (Fin 3 → K)) : Prop where
  fg : L.FG
  span : Submodule.span K (L : Set (Fin 3 → K)) = ⊤

/-- `m ≠ 0` and every prime divisor of `m` lies in `S`. -/
def SuppIn (S : Finset Place) (m : ℕ) : Prop :=
  m ≠ 0 ∧ ∀ v : Place, v.prime ∣ m → v ∈ S

/-- `x ∈ L_S = L ⊗ ℤ_S`. For `S = {p}` this is `L[1/p]`. -/
def InLS (L : Submodule (𝓞 K) (Fin 3 → K)) (S : Finset Place) (x : Fin 3 → K) : Prop :=
  ∃ m : ℕ, SuppIn S m ∧ (m : ℤ) • x ∈ L

variable (σ : K ≃ₐ[ℚ] K) (J : Mat K) (L : Submodule (𝓞 K) (Fin 3 → K)) (S : Finset Place)

/-- The `S`-arithmetic group `Γ_S = {g ∈ G(ℚ) | g L_S = L_S}`. -/
def arith : Subgroup (G σ J) where
  carrier := {g | ∀ x, InLS L S x → InLS L S (val g *ᵥ x) ∧ InLS L S (val g⁻¹ *ᵥ x)}
  one_mem' := fun x hx ↦ by simpa [val] using hx
  mul_mem' := by
    intro g h hg hh x hx
    refine ⟨?_, ?_⟩
    · have := (hg _ (hh x hx).1).1
      rwa [Matrix.mulVec_mulVec] at this
    · have := (hh _ (hg x hx).2).2
      rwa [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, ← Subgroup.coe_mul,
        ← mul_inv_rev] at this
  inv_mem' := fun hg x hx ↦ ⟨(hg x hx).2, by rw [inv_inv]; exact (hg x hx).1⟩

/-! ## The adelic group `G(A_S)` -/

variable (K) in
/-- `A_S ⊗ K`. -/
abbrev KA (S : Finset Place) : Type := Adeles S ⊗[ℚ] K

instance (S : Finset Place) : TopologicalSpace (KA K S) := moduleTopology (Adeles S) (KA K S)

instance (S : Finset Place) : IsModuleTopology (Adeles S) (KA K S) := ⟨rfl⟩

instance (S : Finset Place) : IsTopologicalRing (KA K S) :=
  IsModuleTopology.isTopologicalRing (Adeles S) (KA K S)

/-- The inclusion `K → A_S ⊗ K`. -/
def incl : K →+* KA K S :=
  (Algebra.TensorProduct.includeRight : K →ₐ[ℚ] KA K S).toRingHom

/-- The automorphism `id ⊗ σ` of `A_S ⊗ K`. -/
def conjA : KA K S →+* KA K S :=
  (Algebra.TensorProduct.map (AlgHom.id ℚ (Adeles S)) (σ : K →ₐ[ℚ] K)).toRingHom

/-- `G(A_S)`, the group of matrices of determinant 1 over `A_S ⊗ K` preserving `h`. -/
abbrev GA : Subgroup (Matrix.SpecialLinearGroup (Fin 3) (KA K S)) :=
  SU (conjA σ S) (J.map (incl S))

/-- The diagonal embedding `G(ℚ) → G(A_S)`. -/
def toGA : G σ J →* GA σ J S :=
  ((Matrix.SpecialLinearGroup.map (incl S)).comp (G σ J).subtype).codRestrict _ fun g ↦ by
    have h : (val g)ᵀ * J * (val g).map (σ : K →+* K) = J := g.2
    change ((val g).map (incl S))ᵀ * J.map (incl S) *
      ((val g).map (incl S)).map (conjA σ S) = J.map (incl S)
    have e : ((val g).map (incl S)).map (conjA σ S) =
        ((val g).map (σ : K →+* K)).map (incl S) := by
      ext i j; rfl
    rw [e, ← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, h]

/-! ## The `S`-arithmetic completion -/

/-- The disjoint union of the coset spaces `G ⧸ H`, over the finite-index subgroups `H`
of `Γ`. -/
structure Cosets {Γ₀ : Type} [Group Γ₀] (Γ : Subgroup Γ₀) : Type where
  H : {H : Subgroup Γ // H.FiniteIndex}
  c : Γ₀ ⧸ H.1.map Γ.subtype

namespace Cosets

variable {Γ₀ : Type} [Group Γ₀] {Γ : Subgroup Γ₀}

instance : TopologicalSpace (Cosets Γ) := ⊥
instance : DiscreteTopology (Cosets Γ) := ⟨rfl⟩

instance : MulAction Γ₀ (Cosets Γ) where
  smul g x := ⟨x.H, g • x.c⟩
  one_smul x := congrArg (Cosets.mk x.H) (one_smul _ _)
  mul_smul g h x := congrArg (Cosets.mk x.H) (mul_smul g h _)

/-- Permutations of the cosets, with the topology of pointwise convergence. -/
abbrev Perm (Γ : Subgroup Γ₀) : Type := Equiv.Perm (Cosets Γ)

/-- A permutation and its inverse as functions. -/
def Perm.fn (σ : Perm Γ) : (Cosets Γ → Cosets Γ) × (Cosets Γ → Cosets Γ) := (⇑σ, ⇑σ⁻¹)

instance : TopologicalSpace (Perm Γ) := TopologicalSpace.induced Perm.fn inferInstance

theorem Perm.continuous_iff {X : Type} [TopologicalSpace X] {f : X → Perm Γ} :
    Continuous f ↔ ∀ a, Continuous fun x ↦ (Perm.fn (f x)).1 a := by
  have h0 : Continuous (Perm.fn (Γ := Γ)) := continuous_induced_dom
  constructor
  · exact fun h a ↦ (continuous_apply a).comp (h0.comp h).fst
  · intro h
    refine continuous_induced_rng.2 ((continuous_pi h).prodMk (continuous_pi fun a ↦ ?_))
    refine continuous_discrete_rng.2 fun b ↦ ?_
    convert (isOpen_discrete ({a} : Set (Cosets Γ))).preimage (h b) using 1
    ext x
    exact ((f x).symm_apply_eq).trans eq_comm

instance : IsTopologicalGroup (Perm Γ) where
  continuous_mul := Perm.continuous_iff.2 fun a ↦ by
    have he : Continuous fun p : Perm Γ × Cosets Γ ↦ (Perm.fn p.1).1 p.2 :=
      continuous_prod_of_discrete_right.2 fun b ↦ Perm.continuous_iff.1 continuous_id b
    exact he.comp (continuous_fst.prodMk ((Perm.continuous_iff.1 continuous_id a).comp
      continuous_snd) : Continuous fun x : Perm Γ × Perm Γ ↦ (x.1, x.2 a))
  continuous_inv := Perm.continuous_iff.2 fun a ↦
    (continuous_apply a).comp (continuous_induced_dom (f := Perm.fn (Γ := Γ))).snd

/-- The action of `G` on the cosets by left multiplication. -/
def act (Γ : Subgroup Γ₀) : Γ₀ →* Perm Γ := MulAction.toPermHom Γ₀ (Cosets Γ)

end Cosets

/-- The diagonal map `G(ℚ) → G(A_S) × Perm(cosets)`. -/
def diag : G σ J →* GA σ J S × Cosets.Perm (arith σ J L S) :=
  (toGA σ J S).prod (Cosets.act (arith σ J L S))

/-- `Ghat`, the `S`-arithmetic completion of `G(ℚ)`: the completion of `G(ℚ)` for the
topology in which the finite-index subgroups of `Γ_S` form a basis of neighbourhoods of `1`.
It is realized as the closure of the diagonal image of `G(ℚ)` in `G(A_S) × Perm(cosets)`.
The topology induced on `G(ℚ)` has as a basis the stabilizers of cosets `g H`, which are the
conjugates of finite-index subgroups `H` of `Γ_S`, together with the congruence subgroups,
which have finite index in `Γ_S`. -/
def Ghat : Subgroup (GA σ J S × Cosets.Perm (arith σ J L S)) :=
  (diag σ J L S).range.topologicalClosure

/-- The natural map `θ : Ghat → G(A_S)`. -/
def theta : Ghat σ J L S →* GA σ J S := (MonoidHom.fst _ _).comp (Ghat σ J L S).subtype

/-- The congruence kernel `C^S(G) = ker θ`. -/
abbrev kernel : Subgroup (Ghat σ J L S) := (theta σ J L S).ker

/-- In the topology that `Ghat` induces on `G(ℚ)`, the finite-index subgroups of `Γ_S` form a
basis of neighbourhoods of `1`. -/
def InducesArithmeticTopology : Prop :=
  ∀ U : Set (G σ J), U ∈ Filter.comap (diag σ J L S) (nhds 1) ↔
    ∃ H : Subgroup (arith σ J L S), H.FiniteIndex ∧
      ((↑) '' (H : Set (arith σ J L S)) : Set (G σ J)) ⊆ U

/-! ## The statement -/

/-- The finite-index form for `S = {∞, p}`: with `Γ = {g ∈ G(ℚ) | g L[1/p] = L[1/p]}`, every
finite-index subgroup of `Γ` contains `{g ∈ Γ | (g - 1) L[1/p] ⊆ n L[1/p]}` for some integer
`n ≥ 1` prime to `p`. -/
def CongruenceSubgroupProperty (p : Place) : Prop :=
  ∀ H : Subgroup (arith σ J L {p}), H.FiniteIndex →
    ∃ n : ℕ, 1 ≤ n ∧ Nat.Coprime n p.prime ∧ ∀ g : arith σ J L {p},
      (∀ x, InLS L {p} x → ∃ y, InLS L {p} y ∧ (val (g : G σ J) - 1) *ᵥ x = (n : ℤ) • y) →
        g ∈ H

end

/-- For every imaginary quadratic field `K`, every definite hermitian form of dimension 3 over
`K` and every finite set `S` of places containing the archimedean place and at least one prime
that splits in `K`, the natural map `Ghat → G(A_S)` is surjective and its kernel `C^S(G)` is
trivial, whatever `𝓞 K`-lattice `L` is used to define the `S`-arithmetic group. In particular
the stabilizer of `L[1/p]` has the congruence subgroup property for every prime `p` splitting
in `K`. Such data exist.

This settles Serre's conjecture (Ann. of Math. 92 (1970)) for these groups and these sets `S`. -/
theorem congruence_subgroup_property :
    (∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K ≃ₐ[ℚ] K) (J : Mat K)
      (L : Submodule (𝓞 K) (Fin 3 → K)) (p : Place),
      IsImagQuad K ∧ IsConj σ ∧ IsDefinite σ J ∧ IsLattice L ∧ Splits K p) ∧
    ∀ (K : Type) [Field K] [NumberField K], IsImagQuad K →
      (∃ σ : K ≃ₐ[ℚ] K, IsConj σ) ∧ (∃ L : Submodule (𝓞 K) (Fin 3 → K), IsLattice L) ∧
      ∀ σ : K ≃ₐ[ℚ] K, IsConj σ → ∀ J : Mat K, IsDefinite σ J →
      ∀ L : Submodule (𝓞 K) (Fin 3 → K), IsLattice L →
        (∀ S : Finset Place, (∃ p ∈ S, Splits K p) →
          InducesArithmeticTopology σ J L S ∧
            Function.Surjective (theta σ J L S) ∧ kernel σ J L S = ⊥) ∧
        ∀ p : Place, Splits K p → CongruenceSubgroupProperty σ J L p :=
  sorry

end TernaryKernel
