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

public import Mathlib.Algebra.Central.Defs
public import Mathlib.Algebra.Quaternion
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
public import Mathlib.Tactic
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Topology.Algebra.PontryaginDual

/-!
# The congruence kernel of `SL₁(D)` for division algebras `D` of degree 6 over `ℚ` with
`ℝ ⊗ D ≅ M₃(ℍ)`

Let `D` be a central division algebra of degree 6 over `ℚ` (dimension 36) such that
`ℝ ⊗ D` is the algebra of `3 × 3` matrices over Hamilton's quaternions, and let `G = SL₁(D)`
be the group of its elements of reduced norm one. For a finite set `S` of places of `ℚ`
containing the real place and no prime `p` at which `ℚ_p ⊗ D` is a division algebra, the
congruence kernel `C^S(G)` is finite, lies in the center of the `S`-arithmetic completion
`Ghat` and is isomorphic to the Pontryagin dual of the metaplectic kernel `M(S,G)`. It has
order at most 2, and order 1 if `S` contains a prime.

J.-P. Serre conjectured in 1970 that the congruence kernel of a simply connected, absolutely
almost simple group over a global field is finite whenever the sum of the relative ranks at
the places of `S` is at least two. For the group above this sum is at least two, since
`G(ℝ) ≅ SL₃(ℍ)` has real rank two. G. Prasad and A. S. Rapinchuk (2008) recorded that
centrality of the kernel in the higher rank case was not known for any anisotropic inner form
of type `Aₙ`, and N. Avni and C. Meiri (2026) still described `SL₁(D)` as a main unresolved
case.

In Lean, `S` denotes the finite part of the set of places; the real place always belongs
to it. The metaplectic kernel `M(S,G)` is called `Metaplectic`.

*References:*
- J.-P. Serre, *Le problème des groupes de congruence pour SL₂*, Ann. of Math. 92 (1970),
  489–527. [JSTOR](https://www.jstor.org/stable/1970630)
- G. Prasad and A. S. Rapinchuk, *Developments on the congruence subgroup problem after the
  work of Bass, Milnor and Serre*, Section 5.1.
  [arXiv:0809.1622v2](https://arxiv.org/abs/0809.1622v2)
- A. S. Rapinchuk, *The congruence subgroup property for S-arithmetic subgroups of simple
  algebraic groups when S has positive Dirichlet density*, Section 1.
  [arXiv:2603.27472v1](https://arxiv.org/abs/2603.27472v1)
- N. Avni and C. Meiri, *Conjugacy width in higher-rank arithmetic groups*, Proc. ICM 2026,
  vol. 3, 172–186, Section 4.1. [SIAM](https://epubs.siam.org/doi/full/10.1137/25M1804352)
-/

@[expose] public section

open NumberField IsDedekindDomain TensorProduct
open scoped RestrictedProduct Quaternion

namespace DegreeSixKernel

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

/-! ## The reduced norm and `SL₁` -/

variable (D : Type) [DivisionRing D] [Algebra ℚ D]

/-- A splitting of `D`: a `ℚ`-algebra homomorphism from `D` to `n × n` matrices over an
algebraic closure of `ℚ`. For `D` central of degree `n` it induces an isomorphism
`ℚ̄ ⊗ D ≃ Mₙ(ℚ̄)`, and any two splittings are conjugate. -/
abbrev Splitting (n : ℕ) : Type := D →ₐ[ℚ] Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)

variable {D} {n : ℕ}

/-- The base change of a splitting to a commutative `ℚ`-algebra `R`. -/
def Splitting.baseChange (φ : Splitting D n) (R : Type) [CommRing R] [Algebra ℚ R] :
    R ⊗[ℚ] D →ₐ[ℚ] Matrix (Fin n) (Fin n) (R ⊗[ℚ] AlgebraicClosure ℚ) :=
  Algebra.TensorProduct.lift
    ((Matrix.scalarAlgHom (Fin n) ℚ).comp Algebra.TensorProduct.includeLeft)
    ((Algebra.TensorProduct.includeRight.mapMatrix).comp φ)
    fun r d ↦ by
      refine (Matrix.scalar_commute (r ⊗ₜ[ℚ] (1 : AlgebraicClosure ℚ))
        (fun _ ↦ Commute.all _ _) _).trans ?_
      rfl

theorem Splitting.baseChange_tmul (φ : Splitting D n) (R : Type) [CommRing R] [Algebra ℚ R]
    (x : D) : φ.baseChange R (1 ⊗ₜ x) =
      (Algebra.TensorProduct.includeRight :
        AlgebraicClosure ℚ →ₐ[ℚ] R ⊗[ℚ] AlgebraicClosure ℚ).mapMatrix (φ x) :=
  (congrArg (· * (Algebra.TensorProduct.includeRight.mapMatrix (φ x) :
      Matrix (Fin n) (Fin n) (R ⊗[ℚ] AlgebraicClosure ℚ)))
    (map_one ((Matrix.scalarAlgHom (Fin n) ℚ).comp
      (Algebra.TensorProduct.includeLeft :
        R →ₐ[ℚ] R ⊗[ℚ] AlgebraicClosure ℚ)))).trans (one_mul _)

/-- The reduced norm of `x ∈ D`: its determinant under a splitting. -/
def nrd (φ : Splitting D n) : D →* AlgebraicClosure ℚ :=
  Matrix.detMonoidHom.comp φ.toMonoidHom

/-- The reduced norm on `R ⊗ D`. -/
def nrdBase (φ : Splitting D n) (R : Type) [CommRing R] [Algebra ℚ R] :
    R ⊗[ℚ] D →* R ⊗[ℚ] AlgebraicClosure ℚ :=
  Matrix.detMonoidHom.comp (φ.baseChange R).toMonoidHom

/-- `G(ℚ) = SL₁(D)`, the group of elements of reduced norm one. -/
def G (φ : Splitting D n) : Subgroup Dˣ := ((nrd φ).comp (Units.coeHom D)).ker

/-- `G` is anisotropic at the finite place `v`: `ℚ_v ⊗ D` is a division algebra. -/
def Anisotropic (D : Type) [DivisionRing D] [Algebra ℚ D] (v : Place) : Prop :=
  ∀ x : Kv v ⊗[ℚ] D, x ≠ 0 → IsUnit x

/-! ## Orders and arithmetic groups -/

/-- A `ℤ`-order of `D`: a finitely generated subring spanning `D` over `ℚ`. -/
structure IsOrder (O : Submodule ℤ D) : Prop where
  fg : O.FG
  one_mem : (1 : D) ∈ O
  mul_mem : ∀ x ∈ O, ∀ y ∈ O, x * y ∈ O
  span : Submodule.span ℚ (O : Set D) = ⊤

/-- A maximal order of `D`. -/
def IsMaxOrder (O : Submodule ℤ D) : Prop := Maximal IsOrder O

/-- `m ≠ 0` and every prime divisor of `m` lies in `S`. -/
def SuppIn (S : Finset Place) (m : ℕ) : Prop :=
  m ≠ 0 ∧ ∀ v : Place, v.prime ∣ m → v ∈ S

/-- `x ∈ O_S = O ⊗ ℤ_S`. -/
def InOS (O : Submodule ℤ D) (S : Finset Place) (x : D) : Prop :=
  ∃ m : ℕ, SuppIn S m ∧ (m : ℤ) • x ∈ O

/-- The underlying element of `D`. -/
abbrev val {φ : Splitting D n} (g : G φ) : D := ((g : Dˣ) : D)

/-- The `S`-arithmetic group `Γ_S` of elements of `G(ℚ)` lying in `O_S` together with their
inverse. (For an order the second condition follows from the first.) -/
def arith (φ : Splitting D n) {O : Submodule ℤ D} (hO : IsOrder O) (S : Finset Place) :
    Subgroup (G φ) where
  carrier := {g | InOS O S (val g) ∧ InOS O S (val g⁻¹)}
  one_mem' := by
    have h : InOS O S (1 : D) := ⟨1, ⟨one_ne_zero, fun v hv ↦
      absurd (Nat.dvd_one.1 hv) (Rat.HeightOneSpectrum.prime_natGenerator v).ne_one⟩,
      by simpa using hO.one_mem⟩
    exact ⟨h, by rw [inv_one]; exact h⟩
  mul_mem' := by
    have key : ∀ {x y : D}, InOS O S x → InOS O S y → InOS O S (x * y) := by
      rintro x y ⟨m, hm, hx⟩ ⟨l, hl, hy⟩
      refine ⟨m * l, ⟨mul_ne_zero hm.1 hl.1, fun v hv ↦ ?_⟩, ?_⟩
      · exact ((Rat.HeightOneSpectrum.prime_natGenerator v).dvd_mul.1 hv).elim (hm.2 v) (hl.2 v)
      · have := hO.mul_mem _ hx _ hy
        rwa [smul_mul_smul_comm, ← Nat.cast_mul] at this
    rintro g h ⟨hg, hg'⟩ ⟨hh, hh'⟩
    exact ⟨key hg hh, by rw [mul_inv_rev]; exact key hh' hg'⟩
  inv_mem' := fun ⟨hg, hg'⟩ ↦ ⟨hg', by rwa [inv_inv]⟩

/-! ## The adelic group `G(A_S)` -/

/-- `A_S ⊗ D`. -/
abbrev DA (D : Type) [DivisionRing D] [Algebra ℚ D] (S : Finset Place) : Type :=
  Adeles S ⊗[ℚ] D

instance (S : Finset Place) : TopologicalSpace (DA D S) := moduleTopology (Adeles S) (DA D S)

instance (S : Finset Place) : IsModuleTopology (Adeles S) (DA D S) := ⟨rfl⟩

instance [FiniteDimensional ℚ D] (S : Finset Place) : IsTopologicalRing (DA D S) :=
  IsModuleTopology.isTopologicalRing (Adeles S) (DA D S)

/-- `G(A_S)`, the group of elements of reduced norm one in `A_S ⊗ D`. -/
def GA (φ : Splitting D n) (S : Finset Place) : Subgroup (DA D S)ˣ :=
  ((nrdBase φ (Adeles S)).comp (Units.coeHom _)).ker

/-- The diagonal embedding `G(ℚ) → G(A_S)`. -/
def toGA (φ : Splitting D n) (S : Finset Place) : G φ →* GA φ S :=
  ((Units.map (Algebra.TensorProduct.includeRight :
      D →ₐ[ℚ] DA D S).toMonoidHom).comp (G φ).subtype).codRestrict _ fun g ↦ by
    have h : (φ (val g) : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)).det = 1 := g.2
    change ((φ.baseChange (Adeles S)) (1 ⊗ₜ val g)).det = 1
    rw [Splitting.baseChange_tmul, ← AlgHom.map_det, h, map_one]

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

variable [FiniteDimensional ℚ D] {φ : Splitting D n} {O : Submodule ℤ D} (hO : IsOrder O)
  (S : Finset Place)

variable (φ) in
/-- The diagonal map `G(ℚ) → G(A_S) × Perm(cosets)`. -/
def diag : G φ →* GA φ S × Cosets.Perm (arith φ hO S) :=
  (toGA φ S).prod (Cosets.act (arith φ hO S))

variable (φ) in
/-- `Ghat`, the `S`-arithmetic completion of `G(ℚ)`: the completion of `G(ℚ)` for the
topology in which the finite-index subgroups of `Γ_S` form a basis of neighbourhoods of `1`.
It is realized as the closure of the diagonal image of `G(ℚ)` in `G(A_S) × Perm(cosets)`.
The topology induced on `G(ℚ)` has as a basis the stabilizers of cosets `g H`, which are the
conjugates of finite-index subgroups `H` of `Γ_S`, together with the congruence subgroups,
which have finite index in `Γ_S`. -/
def Ghat : Subgroup (GA φ S × Cosets.Perm (arith φ hO S)) :=
  (diag φ hO S).range.topologicalClosure

variable (φ) in
/-- The natural map `θ : Ghat → G(A_S)`. -/
def theta : Ghat φ hO S →* GA φ S := (MonoidHom.fst _ _).comp (Ghat φ hO S).subtype

variable (φ) in
/-- The congruence kernel `C^S(G) = ker θ`. -/
abbrev kernel : Subgroup (Ghat φ hO S) := (theta φ hO S).ker

variable (φ) in
/-- In the topology that `Ghat` induces on `G(ℚ)`, the finite-index subgroups of `Γ_S` form a
basis of neighbourhoods of `1`. -/
def InducesArithmeticTopology : Prop :=
  ∀ U : Set (G φ), U ∈ Filter.comap (diag φ hO S) (nhds 1) ↔
    ∃ H : Subgroup (arith φ hO S), H.FiniteIndex ∧ ((↑) '' (H : Set (arith φ hO S)) : Set (G φ)) ⊆ U

/-! ## The metaplectic kernel -/

namespace Cohomology

/-- The group `ℝ/ℤ`. -/
abbrev I : Type := UnitAddCircle

variable (A : Type) [Group A] [TopologicalSpace A]

/-- Continuous `2`-cocycles on `A` with values in `ℝ/ℤ`, for the trivial action. -/
def cocycles : AddSubgroup (A × A → I) where
  carrier := {f | Continuous f ∧
    ∀ g h j : A, f (g * h, j) + f (g, h) = f (h, j) + f (g, h * j)}
  zero_mem' := ⟨continuous_const, fun _ _ _ ↦ rfl⟩
  add_mem' := fun {f f'} hf hf' ↦ ⟨hf.1.add hf'.1, fun g h j ↦ by
    simp only [Pi.add_apply]
    rw [add_add_add_comm, hf.2 g h j, hf'.2 g h j, add_add_add_comm]⟩
  neg_mem' := fun {f} hf ↦ ⟨hf.1.neg, fun g h j ↦ by
    simp only [Pi.neg_apply]
    rw [← neg_add, hf.2 g h j, neg_add]⟩

variable {A}

/-- The coboundary `(g, h) ↦ b g + b h - b (g h)` of a `1`-cochain `b`. -/
def coboundary (b : A → I) : A × A → I := fun p ↦ b p.1 + b p.2 - b (p.1 * p.2)

variable (A) in
/-- The continuous `2`-coboundaries. -/
def coboundaries : AddSubgroup (cocycles A) where
  carrier := {f | ∃ b : A → I, Continuous b ∧ f.1 = coboundary b}
  zero_mem' := ⟨0, continuous_const, by funext p; simp [coboundary]⟩
  add_mem' := by
    rintro f f' ⟨b, hb, e⟩ ⟨b', hb', e'⟩
    refine ⟨b + b', hb.add hb', ?_⟩
    rw [AddSubgroup.coe_add, e, e']
    funext p
    simp only [coboundary, Pi.add_apply]
    rw [add_add_add_comm, add_sub_add_comm]
  neg_mem' := by
    rintro f ⟨b, hb, e⟩
    refine ⟨-b, hb.neg, ?_⟩
    rw [AddSubgroup.coe_neg, e]
    funext p
    simp only [coboundary, Pi.neg_apply]
    rw [sub_neg_eq_add, ← neg_add, neg_sub, sub_eq_add_neg, add_comm]

variable (A) in
/-- `H²(A, ℝ/ℤ)` computed with continuous cochains. When `A` is discrete this is abstract
cohomology. -/
abbrev H2 : Type := cocycles A ⧸ coboundaries A

variable {B : Type} [Group B] [TopologicalSpace B]

/-- Restriction of cocycles along a continuous homomorphism. -/
def restrictCocycles (ι : B →* A) (hι : Continuous ι) : cocycles A →+ cocycles B where
  toFun f := ⟨fun p ↦ f.1 (ι p.1, ι p.2),
    f.2.1.comp ((hι.comp continuous_fst).prodMk (hι.comp continuous_snd)),
    fun g h j ↦ by simpa only [map_mul] using f.2.2 (ι g) (ι h) (ι j)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The restriction map `H²(A, ℝ/ℤ) → H²(B, ℝ/ℤ)`. -/
def restrict (ι : B →* A) (hι : Continuous ι) : H2 A →+ H2 B :=
  QuotientAddGroup.map _ _ (restrictCocycles ι hι) <| by
    rintro f ⟨b, hb, e⟩
    refine ⟨b ∘ ι, hb.comp hι, ?_⟩
    funext p
    change f.1 (ι p.1, ι p.2) = _
    rw [e]
    simp [coboundary]

/-- A group regarded with the discrete topology. -/
def Discrete (B : Type) : Type := B

instance (B : Type) [Group B] : Group (Discrete B) := inferInstanceAs (Group B)
instance (B : Type) : TopologicalSpace (Discrete B) := ⊥
instance (B : Type) : DiscreteTopology (Discrete B) := ⟨rfl⟩

end Cohomology

variable (φ) in
/-- The metaplectic kernel `M(S,G)`: the kernel of the restriction map
`H²(G(A_S), ℝ/ℤ) → H²(G(ℚ), ℝ/ℤ)`, with continuous cohomology on the left and abstract
cohomology on the right. -/
abbrev Metaplectic : AddSubgroup (Cohomology.H2 (GA φ S)) :=
  (Cohomology.restrict (B := Cohomology.Discrete (G φ)) (toGA φ S)
    continuous_of_discreteTopology).ker

/-- `M(S,G)` carries the discrete topology. -/
instance : TopologicalSpace (Multiplicative (Metaplectic φ S)) := ⊥

instance : DiscreteTopology (Multiplicative (Metaplectic φ S)) := ⟨rfl⟩

/-! ## The statement -/

variable (D) in
/-- `ℝ ⊗ D` is the algebra `M₃(ℍ)` of `3 × 3` matrices over Hamilton's quaternions. -/
def Quaternionic : Prop := Nonempty (ℝ ⊗[ℚ] D ≃ₐ[ℝ] Matrix (Fin 3) (Fin 3) ℍ[ℝ])

variable (φ) in
/-- The conclusions of the theorem for one set `S`. -/
def Conclusion : Prop :=
  InducesArithmeticTopology φ hO S ∧
  Function.Surjective (theta φ hO S) ∧
  Finite (kernel φ hO S) ∧
  kernel φ hO S ≤ Subgroup.center (Ghat φ hO S) ∧
  Nonempty (kernel φ hO S ≃ₜ* PontryaginDual (Multiplicative (Metaplectic φ S))) ∧
  Nat.card (kernel φ hO S) ≤ 2 ∧
  (S.Nonempty → Nat.card (kernel φ hO S) = 1)

end

/-- **Finiteness and centrality of the congruence kernel of `SL₁(D)`.** For every central
division algebra `D` of degree 6 over `ℚ` with `ℝ ⊗ D ≅ M₃(ℍ)` and every finite set `S` of
places of `ℚ` containing the real place and no prime at which `ℚ_p ⊗ D` is a division
algebra, the congruence kernel `C^S(G)` of `G = SL₁(D)` is finite, lies in the center of
`Ghat` and is isomorphic to the Pontryagin dual of the metaplectic kernel `M(S,G)`; it has
order at most 2, and order 1 if `S` contains a prime. Some such algebra `D` exists.

This confirms Serre's conjecture (Ann. of Math. 92 (1970), 489–527) for these groups, a case
of the open problem for anisotropic inner forms of type `Aₙ` described by Prasad and
Rapinchuk (arXiv:0809.1622, Section 5.1). -/
theorem finite_congruence_kernel :
    (∃ (D : Type) (_ : DivisionRing D) (_ : Algebra ℚ D),
      Algebra.IsCentral ℚ D ∧ Module.finrank ℚ D = 6 ^ 2 ∧ Quaternionic D) ∧
    ∀ (D : Type) [DivisionRing D] [Algebra ℚ D] [Algebra.IsCentral ℚ D]
      [FiniteDimensional ℚ D], Module.finrank ℚ D = 6 ^ 2 → Quaternionic D →
      Nonempty (Splitting D 6) ∧ (∃ O : Submodule ℤ D, IsMaxOrder O) ∧
      ∀ (φ : Splitting D 6) (O : Submodule ℤ D) (hO : IsMaxOrder O)
        (S : Finset Place), (∀ v ∈ S, ¬ Anisotropic D v) → Conclusion φ hO.1 S :=
  sorry

end DegreeSixKernel
