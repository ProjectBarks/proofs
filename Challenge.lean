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
# The congruence subgroup property for division algebras of odd degree over `ℚ`

Let `n ≥ 5` be odd, `D` a central division algebra of degree `n` over `ℚ` and `G = SL₁(D)` the
group of its elements of reduced norm one. For a finite set `S` of places of `ℚ` containing
the archimedean place and no finite place `v` at which `G` is anisotropic, that is, at which
`ℚ_v ⊗ D` is a division algebra, the congruence kernel `C^S(G)` is trivial. In particular,
for every maximal order `O` of `D` and `Γ = {g ∈ O | nrd g = 1}`, every finite-index subgroup
of `Γ` contains `{g ∈ Γ | g - 1 ∈ N O}` for some integer `N ≥ 1`.

This confirms for these groups the conjecture of J.-P. Serre (1970) that the congruence kernel
of a simply connected simple group is finite when the sum of the relative ranks over `S` is at
least two. Prasad and Rapinchuk (2008) and Avni and Meiri (2026) record the case of anisotropic
inner forms of type `Aₙ` as open.

In Lean, `S` denotes the finite part of the set of places; the archimedean place always
belongs to it.

*References:*
- J.-P. Serre, *Le problème des groupes de congruence pour SL₂*, Ann. of Math. 92 (1970),
  489–527. https://doi.org/10.2307/1970630
- G. Prasad and A. S. Rapinchuk, *Developments on the congruence subgroup problem after the work
  of Bass, Milnor and Serre*, Section 5.1. https://arxiv.org/abs/0809.1622
- N. Avni and C. Meiri, *Conjugacy width in higher-rank arithmetic groups*, Proc. ICM 2026,
  vol. 3, 172–186, Conjecture 1.11 and Section 4.1. https://doi.org/10.1137/25M1804352
-/

@[expose] public section

open NumberField IsDedekindDomain TensorProduct
open scoped RestrictedProduct

namespace OddDegreeKernel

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

/-! ## The statement -/

variable (φ) in
/-- The finite-index form: every finite-index subgroup of `Γ = {g ∈ O | nrd g = 1}` contains
`{g ∈ Γ | g - 1 ∈ N O}` for some integer `N ≥ 1`. -/
def CongruenceSubgroupProperty : Prop :=
  ∀ H : Subgroup (arith φ hO ∅), H.FiniteIndex →
    ∃ N : ℕ, 1 ≤ N ∧ ∀ g : arith φ hO ∅,
      (∃ y ∈ O, val (g : G φ) - 1 = (N : ℤ) • y) → g ∈ H

end

/-- **The congruence subgroup property for `SL₁(D)` in odd degree.** For every odd integer
`n ≥ 5`, every central division algebra `D` of degree `n` over `ℚ` and every finite set `S` of
places containing the archimedean place and no finite place at which `G` is anisotropic, the
natural map `Ghat → G(A_S)` is surjective and its kernel `C^S(G)` is trivial; in particular
`Γ = O¹` has the congruence subgroup property for every maximal order `O`. This is the case of
Serre's conjecture (Ann. of Math. 92 (1970)) for these groups. The statement also asserts that
some such algebra `D` exists, that every such `D` has a splitting and a maximal order, and that
`Ghat` induces the `S`-arithmetic topology on `G(ℚ)`. -/
theorem congruence_subgroup_property :
    (∃ (n : ℕ) (D : Type) (_ : DivisionRing D) (_ : Algebra ℚ D),
      Odd n ∧ 5 ≤ n ∧ Algebra.IsCentral ℚ D ∧ Module.finrank ℚ D = n ^ 2) ∧
    ∀ n : ℕ, Odd n → 5 ≤ n →
    ∀ (D : Type) [DivisionRing D] [Algebra ℚ D] [Algebra.IsCentral ℚ D]
      [FiniteDimensional ℚ D], Module.finrank ℚ D = n ^ 2 →
      Nonempty (Splitting D n) ∧ (∃ O : Submodule ℤ D, IsMaxOrder O) ∧
      ∀ (φ : Splitting D n) (O : Submodule ℤ D) (hO : IsMaxOrder O),
        (∀ S : Finset Place, (∀ v ∈ S, ¬ Anisotropic D v) →
          InducesArithmeticTopology φ hO.1 S ∧
            Function.Surjective (theta φ hO.1 S) ∧ kernel φ hO.1 S = ⊥) ∧
        CongruenceSubgroupProperty φ hO.1 :=
  sorry

end OddDegreeKernel
