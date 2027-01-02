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

public import ThinPart.LieArith.CoverAdj
public import ThinPart.LieArith.Inner
public import TauCeti.Algebra.Lie.InnerAutomorphism
public import TauCeti.RepresentationTheory.Lie.AdNilpotent
public import TauCeti.Algebra.Lie.HighestWeight.CompleteReducibility

@[expose] public section

set_option linter.all false

/-!
# Brackets as Lie algebras

A semisimple bracket defines a Lie algebra with nondegenerate Killing form. The image of
`coverGroup ρ` in the automorphisms over the algebraic closure has finite index, and every
invariant subspace of the representation is the range of an equivariant projection.
-/

set_option autoImplicit false
set_option linter.all false

namespace LieArith

open Module Finset Matrix ThinPart TauCeti

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

section BaseChange

variable {n : ℕ} {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {c : Bracket n R}

theorem bilin_ext {M : Type} [AddCommGroup M] [Module S M]
    {B B' : Vec n S →ₗ[S] Vec n S →ₗ[S] M}
    (h : ∀ i j, B (Pi.single i 1) (Pi.single j 1) = B' (Pi.single i 1) (Pi.single j 1)) :
    B = B' :=
  (Pi.basisFun S (Fin n)).ext fun i => (Pi.basisFun S (Fin n)).ext fun j => by
    simpa using h i j

theorem br_map_single (i j : Fin n) :
    br (c.map f) (Pi.single i 1) (Pi.single j 1) = f ∘ br c (Pi.single i 1) (Pi.single j 1) := by
  rw [← br_map, comp_single, comp_single]

theorem comp_neg' (x : Vec n R) : f ∘ (-x) = -(f ∘ x) := funext fun i => map_neg f _

/-- Semisimplicity survives extension of scalars. -/
theorem isSemisimple_map (hc : IsSemisimple c) : IsSemisimple (c.map f) := by
  refine ⟨fun x => ?_, fun x y z => ?_, ?_⟩
  · ext l
    have h1 : ∀ i j, c.map f j i l = -c.map f i j l := fun i j => by
      simp only [Bracket.map, ← br_single c, br_swap hc (Pi.single j 1), Pi.neg_apply, map_neg]
    have h0 : ∀ i, c.map f i i l = 0 := fun i => by
      simp only [Bracket.map, ← br_single c, hc.alt, Pi.zero_apply, map_zero]
    change ∑ i, ∑ j, x i * x j * c.map f i j l = 0
    rw [← Fintype.sum_prod_type']
    refine sum_involution (fun p _ => p.swap) (fun p _ => ?_) (fun p _ hp e => hp ?_)
      (fun _ _ => mem_univ _) (fun _ _ => rfl)
    · simp only [Prod.fst_swap, Prod.snd_swap]; rw [h1 p.1 p.2]; ring
    · have : p.2 = p.1 := congrArg Prod.fst e
      rw [this, h0, mul_zero]
  · have : (brL (c.map f)).compr₂ (adL (c.map f)) =
        ((LinearMap.mul S (Mat n S)) - (LinearMap.mul S (Mat n S)).flip).compl₁₂
          (adL (c.map f)) (adL (c.map f)) := bilin_ext fun i j => by
      change ad (c.map f) (br (c.map f) _ _) = ad (c.map f) _ * ad (c.map f) _ -
        ad (c.map f) _ * ad (c.map f) _
      rw [br_map_single, ← comp_single f, ← comp_single f, ad_map, ad_map, ad_map, ad_br hc,
        Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul]
    have h : ad (c.map f) (br (c.map f) x y) = ad (c.map f) x * ad (c.map f) y -
        ad (c.map f) y * ad (c.map f) x := LinearMap.congr_fun₂ this x y
    have := congrArg (· *ᵥ z) h
    simp only [sub_mulVec, ← mulVec_mulVec, ad_mulVec] at this
    rw [this, sub_add_cancel]
  · rw [killingMat_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact hc.nondeg.map f

theorem preserves_map {g : Mat n R} (hg : PreservesBracket c g) :
    PreservesBracket (c.map f) (g.map f) := by
  have : (brL (c.map f)).compr₂ (toLin' (g.map f)) =
      (brL (c.map f)).compl₁₂ (toLin' (g.map f)) (toLin' (g.map f)) := bilin_ext fun i j => by
    change g.map f *ᵥ br _ _ _ = br _ (g.map f *ᵥ _) (g.map f *ᵥ _)
    have hm : ∀ x : Vec n R, g.map f *ᵥ (f ∘ x) = f ∘ (g *ᵥ x) := fun x =>
      funext fun i => (f.map_mulVec _ _ i).symm
    rw [← comp_single f, ← comp_single f, br_map, hm, hm, hm, br_map, hg]
  exact LinearMap.congr_fun₂ this

end BaseChange

/-! ### The Lie algebra -/

/-- A bundled semisimple bracket. -/
structure SBr (n : ℕ) (F : Type) [CommRing F] where
  c : Bracket n F
  hc : IsSemisimple c

/-- The Lie algebra of a bundled bracket. -/
def LieOf {n : ℕ} {F : Type} [CommRing F] (_ : SBr n F) : Type := Vec n F

namespace LieOf

variable {n : ℕ} {F : Type} [Field F] {B : SBr n F}

instance : LieRing (LieOf B) :=
  { (inferInstance : AddCommGroup (Vec n F)) with
    bracket := br B.c
    add_lie := br_add_left B.c
    lie_add := br_add_right B.c
    lie_self := B.hc.alt
    leibniz_lie := B.hc.jacobi }

instance : LieAlgebra F (LieOf B) :=
  { (inferInstance : Module F (Vec n F)) with lie_smul := fun r x y => br_smul_right B.c r x y }

instance : FiniteDimensional F (LieOf B) := inferInstanceAs (FiniteDimensional F (Vec n F))

variable (B) in
/-- The identity between the Lie algebra and vectors. -/
def vec : LieOf B ≃ₗ[F] Vec n F := LinearEquiv.refl F (Vec n F)

theorem vec_lie (x y : LieOf B) : vec B ⁅x, y⁆ = br B.c (vec B x) (vec B y) := rfl

theorem ad_eq (x : LieOf B) :
    (LieAlgebra.ad F (LieOf B) x : End F (LieOf B)) = toLinAlgEquiv' (ad B.c (vec B x)) :=
  LinearMap.ext fun y => (ad_mulVec B.c x y).symm

instance : LieAlgebra.IsKilling F (LieOf B) := ⟨by
  rw [eq_bot_iff]
  intro x hx
  rw [LieSubmodule.mem_bot]
  refine eq_zero_of_killing (x := vec B x) B.hc fun y => ?_
  have := (LieIdeal.mem_killingCompl F (LieOf B) ⊤).1 hx ((vec B).symm y) trivial
  rw [killingForm_apply_apply, ad_eq, ad_eq] at this
  rw [killing_comm, killing]
  have h2 : LinearMap.trace F (Vec n F) (toLinAlgEquiv' (ad B.c y * ad B.c (vec B x))) = 0 := by
    rw [map_mul]; exact this
  exact (trace_toLin'_eq _).symm.trans h2⟩

theorem isNilpotent_toLin_iff {A : Mat n F} : IsNilpotent (toLinAlgEquiv' A) ↔ IsNilpotent A :=
  ⟨fun h => by simpa using h.map toLinAlgEquiv'.symm, fun h => h.map _⟩

variable (B) in
/-- Matrices as linear automorphisms. -/
def toGL : (Mat n F)ˣ →* LGL F (LieOf B) :=
  Units.map (toLinAlgEquiv' (R := F) (n := Fin n)).toMonoidHom

theorem toGL_smul (g : (Mat n F)ˣ) (x : LieOf B) :
    vec B (toGL B g • x) = (g : Mat n F) *ᵥ vec B x := rfl

theorem toGL_injective : Function.Injective (toGL B) :=
  Units.map_injective (toLinAlgEquiv' (R := F) (n := Fin n)).injective

theorem toGL_mem {g : (Mat n F)ˣ} (hg : PreservesBracket B.c (g : Mat n F)) :
    toGL B g ∈ autL F (LieOf B) := fun x y => hg x y

variable {m : ℕ} (σ : Vec n F →ₗ[F] Mat m F) (hσ : ∀ x y, σ (br B.c x y) = σ x * σ y - σ y * σ x)

/-- A matrix representation as a Lie homomorphism. -/
def rep : LieOf B →ₗ⁅F⁆ End F (Vec m F) :=
  { toLinearMap := (toLinAlgEquiv' (R := F) (n := Fin m)).toLinearMap ∘ₗ σ ∘ₗ
      (vec B).toLinearMap
    map_lie' := fun {x y} => by
      change toLinAlgEquiv' (σ (br B.c (vec B x) (vec B y))) = _
      rw [hσ, map_sub, map_mul, map_mul]; rfl }

theorem rep_apply (x : LieOf B) : rep σ hσ x = toLinAlgEquiv' (σ (vec B x)) := rfl

include hσ in
theorem isNilpotent_of_ad [CharZero F] {x : Vec n F} (hx : IsNilpotent (ad B.c x)) :
    IsNilpotent (σ x) := by
  have h1 : IsNilpotent (LieAlgebra.ad F (LieOf B) ((vec B).symm x)) := by
    rw [ad_eq]; exact hx.map toLinAlgEquiv'
  have := isNilpotent_apply_of_isNilpotent_ad (ρ := rep σ hσ) h1
  rw [rep_apply] at this
  simpa using this.map toLinAlgEquiv'.symm

include hσ in
/-- Complete reducibility. -/
theorem exists_proj [CharZero F] (W : Submodule F (Vec m F))
    (hW : ∀ x, ∀ v ∈ W, σ x *ᵥ v ∈ W) :
    ∃ P : Mat m F, (∀ v, P *ᵥ v ∈ W) ∧ (∀ v ∈ W, P *ᵥ v = v) ∧ ∀ x, P * σ x = σ x * P := by
  letI : LieRingModule (LieOf B) (Vec m F) := LieRingModule.compLieHom _ (rep σ hσ)
  haveI : LieModule F (LieOf B) (Vec m F) := LieModule.compLieHom _ (rep σ hσ)
  let N : LieSubmodule F (LieOf B) (Vec m F) := { W with lie_mem := fun {x v} hv => hW x v hv }
  obtain ⟨ψ, h1, h2, h3⟩ :=
    HasInvariantOutsideIrreducible.exists_equivariant_projection
      (hasInvariantOutsideIrreducible_of_isKilling F (LieOf B)) N
  refine ⟨LinearMap.toMatrix' ψ, fun v => by rw [LinearMap.toMatrix'_mulVec]; exact h1 v,
    fun v hv => by rw [LinearMap.toMatrix'_mulVec]; exact h2 v hv, fun x => ?_⟩
  refine toLin'.injective (LinearMap.ext fun v => ?_)
  simp only [toLin'_apply, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec]
  exact h3 x v

end LieOf

/-! ### Lifting to the cover -/

section Cover

variable {k : Type} [Field k] [CharZero k] {D m : ℕ} {c : Bracket D k}
  {ρ : Vec D k →ₗ[k] Mat m k}

variable (ρ) in
/-- `u` acts on the image of `ρ` over the algebraic closure as `g`. -/
def Acts (u : GL (Fin m) (AlgebraicClosure k)) (g : Mat D (AlgebraicClosure k)) : Prop :=
  ∀ x, extL ρ _ (g *ᵥ x) = cju u (extL ρ _ x)

theorem Acts.one : Acts ρ 1 1 := fun x => by simp [cju]

theorem Acts.mul {u v : GL (Fin m) (AlgebraicClosure k)} {g h : Mat D (AlgebraicClosure k)}
    (hu : Acts ρ u g) (hv : Acts ρ v h) : Acts ρ (u * v) (g * h) := fun x => by
  rw [← mulVec_mulVec, hu, hv, cju_mul_left]

theorem Acts.inv {u : GL (Fin m) (AlgebraicClosure k)} {g : (Mat D (AlgebraicClosure k))ˣ}
    (hu : Acts ρ u g) : Acts ρ u⁻¹ (g⁻¹ : (Mat D (AlgebraicClosure k))ˣ) := fun x => by
  conv_rhs => rw [← one_mulVec x, ← g.mul_inv, ← mulVec_mulVec, hu, cju_inv_cju]

theorem Acts.unique (hρ : Function.Injective ρ) {u : GL (Fin m) (AlgebraicClosure k)}
    {g h : Mat D (AlgebraicClosure k)} (hg : Acts ρ u g) (hh : Acts ρ u h) : g = h :=
  toLin'.injective (LinearMap.ext fun x => extL_injective _ hρ ((hg x).trans (hh x).symm))

theorem acts_of_isAdjointImage {u : GL (Fin m) (AlgebraicClosure k)} {h : Mat m k}
    (e : (u : Mat m (AlgebraicClosure k)) = h.map (algebraMap k _)) {g : Mat D k}
    (hg : IsAdjointImage ρ h g) : Acts ρ u (g.map (algebraMap k _)) := by
  let L := extL ρ (AlgebraicClosure k)
  have : L ∘ₗ toLin' (g.map (algebraMap k _)) = (cjuHom u).toLinearMap ∘ₗ L :=
    (Pi.basisFun _ (Fin D)).ext fun i => by
      change L (g.map (algebraMap k _) *ᵥ _) = cju u (L _)
      rw [Pi.basisFun_apply, ← comp_single (algebraMap k _)]
      rw [show g.map (algebraMap k _) *ᵥ (algebraMap k (AlgebraicClosure k) ∘ Pi.single i 1) =
        algebraMap k _ ∘ (g *ᵥ Pi.single i 1) from
          funext fun j => ((algebraMap k _).map_mulVec _ _ j).symm]
      simp only [L, extL_comp]
      symm
      rw [cju_eq_iff, e, ← Matrix.map_mul, ← Matrix.map_mul, hg]
  exact LinearMap.congr_fun this

variable (ρ) in
/-- The image of `coverGroup ρ` in the automorphisms over the algebraic closure. -/
def liftGroup : Subgroup (Mat D (AlgebraicClosure k))ˣ where
  carrier := {g | ∃ u ∈ coverGroup ρ, Acts ρ u g}
  one_mem' := ⟨1, one_mem _, Acts.one⟩
  mul_mem' := fun ⟨u, hu, h⟩ ⟨v, hv, h'⟩ => ⟨u * v, mul_mem hu hv, h.mul h'⟩
  inv_mem' := fun ⟨u, hu, h⟩ => ⟨u⁻¹, inv_mem hu, h.inv⟩

variable (c) in
/-- The bundled bracket over the algebraic closure. -/
def sbr (hc : IsSemisimple c) : SBr D (AlgebraicClosure k) :=
  ⟨c.map (algebraMap k _), isSemisimple_map _ hc⟩

/-- **The image of the cover has finite index in the automorphisms.** -/
theorem finCov_liftGroup (hc : IsSemisimple c) (hρ : IsFaithfulRep c ρ) :
    FinCov (autGroup (c.map (algebraMap k (AlgebraicClosure k))) :
      Set (Mat D (AlgebraicClosure k))ˣ) (liftGroup ρ) := by
  classical
  let B := sbr c hc
  letI : LieAlgebra ℚ (LieOf B) := ratLieAlgebra (AlgebraicClosure k) (LieOf B)
  have hle : intLieAlgebra (AlgebraicClosure k) (LieOf B) ≤
      (liftGroup ρ).map (LieOf.toGL B) := intLieAlgebra_le_iff.2 fun x hx => by
    have hx' : IsNilpotent (ad B.c (LieOf.vec B x)) := by
      have h := hx
      rw [LieOf.ad_eq] at h
      exact LieOf.isNilpotent_toLin_iff.1 h
    have hn := LieOf.isNilpotent_of_ad (B := B) (extL ρ _) (extL_br _ hρ) hx'
    refine ⟨expU hx', ⟨expU hn, Subgroup.subset_closure ⟨_, hn, (nilExp_eq hn).symm⟩,
      (exp_adj (extL_injective _ hρ.1) (extL_br _ hρ) hn).2⟩, gl_ext fun y => ?_⟩
    change IsNilpotent.exp (ad B.c (LieOf.vec B x)) *ᵥ LieOf.vec B y =
      LieOf.vec B (((LinearMap.GeneralLinearGroup.ofLinearEquiv
        (expAd x hx.exists_pow_apply_eq_zero).toLinearEquiv : LGL (AlgebraicClosure k) (LieOf B)) :
          End (AlgebraicClosure k) (LieOf B)) y)
    have := exp_intertwine hx (hx'.map toLinAlgEquiv') (LieOf.vec B).toLinearMap
      (fun v => ad_mulVec _ _ _) y
    rw [exp_toLin hx'] at this
    rw [coe_ofLinearEquiv_expAd x hx]
    exact this
  obtain ⟨T, -, hT⟩ := (finCov_autL (K := AlgebraicClosure k) (L := LieOf B)).inside
  refine ⟨T.image (Function.invFun (LieOf.toGL B)), fun g hg => ?_⟩
  obtain ⟨t, ht, h⟩ := hT _ (LieOf.toGL_mem (B := B) hg)
  obtain ⟨s, hs, e⟩ := hle h
  have ht' : LieOf.toGL B (g * s⁻¹) = t := by rw [map_mul, map_inv, e]; group
  refine ⟨g * s⁻¹, mem_image.2 ⟨t, ht, ?_⟩, by simpa using hs⟩
  rw [← ht', Function.leftInverse_invFun LieOf.toGL_injective]

theorem exists_proj_extL (hc : IsSemisimple c) (hρ : IsFaithfulRep c ρ)
    (W : Submodule (AlgebraicClosure k) (Vec m (AlgebraicClosure k)))
    (hW : ∀ x, ∀ v ∈ W, extL ρ _ x *ᵥ v ∈ W) :
    ∃ P : Mat m (AlgebraicClosure k), (∀ v, P *ᵥ v ∈ W) ∧ (∀ v ∈ W, P *ᵥ v = v) ∧
      ∀ x, P * extL ρ _ x = extL ρ _ x * P :=
  LieOf.exists_proj (B := sbr c hc) (extL ρ _) (extL_br _ hρ) W hW

end Cover

end

end LieArith
