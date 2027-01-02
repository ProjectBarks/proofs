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

public import ThinPart.LieArith.CvCell
public import ThinPart.LieArith.RSysOf
public import TauCeti.Algebra.Lie.Sl2.Spectrum

@[expose] public section

set_option linter.all false

/-!
# Modules over a split Lie algebra and their highest weight vectors
-/

set_option autoImplicit false
set_option linter.all false

namespace Shared.Tr

open Module Finset Matrix ThinPart LieArith LieArith.Cv
open Shared.Tor (cst ev_cst)
open scoped TensorProduct

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The roots of a base have coordinates of one sign. -/
theorem sgn_rsysOf {ι K M N : Type} [Fintype ι] [Field K] [CharZero K] [AddCommGroup M]
    [Module K M] [AddCommGroup N] [Module K N] {P : RootPairing ι K M N} [P.IsRootSystem]
    [P.IsCrystallographic] [P.IsReduced] (b : P.Base) : Sgn (rsysOf b) := fun i =>
  (b.exists_root_eq_sum_int ((rIx b).symm i)).choose_spec.2.1.imp
    (fun h j => h.le _) fun h j => h.le _

/-! ### Modules -/

/-- A representation of a bracket on a vector space. -/
structure Md {D : ℕ} {F : Type} [Field F] (c : Bracket D F) (V : Type) [AddCommGroup V]
    [Module F V] where
  ρ : Vec D F →ₗ[F] End F V
  hom : ∀ x y, ρ (br c x y) = ρ x * ρ y - ρ y * ρ x

variable {D : ℕ} {F : Type} [Field F] {c : Bracket D F}
  {V W U : Type} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
  [AddCommGroup U] [Module F U]

namespace Md

variable (M : Md c V) (N : Md c W)

/-- A matrix representation as a module. -/
def ofMat {n : ℕ} (σ : Vec D F →ₗ[F] Mat n F) (h : ∀ x y, σ (br c x y) = σ x * σ y - σ y * σ x) :
    Md c (Vec n F) where
  ρ := (toLinAlgEquiv' (R := F) (n := Fin n)).toLinearMap ∘ₗ σ
  hom x y := by
    change toLinAlgEquiv' (σ _) = toLinAlgEquiv' (σ x) * toLinAlgEquiv' (σ y) -
      toLinAlgEquiv' (σ y) * toLinAlgEquiv' (σ x)
    rw [h, map_sub, map_mul, map_mul]

theorem ofMat_apply {n : ℕ} (σ : Vec D F →ₗ[F] Mat n F)
    (h : ∀ x y, σ (br c x y) = σ x * σ y - σ y * σ x) (x : Vec D F) :
    (ofMat (c := c) σ h).ρ x = toLinAlgEquiv' (σ x) := rfl

theorem hom_apply (x y : Vec D F) (v : V) :
    M.ρ (br c x y) v = M.ρ x (M.ρ y v) - M.ρ y (M.ρ x v) := by rw [M.hom]; rfl

/-- Invariant subspaces. -/
def Inv (A : Submodule F V) : Prop := ∀ x, ∀ v ∈ A, M.ρ x v ∈ A

/-- Equivariant linear maps. -/
def Eqv (f : V →ₗ[F] W) : Prop := ∀ x v, f (M.ρ x v) = N.ρ x (f v)

variable {M N}

theorem Eqv.comp {L : Md c U} {f : V →ₗ[F] W} {g : W →ₗ[F] U} (hg : Eqv N L g) (hf : Eqv M N f) :
    Eqv M L (g ∘ₗ f) := fun x v => by rw [LinearMap.comp_apply, hf, hg]; rfl

theorem Eqv.inv_range {f : V →ₗ[F] W} (hf : Eqv M N f) : N.Inv (LinearMap.range f) := by
  rintro x _ ⟨v, rfl⟩; exact ⟨_, hf x v⟩

theorem Eqv.inv_ker {f : V →ₗ[F] W} (hf : Eqv M N f) : M.Inv (LinearMap.ker f) := fun x v hv => by
  rw [LinearMap.mem_ker] at *; rw [hf, hv, map_zero]

theorem Inv.inf {A B : Submodule F V} (hA : M.Inv A) (hB : M.Inv B) : M.Inv (A ⊓ B) :=
  fun x v hv => ⟨hA x v hv.1, hB x v hv.2⟩

theorem Inv.comap {f : V →ₗ[F] W} (hf : Eqv M N f) {A : Submodule F W} (hA : N.Inv A) :
    M.Inv (A.comap f) := fun x v hv => by
  rw [Submodule.mem_comap, hf]; exact hA x _ hv

theorem Inv.map {f : V →ₗ[F] W} (hf : Eqv M N f) {A : Submodule F V} (hA : M.Inv A) :
    N.Inv (A.map f) := by
  rintro x _ ⟨v, hv, rfl⟩; exact ⟨_, hA x v hv, hf x v⟩

variable (M N)

/-- The direct sum. -/
def prod : Md c (V × W) where
  ρ :=
    { toFun := fun x => (M.ρ x).prodMap (N.ρ x)
      map_add' := fun x y => by ext <;> simp
      map_smul' := fun r x => by ext <;> simp }
  hom x y := by ext <;> simp [M.hom, N.hom]

@[simp] theorem prod_apply (x : Vec D F) (v : V × W) :
    (M.prod N).ρ x v = (M.ρ x v.1, N.ρ x v.2) := rfl

theorem eqv_fst : Eqv (M.prod N) M (LinearMap.fst F V W) := fun _ _ => rfl
theorem eqv_snd : Eqv (M.prod N) N (LinearMap.snd F V W) := fun _ _ => rfl

/-- The action on the tensor product. -/
def tA : Vec D F →ₗ[F] End F (V ⊗[F] W) :=
  (End.rTensorAlgHom F V W).toLinearMap ∘ₗ M.ρ + (End.lTensorAlgHom F W V).toLinearMap ∘ₗ N.ρ

theorem tA_apply (x : Vec D F) (v : V) (w : W) :
    M.tA N x (v ⊗ₜ[F] w) = (M.ρ x v ⊗ₜ[F] w) + (v ⊗ₜ[F] N.ρ x w) := rfl

/-- The tensor product. -/
def tens : Md c (V ⊗[F] W) where
  ρ := M.tA N
  hom x y := by
    apply TensorProduct.ext'
    intro v w
    simp only [End.mul_apply, LinearMap.sub_apply, tA_apply, map_add, M.hom_apply, N.hom_apply,
      TensorProduct.sub_tmul, TensorProduct.tmul_sub]
    abel

theorem tens_apply (x : Vec D F) (v : V) (w : W) :
    (M.tens N).ρ x (v ⊗ₜ[F] w) = (M.ρ x v ⊗ₜ[F] w) + (v ⊗ₜ[F] N.ρ x w) := rfl

variable (c) in
/-- The trivial module. -/
def triv : Md c F where
  ρ := 0
  hom _ _ := by simp

/-! ### Bridge to the library -/

variable (hc : IsSemisimple c)

/-- The module as a Lie homomorphism. -/
def lie : LieOf ⟨c, hc⟩ →ₗ⁅F⁆ End F V :=
  { toLinearMap := M.ρ ∘ₗ (LieOf.vec ⟨c, hc⟩).toLinearMap
    map_lie' := fun {x y} => M.hom x y }

variable [CharZero F] [FiniteDimensional F V]

/-- Complete reducibility. -/
theorem exists_proj (hc : IsSemisimple c) {A : Submodule F V} (hA : M.Inv A) :
    ∃ π : End F V, Eqv M M π ∧ (∀ v, π v ∈ A) ∧ ∀ v ∈ A, π v = v := by
  letI : LieRingModule (LieOf ⟨c, hc⟩) V := LieRingModule.compLieHom _ (M.lie hc)
  haveI : LieModule F (LieOf ⟨c, hc⟩) V := LieModule.compLieHom _ (M.lie hc)
  let L : LieSubmodule F (LieOf ⟨c, hc⟩) V := { A with lie_mem := fun {x v} hv => hA x v hv }
  obtain ⟨ψ, h1, h2, h3⟩ := TauCeti.HasInvariantOutsideIrreducible.exists_equivariant_projection
    (TauCeti.hasInvariantOutsideIrreducible_of_isKilling F (LieOf ⟨c, hc⟩)) L
  exact ⟨ψ, h3, h1, h2⟩

theorem nilp (hc : IsSemisimple c) {x y : Vec D F} {r : F} (hr : r ≠ 0) (h : br c y x = r • x) :
    IsNilpotent (M.ρ x) :=
  TauCeti.isNilpotent_apply_of_lie_eq_smul (ρ := M.lie hc) (x := x) (y := y) hr h

/-- An equivariant map injective on an invariant subspace has an equivariant left inverse
there. -/
theorem exists_sect [FiniteDimensional F W] (hc : IsSemisimple c) {f : V →ₗ[F] W}
    (hf : Eqv M N f) {A : Submodule F V} (hA : M.Inv A)
    (hinj : ∀ v ∈ A, f v = 0 → v = 0) :
    ∃ g : W →ₗ[F] V, Eqv N M g ∧ (∀ w, g w ∈ A) ∧ ∀ v ∈ A, g (f v) = v := by
  obtain ⟨π, hπ, h1, h2⟩ := N.exists_proj hc (hA.map hf)
  let q : A →ₗ[F] A.map f := f.submoduleMap A
  have hq : Function.Bijective q := by
    refine ⟨(injective_iff_map_eq_zero q).2 fun v hv => Subtype.ext (hinj v v.2
      (congrArg Subtype.val hv)), f.submoduleMap_surjective A⟩
  let e := LinearEquiv.ofBijective q hq
  let g : W →ₗ[F] V := A.subtype ∘ₗ e.symm.toLinearMap ∘ₗ π.codRestrict _ h1
  have hg : ∀ w, g w ∈ A := fun w => (e.symm _).2
  have hfg : ∀ w, f (g w) = π w := fun w => congrArg Subtype.val (e.apply_symm_apply ⟨π w, h1 w⟩)
  refine ⟨g, fun x w => ?_, hg, fun v hv => ?_⟩
  · refine sub_eq_zero.1 (hinj _ (sub_mem (hg _) (hA x _ (hg w))) ?_)
    rw [map_sub, hfg, hf, hfg, hπ, sub_self]
  · refine sub_eq_zero.1 (hinj _ (sub_mem (hg _) hv) ?_)
    rw [map_sub, hfg, h2 _ ⟨v, hv, rfl⟩, sub_self]

/-- An equivariant surjection splits. -/
theorem exists_split [FiniteDimensional F W] (hc : IsSemisimple c) {f : V →ₗ[F] W}
    (hf : Eqv M N f) (hs : Function.Surjective f) :
    ∃ g : W →ₗ[F] V, Eqv N M g ∧ ∀ w, f (g w) = w := by
  obtain ⟨π, hπ, h1, h2⟩ := M.exists_proj hc hf.inv_ker
  have key : ∀ v, f (v - π v) = f v := fun v => by
    rw [map_sub, LinearMap.mem_ker.1 (h1 v), sub_zero]
  obtain ⟨g, hg, h3, h4⟩ := exists_sect M N hc hf hπ.inv_ker fun v hv h0 => by
    rw [← h2 v h0]; exact hv
  refine ⟨g, hg, fun w => ?_⟩
  obtain ⟨v, rfl⟩ := hs w
  rw [← key v, h4 _ (by rw [LinearMap.mem_ker, map_sub, h2 _ (h1 v), sub_self])]

end Md

/-! ### Common eigenvectors -/

theorem exists_eig [IsAlgClosed F] [FiniteDimensional F V] (a : End F V) {A : Submodule F V}
    (hA : A ≠ ⊥) (ha : ∀ v ∈ A, a v ∈ A) : ∃ (μ : F), ∃ v ∈ A, v ≠ 0 ∧ a v = μ • v := by
  haveI : Nontrivial A := Submodule.nontrivial_iff_ne_bot.2 hA
  obtain ⟨μ, hμ⟩ := End.exists_eigenvalue (a.restrict ha)
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  exact ⟨μ, v, v.2, fun h => hv.2 (Subtype.ext h),
    congrArg Subtype.val (End.mem_eigenspace_iff.1 hv.1)⟩

theorem exists_common_eig [IsAlgClosed F] [FiniteDimensional F V] {ι : Type} [DecidableEq ι]
    (a : ι → End F V) (hc : ∀ i j v, a i (a j v) = a j (a i v)) (s : Finset ι) :
    ∀ A : Submodule F V, A ≠ ⊥ → (∀ i, ∀ v ∈ A, a i v ∈ A) →
      ∃ (μ : ι → F), ∃ v ∈ A, v ≠ 0 ∧ ∀ i ∈ s, a i v = μ i • v := by
  induction s using Finset.induction_on with
  | empty =>
    intro A hA _
    obtain ⟨v, hv, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hA
    exact ⟨0, v, hv, h0, by simp⟩
  | insert i s hi ih =>
    intro A hA hs
    obtain ⟨μ, v, hv, h0, e⟩ := exists_eig (a i) hA (hs i)
    let B := A ⊓ (a i).eigenspace μ
    have hB : B ≠ ⊥ := (Submodule.ne_bot_iff _).2 ⟨v, ⟨hv, End.mem_eigenspace_iff.2 e⟩, h0⟩
    obtain ⟨ν, w, hw, w0, ew⟩ := ih B hB fun j w hw => ⟨hs j w hw.1, End.mem_eigenspace_iff.2 (by
      rw [hc, End.mem_eigenspace_iff.1 hw.2, map_smul])⟩
    refine ⟨Function.update ν i μ, w, hw.1, w0, fun j hj => ?_⟩
    rcases mem_insert.1 hj with rfl | hj
    · rw [Function.update_self]; exact End.mem_eigenspace_iff.1 hw.2
    · rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]; exact ew j hj

end

end Shared.Tr
