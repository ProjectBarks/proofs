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

public import ThinPart.Library
import all ThinPart.Library
public import ThinPart.LibraryAll
import all ThinPart.LibraryAll
public import ThinPart.OrbitGeom.TRed
public import ThinPart.OrbitGeom.TK0
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.LatticeDefect.Lattice

@[expose] public section

set_option linter.all false

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option autoImplicit false
set_option linter.style.openClassical false

namespace OrbitGeom.Tor

open Module
open scoped Classical

noncomputable section

open Representation TensorProduct TauCeti
open scoped MonoidAlgebra

variable {G M N : Type} [Group G] [Fintype G] [AddCommGroup M] [Module.Free ℤ M]
  [Module.Finite ℤ M] [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]

/-- The action as a `DistribMulAction`. -/
abbrev Act.dma (a : Act G M) : DistribMulAction G M where
  smul g x := a g x
  one_smul := a.one_app
  mul_smul := a.mul_app
  smul_zero g := map_zero _
  smul_add g := map_add _

/-- The action as an integral representation. -/
def Act.zrep (a : Act G M) : Representation ℤ G M :=
  letI := a.dma; ofDistribMulAction ℤ G M

theorem uniqDiv (M : Type) [AddCommGroup M] [Module.Free ℤ M] : HasUniqueDiv M :=
  .of_isTorsionFree ℤ M

variable (p : ℕ) [Fact p.Prime]

theorem cls_red (a : Act G M) : cls (a.red p) = reductionK0 (ZMod p) a.zrep := by
  let f : ZMod p ⊗[ℤ] M →ₗ[ZMod p] QM p (⊥ : AddSubgroup M) :=
    (QM.mk p (⊥ : AddSubgroup M)).toIntLinearMap.liftBaseChange (ZMod p)
  have hf (x : M) : f (1 ⊗ₜ x) = QM.mk p ⊥ x := by simp [f]
  let g : QM p (⊥ : AddSubgroup M) →ₗ[ZMod p] ZMod p ⊗[ℤ] M :=
    QM.lift ((TensorProduct.mk ℤ (ZMod p) M 1).toAddMonoidHom) fun x hx => by
      rw [AddSubgroup.mem_bot.1 hx, map_zero]
  let e : ZMod p ⊗[ℤ] M ≃ₗ[ZMod p] QM p (⊥ : AddSubgroup M) := LinearEquiv.ofLinearMap f g (QM.ext fun x => hf x) (by
    ext x; change g (f (1 ⊗ₜ x)) = 1 ⊗ₜ x; rw [hf]; rfl)
  rw [cls_congr (σ := baseChange (ZMod p) a.zrep) e.symm fun h v => ?_, cls, fdRepK0RingEquiv_of,
    reductionK0_def]
  · rfl
  obtain ⟨x, rfl⟩ := QM.mk_surj v
  rfl

/-- Isogenous lattices have the same reduction class. -/
theorem cls_red_eq (a : Act G M) (b : Act G N) (ι : M →+ N) (hι : ∀ g x, ι (a g x) = b g (ι x))
    (hinj : Function.Injective ι) (hfin : ι.range.index ≠ 0) : cls (a.red p) = cls (b.red p) := by
  let := a.dma; let := b.dma
  have := uniqDiv M; have := uniqDiv N
  let f : M →+[G] N := { ι with map_smul' := hι }
  have : (f : M →+ N).range.FiniteIndex := ⟨hfin⟩
  rw [cls_red, cls_red]
  exact (latticeDefect_eq_reductionK0 (ZMod p) G p M).symm.trans
    ((latticeDefect_eq_of_finiteIndex (ZMod p) G p f hinj).trans
      (latticeDefect_eq_reductionK0 (ZMod p) G p N))

/-- The action on a free `ℤ[G]`-module. -/
def fact (G ι : Type) [Group G] : Act G (ι → G → ℤ) where
  toFun g := { toFun := fun f i h => f i (g⁻¹ * h), map_zero' := rfl, map_add' := fun _ _ => rfl }
  map_one' := AddMonoidHom.ext fun f => by ext i h; change f i (1⁻¹ * h) = f i h; simp
  map_mul' g h := AddMonoidHom.ext fun f => by
    ext i k; change f i ((g * h)⁻¹ * k) = f i (h⁻¹ * (g⁻¹ * k)); simp [mul_assoc]

theorem fact_app {ι : Type} (g : G) (f : ι → G → ℤ) (i : ι) (h : G) :
    fact G ι g f i h = f i (g⁻¹ * h) := rfl

theorem cls_red_fact (ι : Type) [Fintype ι] :
    cls ((fact G ι).red p) = Fintype.card ι • permK0 (ZMod p) G G := by
  let σ : Representation (ZMod p) G ((Σ _ : ι, G) → ZMod p) :=
    fn (Σ _ : ι, G) (Representation.trivial (ZMod p) G (ZMod p))
  let f : QM p (⊥ : AddSubgroup (ι → G → ℤ)) →ₗ[ZMod p] ((Σ _ : ι, G) → ZMod p) :=
    QM.lift { toFun := fun x y => x y.1 y.2
              map_zero' := by ext; simp
              map_add' := fun _ _ => by ext; simp } fun x hx => by
      rw [AddSubgroup.mem_bot.1 hx, map_zero]
  have hf (x : ι → G → ℤ) (y : Σ _ : ι, G) : f (QM.mk p ⊥ x) y = x y.1 y.2 := rfl
  have hb : Function.Bijective f := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro v hv
      obtain ⟨x, rfl⟩ := QM.mk_surj v
      have (i : ι) (h : G) : (p : ℤ) ∣ x i h :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun hv ⟨i, h⟩)
      choose y hy using this
      exact mk_bot_eq_zero.2 ⟨y, by ext i h; simp [hy]⟩
    · intro v
      exact ⟨QM.mk p ⊥ fun i h => (v ⟨i, h⟩).val, by ext y; simp [hf]⟩
  have h1 : cls ((fact G ι).red p) = cls σ :=
    cls_congr (.ofBijective f hb) fun g v => by
      obtain ⟨x, rfl⟩ := QM.mk_surj v; rfl
  have h2 : cls (Representation.trivial (ZMod p) G (ZMod p)) = 1 := by
    rw [cls, fdRepK0RingEquiv_of, exactK0_one_eq_of_trivial]; rfl
  rw [h1, cls_fn, h2, mul_one, permK0_sigma, Finset.sum_const, Finset.card_univ]

end

end OrbitGeom.Tor
