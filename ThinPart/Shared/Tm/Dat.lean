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

public import ThinPart.Shared.Torus
public import ThinPart.Shared.Tm.Unit
public import ThinPart.Shared.Tm.Mass
public import ThinPart.OrbitGeom.TFull

@[expose] public section

set_option linter.all false

set_option autoImplicit false
set_option linter.all false

namespace Shared.Tm

open Module Finset Real OrbitGeom.Tor
open OrbitGeom.Tor (pure)
open scoped Classical

noncomputable section

open Shared.Torus AddSubgroup Matrix

variable {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
  [IsGalois k L]

/-- The coordinates of `T`, carrying the Galois action. -/
def Ix (_T : Datum k L) : Type := Fin _T.m

instance (T : Datum k L) : MulAction (L ≃ₐ[k] L) (Ix T) := MulAction.compHom (Fin T.m) T.π

instance (T : Datum k L) : Fintype (Ix T) := inferInstanceAs (Fintype (Fin T.m))

variable (T : Datum k L)

theorem smul_ix (g : L ≃ₐ[k] L) (i : Fin T.m) : (g • (show Ix T from i) : Ix T) = T.π g i := rfl

theorem ga_ix (g : L ≃ₐ[k] L) (y : Ix T → ℤ) : ga g y = T.act g y := by
  funext i
  change y (T.π g⁻¹ i) = y ((T.π g).symm i)
  rw [map_inv]; rfl

/-- The cocharacter lattice. -/
def lat : AddSubgroup (Ix T → ℤ) := (LinearMap.ker T.K.mulVecLin).toAddSubgroup

/-- The map `Φ`. -/
def phi : (Ix T → ℤ) →+ (Fin T.q → ℤ) := T.Φ.mulVecLin.toAddMonoidHom

/-- The vectors divisible by `e`. -/
def dvdE {κ : Type} (e : ℕ) : AddSubgroup (κ → ℤ) where
  carrier := {w | ∀ j, (e : ℤ) ∣ w j}
  add_mem' hx hy j := dvd_add (hx j) (hy j)
  zero_mem' _ := dvd_zero _
  neg_mem' hx j := (hx j).neg_right

/-- The sublattice `Y₁`. -/
def lat₁ : AddSubgroup (Ix T → ℤ) := lat T ⊓ (dvdE T.e).comap (phi T)

variable {T}

theorem mem_lat {y : Ix T → ℤ} : y ∈ lat T ↔ T.Mem y := Iff.rfl

theorem mem_lat₁ {y : Ix T → ℤ} : y ∈ lat₁ T ↔ T.Mem₁ y := Iff.rfl

theorem lat₁_le : lat₁ T ≤ lat T := fun _ h => h.1

theorem rk_lat : rk (lat T) = T.rank := rfl

theorem stb_lat {n : ℕ} (hT : T.Valid n) : Stb (L ≃ₐ[k] L) (lat T) := fun g y hy => by
  exact (congrArg T.Mem (ga_ix T g y)).mpr (hT.stable g y hy)

theorem aniso_lat {n : ℕ} (hT : T.Valid n) :
    ∀ z ∈ lat T, (∀ g : L ≃ₐ[k] L, ga g z = z) → z = 0 :=
  fun z hz h => hT.aniso z hz fun g => (ga_ix T g z).symm.trans (h g)

theorem stb_lat₁ {n : ℕ} (hT : T.Valid n) : Stb (L ≃ₐ[k] L) (lat₁ T) := fun g y hy => by
  refine ⟨stb_lat hT g y hy.1, fun j => ?_⟩
  change _ ∣ (T.Φ *ᵥ ga (X := Ix T) g y) j
  rw [ga_ix]
  have h1 := hT.equivar g y hy.1 j
  have h2 : (T.e : ℤ) ∣ (T.σ g *ᵥ (T.Φ *ᵥ y)) j :=
    Finset.dvd_sum (s := univ) fun i _ => dvd_mul_of_dvd_right ((mem_lat₁.1 hy).2 i) (T.σ g j i)
  simpa using dvd_add h1 h2

/-- The contract for the passage from the mass to separated pairs. -/
def CountC : Prop :=
  ∀ n : ℕ, ∃ (C : ℝ) (c : ℕ), 0 ≤ C ∧
    ∀ (k L : Type) [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
      [IsGalois k L] (T : Datum k L), T.Valid n →
      ∀ (B : Finset (Pr L)) (ι : Type) [Fintype ι] (F : OrbitGeom.Tor.Fam k L ι) (hF : F.Full),
        (∀ q, F.pr q ∉ B ∧ (Ideal.absNorm (F.pr q).asIdeal).Prime) →
        ∀ s : ℝ, 0 ≤ s →
          ∃ (N : ℕ) (δ : Fin N → Div L T.m) (u : Fin N → LogVec L T.m),
            (∀ a, T.DivOK B (δ a) ∧ u a ∈ T.logSpace) ∧
            (∀ a b, a ≠ b → ¬ T.Near s (δ a) (u a) (δ b) (u b)) ∧
            (F.dev hF).emb.h₁ (lat T) (lat₁ T) * reg (urz k L) (lat T) ≤
              exp (C * finrank ℚ k) * (N * (1 + s) ^ c)

end

end Shared.Tm
