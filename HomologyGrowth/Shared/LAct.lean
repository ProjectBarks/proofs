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

public import HomologyGrowth.Shared.LSys
public import HomologyGrowth.Shared.Clamp

@[expose] public section

/-!
# The space of nearly self-dual lattices
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

open NumberField
open ReductionTheory (IsI)

namespace Shared

noncomputable section

variable {F : Type} [Field F] [NumberField F] {V : Type} [AddCommGroup V] [Module F V]
  [Module (𝓞 F) V] [IsScalarTower (𝓞 F) F V]

/-- The image `g A`. -/
def img (g : V ≃ₗ[F] V) (A : Submodule (𝓞 F) V) : Submodule (𝓞 F) V :=
  A.comap ((g.symm : V →ₗ[F] V).restrictScalars (𝓞 F))

theorem mem_img {g : V ≃ₗ[F] V} {A : Submodule (𝓞 F) V} {x : V} : x ∈ img g A ↔ g.symm x ∈ A :=
  Iff.rfl

@[simp] theorem apply_mem_img {g : V ≃ₗ[F] V} {A : Submodule (𝓞 F) V} {x : V} :
    g x ∈ img g A ↔ x ∈ A := by rw [mem_img, LinearEquiv.symm_apply_apply]

theorem img_mul (g h : V ≃ₗ[F] V) (A : Submodule (𝓞 F) V) : img (g * h) A = img g (img h A) := rfl

theorem img_one (A : Submodule (𝓞 F) V) : img (1 : V ≃ₗ[F] V) A = A := rfl

theorem img_eq_iff {g : V ≃ₗ[F] V} {A B : Submodule (𝓞 F) V} :
    img g A = B ↔ ∀ x, g x ∈ B ↔ x ∈ A := by
  constructor
  · rintro rfl x; exact apply_mem_img
  · intro h; ext x
    obtain ⟨x, rfl⟩ := g.surjective x
    rw [apply_mem_img, h]

namespace LSys

variable (D : LSys F V)

/-- The automorphisms acting on the family. -/
structure Aut (g : V ≃ₗ[F] V) : Prop where
  isom : ∀ x y, D.b (g x) (g y) = D.b x y
  op : ∀ f ∈ D.op, ∀ x, g (f x) = f (g x)
  den : ∃ k, D.Le k D.o (img g D.o) ∧ D.Le k (img g D.o) D.o

variable {D}

theorem le_img (g : V ≃ₗ[F] V) {k : ℕ} {A B : Submodule (𝓞 F) V} :
    D.Le k (img g A) (img g B) ↔ D.Le k A B :=
  ⟨fun h x hx => by have := h _ (apply_mem_img.2 hx); rwa [← map_smul, apply_mem_img] at this,
    fun h x hx => by rw [mem_img, map_smul]; exact h _ hx⟩

theorem Aut.inv {g : V ≃ₗ[F] V} (h : D.Aut g) : D.Aut g⁻¹ where
  isom x y := by rw [← h.isom]; simp
  op f hf x := g.injective (by rw [h.op f hf]; simp)
  den := by
    obtain ⟨k, h1, h2⟩ := h.den
    have e : img g⁻¹ (img g D.o) = D.o := by rw [← img_mul, inv_mul_cancel, img_one]
    have a := (le_img g⁻¹).2 h2
    have b := (le_img g⁻¹).2 h1
    rw [e] at a b
    exact ⟨k, a, b⟩

theorem Good.img {A : Submodule (𝓞 F) V} (h : D.Good A) {g : V ≃ₗ[F] V} (hg : D.Aut g) :
    D.Good (Shared.img g A) := by
  obtain ⟨k, h1, h2⟩ := h.cm
  obtain ⟨l, h3, h4⟩ := hg.den
  refine ⟨⟨k + l, ?_, h4 |> ((le_img g).2 h2).trans⟩, fun x hx y hy => ?_, fun x hx => ?_,
    fun f hf x hx => ?_⟩
  · rw [add_comm]; exact h3.trans ((le_img g).2 h1)
  · rw [← hg.inv.isom]; exact h.int hx _ hy
  · rw [mem_img, map_nsmul]
    refine h.idx _ fun y hy => ?_
    rw [← hg.isom, LinearEquiv.apply_symm_apply]; exact hx _ (apply_mem_img.2 hy)
  · rw [mem_img]
    have := hg.inv.op f hf x
    change g.symm (f x) = f (g.symm x) at this
    rw [this]; exact h.op f hf _ hx

variable (D)

/-- The vertices. -/
abbrev Pt : Type := {A : Submodule (𝓞 F) V // D.Good A}

variable {D} {Γ : Type} [Group Γ] (ρ : Γ →* (V ≃ₗ[F] V)) (hρ : ∀ g, D.Aut (ρ g))

abbrev act : MulAction Γ D.Pt where
  smul g A := ⟨img (ρ g) A.1, A.2.img (hρ g)⟩
  one_smul A := Subtype.ext (by change img (ρ 1) A.1 = A.1; rw [map_one, img_one])
  mul_smul g h A := Subtype.ext (by
    change img (ρ (g * h)) A.1 = img (ρ g) (img (ρ h) A.1); rw [map_mul, img_mul])

include hρ in
/-- The group `Γ` is of type `FP_∞` when it has finitely many orbits on the family and the
stabilizers are of type `FP_∞`. -/
theorem fp_of_lsys (T : Theory) (hT : RetrC T)
    (hD : ∀ A B, D.Cm A → D.Cm B → D.d (A ⊓ B) = D.d A ⊔ D.d B)
    (horb : ∃ R : Finset (Submodule (𝓞 F) V), ∀ A, D.Good A → ∃ g, img (ρ g) A ∈ R)
    (hfp : ∀ A, D.Good A → ∀ H : Subgroup Γ, (∀ g, g ∈ H ↔ img (ρ g) A = A) → T.FP H) :
    T.FP Γ := by
  classical
  let := act ρ hρ
  let o : D.Pt := ⟨D.o, D.good0⟩
  refine CSpace.fp_group (α := D.Pt) ?_ hT
  exact
    { near := fun r A B => D.Le r A.1 B.1 ∧ D.Le r B.1 A.1
      o := o
      cl := fun t A => ⟨D.cl t A.1, A.2.cl hD t⟩
      mono := fun h h' => ⟨h'.1.mono h, h'.2.mono h⟩
      refl := fun A => ⟨le_self 0 _, le_self 0 _⟩
      symm := fun h => h.symm
      trans := fun h h' => ⟨h.1.trans h'.1, add_comm (_ : ℕ) _ ▸ h'.2.trans h.2⟩
      inv := fun g _ _ h => ⟨(le_img (ρ g)).2 h.1, (le_img (ρ g)).2 h.2⟩
      fin := fun r A => ((finite_near r A.2.cm).preimage Subtype.val_injective.injOn)
      orb := by
        obtain ⟨R, hR⟩ := horb
        refine ⟨R.subtype D.Good, fun A => ?_⟩
        obtain ⟨g, hg⟩ := hR A.1 A.2
        exact ⟨g, Finset.mem_subtype.2 hg⟩
      start := fun A => Subtype.ext (D.cl_zero _)
      stop := fun A => by
        obtain ⟨t, ht⟩ := A.2.cl_stop
        exact ⟨t, fun t' h => Subtype.ext (ht t' h)⟩
      lip := fun r => ⟨r, fun t _ _ h => ⟨cl_lip h.1 t, cl_lip h.2 t⟩⟩
      step := ⟨1, fun t A => cl_step A.1 t⟩
      fp := fun A => hfp A.1 A.2 _ fun g => Subtype.ext_iff }

end LSys

end

end Shared
