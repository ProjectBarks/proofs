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

public import ThinPart.GapTheory.Effective

@[expose] public section

set_option linter.all false

/-!
# Representations linearizing the functions of §2.1

* `powRep ρ N` sends `g` to `ρ g ⊗ ⋯ ⊗ ρ g` (`N` factors); `ρ (g ^ N)` is linear in it, which
  gives the certificate `nonCommCert`.
* `transRep f` is the action by right translation on the span of the translates of a function
  `f : Γ → F`; `f` is linear in it.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace GapTheory

open PiTensorProduct Submodule Module
open scoped TensorProduct

variable {F Γ B : Type*} [Field F] [Group Γ] [Ring B] [Algebra F B]

variable (F) in
/-- The `N`-th tensor power of a representation. -/
noncomputable def powRep (ρ : Γ →* B) (N : ℕ) : Γ →* ⨂[F] _ : Fin N, B :=
  (tprodMonoidHom F (A := fun _ : Fin N => B)).comp (MonoidHom.pi fun _ => ρ)

variable (F B) in
/-- The linear map sending `b ⊗ ⋯ ⊗ b` to `b ^ N`. -/
noncomputable def powLin (N : ℕ) : (⨂[F] _ : Fin N, B) →ₗ[F] B :=
  lift (MultilinearMap.mkPiAlgebraFin F N B)

theorem powLin_powRep (ρ : Γ →* B) (N : ℕ) (g : Γ) : powLin F B N (powRep F ρ N g) = ρ (g ^ N) := by
  change lift (MultilinearMap.mkPiAlgebraFin F N B) (tprod F fun _ => ρ g) = _
  rw [lift.tprod, MultilinearMap.mkPiAlgebraFin_apply_const, map_pow]

variable (F B) in
/-- The commutator bracket as a bilinear map. -/
def bracket : B →ₗ[F] B →ₗ[F] B := LinearMap.mul F B - (LinearMap.mul F B).flip

theorem bracket_apply (a b : B) : bracket F B a b = a * b - b * a := rfl

/-- The certificate that some `N`-th powers do not commute, for any representation `σ` through
which `powRep ρ N` factors linearly. -/
noncomputable def nonCommCert {A : Type*} [Ring A] [Algebra F A] (ρ : Γ →* B) (N : ℕ)
    (σ : Γ →* A) (π : A →ₗ[F] ⨂[F] _ : Fin N, B) (hπ : ∀ g, π (σ g) = powRep F ρ N g)
    (hne : ∃ g h : Γ, ρ (g ^ N) * ρ (h ^ N) ≠ ρ (h ^ N) * ρ (g ^ N)) :
    NonCommCert (F := F) σ N B where
  b := (bracket F B).compl₁₂ (powLin F B N ∘ₗ π) (powLin F B N ∘ₗ π)
  zero g h e := by
    simp only [LinearMap.compl₁₂_apply, LinearMap.comp_apply, hπ, powLin_powRep, bracket_apply,
      ← map_mul, e, sub_self]
  nonzero := by
    obtain ⟨g, h, hgh⟩ := hne
    refine ⟨g, h, ?_⟩
    simpa [hπ, powLin_powRep, bracket_apply, sub_eq_zero] using hgh

/-! ### Translates of a function -/

/-- Right translation of functions. -/
def rtrans (g : Γ) : (Γ → F) →ₗ[F] (Γ → F) where
  toFun f x := f (x * g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem rtrans_apply (g x : Γ) (f : Γ → F) : rtrans g f x = f (x * g) := rfl

/-- The span of the right translates of `f`. -/
def transSpan (f : Γ → F) : Submodule F (Γ → F) := span F (Set.range fun g => rtrans g f)

theorem rtrans_mem_transSpan (f : Γ → F) (g : Γ) : rtrans g f ∈ transSpan f :=
  subset_span ⟨g, rfl⟩

theorem self_mem_transSpan (f : Γ → F) : f ∈ transSpan f := by
  convert rtrans_mem_transSpan f 1; funext x; simp

theorem rtrans_mem_of_mem {f u : Γ → F} (g : Γ) (hu : u ∈ transSpan f) :
    rtrans g u ∈ transSpan f := by
  have : transSpan f ≤ (transSpan f).comap (rtrans g) := by
    rw [transSpan, span_le]
    rintro _ ⟨h, rfl⟩
    have e : rtrans g (rtrans h f) = rtrans (g * h) f := by funext x; simp [mul_assoc]
    change rtrans g (rtrans h f) ∈ transSpan f
    rw [e]; exact rtrans_mem_transSpan f _
  exact this hu

/-- The representation on the span of the translates of `f`. -/
def transRep (f : Γ → F) : Γ →* Module.End F (transSpan f) where
  toFun g := (rtrans g).restrict fun _ => rtrans_mem_of_mem g
  map_one' := by ext u x; simp [LinearMap.restrict_apply]
  map_mul' g h := by ext u x; simp [LinearMap.restrict_apply, mul_assoc]

/-- The linear form recovering `f` from `transRep f`. -/
def transForm (f : Γ → F) : Module.End F (transSpan f) →ₗ[F] F where
  toFun T := (T ⟨f, self_mem_transSpan f⟩ : Γ → F) 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem transForm_transRep (f : Γ → F) (g : Γ) : transForm f (transRep f g) = f g := by
  change f (1 * g) = f g; rw [one_mul]

/-- A matrix coefficient of a finite-dimensional representation has finite-dimensional span of
translates. -/
theorem finite_transSpan [FiniteDimensional F B] (ρ : Γ →* B) (ℓ : B →ₗ[F] F) :
    FiniteDimensional F (transSpan fun g => ℓ (ρ g)) := by
  let Φ : Module.Dual F B →ₗ[F] (Γ → F) :=
    { toFun := fun m x => m (ρ x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have : transSpan (fun g => ℓ (ρ g)) ≤ LinearMap.range Φ := by
    rw [transSpan, span_le]
    rintro _ ⟨g, rfl⟩
    exact ⟨ℓ ∘ₗ LinearMap.mulRight F (ρ g), by funext x; simp [Φ]⟩
  exact Submodule.finiteDimensional_of_le this

end GapTheory
