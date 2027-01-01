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

public import QuaternionKernel.Iface.Arith

/-!
# Strong approximation, embedding and Stark's lemmas

Strong approximation is proved in `QuaternionKernel.Approx` and the embedding theorem in
`QuaternionKernel.Embed`. Stark's lemmas are stated only: `QuaternionKernel.Zeta` proves the bound they
were meant to give by another route, and the main theorem does not use them.
-/

@[expose] public section

open NumberField

namespace QuaternionKernel

noncomputable section

/-- **Strong approximation** (Voight, Main Theorem 28.5.3): `G(k)` is dense in
`G(A_S)`. -/
def StrongApprox (Z : Setup) : Prop :=
  ∀ (T : Finset Z.Out) (g : ∀ v : Z.Out, Z.Gv v.1) (l : Z.Lev),
    ∃ x : Z.G, (∀ v ∈ T, Z.InKl v.1 l ((g v)⁻¹ * Z.toLoc v.1 x)) ∧
      ∀ v : Z.Out, v ∉ T → Z.InK v.1 0 (Z.toLoc v.1 x)

/-- **Embedding** (Voight, Proposition 14.6.7). -/
def EmbedThm (Q : Alg) : Prop := ∀ F : Q.k, Embeddable Q F → ∃ r : Q.D, IsRoot Q F r

/-! ## Stark's lemmas -/

namespace Stark

open Module

/-- The half plane `Re s > 0`. -/
def halfPlane : Set ℂ := {s | 0 < s.re}

/-- `f` is the holomorphic continuation of `(s - 1) ζ_M(s)` to `Re s > 0`. -/
def IsCont (M : Type) [Field M] [NumberField M] (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f halfPlane ∧ ∀ s : ℂ, 1 < s.re → f s = (s - 1) * dedekindZeta M s

/-- `M` is the compositum over `k` of two distinct quadratic extensions `L₁`, `L₂`. -/
def IsCompositum (k L₁ L₂ M : Type) [Field k] [Field L₁] [Field L₂] [Field M]
    [Algebra k L₁] [Algebra k L₂] [Algebra k M] : Prop :=
  finrank k L₁ = 2 ∧ finrank k L₂ = 2 ∧ finrank k M = 4 ∧
    Nonempty (L₁ →ₐ[k] M) ∧ Nonempty (L₂ →ₐ[k] M) ∧ IsEmpty (L₂ →ₐ[k] L₁)

/-- `ζ_L / ζ_k` extends holomorphically to `Re s > 0`. -/
def Factors (k L : Type) [Field k] [NumberField k] [Field L] [NumberField L] : Prop :=
  ∃ g : ℂ → ℂ, DifferentiableOn ℂ g halfPlane ∧
    ∀ s : ℂ, 1 < s.re → dedekindZeta L s = dedekindZeta k s * g s

/-- `ζ_k ζ_M / (ζ_{L₁} ζ_{L₂})` extends holomorphically to `Re s > 0`. -/
def FactorsComp (k L₁ L₂ M : Type) [Field k] [NumberField k] [Field L₁] [NumberField L₁]
    [Field L₂] [NumberField L₂] [Field M] [NumberField M] : Prop :=
  ∃ g : ℂ → ℂ, DifferentiableOn ℂ g halfPlane ∧
    ∀ s : ℂ, 1 < s.re →
      dedekindZeta M s * dedekindZeta k s = dedekindZeta L₁ s * dedekindZeta L₂ s * g s

/-- `f` has a real zero in `[b, 1)`. -/
def HasZero (f : ℂ → ℂ) (b : ℝ) : Prop := ∃ β : ℝ, b ≤ β ∧ β < 1 ∧ f β = 0

/-- Continuation and factorization. -/
structure FactorInputs (k : Type) [Field k] [NumberField k] : Prop where
  cont : ∃ f, IsCont k f
  contQuad : ∀ (L : Type) [Field L] [NumberField L] [Algebra k L], finrank k L = 2 →
    ∃ f, IsCont L f
  factor : ∀ (L : Type) [Field L] [NumberField L] [Algebra k L], finrank k L = 2 → Factors k L
  contComp : ∀ (L₁ L₂ M : Type) [Field L₁] [NumberField L₁] [Algebra k L₁] [Field L₂]
    [NumberField L₂] [Algebra k L₂] [Field M] [NumberField M] [Algebra k M],
    IsCompositum k L₁ L₂ M → ∃ f, IsCont M f
  factorComp : ∀ (L₁ L₂ M : Type) [Field L₁] [NumberField L₁] [Algebra k L₁] [Field L₂]
    [NumberField L₂] [Algebra k L₂] [Field M] [NumberField M] [Algebra k M],
    IsCompositum k L₁ L₂ M → FactorsComp k L₁ L₂ M

/-- `1 / (4 log |disc M|)`. -/
def width (M : Type) [Field M] [NumberField M] : ℝ := 1 / (4 * Real.log (absDisc M))

/-- The region of Stark's Lemma 3. -/
def InRegion (M : Type) [Field M] [NumberField M] (s : ℂ) : Prop :=
  1 - width M ≤ s.re ∧ |s.im| ≤ width M

/-- **Stark, Lemma 3.** -/
def Lemma3 (M : Type) [Field M] [NumberField M] (f : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, InRegion M s → f s = 0 →
    s.im = 0 ∧ deriv f s ≠ 0 ∧ ∀ t : ℂ, InRegion M t → f t = 0 → t = s

/-- **Stark, Lemma 4.** -/
def Lemma4 (M : Type) [Field M] [NumberField M] (c : ℝ) (f : ℂ → ℂ) : Prop :=
  (∀ β : ℝ, 1 - width M ≤ β → β < 1 → f β = 0 → c * (1 - β) < dedekindZeta_residue M) ∧
    (¬ HasZero f (1 - width M) → c * width M < dedekindZeta_residue M)

end Stark

/-- The analytic inputs of Lemma 18. -/
structure StarkInputs (k : Type) [Field k] [NumberField k] : Prop where
  factors : Stark.FactorInputs k
  lemma3 : ∀ (L₁ L₂ M : Type) [Field L₁] [NumberField L₁] [Algebra k L₁] [Field L₂]
    [NumberField L₂] [Algebra k L₂] [Field M] [NumberField M] [Algebra k M],
    Stark.IsCompositum k L₁ L₂ M → ∀ f, Stark.IsCont M f → Stark.Lemma3 M f
  lemma4 : ∃ c : ℝ, 0 < c ∧ ∀ (L : Type) [Field L] [NumberField L] [Algebra k L],
    Module.finrank k L = 2 → ∀ f, Stark.IsCont L f → Stark.Lemma4 L c f

end

end QuaternionKernel
