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

public import FunctionFieldKernel.Crit.Defs
public import FunctionFieldKernel.Crit.Tests.Decompose

/-!
# The right regular representation of a finite group

`l²(Q)` with the action by right translation, and the dictionary between its irreducible
subspaces and the constituents `IsConstituent` of the shared definitions.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace Crit.Tests

set_option linter.unusedSectionVars false

noncomputable section

variable {Q : Type} [Group Q] [Fintype Q]

/-- Right translation on `l²(Q)`: `(reg Q s f) x = f (x * s)`. -/
def reg (Q : Type) [Group Q] [Fintype Q] : URep Q (EuclideanSpace ℂ Q) where
  toFun s := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.mulRight s).symm
  map_one' := by
    ext f x
    change f (x * 1) = f x
    rw [mul_one]
  map_mul' s t := by
    ext f x
    change f (x * (s * t)) = f (x * s * t)
    rw [mul_assoc]

@[simp] theorem reg_apply (s : Q) (f : EuclideanSpace ℂ Q) (x : Q) : reg Q s f x = f (x * s) :=
  rfl

theorem ofLp_reg (s : Q) (f : EuclideanSpace ℂ Q) : (reg Q s f).ofLp = rtrans s f.ofLp := by
  funext x; simp [rtrans]

theorem l2norm_ofLp (f : EuclideanSpace ℂ Q) : l2norm f.ofLp = ‖f‖ := by
  rw [l2norm, ← EuclideanSpace.norm_sq_eq, Real.sqrt_sq (norm_nonneg _)]

/-- The identification of `l²(Q)` with plain functions. -/
abbrev toFn (Q : Type) : EuclideanSpace ℂ Q ≃ₗ[ℂ] (Q → ℂ) := WithLp.linearEquiv 2 ℂ (Q → ℂ)

/-- A subspace of plain functions, viewed in `l²(Q)`. -/
def up (U : Submodule ℂ (Q → ℂ)) : Submodule ℂ (EuclideanSpace ℂ Q) :=
  U.comap (toFn Q).toLinearMap

/-- A subspace of `l²(Q)`, viewed as plain functions. -/
def down (W : Submodule ℂ (EuclideanSpace ℂ Q)) : Submodule ℂ (Q → ℂ) :=
  W.comap (toFn Q).symm.toLinearMap

@[simp] theorem mem_up {U : Submodule ℂ (Q → ℂ)} {f : EuclideanSpace ℂ Q} :
    f ∈ up U ↔ f.ofLp ∈ U := Iff.rfl

@[simp] theorem mem_down {W : Submodule ℂ (EuclideanSpace ℂ Q)} {f : Q → ℂ} :
    f ∈ down W ↔ WithLp.toLp 2 f ∈ W := Iff.rfl

@[simp] theorem up_down (W : Submodule ℂ (EuclideanSpace ℂ Q)) : up (down W) = W := rfl
@[simp] theorem down_up (U : Submodule ℂ (Q → ℂ)) : down (up U) = U := rfl

theorem stable_iff {W : Submodule ℂ (EuclideanSpace ℂ Q)} :
    Stable (reg Q) W ↔ Crit.Invariant (down W) := by
  constructor
  · intro h s f hf
    have := h s _ hf
    rw [← up_down W, mem_up, ofLp_reg] at this
    exact this
  · intro h s f hf
    rw [← up_down W, mem_up, ofLp_reg]
    exact h s _ hf

theorem stable_up_translateSpan (fn : Q → ℝ) : Stable (reg Q) (up (translateSpan fn)) := by
  rw [stable_iff, down_up]
  intro s f hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨t, rfl⟩ := hf
    exact Submodule.subset_span ⟨s * t, by funext x; simp [rtrans, mul_assoc]⟩
  | zero => exact Submodule.zero_mem _
  | add f g _ _ hf hg => exact Submodule.add_mem _ hf hg
  | smul c f _ hf => exact Submodule.smul_mem _ c hf

theorem isConstituent_down {fn : Q → ℝ} {W : Submodule ℂ (EuclideanSpace ℂ Q)}
    (hle : W ≤ up (translateSpan fn)) (hW : Irreducible (reg Q) W) :
    IsConstituent fn (down W) := by
  refine ⟨fun f hf => hle hf, stable_iff.mp hW.2.1, fun h => hW.1 ?_, fun Z hZ hZi => ?_⟩
  · rw [← up_down W, h, up, Submodule.comap_bot, LinearEquiv.ker]
  · rcases hW.2.2 (up Z) (fun f hf => hZ hf) (stable_iff.mpr hZi) with h | h
    · exact Or.inl (by
      rw [← down_up Z, h, down, Submodule.comap_bot, LinearEquiv.ker])
    · exact Or.inr (by rw [← h]; rfl)

/-- The pullback of an irreducible constituent along a surjection is displacing. -/
theorem displacing_restrict {G : Type} [Group G] (φ : G →* Q) (hφ : Function.Surjective φ)
    {fn : Q → ℝ} {η : ℝ} (hd : ConstituentsDisplacing fn η)
    {W : Submodule ℂ (EuclideanSpace ℂ Q)} (hle : W ≤ up (translateSpan fn))
    (hW : Irreducible (reg Q) W) : Displacing (E := W) (hW.2.1.restrict.comp φ) η := by
  intro S hS v hv
  have hv' : ‖(v : EuclideanSpace ℂ Q)‖ = 1 := hv
  have hne : (v : EuclideanSpace ℂ Q).ofLp ≠ 0 := fun h => by
    have : (v : EuclideanSpace ℂ Q) = 0 := WithLp.ofLp_injective 2 h
    rw [this, norm_zero] at hv'; exact zero_ne_one hv'
  obtain ⟨_, ⟨s, hs, rfl⟩, hle'⟩ := hd _ (isConstituent_down hle hW) _
    (closure_image_eq_top φ hφ hS) _ v.2 hne
  refine ⟨s, hs, ?_⟩
  change η ≤ ‖reg Q (φ s) v - v‖
  rw [← l2norm_ofLp]
  rw [l2norm_ofLp, hv', mul_one, ← ofLp_reg] at hle'
  exact hle'

/-- The function of a test as a vector of `l²(Q)`. -/
def vec (fn : Q → ℝ) : EuclideanSpace ℂ Q := WithLp.toLp 2 fun x => (fn x : ℂ)

theorem vec_mem (fn : Q → ℝ) : vec fn ∈ up (translateSpan fn) :=
  Submodule.subset_span ⟨1, by funext x; simp [rtrans, vec]⟩

theorem norm_vec_le {fn : Q → ℝ} (hfn : ∀ x, -1 ≤ fn x ∧ fn x ≤ 1) :
    ‖vec fn‖ ≤ Real.sqrt (Fintype.card Q) := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ((Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun x _ => ?_).trans ?_)
  · have : ‖vec fn x‖ ≤ 1 := by
      simpa [vec] using abs_le.mpr (hfn x)
    exact pow_le_one₀ (norm_nonneg _) this
  · simp

end

end Crit.Tests
