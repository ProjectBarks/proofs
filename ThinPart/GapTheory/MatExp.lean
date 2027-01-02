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

public import ThinPart.GapTheory.Drift

@[expose] public section

set_option linter.all false

/-!
# Elementary facts on exponentials of real matrices
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace GapTheory

open Matrix NormedSpace Filter Topology

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

theorem hasSum_mexp (A : Matrix n n ℝ) :
    HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) • A ^ k) (exp A) := by
  open scoped Matrix.Norms.Operator in exact exp_series_hasSum_exp' A

/-- A linear image of `exp A` lies in every subspace containing the images of the powers. -/
theorem mexp_mem {V : Type*} [AddCommGroup V] [Module ℝ V] (φ : Matrix n n ℝ →ₗ[ℝ] V)
    (W : Submodule ℝ V) {A : Matrix n n ℝ} (h : ∀ k : ℕ, φ (A ^ k) ∈ W) : φ (exp A) ∈ W :=
  show exp A ∈ W.comap φ from
    (W.comap φ).isClosed_of_finiteDimensional.mem_of_tendsto (hasSum_mexp A)
      (Eventually.of_forall fun s => Submodule.sum_mem _ fun k _ =>
        Submodule.smul_mem _ _ (h k))

/-- If `φ (A ^ k) - φ 1 ∈ W` for all `k`, the same holds for `exp A`. -/
theorem mexp_sub_mem {V : Type*} [AddCommGroup V] [Module ℝ V] (φ : Matrix n n ℝ →ₗ[ℝ] V)
    (W : Submodule ℝ V) {A : Matrix n n ℝ} (h : ∀ k : ℕ, φ (A ^ (k + 1)) ∈ W) :
    φ (exp A) - φ 1 ∈ W := by
  let Z : Submodule ℝ (Matrix n n ℝ) := Submodule.span ℝ (Set.range fun k : ℕ => A ^ (k + 1))
  have hZ : Z ≤ W.comap φ := by
    rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; exact h k
  have h3 : HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) • A ^ k - if k = 0 then 1 else 0)
      (exp A - 1) := (hasSum_mexp A).sub (hasSum_ite_eq 0 1)
  have : exp A - 1 ∈ Z := by
    refine Z.isClosed_of_finiteDimensional.mem_of_tendsto h3
      (Eventually.of_forall fun s => Submodule.sum_mem _ fun k _ => ?_)
    cases k with
    | zero => simp
    | succ k => simpa using Z.smul_mem _ (Submodule.subset_span ⟨k, rfl⟩)
  rw [← map_sub]; exact hZ this

/-- Evaluation at a vector. -/
def evAt (u : n → ℝ) : Matrix n n ℝ →ₗ[ℝ] (n → ℝ) where
  toFun A := A *ᵥ u
  map_add' A B := add_mulVec A B u
  map_smul' c A := smul_mulVec c A u

theorem evAt_apply (u : n → ℝ) (A : Matrix n n ℝ) : evAt u A = A *ᵥ u := rfl

theorem mexp_mulVec_of_eq_zero {A : Matrix n n ℝ} {u : n → ℝ} (h : A *ᵥ u = 0) :
    exp A *ᵥ u = u := by
  have := mexp_sub_mem (evAt u) ⊥ (A := A) fun k => by
    simp [evAt_apply, pow_succ, ← mulVec_mulVec, h]
  simpa [evAt_apply, sub_eq_zero] using this

theorem mexp_mulVec_sub_mem {A : Matrix n n ℝ} {W : Submodule ℝ (n → ℝ)}
    (h : ∀ v, A *ᵥ v ∈ W) (u : n → ℝ) : exp A *ᵥ u - u ∈ W := by
  have := mexp_sub_mem (evAt u) W (A := A) fun k => by
    rw [evAt_apply, pow_succ', ← mulVec_mulVec]; exact h _
  simpa [evAt_apply] using this

theorem mexp_mulVec_mem {A : Matrix n n ℝ} {W : Submodule ℝ (n → ℝ)}
    (h : ∀ v ∈ W, A *ᵥ v ∈ W) {u : n → ℝ} (hu : u ∈ W) : exp A *ᵥ u ∈ W := by
  refine mexp_mem (evAt u) W fun k => ?_
  rw [evAt_apply]
  induction k with
  | zero => simpa using hu
  | succ k ih => rw [pow_succ', ← mulVec_mulVec]; exact h _ ih

theorem mexp_add_neg (A : Matrix n n ℝ) : exp A * exp (-A) = 1 := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl A).neg_right, add_neg_cancel, exp_zero]

theorem mexp_neg_add (A : Matrix n n ℝ) : exp (-A) * exp A = 1 := by
  simpa using mexp_add_neg (-A)

theorem mexp_two_smul (t : ℝ) (A : Matrix n n ℝ) :
    exp ((2 * t) • A) = exp (t • A) * exp (t • A) := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul, two_mul]

/-- Algebra maps between matrix algebras commute with `exp`. -/
theorem map_mexp (f : Matrix n n ℝ →ₐ[ℝ] Matrix m m ℝ) (A : Matrix n n ℝ) :
    f (exp A) = exp (f A) := by
  have h1 : HasSum (fun k : ℕ => f (((k.factorial : ℝ)⁻¹) • A ^ k)) (f (exp A)) :=
    (hasSum_mexp A).map f.toRingHom.toAddMonoidHom f.toLinearMap.continuous_of_finiteDimensional
  simp only [map_smul, map_pow] at h1
  exact h1.unique (hasSum_mexp _)

theorem tendsto_mexp_slope (A : Matrix n n ℝ) :
    Tendsto (fun t : ℝ => t⁻¹ • (exp (t • A) - 1)) (𝓝[≠] 0) (𝓝 A) := by
  open scoped Matrix.Norms.Operator in
  have h := (hasDerivAt_exp_smul_const (𝕂 := ℝ) A 0).tendsto_slope_zero
  simp only [zero_add, zero_smul, exp_zero, one_mul] at h
  exact h

/-- If the line through `u` is stable under `exp (t A)` for all `t`, it is stable under `A`. -/
theorem par_of_mexp {A : Matrix n n ℝ} {u : n → ℝ} (h : ∀ t : ℝ, Par (exp (t • A) *ᵥ u) u) :
    Par (A *ᵥ u) u := by
  have hc : Continuous (evAt u) := (evAt u).continuous_of_finiteDimensional
  have h1 := (hc.tendsto A).comp (tendsto_mexp_slope A)
  have : A *ᵥ u ∈ (ℝ ∙ u) := by
    refine (ℝ ∙ u).isClosed_of_finiteDimensional.mem_of_tendsto h1
      (Eventually.of_forall fun t => ?_)
    obtain ⟨c, hc⟩ := h t
    change (t⁻¹ • (exp (t • A) - 1)) *ᵥ u ∈ (ℝ ∙ u)
    rw [smul_mulVec, sub_mulVec, hc, one_mulVec]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.smul_mem _ _
      (Submodule.mem_span_singleton_self u)) (Submodule.mem_span_singleton_self u))
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 this
  exact ⟨c, hc.symm⟩

/-- A property of `exp (t A) - 1` passes to `A` in the limit. -/
theorem mem_of_mexp_sub_mem {V : Type*} [AddCommGroup V] [Module ℝ V]
    (φ : Matrix n n ℝ →ₗ[ℝ] V) (W : Submodule ℝ V) {A : Matrix n n ℝ}
    (h : ∀ t : ℝ, φ (exp (t • A) - 1) ∈ W) : φ A ∈ W :=
  show A ∈ W.comap φ from
    (W.comap φ).isClosed_of_finiteDimensional.mem_of_tendsto (tendsto_mexp_slope A)
      (Eventually.of_forall fun t => Submodule.smul_mem _ _ (h t))

theorem mulVec_mem_of_mexp {A : Matrix n n ℝ} {W : Submodule ℝ (n → ℝ)} {u : n → ℝ}
    (hu : u ∈ W) (h : ∀ t : ℝ, exp (t • A) *ᵥ u ∈ W) : A *ᵥ u ∈ W :=
  mem_of_mexp_sub_mem (evAt u) W fun t => by
    rw [evAt_apply, sub_mulVec, one_mulVec]; exact W.sub_mem (h t) hu

/-- Intertwining passes to exponentials. -/
theorem mul_mexp_eq {M X Y : Matrix n n ℝ} (h : M * X = Y * M) : M * exp X = exp Y * M := by
  have hp : ∀ k : ℕ, M * X ^ k = Y ^ k * M := fun k => SemiconjBy.pow_right h k
  have h1 := (hasSum_mexp X).mul_left M
  have h2 := (hasSum_mexp Y).mul_right M
  simp only [mul_smul_comm, hp] at h1
  simp only [smul_mul_assoc] at h2
  exact h1.unique h2

/-- Intertwining descends from exponentials. -/
theorem mul_eq_of_mexp {M X Y : Matrix n n ℝ}
    (h : ∀ t : ℝ, M * exp (t • X) = exp (t • Y) * M) : M * X = Y * M := by
  refine tendsto_nhds_unique ((tendsto_mexp_slope X).const_mul M)
    (((tendsto_mexp_slope Y).mul_const M).congr fun t => ?_)
  rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, h, mul_one, one_mul]

end GapTheory
