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

@[expose] public section

set_option linter.all false

/-!
# Burnside's theorem on matrix algebras

A subalgebra of `Matrix n n F` over an algebraically closed field that leaves no nontrivial
subspace invariant is the whole matrix algebra. Over an arbitrary field, the same holds if
irreducibility persists over the algebraic closure.
-/

set_option autoImplicit false
set_option linter.all false

namespace LieArith

open Module Finset Matrix Submodule

noncomputable section

/-- No nontrivial subspace is invariant under the set `S` of matrices. -/
def Irred {F n : Type*} [Field F] [Fintype n] (S : Set (Matrix n n F)) : Prop :=
  ∀ W : Submodule F (n → F), (∀ A ∈ S, ∀ v ∈ W, A *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤

section Closed

variable {F n : Type*} [Field F] [Fintype n] [DecidableEq n] {A : Subalgebra F (Matrix n n F)}

theorem Irred.exists_mulVec (hA : Irred (A : Set (Matrix n n F))) {v : n → F} (hv : v ≠ 0)
    (w : n → F) : ∃ a ∈ A, a *ᵥ v = w := by
  let W : Submodule F (n → F) := A.toSubmodule.map (toLin'.toLinearMap.flip v)
  have hW : ∀ a ∈ A, a *ᵥ v ∈ W := fun a ha => ⟨a, ha, rfl⟩
  rcases hA W (by rintro b hb _ ⟨a, ha, rfl⟩; exact ⟨b * a, A.mul_mem hb ha, (mulVec_mulVec _ _ _).symm⟩)
    with h | h
  · exact absurd (by simpa [h] using hW 1 (one_mem A)) hv
  · obtain ⟨a, ha, e⟩ : w ∈ W := h ▸ mem_top
    exact ⟨a, ha, e⟩

theorem Irred.exists_vecMul (hA : Irred (A : Set (Matrix n n F))) {f : n → F} (hf : f ≠ 0)
    (g : n → F) : ∃ a ∈ A, f ᵥ* a = g := by
  let W : Submodule F (n → F) := A.toSubmodule.map ((mulVecBilin F F).flip f ∘ₗ
    (transposeLinearEquiv n n F F).toLinearMap)
  have hW : ∀ a ∈ A, f ᵥ* a ∈ W := fun a ha => ⟨a, ha, mulVec_transpose a f⟩
  by_contra hne
  have hne' : W ≠ ⊤ := fun h => by
    obtain ⟨a, ha, e⟩ : g ∈ W := h ▸ mem_top
    exact hne ⟨a, ha, (mulVec_transpose a f).symm.trans e⟩
  obtain ⟨φ, hφ, hle⟩ := W.exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 hne')
  let v : n → F := fun i => φ (Pi.single i 1)
  have hv : ∀ x, x ⬝ᵥ v = φ x := fun x => by
    conv_rhs => rw [pi_eq_sum_univ' x]
    simp [dotProduct, v]
  have hv0 : v ≠ 0 := fun h => hφ (LinearMap.ext fun x => by rw [← hv, h]; simp)
  have key : ∀ a ∈ A, f ⬝ᵥ (a *ᵥ v) = 0 := fun a ha => by
    rw [dotProduct_mulVec, hv]; exact hle (hW a ha)
  apply hf
  ext i
  obtain ⟨a, ha, e⟩ := hA.exists_mulVec hv0 (Pi.single i 1)
  simpa [e] using key a ha

theorem exists_mulVec_ne_zero {a : Matrix n n F} (ha : a ≠ 0) : ∃ v, a *ᵥ v ≠ 0 := by
  by_contra! h
  exact ha (toLin'.injective (LinearMap.ext fun v => by simpa using h v))

/-- The rank of a matrix. -/
def rk (a : Matrix n n F) : ℕ := finrank F (LinearMap.range (toLin' a))

variable [IsAlgClosed F]

/-- An irreducible algebra contains a matrix of rank one. -/
theorem Irred.exists_rankOne [Nonempty n] (hA : Irred (A : Set (Matrix n n F))) :
    ∃ u f : n → F, u ≠ 0 ∧ f ≠ 0 ∧ vecMulVec u f ∈ A := by
  classical
  have hex : ∃ r, ∃ a ∈ A, a ≠ 0 ∧ rk a = r := ⟨_, 1, one_mem A, one_ne_zero, rfl⟩
  obtain ⟨a, ha, ha0, hr⟩ := Nat.find_spec hex
  obtain ⟨x, hx⟩ := exists_mulVec_ne_zero ha0
  -- every vector in the image is a multiple of `a x`
  have hdep : ∀ y, ∃ c : F, a *ᵥ y = c • (a *ᵥ x) := by
    intro y
    by_contra! hy
    obtain ⟨b, hb, hbx⟩ := hA.exists_mulVec hx y
    let W := LinearMap.range (toLin' a)
    have : Nontrivial W := ⟨⟨⟨_, x, rfl⟩, 0, fun h => hx (congrArg Subtype.val h)⟩⟩
    let T : End F W := (toLin' (a * b)).restrict (p := W) (q := W) fun v _ =>
      ⟨b *ᵥ v, by simp [mulVec_mulVec]⟩
    obtain ⟨c, hc⟩ := T.exists_eigenvalue
    obtain ⟨⟨_, z, rfl⟩, hz⟩ := hc.exists_hasEigenvector
    have hz' : (a * b) *ᵥ (a *ᵥ z) = c • (a *ᵥ z) := congrArg Subtype.val hz.apply_eq_smul
    have hz0 : a *ᵥ z ≠ 0 := fun h => hz.2 (Subtype.ext h)
    let a' := (a * b - c • 1) * a
    have ha' : a' ∈ A := mul_mem (sub_mem (mul_mem ha hb) (A.smul_mem (one_mem A) c)) ha
    have happ : ∀ v, a' *ᵥ v = a *ᵥ (b *ᵥ (a *ᵥ v)) - c • (a *ᵥ v) := fun v => by
      simp [a', ← mulVec_mulVec, sub_mulVec, smul_mulVec]
    have ha'0 : a' ≠ 0 := fun h => hy c (by
      have := happ x
      rw [h, zero_mulVec, hbx] at this
      exact (sub_eq_zero.1 this.symm))
    refine Nat.find_min hex ?_ ⟨a', ha', ha'0, rfl⟩
    rw [← hr]
    -- `a'` factors through `W` with a kernel
    let T' : W →ₗ[F] n → F := toLin' (a * b - c • 1) ∘ₗ W.subtype
    have hrange : LinearMap.range (toLin' a') = LinearMap.range T' := by
      simp only [T', a', W, toLin'_mul, LinearMap.range_comp, range_subtype, Submodule.map_top]
    have hker : LinearMap.ker T' ≠ ⊥ := fun h => by
      have : (⟨_, z, rfl⟩ : W) ∈ LinearMap.ker T' := by
        change (a * b - c • 1) *ᵥ (a *ᵥ z) = 0
        rw [sub_mulVec, hz', smul_mulVec, one_mulVec, sub_self]
      rw [h, mem_bot] at this
      exact hz0 (congrArg Subtype.val this)
    have h1 := LinearMap.finrank_range_add_finrank_ker T'
    have h2 := Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.1 hker)
    rw [rk, rk, hrange]
    change _ < finrank F W
    omega
  -- write `a` as a rank one matrix
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  let f : n → F := ((a *ᵥ x) i)⁻¹ • a i
  have hf : ∀ y, a *ᵥ y = (f ⬝ᵥ y) • (a *ᵥ x) := fun y => by
    obtain ⟨c, hc⟩ := hdep y
    have : f ⬝ᵥ y = c := by
      rw [smul_dotProduct, show a i ⬝ᵥ y = (a *ᵥ y) i from rfl, hc]
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
      field_simp
    rw [this, hc]
  have he : vecMulVec (a *ᵥ x) f = a := toLin'.injective (LinearMap.ext fun y => by
    rw [toLin'_apply, toLin'_apply, vecMulVec_mulVec, hf y]; ext j; simp [mul_comm])
  have hf0 : f ≠ 0 := fun h => hx (by rw [hf x, h]; simp)
  exact ⟨_, f, hx, hf0, by rw [he]; exact ha⟩

/-- **Burnside's theorem.** -/
theorem Irred.eq_top (hA : Irred (A : Set (Matrix n n F))) : A = ⊤ := by
  rcases isEmpty_or_nonempty n with _ | _
  · exact eq_top_iff.2 fun M _ => Subsingleton.elim (0 : Matrix n n F) M ▸ zero_mem A
  obtain ⟨u, f, hu, hf, h⟩ := hA.exists_rankOne
  have hall : ∀ i j, single i j (1 : F) ∈ A := fun i j => by
    obtain ⟨b, hb, e⟩ := hA.exists_mulVec hu (Pi.single i 1)
    obtain ⟨c, hc, e'⟩ := hA.exists_vecMul hf (Pi.single j 1)
    have := mul_mem (mul_mem hb h) hc
    rwa [mul_vecMulVec, vecMulVec_mul, e, e', ← single_eq_single_vecMulVec_single] at this
  refine eq_top_iff.2 fun M _ => ?_
  rw [matrix_eq_sum_single M]
  refine sum_mem fun i _ => sum_mem fun j _ => ?_
  simpa using A.smul_mem (hall i j) (M i j)

end Closed

/-! ### Descent -/

section Descent

variable {K F n : Type*} [Field K] [Field F] [Algebra K F] [Fintype n] [DecidableEq n]

/-- If the span of the image of a subspace of matrices over an extension field is everything,
the subspace is everything. -/
theorem eq_top_of_span_map {W : Submodule K (Matrix n n K)}
    (h : span F ((fun M : Matrix n n K => M.map (algebraMap K F)) '' W) = ⊤) : W = ⊤ := by
  by_contra hne
  obtain ⟨φ, hφ, hle⟩ := W.exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 hne)
  let C : Matrix n n K := Matrix.of fun i j => φ (single j i 1)
  have hC : ∀ M, (C * M).trace = φ M := fun M => by
    conv_rhs => rw [matrix_eq_sum_single M]
    simp only [map_sum, trace, Matrix.diag, Matrix.mul_apply, C, of_apply]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]
  have : ∀ M : Matrix n n F, (C.map (algebraMap K F) * M).trace = 0 := fun M => by
    have hM : M ∈ span F ((fun M : Matrix n n K => M.map (algebraMap K F)) '' W) := h ▸ mem_top
    induction hM using span_induction with
    | mem M hM =>
      obtain ⟨M, hM, rfl⟩ := hM
      have : φ M = 0 := hle hM
      rw [← Matrix.map_mul, ← AddMonoidHom.map_trace, hC, this, map_zero]
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add, trace_add, hx, hy, add_zero]
    | smul c x _ hx => rw [mul_smul_comm, trace_smul, hx, smul_zero]
  refine hφ (LinearMap.ext fun M => ?_)
  have := this (M.map (algebraMap K F))
  rw [← Matrix.map_mul, ← AddMonoidHom.map_trace, hC] at this
  simpa using this

/-- The monoid generated by a set of matrices, mapped to an extension field. -/
theorem span_closure_eq_top [IsAlgClosed F] (S : Set (Matrix n n K))
    (hS : Irred ((fun M : Matrix n n K => M.map (algebraMap K F)) '' S)) :
    span K (Submonoid.closure S : Set (Matrix n n K)) = ⊤ := by
  let ι : Matrix n n K →+* Matrix n n F := (algebraMap K F).mapMatrix
  refine eq_top_of_span_map (F := F) ?_
  have htop : Algebra.adjoin F (ι '' S) = ⊤ :=
    Irred.eq_top fun W hW => hS W fun M hM => hW M (Algebra.subset_adjoin hM)
  rw [eq_top_iff, ← Algebra.top_toSubmodule, ← htop, Algebra.adjoin_eq_span,
    ← MonoidHom.map_mclosure]
  exact span_mono (Set.image_mono subset_span)

end Descent

end

end LieArith
