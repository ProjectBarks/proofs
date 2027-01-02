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
# Families spanning an algebra are determined by their trace invariants

Let `A` carry a bilinear multiplication `μ` and a bilinear form `β`, and let `b` be a basis
such that the Gram matrix `β (b i) (b j)` is invertible. The values `β (b i) (b j)` and
`β (μ (b i) (b j)) (b k)` determine the structure constants of `μ` in the basis `b`
(`equiv_map_mul`). For matrix algebras with the trace form, two such bases with equal traces
of double and triple products are conjugate (`exists_conj_of_trace_eq`).
-/

set_option autoImplicit false
set_option linter.all false

namespace LieArith

open Module Finset Matrix

noncomputable section

section General

variable {K A A' ι : Type*} [Field K] [AddCommGroup A] [Module K A] [AddCommGroup A']
  [Module K A'] [Fintype ι] [DecidableEq ι]

/-- The Gram matrix of a family. -/
def gram (β : A →ₗ[K] A →ₗ[K] K) (b : ι → A) : Matrix ι ι K := Matrix.of fun i j => β (b i) (b j)

@[simp] theorem gram_apply (β : A →ₗ[K] A →ₗ[K] K) (b : ι → A) (i j : ι) :
    gram β b i j = β (b i) (b j) := rfl

/-- The coordinates of `x` are recovered from its pairings with a basis. -/
theorem repr_vecMul_gram (β : A →ₗ[K] A →ₗ[K] K) (b : Basis ι K A) (x : A) :
    (fun i => b.repr x i) ᵥ* gram β b = fun k => β x (b k) := by
  ext k
  have : β x (b k) = β (∑ i, b.repr x i • b i) (b k) := by rw [b.sum_repr]
  rw [this]
  simp only [vecMul, dotProduct, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, gram_apply]

theorem ext_of_gram {β : A →ₗ[K] A →ₗ[K] K} {b : Basis ι K A} (hG : (gram β b).det ≠ 0)
    {x y : A} (h : ∀ k, β x (b k) = β y (b k)) : x = y := by
  have h1 : (fun i => b.repr x i) ᵥ* gram β b = (fun i => b.repr y i) ᵥ* gram β b := by
    rw [repr_vecMul_gram, repr_vecMul_gram]; exact funext h
  have h2 := congrArg (· ᵥ* (gram β b)⁻¹) h1
  simp only [vecMul_vecMul, mul_nonsing_inv _ (Ne.isUnit hG), vecMul_one] at h2
  exact b.repr.injective (Finsupp.ext (congrFun h2))

/-- A family of the right length with invertible Gram matrix is a basis. -/
theorem linearIndependent_of_gram {β : A →ₗ[K] A →ₗ[K] K} {b : ι → A}
    (hG : (gram β b).det ≠ 0) : LinearIndependent K b := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h1 : c ᵥ* gram β b = 0 := by
    ext k
    have := congrArg (fun x => β x (b k)) hc
    simpa [vecMul, dotProduct, map_sum, LinearMap.sum_apply] using this
  have h2 := congrArg (· ᵥ* (gram β b)⁻¹) h1
  simp only [vecMul_vecMul, mul_nonsing_inv _ (Ne.isUnit hG), vecMul_one, zero_vecMul] at h2
  exact congrFun h2

/-- The basis with given invertible Gram matrix. -/
def basisOfGram [FiniteDimensional K A] {β : A →ₗ[K] A →ₗ[K] K} {b : ι → A}
    (hG : (gram β b).det ≠ 0) (hcard : Fintype.card ι = finrank K A) : Basis ι K A :=
  basisOfLinearIndependentOfCardEqFinrank' b (linearIndependent_of_gram hG) hcard

@[simp] theorem coe_basisOfGram [FiniteDimensional K A] {β : A →ₗ[K] A →ₗ[K] K} {b : ι → A}
    (hG : (gram β b).det ≠ 0) (hcard : Fintype.card ι = finrank K A) :
    ⇑(basisOfGram hG hcard) = b := coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _

/-- A nondegenerate form has invertible Gram matrix in every basis. -/
theorem det_gram_ne_zero {β : A →ₗ[K] A →ₗ[K] K} (b : Basis ι K A)
    (hβ : ∀ x, (∀ y, β x y = 0) → x = 0) : (gram β b).det ≠ 0 := by
  intro h
  obtain ⟨c, hc0, hc⟩ := exists_vecMul_eq_zero_iff.2 h
  have hx : b.equivFun.symm c = 0 := by
    refine hβ _ fun y => ?_
    have : β (b.equivFun.symm c) = 0 := b.ext fun k => by
      have := congrFun hc k
      simpa [Basis.equivFun_symm_apply, vecMul, dotProduct, map_sum, LinearMap.sum_apply]
        using this
    rw [this]; rfl
  exact hc0 (b.equivFun.symm.map_eq_zero_iff.1 hx)

variable {β : A →ₗ[K] A →ₗ[K] K} {β' : A' →ₗ[K] A' →ₗ[K] K} {b : Basis ι K A}
  {b' : Basis ι K A'}

/-- The linear isomorphism matching two bases preserves the form. -/
theorem equiv_form (h2 : ∀ i j, β (b i) (b j) = β' (b' i) (b' j)) (x y : A) :
    β' (b.equiv b' (Equiv.refl ι) x) (b.equiv b' (Equiv.refl ι) y) = β x y := by
  let φ : A →ₗ[K] A' := b.equiv b' (Equiv.refl ι)
  have : β'.compl₁₂ φ φ = β := b.ext fun i => b.ext fun j => by simp [φ, h2]
  exact LinearMap.congr_fun₂ this x y

/-- An element is matched with the element having the same pairings. -/
theorem equiv_eq_of_form (hG : (gram β b).det ≠ 0)
    (h2 : ∀ i j, β (b i) (b j) = β' (b' i) (b' j)) {x : A} {x' : A'}
    (h : ∀ k, β x (b k) = β' x' (b' k)) : b.equiv b' (Equiv.refl ι) x = x' := by
  have hG' : (gram β' b').det ≠ 0 := by
    rwa [show gram β' b' = gram β b from Matrix.ext fun i j => (h2 i j).symm]
  refine ext_of_gram hG' fun k => ?_
  rw [← h, ← equiv_form h2 x (b k)]
  simp

/-- **Structure constants are determined by pairings of products.** -/
theorem equiv_map_mul {μ : A →ₗ[K] A →ₗ[K] A} {μ' : A' →ₗ[K] A' →ₗ[K] A'}
    (hG : (gram β b).det ≠ 0) (h2 : ∀ i j, β (b i) (b j) = β' (b' i) (b' j))
    (h3 : ∀ i j k, β (μ (b i) (b j)) (b k) = β' (μ' (b' i) (b' j)) (b' k)) (x y : A) :
    b.equiv b' (Equiv.refl ι) (μ x y) =
      μ' (b.equiv b' (Equiv.refl ι) x) (b.equiv b' (Equiv.refl ι) y) := by
  let φ : A →ₗ[K] A' := b.equiv b' (Equiv.refl ι)
  have : μ.compr₂ φ = μ'.compl₁₂ φ φ := b.ext fun i => b.ext fun j => by
    simpa [φ] using equiv_eq_of_form hG h2 (h3 i j)
  exact LinearMap.congr_fun₂ this x y

/-- The same for a linear operator. -/
theorem equiv_map_op {f : A →ₗ[K] A} {f' : A' →ₗ[K] A'}
    (hG : (gram β b).det ≠ 0) (h2 : ∀ i j, β (b i) (b j) = β' (b' i) (b' j))
    (h3 : ∀ i k, β (f (b i)) (b k) = β' (f' (b' i)) (b' k)) (x : A) :
    b.equiv b' (Equiv.refl ι) (f x) = f' (b.equiv b' (Equiv.refl ι) x) := by
  let φ : A →ₗ[K] A' := b.equiv b' (Equiv.refl ι)
  have : φ ∘ₗ f = f' ∘ₗ φ := b.ext fun i => by
    simpa [φ] using equiv_eq_of_form hG h2 (h3 i)
  exact LinearMap.congr_fun this x

end General

/-! ### Associative algebras -/

section Assoc

variable {K A A' ι : Type*} [Field K] [Ring A] [Algebra K A] [Ring A'] [Algebra K A']
  [Fintype ι] [DecidableEq ι]

/-- The trace form of a linear form. -/
def trForm (τ : A →ₗ[K] K) : A →ₗ[K] A →ₗ[K] K := (LinearMap.mul K A).compr₂ τ

@[simp] theorem trForm_apply (τ : A →ₗ[K] K) (x y : A) : trForm τ x y = τ (x * y) := rfl

/-- Two bases with equal traces of double and triple products correspond under an algebra
isomorphism. -/
theorem exists_algEquiv_of_trace_eq {τ : A →ₗ[K] K} {τ' : A' →ₗ[K] K} {b : Basis ι K A}
    {b' : Basis ι K A'} (hG : (gram (trForm τ) b).det ≠ 0)
    (h2 : ∀ i j, τ (b i * b j) = τ' (b' i * b' j))
    (h3 : ∀ i j k, τ (b i * b j * b k) = τ' (b' i * b' j * b' k)) :
    ∃ φ : A ≃ₐ[K] A', (∀ i, φ (b i) = b' i) ∧
      ∀ x x', (∀ k, τ (x * b k) = τ' (x' * b' k)) → φ x = x' :=
  have hm : ∀ x y, b.equiv b' (Equiv.refl ι) (x * y) =
      b.equiv b' (Equiv.refl ι) x * b.equiv b' (Equiv.refl ι) y :=
    equiv_map_mul (β := trForm τ) (β' := trForm τ') (μ := LinearMap.mul K A)
      (μ' := LinearMap.mul K A') hG h2 h3
  have h1 : b.equiv b' (Equiv.refl ι) 1 = 1 := by
    obtain ⟨x, hx⟩ := (b.equiv b' (Equiv.refl ι)).surjective 1
    rw [← mul_one (b.equiv b' (Equiv.refl ι) 1), ← hx, ← hm, one_mul]
  ⟨AlgEquiv.ofLinearEquiv (b.equiv b' (Equiv.refl ι)) h1 hm,
    fun i => by simp, fun _ _ h => equiv_eq_of_form (β' := trForm τ') hG h2 h⟩

end Assoc

/-! ### Matrix algebras -/

section Mat

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- **Every algebra endomorphism of a matrix algebra is inner.** -/
theorem exists_conj_of_algHom (φ : Matrix n n K →ₐ[K] Matrix n n K) :
    ∃ g : (Matrix n n K)ˣ, ∀ M, φ M = g * M * (g⁻¹ : (Matrix n n K)ˣ) := by
  rcases isEmpty_or_nonempty n with hn | ⟨⟨i₀⟩⟩
  · exact ⟨1, fun M => Subsingleton.elim _ _⟩
  let E : n → n → Matrix n n K := fun i j => single i j 1
  have hE : ∀ i j k, E i j * E j k = E i k := fun i j k => by simp [E]
  have hE' : ∀ i j k l, j ≠ k → E i j * E k l = 0 := fun i j k l h => by simp [E, h]
  have hφ : ∀ i j k, φ (E i j) * φ (E j k) = φ (E i k) := fun i j k => by rw [← map_mul, hE]
  have hφ' : ∀ i j k l, j ≠ k → φ (E i j) * φ (E k l) = 0 := fun i j k l h => by
    rw [← map_mul, hE' i j k l h, map_zero]
  obtain ⟨p, q, hpq⟩ : ∃ p q, φ (E i₀ i₀) p q ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : φ (E i₀ i₀) = 0 := by ext p q; exact h p q
    have h1 : ∀ j, φ (E j j) = 0 := fun j => by rw [← hE j i₀ j, ← hE j i₀ i₀, map_mul, map_mul,
      h0, mul_zero, zero_mul]
    have h2 : (1 : Matrix n n K) = 0 := by
      rw [← map_one φ, ← sum_single_one]
      exact (map_sum φ _ _).trans (sum_eq_zero fun j _ => h1 j)
    simpa using congrFun (congrFun h2 i₀) i₀
  let P : Matrix n n K := ∑ j, φ (E j i₀) * E q j
  have hP : ∀ a c, φ (E a c) * P = P * E a c := fun a c => by
    have e1 : φ (E a c) * P = φ (E a i₀) * E q c := by
      simp only [P, mul_sum, ← mul_assoc]
      rw [sum_eq_single c (fun j _ hj => by rw [hφ' a c j i₀ hj.symm, zero_mul]) (by simp), hφ]
    have e2 : P * E a c = φ (E a i₀) * E q c := by
      simp only [P, sum_mul, mul_assoc]
      rw [sum_eq_single a (fun j _ hj => by rw [hE' q j a c hj, mul_zero]) (by simp), hE]
    rw [e1, e2]
  have hsum : ∀ M : Matrix n n K, M = ∑ a, ∑ c, M a c • E a c := fun M => by
    conv_lhs => rw [matrix_eq_sum_single M]
    simp [E]
  have hPM : ∀ M, φ M * P = P * M := fun M => by
    rw [hsum M]
    simp only [map_sum, map_smul, sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, hP]
  have hP0 : P ≠ 0 := fun h => by
    have e2 : P * E i₀ i₀ = φ (E i₀ i₀) * E q i₀ := by
      simp only [P, sum_mul, mul_assoc]
      rw [sum_eq_single i₀ (fun j _ hj => by rw [hE' q j i₀ i₀ hj, mul_zero]) (by simp), hE]
    rw [h, zero_mul] at e2
    have := congrFun (congrFun e2 p) i₀
    simp [E] at this
    exact hpq this.symm
  have hU : IsUnit P := by
    rw [← mulVec_injective_iff_isUnit]
    intro v w hvw
    by_contra hne
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
    have h0 : P *ᵥ (v - w) = 0 := by rw [mulVec_sub, hvw, sub_self]
    apply hP0
    ext r c
    have h1 : (P * E c j) *ᵥ (v - w) = 0 := by rw [← hPM, ← mulVec_mulVec, h0, mulVec_zero]
    have h2 := congrFun h1 r
    have e : ∀ t, (P * E c j) r t = if t = j then P r c else 0 := fun t => by
      split_ifs with ht
      · subst ht; simp [E]
      · simp [E, ht]
    simp only [mulVec, dotProduct, e, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true,
      Pi.zero_apply, Pi.sub_apply] at h2
    exact (mul_eq_zero.1 h2).resolve_right (sub_ne_zero.2 hj)
  refine ⟨hU.unit, fun M => ?_⟩
  rw [Units.eq_mul_inv_iff_mul_eq, IsUnit.unit_spec, hPM]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The trace form on matrices. -/
def mtrForm : Matrix n n K →ₗ[K] Matrix n n K →ₗ[K] K := trForm (traceLinearMap n K K)

theorem det_gram_mtrForm (b : Basis ι K (Matrix n n K)) : (gram mtrForm b).det ≠ 0 :=
  det_gram_ne_zero b fun x hx => ext_iff_trace_mul_right.2 fun y => by
    rw [zero_mul, trace_zero]; exact hx y

/-- **Two bases of a matrix algebra with the same traces of double and triple products are
conjugate**, and the conjugation matches all matrices with the same pairings. -/
theorem exists_conj_of_trace_eq {b b' : Basis ι K (Matrix n n K)}
    (h2 : ∀ i j, (b i * b j).trace = (b' i * b' j).trace)
    (h3 : ∀ i j k, (b i * b j * b k).trace = (b' i * b' j * b' k).trace) :
    ∃ g : (Matrix n n K)ˣ, (∀ i, (g : Matrix n n K) * b i * (g⁻¹ : (Matrix n n K)ˣ) = b' i) ∧
      ∀ x x' : Matrix n n K, (∀ k, (x * b k).trace = (x' * b' k).trace) →
        (g : Matrix n n K) * x * (g⁻¹ : (Matrix n n K)ˣ) = x' := by
  obtain ⟨φ, hφ, hφ'⟩ := exists_algEquiv_of_trace_eq (τ := traceLinearMap n K K)
    (τ' := traceLinearMap n K K) (det_gram_mtrForm b) h2 h3
  obtain ⟨g, hg⟩ := exists_conj_of_algHom φ.toAlgHom
  exact ⟨g, fun i => (hg _).symm.trans (hφ i), fun x x' h => (hg _).symm.trans (hφ' x x' h)⟩

end Mat

end

end LieArith
