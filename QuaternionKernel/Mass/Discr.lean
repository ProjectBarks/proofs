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
public import QuaternionKernel.Mass.Squarefree

/-!
# The discriminant of `k(√F)` in terms of `Nm(F)`

Let `L/K` be quadratic with `α ∈ L`, `α² = F ∈ 𝓞 K` and `F` a nonsquare. The discriminant of
`𝓞 K + 𝓞 K α` is `disc(K)² Nm(4F)`. It is a multiple of `disc L`, and when `(F)` is
squarefree `2 𝓞 L ⊆ 𝓞 K + 𝓞 K α`, so it is a divisor of `16^d disc L`.
-/

@[expose] public section

namespace QuaternionKernel.Mass

open NumberField Module Matrix _root_.Algebra

set_option linter.unusedSectionVars false

section Compare

variable {L : Type*} [Field L] [NumberField L] {ι κ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

/-- If the coordinates of `v` in the basis `b` are integers, then `disc b` divides `disc v`
with a square quotient. -/
theorem discr_eq_sq_mul (b : Basis ι ℚ L) (v : ι → L)
    (h : ∀ i j, IsIntegral ℤ (b.repr (v j) i)) :
    ∃ n : ℤ, discr ℚ v = (n : ℚ) ^ 2 * discr ℚ b := by
  have : IsIntegral ℤ (b.toMatrix v).det := IsIntegral.det fun i j => h i j
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 this
  refine ⟨n, ?_⟩
  conv_lhs => rw [← b.toMatrix_map_vecMul v]
  rw [discr_of_matrix_vecMul, ← hn]; rfl

theorem isIntegral_repr {x : L} (hx : IsIntegral ℤ x) (i : Free.ChooseBasisIndex ℤ (𝓞 L)) :
    IsIntegral ℤ ((integralBasis L).repr x i) := by
  have := integralBasis_repr_apply L ⟨x, hx⟩ i
  rw [show algebraMap (𝓞 L) L ⟨x, hx⟩ = x from rfl] at this
  rw [this]; exact isIntegral_algebraMap

theorem discr_reindex_integral (b : Basis ι ℚ L) :
    discr ℚ ((integralBasis L).reindex ((integralBasis L).indexEquiv b)) = discr ℚ
      (integralBasis L) := by
  rw [Basis.coe_reindex, discr_reindex]

end Compare

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [_root_.Algebra K L]

/-- The determinant of `(tr(a bᵢ bⱼ))` is `N(a) disc(b)`. -/
theorem det_trace_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℚ K) (a : K) :
    (Matrix.of fun i j => trace ℚ K (a * (b i * b j))).det = norm ℚ a * discr ℚ b := by
  have : (Matrix.of fun i j => trace ℚ K (a * (b i * b j))) =
      traceMatrix ℚ b * leftMulMatrix b a := by
    ext i j
    rw [Matrix.of_apply, mul_left_comm, Matrix.mul_apply]
    conv_lhs => rw [← b.sum_repr (a * b j)]
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_smul_comm, map_smul, smul_eq_mul, mul_comm, leftMulMatrix_apply,
      LinearMap.toMatrix_apply]
    rfl
  rw [this, det_mul, mul_comm, norm_eq_matrix_det b]; rfl

/-- A quadratic extension `L = K(α)` with `α² = F`. -/
structure QuadExt (K L : Type*) [Field K] [Field L] [_root_.Algebra K L] where
  F : K
  α : L
  α_sq : α ^ 2 = algebraMap K L F
  rank : finrank K L = 2
  nonsq : ¬ IsSquare F

namespace QuadExt

variable (E : QuadExt K L)

theorem isQuad (E : QuadExt K L) : IsQuadraticExtension K L := ⟨E.rank⟩

theorem not_mem (x : K) : algebraMap K L x ≠ E.α := by
  rintro h
  refine E.nonsq ⟨x, (algebraMap K L).injective ?_⟩
  rw [← E.α_sq, ← h, map_mul, sq]

theorem F_ne : E.F ≠ 0 := fun h => E.nonsq ⟨0, by simp [h]⟩

theorem α_ne : E.α ≠ 0 := fun h => E.F_ne ((algebraMap K L).injective (by
  rw [← E.α_sq, h]; simp))

theorem trace_α : trace K L E.α = 0 := by
  have := E.isQuad
  have h := IsQuadraticExtension.sq_sub_trace_smul_add_norm_eq_zero K E.α
  rw [E.α_sq, smul_def] at h
  by_contra ht
  have ht' : algebraMap K L (trace K L E.α) ≠ 0 := by simpa using ht
  refine E.not_mem ((E.F + norm K E.α) / trace K L E.α) ?_
  rw [map_div₀, map_add, div_eq_iff ht']
  linear_combination h

/-- The element `x + y α`. -/
def elt (x y : K) : L := algebraMap K L x + algebraMap K L y * E.α

theorem trace_elt (x y : K) : trace K L (E.elt x y) = 2 * x := by
  rw [elt, map_add, ← smul_def, map_smul, E.trace_α, trace_algebraMap, E.rank]; simp

theorem elt_mul (x y x' y' : K) :
    E.elt x y * E.elt x' y' = E.elt (x * x' + E.F * y * y') (x * y' + y * x') := by
  simp only [elt, map_add, map_mul]
  linear_combination (algebraMap K L y * algebraMap K L y') * E.α_sq

theorem elt_inj {x y x' y' : K} (h : E.elt x y = E.elt x' y') : x = x' ∧ y = y' := by
  have hx : x = x' := by
    have := congrArg (trace K L) h
    rw [trace_elt, trace_elt] at this
    exact mul_left_cancel₀ two_ne_zero this
  subst hx
  refine ⟨rfl, (algebraMap K L).injective ?_⟩
  exact mul_right_cancel₀ E.α_ne (add_left_cancel h)

/-- The basis `1, α`. -/
noncomputable def basis : Basis (Fin 2) K L :=
  basisOfLinearIndependentOfCardEqFinrank (b := ![1, E.α]) (by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have : E.elt s t = E.elt 0 0 := by simpa [elt, smul_def] using hst
    exact E.elt_inj this) (by simp [E.rank])

@[simp] theorem basis_zero : E.basis 0 = 1 := by simp [basis]
@[simp] theorem basis_one : E.basis 1 = E.α := by simp [basis]

theorem elt_repr (β : L) : E.elt (E.basis.repr β 0) (E.basis.repr β 1) = β := by
  conv_rhs => rw [← E.basis.sum_repr β]
  simp [elt, Fin.sum_univ_two, smul_def]

theorem repr_elt (x y : K) : E.basis.repr (E.elt x y) 0 = x ∧ E.basis.repr (E.elt x y) 1 = y :=
  E.elt_inj (E.elt_repr _)

/-- `e` has a square root in `L` iff `F e` is a square in `K`. -/
theorem exists_sq_iff (e : K) :
    (∃ β : L, β ^ 2 = algebraMap K L e) ↔ IsSquare e ∨ IsSquare (E.F * e) := by
  constructor
  · rintro ⟨β, hβ⟩
    rw [← E.elt_repr β, sq, elt_mul] at hβ
    obtain ⟨h1, h2⟩ := E.elt_inj (x' := e) (y' := 0) (by rw [hβ]; simp [elt])
    set x := E.basis.repr β 0
    set y := E.basis.repr β 1
    have : x * y = 0 := by linear_combination h2 / 2
    rcases mul_eq_zero.1 this with hx | hy
    · exact Or.inr ⟨E.F * y, by rw [← h1, hx]; ring⟩
    · exact Or.inl ⟨x, by rw [← h1, hy]; ring⟩
  · rintro (⟨r, rfl⟩ | ⟨r, hr⟩)
    · exact ⟨algebraMap K L r, by rw [map_mul, sq]⟩
    · refine ⟨E.elt 0 (r / E.F), ?_⟩
      have := E.F_ne
      rw [sq, elt_mul]
      have : (0 : K) * 0 + E.F * (r / E.F) * (r / E.F) = e := by
        field_simp; linear_combination -hr
      rw [this]; simp [elt]

/-- For integral `x + y α`, both `2x` and `(2y)² F` are integral. -/
theorem integral_coords {x y : K} (h : IsIntegral ℤ (E.elt x y)) :
    IsIntegral ℤ (2 * x) ∧ IsIntegral ℤ ((2 * y) ^ 2 * E.F) := by
  have := E.isQuad
  have ht : IsIntegral ℤ (2 * x) := E.trace_elt x y ▸ isIntegral_trace h
  have hn : IsIntegral ℤ (norm K (E.elt x y)) := isIntegral_norm K h
  refine ⟨ht, ?_⟩
  have hc := IsQuadraticExtension.sq_sub_trace_smul_add_norm_eq_zero K (E.elt x y)
  rw [E.trace_elt, smul_def, sq, elt_mul] at hc
  have e : E.elt (x * x + E.F * y * y - 2 * x * x + norm K (E.elt x y)) 0 = E.elt 0 0 := by
    simp only [elt, map_add, map_sub, map_mul, map_ofNat, map_zero] at hc ⊢
    linear_combination hc
  have e' : (2 * y) ^ 2 * E.F = (2 * x) ^ 2 - 4 * norm K (E.elt x y) := by
    linear_combination 4 * (E.elt_inj e).1
  rw [e']
  exact (ht.pow 2).sub ((isIntegral_natCast 4).mul hn)

/-- The index type of an integral basis. -/
abbrev Idx (K : Type*) [Field K] [NumberField K] := Free.ChooseBasisIndex ℤ (𝓞 K)

/-- The `ℚ`-basis `(bᵢ, bᵢ α)` of `L`. -/
noncomputable def qbasis : Basis (Idx K ⊕ Idx K) ℚ L :=
  ((integralBasis K).smulTower E.basis).reindex
    { toFun := fun p => if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1
      invFun := Sum.elim (fun i => (i, 0)) (fun i => (i, 1))
      left_inv := by rintro ⟨i, j⟩; fin_cases j <;> rfl
      right_inv := by rintro (i | i) <;> rfl }

theorem qbasis_inl (i : Idx K) : E.qbasis (Sum.inl i) = E.elt (integralBasis K i) 0 := by
  simp [qbasis, elt, smul_def]

theorem qbasis_inr (i : Idx K) : E.qbasis (Sum.inr i) = E.elt 0 (integralBasis K i) := by
  simp [qbasis, elt, smul_def]

theorem qbasis_repr_inl (x y : K) (i : Idx K) :
    E.qbasis.repr (E.elt x y) (Sum.inl i) = (integralBasis K).repr x i := by
  simp [qbasis, (E.repr_elt x y).1]

theorem qbasis_repr_inr (x y : K) (i : Idx K) :
    E.qbasis.repr (E.elt x y) (Sum.inr i) = (integralBasis K).repr y i := by
  simp [qbasis, (E.repr_elt x y).2]

theorem trace_q (x y : K) : trace ℚ L (E.elt x y) = trace ℚ K (2 * x) := by
  rw [← trace_trace (S := K), trace_elt]

theorem card_idx : Fintype.card (Idx K) = finrank ℚ K :=
  (finrank_eq_card_basis (integralBasis K)).symm

/-- The discriminant of `𝓞 K + 𝓞 K α`. -/
theorem discr_qbasis :
    discr ℚ E.qbasis = (NumberField.discr K : ℚ) ^ 2 * 4 ^ finrank ℚ K * norm ℚ E.F := by
  classical
  have hm : traceMatrix ℚ E.qbasis = fromBlocks
      (Matrix.of fun i j => trace ℚ K (2 * (integralBasis K i * integralBasis K j))) 0 0
      (Matrix.of fun i j => trace ℚ K (2 * E.F *
        (integralBasis K i * integralBasis K j))) := by
    ext (i | i) (j | j) <;>
      simp only [traceMatrix_apply, traceForm_apply, qbasis_inl, qbasis_inr, elt_mul, trace_q,
        fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        Matrix.of_apply, Matrix.zero_apply]
    · congr 1; ring
    · simp
    · simp
    · congr 1; ring
  have h2 : norm ℚ (2 : K) = 2 ^ finrank ℚ K := by
    have := _root_.Algebra.norm_algebraMap (S := K) (2 : ℚ)
    simpa using this
  rw [discr_def, hm, det_fromBlocks_zero₂₁, det_trace_mul, det_trace_mul, coe_discr, map_mul,
    h2, show (4 : ℚ) = 2 * 2 by norm_num, mul_pow]
  ring

theorem isIntegral_qbasis (hF : IsIntegral ℤ E.F) (p : Idx K ⊕ Idx K) :
    IsIntegral ℤ (E.qbasis p) := by
  have hα : IsIntegral ℤ E.α := IsIntegral.of_pow two_pos (by
    rw [E.α_sq]; exact hF.algebraMap)
  have hb : ∀ i, IsIntegral ℤ (algebraMap K L (integralBasis K i)) := fun i => by
    rw [integralBasis_apply]; exact (RingOfIntegers.basis K i).2.algebraMap
  rcases p with i | i
  · simpa [qbasis_inl, elt] using hb i
  · simpa [qbasis_inr, elt] using (hb i).mul hα

theorem abs_discr_qbasis :
    |discr ℚ E.qbasis| = (NumberField.discr K : ℚ) ^ 2 * 4 ^ finrank ℚ K * |norm ℚ E.F| := by
  rw [discr_qbasis, abs_mul, abs_mul, abs_sq, abs_of_nonneg (by positivity)]

theorem one_le_sq {n : ℤ} (hn : n ≠ 0) : (1 : ℚ) ≤ (n : ℚ) ^ 2 := by
  have : (1 : ℤ) ≤ n ^ 2 := Int.add_one_le_of_lt (sq_pos_of_ne_zero hn)
  exact_mod_cast this

/-- Upper bound: `|disc L| ≤ disc(K)² 4^d Nm(F)`. -/
theorem abs_discr_le (hF : IsIntegral ℤ E.F) :
    |(NumberField.discr L : ℚ)| ≤
      (NumberField.discr K : ℚ) ^ 2 * 4 ^ finrank ℚ K * |norm ℚ E.F| := by
  classical
  set b := (integralBasis L).reindex ((integralBasis L).indexEquiv E.qbasis) with hb
  obtain ⟨n, hn⟩ := discr_eq_sq_mul b E.qbasis fun i j => by
    rw [hb, Basis.repr_reindex_apply]; exact isIntegral_repr (E.isIntegral_qbasis hF j) _
  have hne := discr_not_zero_of_basis ℚ E.qbasis
  rw [hb, discr_reindex_integral, ← coe_discr] at hn
  have hn0 : n ≠ 0 := by rintro rfl; simp [hn] at hne
  rw [← abs_discr_qbasis, hn, abs_mul, abs_sq]
  exact le_mul_of_one_le_left (abs_nonneg _) (one_le_sq hn0)

/-- Lower bound: `disc(K)² Nm(F) ≤ 4^d |disc L|` when `(F)` is squarefree. -/
theorem le_abs_discr {F : 𝓞 K} (hF : E.F = F) (hsq : SqFree F) :
    (NumberField.discr K : ℚ) ^ 2 * |norm ℚ E.F| ≤
      4 ^ finrank ℚ K * |(NumberField.discr L : ℚ)| := by
  classical
  set b := (integralBasis L).reindex ((integralBasis L).indexEquiv E.qbasis) with hb
  set M : Matrix (Idx K ⊕ Idx K) (Idx K ⊕ Idx K) ℚ := (2 : ℚ) • 1 with hM
  have hv : ∀ j, ((b : _ → L) ᵥ* M.map (algebraMap ℚ L)) j = 2 * b j := by
    intro j
    have : M.map (algebraMap ℚ L) = (2 : L) • 1 := by
      ext i j; by_cases h : i = j <;> simp [hM, h]
    rw [this, vecMul_smul, vecMul_one]
    simp
  obtain ⟨n, hn⟩ := discr_eq_sq_mul E.qbasis ((b : _ → L) ᵥ* M.map (algebraMap ℚ L))
    fun i j => by
      rw [hv]
      have hint : IsIntegral ℤ (b j) := by
        rw [hb, Basis.coe_reindex, Function.comp_apply, integralBasis_apply]
        exact (RingOfIntegers.basis L _).2
      rw [← E.elt_repr (b j)] at hint ⊢
      obtain ⟨h1, h2⟩ := E.integral_coords hint
      rw [hF] at h2
      have e : ∀ x y, 2 * E.elt x y = E.elt (2 * x) (2 * y) := fun x y => by
        simp only [elt, map_mul, map_ofNat]; ring
      rw [e]
      rcases i with i | i
      · rw [qbasis_repr_inl]; exact isIntegral_repr h1 i
      · rw [qbasis_repr_inr]; exact isIntegral_repr (hsq.mem_of_sq_mul h2) i
  rw [discr_of_matrix_vecMul, hM, det_smul, det_one, mul_one, hb, discr_reindex_integral,
    ← coe_discr, Fintype.card_sum, card_idx] at hn
  have hd : (NumberField.discr L : ℚ) ≠ 0 := by exact_mod_cast NumberField.discr_ne_zero L
  have hn0 : n ≠ 0 := by rintro rfl; simp [hd] at hn
  have h := congrArg abs hn
  rw [abs_mul, abs_mul, abs_discr_qbasis, abs_sq, abs_sq] at h
  have h16 : ((2 : ℚ) ^ (finrank ℚ K + finrank ℚ K)) ^ 2 =
      4 ^ finrank ℚ K * 4 ^ finrank ℚ K := by
    rw [← pow_mul, ← pow_add, show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul]; ring_nf
  rw [h16] at h
  have h4 : (0 : ℚ) < 4 ^ finrank ℚ K := by positivity
  refine le_of_mul_le_mul_left ?_ h4
  calc _ = (NumberField.discr K : ℚ) ^ 2 * 4 ^ finrank ℚ K * |norm ℚ E.F| := by ring
    _ ≤ (n : ℚ) ^ 2 * ((NumberField.discr K : ℚ) ^ 2 * 4 ^ finrank ℚ K * |norm ℚ E.F|) :=
        le_mul_of_one_le_left (by positivity) (one_le_sq hn0)
    _ = _ := by rw [← h]; ring

/-- Both bounds in real form, with constants depending only on `K`. -/
theorem discr_bounds {F : 𝓞 K} (hF : E.F = F) (hsq : SqFree F) :
    nm E.F ≤ 4 ^ finrank ℚ K * |(NumberField.discr L : ℝ)| ∧
      |(NumberField.discr L : ℝ)| ≤
        (NumberField.discr K : ℝ) ^ 2 * 4 ^ finrank ℚ K * nm E.F := by
  have h1 := E.le_abs_discr hF hsq
  have h2 := E.abs_discr_le (hF ▸ F.2)
  have hk : (1 : ℚ) ≤ (NumberField.discr K : ℚ) ^ 2 := one_le_sq (NumberField.discr_ne_zero K)
  have h3 : |norm ℚ E.F| ≤ 4 ^ finrank ℚ K * |(NumberField.discr L : ℚ)| :=
    (le_mul_of_one_le_left (abs_nonneg _) hk).trans h1
  rw [nm_eq]
  constructor
  · exact_mod_cast h3
  · exact_mod_cast h2

end QuadExt

end QuaternionKernel.Mass
