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

public import Fried.Fields.Basic

/-! The Sah–Arnoux–Fathi invariant and the vanishing criterion of Calta–Schmidt
(Strenner, arXiv:1604.05614, Lemmas 2.1 and 2.2). -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Fried.Fields

open Polynomial IntermediateField Finset Matrix

/-! ### Strenner's Lemma 2.2, both directions -/

lemma isConj_ofReal {x y : ℝ} : IsConj x (y : ℂ) ↔ aeval y (minpoly ℚ x) = 0 := by
  have := aeval_algHom_apply (IsScalarTower.toAlgHom ℚ ℝ ℂ) y (minpoly ℚ x)
  change aeval (y : ℂ) _ = ((aeval y _ : ℝ) : ℂ) at this
  rw [IsConj, this, Complex.ofReal_eq_zero]

/-- If `ℚ(α) = ℚ(α + 1/α)` and `α ≠ 1/α`, then `1/α` is not a conjugate of `α`. -/
theorem not_isConj_inv {α : ℝ} (hα : IsIntegral ℚ α) (hne : α ≠ α⁻¹)
    (h : traceField α = ℚ⟮α⟯) : ¬ IsConj α ((α⁻¹ : ℝ) : ℂ) := by
  intro hc
  have hm : α ∈ ℚ⟮α + α⁻¹⟯ := by
    change α ∈ traceField α
    rw [h]; exact mem_adjoin_simple_self ℚ α
  obtain ⟨r, s, e⟩ := (mem_adjoin_simple_iff ℚ α).1 hm
  obtain ⟨φ, hφ⟩ := exists_algHom hα hc
  let a : ℚ⟮α⟯ := AdjoinSimple.gen ℚ α
  have hφ' : φ a = ((α⁻¹ : ℝ) : ℂ) := hφ
  have e' : a = aeval (a + a⁻¹) r / aeval (a + a⁻¹) s := by
    apply ℚ⟮α⟯.val.toRingHom.injective
    change α = ℚ⟮α⟯.val (aeval (a + a⁻¹) r / aeval (a + a⁻¹) s)
    rw [map_div₀, ← aeval_algHom_apply, ← aeval_algHom_apply]
    exact e
  have := congrArg φ e'
  rw [map_div₀, ← aeval_algHom_apply, ← aeval_algHom_apply, map_add, map_inv₀, hφ'] at this
  have hcast : ∀ p : ℚ[X], aeval (((α + α⁻¹ : ℝ)) : ℂ) p = ((aeval (α + α⁻¹) p : ℝ) : ℂ) :=
    fun p => aeval_algHom_apply (IsScalarTower.toAlgHom ℚ ℝ ℂ) _ p
  rw [show ((α⁻¹ : ℝ) : ℂ) + ((α⁻¹ : ℝ) : ℂ)⁻¹ = ((α + α⁻¹ : ℝ) : ℂ) by push_cast; rw [_root_.inv_inv, add_comm],
    hcast, hcast, ← Complex.ofReal_div, ← e] at this
  exact hne (Complex.ofReal_injective this).symm

/-- **Strenner, Lemma 2.2.** -/
theorem traceField_eq_iff {α : ℝ} (hα : IsIntegral ℚ α) (h0 : α ≠ 0) (hne : α ≠ α⁻¹) :
    traceField α = ℚ⟮α⟯ ↔ ¬ IsConj α ((α⁻¹ : ℝ) : ℂ) :=
  ⟨not_isConj_inv hα hne, traceField_eq hα h0⟩

/-! ### The wedge product over `ℚ` -/

lemma wedge_apply (a b : ℝ) : wedge a b = exteriorPower.ιMulti ℚ 2 ![a, b] := rfl

lemma wedge_self (a : ℝ) : wedge a a = 0 :=
  (exteriorPower.ιMulti ℚ 2 (M := ℝ)).map_eq_zero_of_eq ![a, a] (i := 0) (j := 1) rfl (by decide)

lemma wedge_swap (a b : ℝ) : wedge b a = - wedge a b := by
  have h := wedge_self (a + b)
  simp only [map_add, LinearMap.add_apply, wedge_self, add_zero, zero_add] at h
  exact eq_neg_of_add_eq_zero_left h

/-! ### The invariant -/

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A rational matrix acting on real vectors. -/
noncomputable abbrev toR (M : Matrix V V ℚ) : Matrix V V ℝ := M.map (algebraMap ℚ ℝ)

/-- The pairing `∑ i j, J i j • W (u i) (w j)`. -/
noncomputable def pair {E : Type*} [AddCommGroup E] [Module ℚ E] (W : ℝ →ₗ[ℚ] ℝ →ₗ[ℚ] E)
    (J : Matrix V V ℚ) (u w : V → ℝ) : E :=
  ∑ i, W (u i) ((toR J *ᵥ w) i)

/-- The Sah–Arnoux–Fathi invariant of the class `v` of an orientable measured foliation in
`H¹(S, ℝ)`, for the intersection form `J`: `∑ i j, J i j • (v i ∧_ℚ v j)`. -/
noncomputable def saf (J : Matrix V V ℚ) (v : V → ℝ) : Wedge := pair wedge J v v

lemma saf_eq_sum (J : Matrix V V ℚ) (v : V → ℝ) :
    saf J v = ∑ i, ∑ j, J i j • wedge (v i) (v j) := by
  refine sum_congr rfl fun i _ => ?_
  simp only [mulVec, dotProduct, map_sum, toR, map_apply, eq_ratCast]
  refine sum_congr rfl fun j _ => ?_
  rw [← Rat.smul_def, map_smul]

section Pair
variable {E : Type*} [AddCommGroup E] [Module ℚ E] (W : ℝ →ₗ[ℚ] ℝ →ₗ[ℚ] E) (J : Matrix V V ℚ)

lemma pair_add_left (u u' w : V → ℝ) : pair W J (u + u') w = pair W J u w + pair W J u' w := by
  simp [pair, sum_add_distrib]
lemma pair_add_right (u w w' : V → ℝ) : pair W J u (w + w') = pair W J u w + pair W J u w' := by
  simp [pair, mulVec_add, sum_add_distrib]
lemma pair_zero_left (w : V → ℝ) : pair W J 0 w = 0 := by simp [pair]
lemma pair_zero_right (u : V → ℝ) : pair W J u 0 = 0 := by simp [pair]
lemma pair_qsmul_left (c : ℚ) (u w : V → ℝ) : pair W J (c • u) w = c • pair W J u w := by
  simp [pair, smul_sum]
lemma pair_qsmul_right (c : ℚ) (u w : V → ℝ) : pair W J u (c • w) = c • pair W J u w := by
  simp [pair, mulVec_smul, smul_sum]
lemma pair_sum_left {ι : Type*} (s : Finset ι) (u : ι → V → ℝ) (w : V → ℝ) :
    pair W J (∑ k ∈ s, u k) w = ∑ k ∈ s, pair W J (u k) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pair_zero_left]
  | insert k s hk ih => rw [sum_insert hk, sum_insert hk, pair_add_left, ih]
lemma pair_sum_right {ι : Type*} (s : Finset ι) (u : V → ℝ) (w : ι → V → ℝ) :
    pair W J u (∑ k ∈ s, w k) = ∑ k ∈ s, pair W J u (w k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pair_zero_right]
  | insert k s hk ih => rw [sum_insert hk, sum_insert hk, pair_add_right, ih]

lemma pair_mulVec_left (A : Matrix V V ℚ) (u w : V → ℝ) :
    pair W J (toR A *ᵥ u) w = pair W (Aᵀ * J) u w := by
  have : toR (Aᵀ * J) *ᵥ w = toR Aᵀ *ᵥ (toR J *ᵥ w) := by
    rw [mulVec_mulVec, toR, toR, toR, Matrix.map_mul]
  rw [pair, pair, this]
  generalize toR J *ᵥ w = y
  simp only [mulVec, dotProduct, map_sum, LinearMap.sum_apply, toR, map_apply, eq_ratCast,
    transpose_apply, ← Rat.smul_def, map_smul, LinearMap.smul_apply]
  exact sum_comm

lemma pair_mulVec_right (A : Matrix V V ℚ) (u w : V → ℝ) :
    pair W J u (toR A *ᵥ w) = pair W (J * A) u w := by
  rw [pair, pair, mulVec_mulVec, toR, toR, toR, Matrix.map_mul]

lemma pair_inv {A : Matrix V V ℚ} (hA : Aᵀ * J * A = J) (u w : V → ℝ) :
    pair W J (toR A *ᵥ u) (toR A *ᵥ w) = pair W J u w := by
  rw [pair_mulVec_left, pair_mulVec_right, hA]

lemma pair_inv_pow {A : Matrix V V ℚ} (hA : Aᵀ * J * A = J) (k : ℕ) (u w : V → ℝ) :
    pair W J ((toR A ^ k) *ᵥ u) ((toR A ^ k) *ᵥ w) = pair W J u w := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', ← mulVec_mulVec, ← mulVec_mulVec, pair_inv W J hA, ih]

end Pair

lemma pow_mulVec_eig {A : Matrix V V ℝ} {v : V → ℝ} {c : ℝ} (h : A *ᵥ v = c • v) (k : ℕ) :
    (A ^ k) *ᵥ v = (c ^ k) • v := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ']

/-- The vanishing criterion in its general form, for any rational form `J` preserved by `A`
and any eigenvector `v` of `A` whose eigenvalue is not conjugate to its inverse. -/
theorem saf_eq_zero {A J : Matrix V V ℚ} (hA : Aᵀ * J * A = J) {v : V → ℝ} {c : ℝ}
    (hv : toR A *ᵥ v = c • v) (hc : IsIntegral ℚ c) (hc0 : c ≠ 0)
    (hn : ¬ IsConj c ((c⁻¹ : ℝ) : ℂ)) : saf J v = 0 := by
  let q := minpoly ℚ c⁻¹
  let n := q.natDegree
  have hq : aeval c q ≠ 0 := fun h =>
    hn (isConj_ofReal.2 ((minpoly.eq_iff_aeval_minpoly_eq_zero hc).1
      ((minpoly.eq_iff_aeval_minpoly_eq_zero hc.inv).2 h).symm))
  let a := aeval c q
  let W : ℝ →ₗ[ℚ] ℝ →ₗ[ℚ] Wedge :=
    (wedge.comp (LinearMap.mulLeft ℚ a⁻¹)).compl₂ (LinearMap.mulLeft ℚ (c ^ n)⁻¹)
  -- `∑ k, q_k • pair (A^k v) (A^n v) = ∑ k, q_k • pair v (A^(n-k) v)`
  have key : ∀ k ∈ range (n + 1),
      q.coeff k • pair W J ((toR A ^ k) *ᵥ v) ((toR A ^ n) *ᵥ v) =
        q.coeff k • pair W J v ((toR A ^ (n - k)) *ᵥ v) := by
    intro k hk
    have hk' : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
    congr 1
    conv_lhs => rw [show n = k + (n - k) by omega, pow_add, ← mulVec_mulVec v (toR A ^ k)]
    exact pair_inv_pow W J hA k v _
  have hR : ∑ k ∈ range (n + 1), (q.coeff k • (c ^ (n - k)) : ℝ) = 0 := by
    have : c ^ n * aeval c⁻¹ q = 0 := by rw [minpoly.aeval, mul_zero]
    rw [← this, aeval_eq_sum_range, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
    rw [mul_smul_comm, pow_sub₀ c hc0 hk', inv_pow]
  have hL : ∑ k ∈ range (n + 1), q.coeff k • pair W J ((toR A ^ k) *ᵥ v) ((toR A ^ n) *ᵥ v) =
      pair W J (a • v) (c ^ n • v) := by
    change _ = pair W J (aeval c q • v) _
    rw [aeval_eq_sum_range, sum_smul, pair_sum_left]
    refine sum_congr rfl fun k _ => ?_
    rw [pow_mulVec_eig hv, pow_mulVec_eig hv, smul_assoc, pair_qsmul_left]
  have hR' : ∑ k ∈ range (n + 1), q.coeff k • pair W J v ((toR A ^ (n - k)) *ᵥ v) = 0 := by
    rw [← pair_zero_right W J v, ← zero_smul ℝ v, ← hR, sum_smul, pair_sum_right]
    refine sum_congr rfl fun k _ => ?_
    rw [pow_mulVec_eig hv, smul_assoc, pair_qsmul_right]
  have hsum := hL.symm.trans ((sum_congr rfl key).trans hR')
  rw [← hsum, saf, pair, pair, mulVec_smul]
  refine sum_congr rfl fun i _ => ?_
  change wedge (v i) _ = wedge (a⁻¹ * (a * v i)) ((c ^ n)⁻¹ * (c ^ n * (toR J *ᵥ v) i))
  rw [inv_mul_cancel_left₀ hq, inv_mul_cancel_left₀ (pow_ne_zero _ hc0)]

lemma ne_inv_of_one_lt {x : ℝ} (hx : 1 < |x|) : x ≠ x⁻¹ ∧ x ≠ 0 := by
  have h0 : x ≠ 0 := by rintro rfl; norm_num at hx
  refine ⟨fun e => ?_, h0⟩
  have : |x| < 1 := by
    have := inv_lt_one_of_one_lt₀ hx
    rwa [← abs_inv, ← e] at this
  linarith

/-- **The vanishing criterion** (Calta–Schmidt, Lemma 2; Strenner, Lemma 2.1). Let `A` be the
action of a map on `H¹(S, ℚ)`, preserving the intersection form `J`, and let `v` be the class
of an invariant orientable foliation, an eigenvector with eigenvalue `c`. If
`ℚ(c) = ℚ(c + 1/c)`, the Sah–Arnoux–Fathi invariant of `v` vanishes. -/
theorem saf_eq_zero_of_traceField {A J : Matrix V V ℚ} (hA : Aᵀ * J * A = J) {v : V → ℝ} {c : ℝ}
    (hv : toR A *ᵥ v = c • v) (hc : IsIntegral ℚ c) (hne : c ≠ c⁻¹)
    (h : traceField c = ℚ⟮c⟯) : saf J v = 0 :=
  saf_eq_zero hA hv hc (fun e => hne (by rw [e, _root_.inv_zero])) (not_isConj_inv hc hne h)

lemma traceField_inv (x : ℝ) : traceField x⁻¹ = traceField x := by
  rw [traceField, traceField, _root_.inv_inv, add_comm]

lemma traceField_neg (x : ℝ) : traceField (-x) = traceField x := by
  rw [traceField, traceField, _root_.inv_neg, ← neg_add]
  exact le_antisymm (adjoin_simple_le_iff.2 (neg_mem (mem_adjoin_simple_self ℚ _)))
    (adjoin_simple_le_iff.2 (by simpa using neg_mem (mem_adjoin_simple_self ℚ (-(x + x⁻¹)))))

lemma adjoin_inv (x : ℝ) : ℚ⟮x⁻¹⟯ = ℚ⟮x⟯ :=
  le_antisymm (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self ℚ _)))
    (adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self ℚ x⁻¹)))

lemma adjoin_neg (x : ℝ) : ℚ⟮-x⟯ = ℚ⟮x⟯ :=
  le_antisymm (adjoin_simple_le_iff.2 (neg_mem (mem_adjoin_simple_self ℚ _)))
    (adjoin_simple_le_iff.2 (by simpa using neg_mem (mem_adjoin_simple_self ℚ (-x))))

/-- Both invariant foliations of a map with stretch factor `lam > 1`, with either orientation,
have vanishing Sah–Arnoux–Fathi invariant when `ℚ(lam) = ℚ(lam + 1/lam)`. -/
theorem saf_eq_zero_of_stretch {A J : Matrix V V ℚ} (hA : Aᵀ * J * A = J) {v : V → ℝ}
    {lam c : ℝ} (hl : 1 < lam) (hi : IsIntegral ℚ lam) (h : traceField lam = ℚ⟮lam⟯)
    (hv : toR A *ᵥ v = c • v) (hc : c = lam ∨ c = -lam ∨ c = lam⁻¹ ∨ c = -lam⁻¹) :
    saf J v = 0 := by
  have h0 : 0 < lam := by linarith
  have hne : lam ≠ lam⁻¹ := (ne_inv_of_one_lt (by rwa [abs_of_pos h0])).1
  have hne' : lam⁻¹ ≠ lam⁻¹⁻¹ := by rw [_root_.inv_inv]; exact hne.symm
  have hneg : ∀ x : ℝ, x ≠ x⁻¹ → -x ≠ (-x)⁻¹ := fun x hx e => hx (by rwa [_root_.inv_neg, neg_inj] at e)
  rcases hc with rfl | rfl | rfl | rfl
  · exact saf_eq_zero_of_traceField hA hv hi hne h
  · exact saf_eq_zero_of_traceField hA hv hi.neg (hneg _ hne) (by rwa [traceField_neg, adjoin_neg])
  · exact saf_eq_zero_of_traceField hA hv hi.inv hne' (by rwa [traceField_inv, adjoin_inv])
  · exact saf_eq_zero_of_traceField hA hv hi.inv.neg (hneg _ hne')
      (by rwa [traceField_neg, adjoin_neg, traceField_inv, adjoin_inv])

end Fried.Fields
