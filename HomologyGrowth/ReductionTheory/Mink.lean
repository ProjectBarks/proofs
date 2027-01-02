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

/-!
# Short spanning sets of lattices without short vectors
-/

set_option autoImplicit false

namespace ReductionTheory

open Matrix MeasureTheory Module

noncomputable section

variable {n : ℕ}

/-- The squared Euclidean norm. -/
def nsq (x : Fin n → ℝ) : ℝ := x ⬝ᵥ x

theorem nsq_eq (x : Fin n → ℝ) : nsq x = ∑ i, x i ^ 2 := by simp [nsq, dotProduct, sq]

theorem nsq_nonneg (x : Fin n → ℝ) : 0 ≤ nsq x := by
  rw [nsq_eq]; positivity

theorem sq_le_nsq (x : Fin n → ℝ) (i : Fin n) : x i ^ 2 ≤ nsq x := by
  rw [nsq_eq]
  exact Finset.single_le_sum (f := fun i => x i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem nsq_le {x : Fin n → ℝ} {c : ℝ} (h : ∀ i, x i ^ 2 ≤ c) : nsq x ≤ n * c := by
  rw [nsq_eq]
  simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => x i ^ 2) c fun i _ => h i

theorem abs_le_of_sq_le {a c : ℝ} (hc : 0 ≤ c) (h : a ^ 2 ≤ c ^ 2) : |a| ≤ c :=
  abs_le_of_sq_le_sq h hc

/-- Real vector of an integer vector. -/
def zr (z : Fin n → ℤ) : Fin n → ℝ := fun i => z i

/-- Minkowski's theorem for the preimage of the unit cube. -/
theorem mink (T : Matrix (Fin n) (Fin n) ℝ) (h0 : T.det ≠ 0) (h1 : |T.det| < 1) :
    ∃ z : Fin n → ℤ, z ≠ 0 ∧ ∀ i, |(T *ᵥ zr z) i| ≤ 1 := by
  let b := Pi.basisFun ℝ (Fin n)
  have hfund := ZSpan.isAddFundamentalDomain' b volume
  have : Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup := by
    change Countable (Submodule.span ℤ (Set.range b)); infer_instance
  have hdet : LinearMap.det (Matrix.toLin' T) = T.det := LinearMap.det_toLin' T
  have hpos : 0 < |T.det| := abs_pos.2 h0
  obtain ⟨⟨x, hx⟩, hne, hmem⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    (s := Matrix.toLin' T ⁻¹' Metric.closedBall 0 1) hfund
    (fun x hx => by simpa [mulVec_neg] using hx) ((convex_closedBall _ _).linear_preimage _) (by
      rw [Measure.addHaar_preimage_linearMap _ (hdet ▸ h0), hdet, ZSpan.volume_fundamentalDomain,
        Real.volume_pi_closedBall _ zero_le_one, ← ENNReal.ofReal_mul (by positivity)]
      have : |(Matrix.of b).det| = 1 := by
        have : Matrix.of b = (1 : Matrix (Fin n) (Fin n) ℝ) := by
          ext i j; simp [b, Matrix.one_apply, Pi.single_apply, eq_comm]
        simp [this]
      rw [this, ENNReal.ofReal_one, one_mul, mul_one,
        show (2 : ENNReal) ^ finrank ℝ (Fin n → ℝ) = ENNReal.ofReal (2 ^ n) by simp, abs_inv, Fintype.card_fin,
        ENNReal.ofReal_lt_ofReal_iff (by positivity)]
      exact lt_mul_of_one_lt_left (pow_pos two_pos _) ((one_lt_inv₀ hpos).2 h1))
  rw [Submodule.mem_toAddSubgroup, b.mem_span_iff_repr_mem ℤ] at hx
  choose z hz using hx
  have hxz : zr z = x := funext fun i => by simpa [zr, b] using hz i
  refine ⟨z, ?_, fun i => ?_⟩
  · rintro rfl
    apply hne
    ext i
    have := congrFun hxz i
    simpa [zr] using this.symm
  · rw [hxz]
    have : ‖T *ᵥ x‖ ≤ 1 := by simpa using hmem
    exact (norm_le_pi_norm (T *ᵥ x) i).trans this

/-- A vector outside a given hyperplane. -/
theorem mink_out (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.det ≠ 0) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hvol : |A.det| < a ^ n * (b / a)) (u : Fin n → ℝ) (k : Fin n) (hk : u k = 1)
    (hu : ∀ i, |u i| ≤ 1) :
    ∃ z : Fin n → ℤ, z ≠ 0 ∧ (∀ i, |(A *ᵥ zr z) i| ≤ b + n * a) ∧
      (u ⬝ᵥ (A *ᵥ zr z) = 0 → ∀ i, |(A *ᵥ zr z) i| ≤ n * a + a) := by
  let e : Fin n → ℝ := Pi.single k 1
  let T : Matrix (Fin n) (Fin n) ℝ :=
    a⁻¹ • (1 + replicateCol Unit e * replicateRow Unit ((a / b) • u - e))
  have hT : T.det = (a ^ n * (b / a))⁻¹ := by
    simp only [T, det_smul, det_one_add_replicateCol_mul_replicateRow, Fintype.card_fin]
    simp [e, hk]
    field_simp
  have hTv : ∀ v i, (T *ᵥ v) i = a⁻¹ * (v i + if i = k then a / b * (u ⬝ᵥ v) - v k else 0) := by
    intro v i
    simp only [T, ← vecMulVec_eq Unit, smul_mulVec, add_mulVec, one_mulVec, vecMulVec_mulVec,
      sub_dotProduct, smul_dotProduct]
    by_cases h : i = k
    · subst h; simp [e, div_eq_mul_inv]
    · simp [e, h]
  have hpos : 0 < a ^ n * (b / a) := by positivity
  obtain ⟨z, hz, hzi⟩ := mink (T * A) (by rw [det_mul, hT]; exact mul_ne_zero (by positivity) hA)
    (by rw [det_mul, hT, abs_mul, abs_of_pos (inv_pos.2 hpos), inv_mul_lt_iff₀ hpos]; simpa)
  rw [← mulVec_mulVec] at hzi
  set v := A *ᵥ zr z
  have h1 : ∀ i, i ≠ k → |v i| ≤ a := fun i hi => by
    have := hzi i
    rwa [hTv, ite_eq_right hi, add_zero, abs_mul, abs_of_pos (inv_pos.2 ha), inv_mul_le_iff₀ ha,
      mul_one] at this
  have h2 : |u ⬝ᵥ v| ≤ b := by
    have := hzi k
    rw [hTv, ite_eq_left rfl, add_sub_cancel, ← mul_assoc,
      show a⁻¹ * (a / b) = b⁻¹ by field_simp, abs_mul, abs_of_pos (inv_pos.2 hb),
      inv_mul_le_iff₀ hb, mul_one] at this
    exact this
  have h3 : |v k| ≤ |u ⬝ᵥ v| + n * a := by
    have e1 : v k = u ⬝ᵥ v - ∑ i ∈ Finset.univ.erase k, u i * v i := by
      rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), hk]; ring
    have e2 : |∑ i ∈ Finset.univ.erase k, u i * v i| ≤ n * a := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ a fun i hi => ?_).trans ?_
      · rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hu i)).trans
          (h1 i (Finset.ne_of_mem_erase hi))
      · rw [nsmul_eq_mul]
        gcongr
        exact_mod_cast (Finset.card_le_univ _).trans (by simp)
    rw [e1]
    exact (abs_sub _ _).trans (by linarith)
  refine ⟨z, hz, fun i => ?_, fun h i => ?_⟩
  · by_cases hi : i = k
    · subst hi; linarith
    · have := h1 i hi
      have : (1 : ℝ) ≤ n := by exact_mod_cast k.pos
      nlinarith
  · by_cases hi : i = k
    · subst hi; rw [h, abs_zero] at h3; linarith
    · have := h1 i hi
      have : (0 : ℝ) ≤ n * a := by positivity
      linarith

theorem nsq_le_of_abs {x : Fin n → ℝ} {c : ℝ} (h : ∀ i, |x i| ≤ c) : nsq x ≤ n * c ^ 2 :=
  nsq_le fun i => sq_le_sq' (abs_le.1 (h i)).1 (abs_le.1 (h i)).2

/-- A lattice `A ℤⁿ` of bounded covolume without short vectors has a short spanning set. -/
theorem short_span (n : ℕ) {ε C : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ A : Matrix (Fin n) (Fin n) ℝ, A.det ≠ 0 → |A.det| ≤ C →
      (∀ z : Fin n → ℤ, z ≠ 0 → ε ≤ nsq (A *ᵥ zr z)) →
      ∃ Z : Matrix (Fin n) (Fin n) ℤ, Z.det ≠ 0 ∧ ∀ j, nsq (A *ᵥ zr fun i => Z i j) ≤ R := by
  -- choose scales
  obtain ⟨a, ha, haε⟩ : ∃ a : ℝ, 0 < a ∧ (n : ℝ) * (n * a + a) ^ 2 < ε := by
    refine ⟨min 1 (ε / (2 * ((n + 1) ^ 3))), by positivity, ?_⟩
    set a := min 1 (ε / (2 * ((n + 1) ^ 3)))
    have ha0 : 0 < a := by positivity
    have ha1 : a ≤ 1 := min_le_left _ _
    have ha2 : a * (2 * ((n + 1) ^ 3)) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    have : (n : ℝ) * (n * a + a) ^ 2 ≤ a * ((n + 1) ^ 3) := by
      have : a ^ 2 ≤ a := by nlinarith
      calc (n : ℝ) * (n * a + a) ^ 2 = (n * (n + 1) ^ 2) * a ^ 2 := by ring
        _ ≤ ((n + 1) * (n + 1) ^ 2) * a := by gcongr; linarith
        _ = _ := by ring
    nlinarith
  set b : ℝ := (|C| + 1) * a / a ^ n + 1 with hbdef
  have hb : 0 < b := by positivity
  refine ⟨n * (b + n * a) ^ 2 + 1, by positivity, fun A hA hC hgap => ?_⟩
  have hvol : |A.det| < a ^ n * (b / a) := by
    have : a ^ n * (b / a) = |C| + 1 + a ^ n / a := by rw [hbdef]; field_simp
    rw [this]
    have : 0 < a ^ n / a := by positivity
    linarith [le_abs_self C]
  let S : Set (Fin n → ℝ) := {v | ∃ z : Fin n → ℤ, v = zr z ∧
    nsq (A *ᵥ zr z) ≤ n * (b + n * a) ^ 2 + 1}
  have hS : Submodule.span ℝ S = ⊤ := by
    by_contra hne
    obtain ⟨f, hf, hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    -- the functional `f ∘ A⁻¹`
    let g : (Fin n → ℝ) →ₗ[ℝ] ℝ := f ∘ₗ Matrix.toLin' A⁻¹
    let u : Fin n → ℝ := fun i => g (Pi.single i 1)
    have hAu : IsUnit A.det := isUnit_iff_ne_zero.2 hA
    have hu : ∀ x, u ⬝ᵥ (A *ᵥ x) = f x := fun x => by
      have : f x = g (A *ᵥ x) := by
        simp [g, mulVec_mulVec, nonsing_inv_mul _ hAu]
      rw [this, LinearMap.pi_apply_eq_sum_univ g]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : (fun j => if i = j then (1 : ℝ) else 0) = Pi.single i 1 := by
        ext j; simp [Pi.single_apply, eq_comm]
      rw [this, smul_eq_mul, mul_comm]
    obtain ⟨k0, hk0⟩ : ∃ k, u k ≠ 0 := by
      by_contra! h
      exact hf (LinearMap.ext fun x => by rw [← hu]; simp [dotProduct, h])
    obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun i => |u i|) ⟨k0, by simp⟩
    have huk : 0 < |u k| := (abs_pos.2 hk0).trans_le (hk k0 (by simp))
    have huk' : u k ≠ 0 := abs_pos.1 huk
    obtain ⟨z, hz, hzb, hza⟩ := mink_out A hA ha hb hvol ((u k)⁻¹ • u) k
      (by simp [huk']) fun i => by
        rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, inv_mul_le_iff₀ huk, mul_one]
        exact hk i (by simp)
    have hfz : f (zr z) = 0 := hker (Submodule.subset_span
      ⟨z, rfl, (nsq_le_of_abs hzb).trans (by linarith)⟩)
    exact (hgap z hz).not_gt ((nsq_le_of_abs (hza (by simp [hu, hfz]))).trans_lt haε)
  obtain ⟨v, hv, -, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ S
  have hcard : finrank ℝ (Submodule.span ℝ S) = n := by rw [hS]; simp
  let v' : Fin n → Fin n → ℝ := v ∘ finCongr hcard.symm
  have hli' : LinearIndependent ℝ v' := hli.comp _ (finCongr hcard.symm).injective
  choose z hz hzR using fun j => hv (finCongr hcard.symm j)
  refine ⟨Matrix.of fun i j => z j i, fun h0 => ?_, hzR⟩
  have hunit : IsUnit (Matrix.of v') := linearIndependent_row_iff_isUnit.1 hli'
  have : Matrix.of v' = ((Matrix.of fun i j => z j i).map (Int.cast : ℤ → ℝ))ᵀ := by
    ext j i
    exact congrFun (hz j) i
  rw [this, isUnit_iff_isUnit_det, det_transpose, ← Int.cast_det, h0] at hunit
  simp at hunit

end

end ReductionTheory
