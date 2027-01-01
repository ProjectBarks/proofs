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

public import OddDegreeKernel.Reduction.Atlas
import all OddDegreeKernel.Reduction.Atlas

/-! The region attached to one cell of the main body. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace Inputs.BB

open Matrix Finset MeasureTheory

noncomputable section

variable {n : ℕ}

/-- The diagonal of scales. -/
def dsc (ν : ℕ) (k : ℕ → ℕ) : Mat n ℝ := diagonal (sc ν k)

/-- Its inverse. -/
def dsci (ν : ℕ) (k : ℕ → ℕ) : Mat n ℝ := diagonal fun i => 1 / sc ν k i

lemma dsc_mul (ν : ℕ) (k : ℕ → ℕ) : dsc (n := n) ν k * dsci ν k = 1 := by
  rw [dsc, dsci, diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext i
  exact mul_one_div_cancel (sc_pos ν k i).ne'

lemma dsci_mul (ν : ℕ) (k : ℕ → ℕ) : dsci (n := n) ν k * dsc ν k = 1 := mul_eq_one_comm.1 (dsc_mul ν k)

lemma pb_dsc {ν : ℕ} (hν : 2 * ν ≤ n) (k : ℕ → ℕ) : pb (dsc ν k) (anu n ν ℝ) = anu n ν ℝ := by
  ext i j
  rw [pb, dsc, diagonal_transpose, mul_diagonal, diagonal_mul, anu, castM_apply, Anu_apply]
  split_ifs with h
  · subst h
    rw [sc_pr hν]; have := (sc_pos ν k i).ne'; field_simp
  · simp

lemma det_dsc {ν : ℕ} (hν : 2 * ν ≤ n) (k : ℕ → ℕ) : (dsc (n := n) ν k).det = 1 := by
  have hN : (anu n ν ℝ).det ≠ 0 := fun e => by
    have := congrArg det (anu_mul_self (n := n) (K := ℝ) ν)
    rw [det_mul, e] at this; simp at this
  have h := congrArg det (pb_dsc hν k)
  rw [det_pb] at h
  have h2 : (dsc (n := n) ν k).det ^ 2 = 1 := mul_right_cancel₀ hN (by rw [h, one_mul])
  have hp : 0 < (dsc (n := n) ν k).det := by rw [dsc, det_diagonal]; exact prod_pos fun i _ => sc_pos ν k i
  exact (pow_eq_one_iff_of_nonneg hp.le two_ne_zero).1 h2

lemma abs_sc_le {ν : ℕ} (hν : 2 * ν ≤ n) {k : ℕ → ℕ} (hk : GoodK ν k) (i : Fin n) :
    |sc ν k i| ≤ alOf k 0 := by
  rw [abs_of_pos (sc_pos ν k i)]
  by_cases h1 : i.1 < ν
  · rw [sc_lo k h1]; exact ((div_le_one (alOf_pos _ _)).2 (one_le_alOf k i)).trans (one_le_alOf _ _)
  by_cases h2 : n ≤ i.1 + ν
  · rw [sc_hi hν k h2]; exact hk.anti (Nat.zero_le _)
  · rw [sc_mid k (by unfold Outer; omega)]; exact one_le_alOf _ _

lemma abs_sci_le {ν : ℕ} (hν : 2 * ν ≤ n) {k : ℕ → ℕ} (hk : GoodK ν k) (i : Fin n) :
    |1 / sc ν k i| ≤ alOf k 0 := by rw [← sc_rev hν]; exact abs_sc_le hν hk _

lemma det_mul_of_inv {P Q : Mat n ℝ} (h : P * Q = 1) (hP : P.det = 1) : Q.det = 1 := by
  have := congrArg det h; rwa [det_mul, hP, one_mul, det_one] at this

lemma abs_det_finv {ν : ℕ} {ε : Fin n → Bool} {G : Mat n ℝ} (hN : (anu n ν ℝ).det = 1)
    (h : pb G (diagonal (sgn ε)) = anu n ν ℝ) : |(finv ν ε G).det| = 1 := by
  have hG := abs_det_of_pb (abs_det_sgn ε) (by rw [hN, abs_one]) h
  have := congrArg (fun M => |det M|) (mul_finv h)
  simpa [abs_mul, hG] using this

/-- The charts of one cell: pairs `(ε, G₀)`. -/
def region (ν : ℕ) (ξ : Mat n ℝ) (k : ℕ → ℕ) (T : (Fin n → Bool) → Finset (Mat n ℝ)) (X : ℝ) :
    Set (Mat n ℝ) :=
  ⋃ ε, ⋃ G₀ ∈ T ε, pb (ξ * dsci ν k * finv ν ε G₀) ⁻¹' chart ε X

/-- The constant in the volume of a chart. -/
def chartC (n : ℕ) : ℝ := (3 * (2 * lipC n)) ^ Fintype.card (SymIdx n) * (2 * n) ^ (n - 1)

lemma chartC_nonneg (n : ℕ) : 0 ≤ chartC n := by unfold chartC lipC; positivity

lemma coneVol_iUnion_le {ι κ : Type} [Fintype ι] (T : ι → Finset κ) (E : ι → κ → Set (Mat n ℝ))
    {V : ℝ} (hV : 0 ≤ V) (h : ∀ ε, ∀ c ∈ T ε, volume (cone (E ε c)) ≤ ENNReal.ofReal V) :
    coneVol (⋃ ε, ⋃ c ∈ T ε, E ε c) ≤ (∑ ε, ((T ε).card : ℝ)) * V := by
  have hsub : cone (⋃ ε, ⋃ c ∈ T ε, E ε c) ⊆ ⋃ ε, ⋃ c ∈ T ε, cone (E ε c) := by
    rintro c ⟨h0, h1, hc⟩
    simp only [Set.mem_iUnion] at hc ⊢
    obtain ⟨ε, G₀, hG, hc⟩ := hc
    exact ⟨ε, G₀, hG, h0, h1, hc⟩
  have hle : volume (cone (⋃ ε, ⋃ c ∈ T ε, E ε c)) ≤
      ENNReal.ofReal ((∑ ε, ((T ε).card : ℝ)) * V) := by
    refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
    rw [sum_mul, ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
    refine sum_le_sum fun ε _ => (measure_biUnion_finset_le _ _).trans ?_
    calc _ ≤ ∑ _c ∈ T ε, ENNReal.ofReal V := sum_le_sum (h ε)
      _ = _ := by
          rw [sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle

lemma volume_region (hn : 5 ≤ n) {ν : ℕ} (hν : 2 * ν ≤ n) (hN : (anu n ν ℝ).det = 1)
    {ξ : Mat n ℝ} (hξ : ξ.det = 1) (k : ℕ → ℕ) {T : (Fin n → Bool) → Finset (Mat n ℝ)}
    (hT : ∀ ε, ∀ G₀ ∈ T ε, pb G₀ (diagonal (sgn ε)) = anu n ν ℝ) {X : ℝ} (hX : 2 ≤ X) :
    coneVol (region ν ξ k T X) ≤ (∑ ε, ((T ε).card : ℝ)) * chartC n * X ^ pairs n := by
  have hdi : (dsci (n := n) ν k).det = 1 := det_mul_of_inv (dsc_mul ν k) (det_dsc hν k)
  rw [mul_assoc]
  have := chartC_nonneg n
  refine coneVol_iUnion_le T _ (by positivity) fun ε G₀ hG => ?_
  rw [volume_cone_preimage (by rw [det_mul, det_mul, hξ, hdi, one_mul, one_mul,
    abs_det_finv hN (hT ε G₀ hG)])]
  exact volume_chart hn ε hX

lemma bd_chart (hn : 3 ≤ n) {ε : Fin n → Bool} {X : ℝ} (hX : 0 ≤ X) {M : Mat n ℝ}
    (hM : M ∈ chart ε X) : Bd (n * (n * (2 * (n * X)) * 2)) M := by
  obtain ⟨g, r, hg, hr, -, rfl⟩ := hM
  exact (bd_two hg.2).pb (bd_sdiag ε (by positivity) (hr.le hX (by norm_num) hn))

lemma le_of_eig {T : Mat n ℝ} {c t : ℝ} {v : Fin n → ℝ} (hT : Bd c T) (hv : v ≠ 0)
    (h : T *ᵥ v = t • v) : |t| ≤ n * c := by
  have h1 := (hT.mulVec (vbd_norm v)).norm_le (by
    obtain ⟨i, -⟩ := Function.ne_iff.1 hv
    have := (abs_nonneg _).trans (hT i i); positivity)
  rw [h, norm_smul, Real.norm_eq_abs] at h1
  have : 0 < ‖v‖ := norm_pos_iff.2 hv
  exact le_of_mul_le_mul_right (by linarith) this

lemma chart_height (hn : 5 ≤ n) {ε : Fin n → Bool} {X : ℝ} (hX : 0 ≤ X) {M : Mat n ℝ}
    (hM : M ∈ chart ε X) {c : ℝ} (hc : Bd c M) : X / 2 ≤ n * c := by
  obtain ⟨g, r, hg, hr, -, rfl⟩ := hM
  have hF : Frame (diagonal (sgn ε)) (form ε g r) (ginv ε g) ε r :=
    ⟨pb_ginv hg.1, by rw [form, pb_pb, mul_ginv hg.1, pb_one]⟩
  let i : Fin n := ⟨0, by omega⟩
  have hT : diagonal (sgn ε) * (diagonal (sgn ε) * form ε g r) = form ε g r := by
    rw [← Matrix.mul_assoc, sgn_mul_sgn, Matrix.one_mul]
  have hconj := hF.conj hT
  have := le_of_eig (v := cl (ginv ε g) i) (t := r i)
    (bd_diag_mul' (fun i => (abs_sgn ε i).le) hc)
    (fun h0 => hF.isUnit.ne_zero (det_eq_zero_of_column_eq_zero i fun k => congrFun h0 k))
    (by rw [← mulVec_cl, hconj]; ext k; simp [cl, mul_comm])
  rw [one_mul] at this
  exact (hr.big hX (by norm_num) (by simp [i])).trans this

end
end Inputs.BB
