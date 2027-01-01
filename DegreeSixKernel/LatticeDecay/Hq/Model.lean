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

public import DegreeSixKernel.Imports
public import DegreeSixKernel.LatticeDecay.Hq.Meas
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # The real model (Lemma 14)

The real block sits at index `1` and the complex block on indices `0, 2`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

namespace LatticeDecay.Hq

open Matrix TauCeti Quaternion Filter Topology LatticeDecay.Sh
open scoped Quaternion

noncomputable section
/-- The quaternion unit `j`. -/
def qj : ℍ := ⟨0, 0, 1, 0⟩

/-- The quaternion unit `i`. -/
def qi : ℍ := ⟨0, 1, 0, 0⟩

/-- The block matrix `[[a, 0, -b], [0, c, 0], [b, 0, a]]`. -/
def blk (a b c : ℍ) : MH := !![a, 0, -b; 0, c, 0; b, 0, a]

theorem blk_mul (a b c a' b' c' : ℍ) :
    blk a b c * blk a' b' c' = blk (a * a' - b * b') (b * a' + a * b') (c * c') := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [blk, Matrix.mul_apply, Fin.sum_univ_three] <;> abel

theorem blk_one : blk 1 0 1 = 1 := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [blk]

/-- The embedding of `ℝ × ℂ` into `M₃(ℍ)`. -/
def emb (r : ℝ) (w : ℂ) : MH := blk w.re w.im r

theorem emb_mul (r r' : ℝ) (w w' : ℂ) : emb r w * emb r' w' = emb (r * r') (w * w') := by
  simp only [emb, blk_mul, Complex.mul_re, Complex.mul_im, coe_mul, coe_add, coe_sub]
  rw [add_comm ((w.im : ℍ) * w'.re)]

/-- The matrix `z + z' j` in the complex block and `c` in the real block. -/
def mdl (c : ℍ) (z z' : ℂ) : MH := blk ⟨z.re, 0, z'.re, 0⟩ ⟨z.im, 0, z'.im, 0⟩ c

theorem mdl_mul_inv {c c' : ℍ} (hc : c * c' = 1) {z z' : ℂ} (h : z ^ 2 + z' ^ 2 = 1) :
    mdl c z z' * mdl c' z (-z') = 1 := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp [sq] at h1 h2
  rw [mdl, mdl, blk_mul, hc, ← blk_one]
  congr 1 <;> ext <;> simp [qj] <;> linarith

/-! ### Diagonalization -/

/-- The change of basis diagonalizing the complex block. -/
def wb : SLH := tv h02.symm qj * tv h02 ⟨0, 0, 1 / 2, 0⟩

/-- The quaternion `x - y j`. -/
def qm (w : ℂ) : ℍ := ⟨w.re, 0, -w.im, 0⟩
/-- The quaternion `x + y j`. -/
def qp (w : ℂ) : ℍ := ⟨w.re, 0, w.im, 0⟩

theorem norm_qm (w : ℂ) : ‖qm w‖ = ‖w‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, sq, ← normSq_eq_norm_mul_self,
    normSq_def', Complex.normSq_apply]
  simp [qm]; ring

theorem norm_qp (w : ℂ) : ‖qp w‖ = ‖w‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, sq, ← normSq_eq_norm_mul_self,
    normSq_def', Complex.normSq_apply]
  simp [qp]; ring

theorem mt_wb : mt wb = !![1, 0, ⟨0, 0, 1 / 2, 0⟩; 0, 1, 0; qj, 0, ⟨1 / 2, 0, 0, 0⟩] := by
  rw [wb, mt_mul, mt_tv, mt_tv]
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;>
    (try ext) <;> simp [qj] <;> norm_num

theorem mdl_mul_wb (c : ℍ) (z z' : ℂ) :
    mdl c z z' * mt wb = mt wb * diagonal ![qm (z - Complex.I * z'), c, qp (z + Complex.I * z')] := by
  rw [mt_wb]
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [mdl, blk, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply] <;>
    ext <;> simp [qj, qm, qp] <;> ring

/-! ### Quaternionic diagonal elements -/

/-- A quaternionic diagonal element of `SL₃(ℍ)`. -/
def qdg (d : Fin 3 → ℍ) (h : ∏ i, ‖d i‖ = 1) : SLH :=
  have hne : ∀ i, d i ≠ 0 := fun i h0 ↦ by
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h0, norm_zero])] at h; norm_num at h
  ⟨⟨diagonal d, diagonal fun i ↦ (d i)⁻¹,
    by rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; exact mul_inv_cancel₀ (hne i),
    by rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; exact inv_mul_cancel₀ (hne i)⟩,
    mem_slH.2 (by
      change rdet (diagonal d) = 1
      rw [rdet_diag]
      simp only [normSq_eq_norm_mul_self, ← sq, ← pow_mul, Finset.prod_pow, h, one_pow])⟩

theorem mt_qdg (d : Fin 3 → ℍ) (h : ∏ i, ‖d i‖ = 1) : mt (qdg d h) = diagonal d := rfl

theorem sz_qdg {d : Fin 3 → ℍ} (h : ∏ i, ‖d i‖ = 1) {R : ℝ} (hR : 0 ≤ R)
    (hd : ∀ i, ‖d i‖ ≤ R) : sz (qdg d h) ≤ R + 1 :=
  sz_le_of hR fun i j ↦ by
    rw [mt_qdg, Matrix.diagonal_apply]; split_ifs
    exacts [hd i, by simpa]

/-! ### The model element -/

theorem prod_pq {z z' : ℂ} (h : z ^ 2 + z' ^ 2 = 1) :
    (z - Complex.I * z') * (z + Complex.I * z') = 1 := by
  linear_combination h - z' ^ 2 * Complex.I_sq

theorem norm_prod_pq {z z' : ℂ} (h : z ^ 2 + z' ^ 2 = 1) :
    ‖z - Complex.I * z'‖ * ‖z + Complex.I * z'‖ = 1 := by
  rw [← norm_mul, prod_pq h, norm_one]

/-- The model element of `SL₃(ℍ)`. -/
def gM (c : ℍ) (hc : ‖c‖ = 1) (z z' : ℂ) (h : z ^ 2 + z' ^ 2 = 1) : SLH :=
  wb * qdg ![qm (z - Complex.I * z'), c, qp (z + Complex.I * z')]
    (by simp [Fin.prod_univ_three, norm_qm, norm_qp, hc, norm_prod_pq h]) * wb⁻¹

theorem mt_gM (c : ℍ) (hc : ‖c‖ = 1) (z z' : ℂ) (h : z ^ 2 + z' ^ 2 = 1) :
    mt (gM c hc z z' h) = mdl c z z' := by
  rw [gM, mt_mul, mt_mul, mt_qdg, ← mdl_mul_wb, mul_assoc, mt_mul_inv, mul_one]

theorem mt_gM_inv (c : ℍ) (hc : ‖c‖ = 1) (z z' : ℂ) (h : z ^ 2 + z' ^ 2 = 1) :
    mt (gM c hc z z' h)⁻¹ = mdl (star c) z (-z') := by
  have : mt (gM c hc z z' h) * mdl (star c) z (-z') = 1 := by
    rw [mt_gM]
    exact mdl_mul_inv (by rw [self_mul_star, normSq_eq_norm_mul_self, hc]; simp) h
  rw [← mul_one (mt _), ← this, ← mul_assoc, mt_inv_mul, one_mul]

theorem gM_comm (c : ℍ) (hc : ‖c‖ = 1) (z z' : ℂ) (h : z ^ 2 + z' ^ 2 = 1) (l : ℝ) :
    gM c hc z z' h * line.at' l = line.at' l * gM c hc z z' h := by
  refine ext_mt (Matrix.ext fun i j ↦ ?_)
  rw [(isDg_line l).apply_mul, (isDg_line l).mul_apply, mt_gM]
  fin_cases i <;> fin_cases j <;> simp [mdl, blk, lv]

/-- The model commutes with the embedded `ℝ × ℂ`. -/
theorem mdl_comm (c : ℍ) (z z' : ℂ) (r : ℝ) (w : ℂ) : mdl c z z' * emb r w = emb r w * mdl c z z' := by
  rw [mdl, emb, blk_mul, blk_mul, mul_coe_eq_smul, coe_mul_eq_smul]
  congr 1 <;> ext <;> simp <;> ring

/-! ### The invariant -/

/-- The scalar matrix `i`. -/
def sM : MH := diagonal fun _ ↦ qi

/-- Conjugation by `i` inverts the model. -/
theorem sM_mul_mdl (c : ℍ) (z z' : ℂ) :
    sM * mdl c z z' = mdl (qi * c * -qi) z (-z') * sM := by
  refine Matrix.ext fun i j ↦ ?_
  rw [sM, diagonal_mul, mul_diagonal]
  fin_cases i <;> fin_cases j <;> simp [mdl, blk] <;> ext <;> simp [qi]

/-- The real block `√h₁ + √(1-h₁) j`. -/
def g1 (h₁ : ℝ) : ℍ := ⟨√h₁, 0, √(1 - h₁), 0⟩

theorem norm_g1 {h₁ : ℝ} (h0 : 0 ≤ h₁) (h1 : h₁ ≤ 1) : ‖g1 h₁‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, sq, ← normSq_eq_norm_mul_self, normSq_def']
  simp [g1, Real.sq_sqrt h0, Real.sq_sqrt (sub_nonneg.2 h1)]

theorem qi_g1 (h₁ : ℝ) : qi * g1 h₁ * -qi = star (g1 h₁) := by
  ext <;> simp [qi, g1]

/-- The invariant `(2 + t + t⁻¹)/4` of the model, where `t = g²`. -/
theorem mdl_inv {h₁ : ℝ} (h0 : 0 ≤ h₁) (h1 : h₁ ≤ 1) {z z' : ℂ} (h : z ^ 2 + z' ^ 2 = 1) :
    (1 / 4 : ℝ) • ((2 : ℝ) • (1 : MH) + mdl (g1 h₁) z z' * mdl (g1 h₁) z z' +
      mdl (star (g1 h₁)) z (-z') * mdl (star (g1 h₁)) z (-z')) = emb h₁ (z ^ 2) := by
  have a := Real.mul_self_sqrt h0
  have b := Real.mul_self_sqrt (sub_nonneg.2 h1)
  have k1 := congrArg Complex.re h
  have k2 := congrArg Complex.im h
  simp [sq] at k1 k2
  rw [mdl, mdl, blk_mul, blk_mul, emb]
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [blk, Matrix.one_apply] <;> ext <;>
    simp [g1, sq] <;> linarith

/-! ### Size -/

theorem exists_csqrt (w : ℂ) : ∃ z : ℂ, z ^ 2 = w := IsAlgClosed.exists_pow_nat_eq w two_pos

theorem par_law (z z' : ℂ) :
    ‖z - Complex.I * z'‖ ^ 2 + ‖z + Complex.I * z'‖ ^ 2 = 2 * (‖z‖ ^ 2 + ‖z'‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply]; simp; ring

theorem exists_roots (h₂ : ℂ) : ∃ z z' : ℂ, z ^ 2 = h₂ ∧ z ^ 2 + z' ^ 2 = 1 ∧
    ‖h₂‖ + ‖1 - h₂‖ ≤ ‖z - Complex.I * z'‖ ^ 2 ∧
    ‖z - Complex.I * z'‖ ^ 2 ≤ 2 * (‖h₂‖ + ‖1 - h₂‖) := by
  obtain ⟨z, hz⟩ := exists_csqrt h₂
  obtain ⟨z', hz'⟩ := exists_csqrt (1 - h₂)
  have e1 : ‖z‖ ^ 2 = ‖h₂‖ := by rw [← norm_pow, hz]
  have e2 : ‖z'‖ ^ 2 = ‖1 - h₂‖ := by rw [← norm_pow, hz']
  have hp := par_law z z'
  have hs : z ^ 2 + z' ^ 2 = 1 := by rw [hz, hz']; ring
  rcases le_total (‖z + Complex.I * z'‖ ^ 2) (‖z - Complex.I * z'‖ ^ 2) with h | h
  · exact ⟨z, z', hz, hs, by linarith, by nlinarith [sq_nonneg ‖z + Complex.I * z'‖]⟩
  · refine ⟨z, -z', hz, by rw [neg_sq, hs], ?_, ?_⟩ <;> rw [mul_neg, sub_neg_eq_add]
    · linarith
    · nlinarith [sq_nonneg ‖z - Complex.I * z'‖]

theorem gM_factor {c : ℍ} (hc : ‖c‖ = 1) {z z' : ℂ} (hs : z ^ 2 + z' ^ 2 = 1) {X : ℝ}
    (hX0 : 0 < X) (lo' : X ≤ ‖z - Complex.I * z'‖) (hi' : ‖z - Complex.I * z'‖ ≤ 3 * X) :
    ∃ c₂ : SLH, (∃ f : SLH, sz f ≤ 5 ∧ c₂ = f * wb⁻¹) ∧ gM c hc z z' hs = wb * dX X * c₂ := by
  have pq := norm_prod_pq hs
  have hq0 : 0 ≤ ‖z + Complex.I * z'‖ := norm_nonneg _
  have hd := isDg_dX hX0.ne'
  let e : Fin 3 → ℍ := ![X⁻¹ • qm (z - Complex.I * z'), c, X • qp (z + Complex.I * z')]
  have e0 : ‖e 0‖ = X⁻¹ * ‖z - Complex.I * z'‖ := by
    change ‖X⁻¹ • qm _‖ = _; rw [norm_smul, norm_qm, Real.norm_of_nonneg (by positivity)]
  have e2 : ‖e 2‖ = X * ‖z + Complex.I * z'‖ := by
    change ‖X • qp _‖ = _; rw [norm_smul, norm_qp, Real.norm_of_nonneg hX0.le]
  have he : ∏ i, ‖e i‖ = 1 := by
    rw [Fin.prod_univ_three, e0, e2, show e 1 = c from rfl, hc]
    refine Eq.trans ?_ pq
    field_simp [hX0.ne']
  refine ⟨qdg e he * wb⁻¹, ⟨_, (sz_qdg he (R := 4) (by norm_num) fun i ↦ ?_).trans
    (by norm_num), rfl⟩, ?_⟩
  · have : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    rcases this with rfl | rfl | rfl
    · rw [e0, inv_mul_le_iff₀ hX0]; linarith
    · change ‖c‖ ≤ 4; rw [hc]; norm_num
    · rw [e2]; nlinarith
  · have key : ∀ (f : Fin 3 → ℍ) (hf : ∏ i, ‖f i‖ = 1),
        f = ![qm (z - Complex.I * z'), c, qp (z + Complex.I * z')] → qdg f hf = dX X * qdg e he := by
      rintro f hf rfl
      refine ext_mt (Matrix.ext fun i j ↦ ?_)
      rw [hd.mul_apply, mt_qdg, mt_qdg, Matrix.diagonal_apply, Matrix.diagonal_apply]
      split_ifs
      · have : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
        rcases this with rfl | rfl | rfl
        · change qm _ = X • X⁻¹ • qm _; rw [smul_smul, mul_inv_cancel₀ hX0.ne', one_smul]
        · change c = (1 : ℝ) • c; rw [one_smul]
        · change qp _ = X⁻¹ • X • qp _; rw [smul_smul, inv_mul_cancel₀ hX0.ne', one_smul]
      · simp
    rw [gM, key _ _ rfl]; simp only [mul_assoc]

theorem exists_factor : ∃ R : ℝ, ∀ c₂ : SLH, (∃ f : SLH, sz f ≤ 5 ∧ c₂ = f * wb⁻¹) →
    c₂ ∈ ball R := by
  obtain ⟨R, hR⟩ := exists_ball_mul (G := SLH) 5 (sz wb⁻¹)
  exact ⟨R, fun c₂ ⟨f, hf, e⟩ ↦ e ▸ hR f hf _ (le_refl (nrm wb⁻¹))⟩

/-- **Lemma 14.** For `h₁ ∈ [0,1]` and `h₂` near `(1+i)X²` there is a model element with
invariant `(h₁, h₂)` that commutes with `line` and lies in `B d_X B` for a fixed ball `B`. -/
theorem exists_model : ∃ R : ℝ, ∀ X : ℝ, 400 ≤ X → ∀ (h₁ : ℝ) (w : ℂ), 0 ≤ h₁ → h₁ ≤ 1 →
    ‖w - (1 + Complex.I) * (X ^ 2 : ℝ)‖ < X ^ 2 / 10 →
    ∃ (g : SLH) (z z' : ℂ), z ^ 2 = 1 + w ∧ z ^ 2 + z' ^ 2 = 1 ∧
      mt g = mdl (g1 h₁) z z' ∧ mt g⁻¹ = mdl (star (g1 h₁)) z (-z') ∧
      (∀ l, g * line.at' l = line.at' l * g) ∧
      ∃ c₁ ∈ ball R, ∃ c₂ ∈ ball R, g = c₁ * dX X * c₂ := by
  obtain ⟨R, hR⟩ := exists_factor
  refine ⟨max R (sz wb), fun X hX h₁ w h0 h1 hw ↦ ?_⟩
  have hX0 : 0 < X := by linarith
  have hX2 : 160000 ≤ X ^ 2 := by nlinarith
  set v : ℂ := (1 + Complex.I) * (X ^ 2 : ℝ) with hv
  have nv : 1.4 * X ^ 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 1.5 * X ^ 2 := by
    have : ‖v‖ ^ 2 = 2 * (X ^ 2) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [hv, ← Complex.ofReal_pow]; ring
    constructor <;> nlinarith [norm_nonneg v]
  have nw1 := norm_sub_norm_le v w
  have nw2 := norm_sub_norm_le w v
  rw [norm_sub_rev] at nw1
  obtain ⟨z, z', hz, hs, p1, p2⟩ := exists_roots (1 + w)
  rw [sub_add_cancel_left, norm_neg] at p1 p2
  have n1 := norm_add_le (1 : ℂ) w
  have n2 := norm_sub_norm_le w (-1)
  rw [sub_neg_eq_add, add_comm w, norm_neg, norm_one] at n2
  rw [norm_one] at n1
  set p := ‖z - Complex.I * z'‖
  set q := ‖z + Complex.I * z'‖
  have pq : p * q = 1 := norm_prod_pq hs
  have hp0 : 0 ≤ p := norm_nonneg _
  have hq0 : 0 ≤ q := norm_nonneg _
  have lo' : X ≤ p := by nlinarith
  have hi' : p ≤ 3 * X := by nlinarith
  have hc := norm_g1 h0 h1
  obtain ⟨c₂, h2, e⟩ := gM_factor hc hs hX0 lo' hi'
  exact ⟨gM _ hc z z' hs, z, z', hz, hs, mt_gM .., mt_gM_inv .., gM_comm _ hc z z' hs, wb,
    (le_max_right R (sz wb) : sz wb ≤ _), c₂, ball_mono (hR _ h2) (le_max_left _ _), e⟩

end

end LatticeDecay.Hq
end
