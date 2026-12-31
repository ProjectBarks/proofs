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

public import Fried.Yazdi.Perron
public import Fried.Yazdi.Polygon

/-! A variant of Yazdi's Theorem 1.1 (arXiv:1711.06885): a lower bound for the size of a
nonnegative integral primitive matrix with spectral radius `ρ`, in terms of a nonreal
conjugate `z` of `ρ`. -/

@[expose] public section

namespace Fried.Yazdi

open Finset Matrix Polynomial IntermediateField

variable {n : ℕ}

/-- An eigenvector for `ρ` with entries in `ℚ(ρ)`, together with its image under the
embedding sending `ρ` to the conjugate `z`. -/
lemma exists_conj_eig (M : Matrix (Fin n) (Fin n) ℕ) {ρ : ℝ} (hint : IsIntegral ℚ ρ)
    {w : Fin n → ℝ} (hw : w ≠ 0) (hMw : (M.map fun a : ℕ => (a : ℝ)) *ᵥ w = ρ • w)
    {z : ℂ} (hz : IsConj ρ z) :
    ∃ (v : Fin n → ℝ) (u : Fin n → ℂ), v ≠ 0 ∧
      (M.map fun a : ℕ => (a : ℝ)) *ᵥ v = ρ • v ∧
      (∀ i, z * u i = ∑ j, (M i j : ℂ) * u j) ∧ ∀ i, v i ≠ 0 → u i ≠ 0 := by
  let φ : ℚ⟮ρ⟯ →ₐ[ℚ] ℂ := (algHomAdjoinIntegralEquiv ℚ hint).symm
    ⟨z, mem_aroots.2 ⟨minpoly.ne_zero hint, hz⟩⟩
  let a : ℚ⟮ρ⟯ := AdjoinSimple.gen ℚ ρ
  have hφ : φ a = z := algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hint _
  let ι : ℚ⟮ρ⟯ →+* ℝ := algebraMap ℚ⟮ρ⟯ ℝ
  have hι : ι a = ρ := rfl
  let B : Matrix (Fin n) (Fin n) ℚ⟮ρ⟯ := Matrix.of fun i j => (if i = j then a else 0) - M i j
  have hB : ∀ {F : Type} [Field F] (f : ℚ⟮ρ⟯ →+* F) (x : Fin n → F) (i : Fin n),
      (B.map f *ᵥ x) i = f a * x i - ∑ j, (M i j : F) * x j := by
    intro F _ f x i
    simp [B, mulVec, dotProduct, sub_mul, sum_sub_distrib, apply_ite f, ite_mul]
  have hdet : B.det = 0 := by
    have : (B.map ι).det = 0 := by
      refine exists_mulVec_eq_zero_iff.1 ⟨w, hw, funext fun i => ?_⟩
      rw [hB, hι, Pi.zero_apply, sub_eq_zero]
      exact (congrFun hMw i).symm
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det] at this
    exact (map_eq_zero ι).1 this
  obtain ⟨x, hx, hBx⟩ := exists_mulVec_eq_zero_iff.2 hdet
  have key : ∀ {F : Type} [Field F] (f : ℚ⟮ρ⟯ →+* F) (i : Fin n),
      f a * f (x i) = ∑ j, (M i j : F) * f (x j) := by
    intro F _ f i
    have := RingHom.map_mulVec f B x i
    rw [hBx, Pi.zero_apply, map_zero] at this
    exact sub_eq_zero.1 ((hB f _ i).symm.trans this.symm)
  refine ⟨fun i => ι (x i), fun i => φ (x i), fun e => hx (funext fun i => ?_), ?_,
    fun i => ?_, fun i h h' => h ?_⟩
  · exact (map_eq_zero ι).1 (congrFun e i)
  · funext i; exact (key ι i).symm
  · rw [← hφ]; exact key (φ : ℚ⟮ρ⟯ →+* ℂ) i
  · simp [(map_eq_zero φ).1 h']

/-- **Variant of Yazdi's Theorem 1.1.** If `ρ > 0` is algebraic with a conjugate `z` in the
upper half plane such that `ρ - z.re ≤ η z.im`, then every nonnegative integral primitive
matrix with spectral radius `ρ` has size at least `3 / (4 η)`. -/
theorem pf_bound {ρ : ℝ} (hρ : 0 < ρ) (hint : IsIntegral ℚ ρ) {z : ℂ} (hz : IsConj ρ z)
    (him : 0 < z.im) {η : ℝ} (hη0 : 0 < η) (hη : ρ - z.re ≤ η * z.im)
    (hM : HasPFMatrix ρ n) : 3 ≤ 4 * η * n := by
  obtain ⟨M, hn, ⟨k, -, hk⟩, hspec⟩ := hM
  set A : Matrix (Fin n) (Fin n) ℝ := M.map fun a : ℕ => (a : ℝ) with hA
  have hAk : ∀ i j, 0 < (A ^ k) i j := by
    intro i j
    have : A ^ k = (M ^ k).map (Nat.castRingHom ℝ) := by
      rw [← RingHom.mapMatrix_apply, map_pow]; rfl
    rw [this]; simpa using hk i j
  obtain ⟨v0, hv0, huniq⟩ := exists_pos_eig hn (fun i j => Nat.cast_nonneg _) hAk hρ hspec
  obtain ⟨w, hw, hMw⟩ := hspec.1
  obtain ⟨v, u, hv, hAv, hu, hvu⟩ := exists_conj_eig M hint hw hMw hz
  obtain ⟨c, rfl⟩ := huniq v hAv
  have hc : c ≠ 0 := by rintro rfl; simp at hv
  have hrow : ∀ i, ∑ j, (M i j : ℝ) * v0 j = ρ * v0 i := by
    intro i
    have : ∑ j, (M i j : ℝ) * (c * v0 j) = ρ * (c * v0 i) := congrFun hAv i
    apply mul_left_cancel₀ hc
    rw [mul_sum, mul_left_comm c]
    rw [← this]
    exact sum_congr rfl fun j _ => by ring
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hv0c : ∀ i, (v0 i : ℂ) ≠ 0 := fun i => by exact_mod_cast (hv0 i).ne'
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have := card_bound (p := fun i => u i / v0 i) (t := z / ρ) (η := η)
    (fun i => div_ne_zero (hvu i (mul_ne_zero hc (hv0 i).ne')) (hv0c i))
    (by rwa [Complex.div_ofReal_im, div_pos_iff_of_pos_right hρ]) hη0
    (by
      rw [Complex.div_ofReal_im, Complex.div_ofReal_re, ← mul_div_assoc, ← add_div,
        le_div_iff₀ hρ]
      linarith)
    (fun i j => M i j * v0 j / (ρ * v0 i))
    (fun i j => div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hv0 j).le)
      (mul_pos hρ (hv0 i)).le)
    (fun i => by rw [← sum_div, hrow, div_self (mul_pos hρ (hv0 i)).ne'])
    (fun i => by
      rw [div_mul_div_comm, hu i, sum_div]
      refine sum_congr rfl fun j _ => ?_
      have := hv0c j
      push_cast
      field_simp)
  simpa using this

end Fried.Yazdi
