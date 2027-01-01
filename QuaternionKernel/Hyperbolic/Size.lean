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

public import QuaternionKernel.Hyperbolic.Arch

/-!
# Comparing quaternion coordinates with hyperbolic displacement
-/

@[expose] public section

namespace QuaternionKernel.Hyperbolic

open RCLike Real

noncomputable section

/-- The coordinates of a quaternion. -/
def qc {R : Type} [CommRing R] {a b : R} (x : Quat a b) : Fin 4 → R := ![x.re, x.imI, x.imJ, x.imK]

/-- The quaternion with given coordinates. -/
def qmk {R : Type} [CommRing R] {a b : R} (c : Fin 4 → R) : Quat a b := ⟨c 0, c 1, c 2, c 3⟩

theorem qc_qmk {R : Type} [CommRing R] {a b : R} (c : Fin 4 → R) (i : Fin 4) :
    qc (qmk c : Quat a b) i = c i := by fin_cases i <;> rfl

theorem qmk_qc {R : Type} [CommRing R] {a b : R} (x : Quat a b) : qmk (qc x) = x := rfl

theorem qc_add {R : Type} [CommRing R] {a b : R} (x y : Quat a b) (i : Fin 4) :
    qc (x + y) i = qc x i + qc y i := by fin_cases i <;> rfl

/-- A bound for linear maps between finite coordinate spaces. -/
theorem exists_linear_bound {𝕜 : Type} [RCLike 𝕜] {m n : Type} [Fintype m] [Fintype n]
    [DecidableEq m] (f : (m → 𝕜) → n → 𝕜)
    (hf : ∀ v j, f v j = ∑ i, v i * f (Pi.single i 1) j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : m → 𝕜) (M : ℝ), 0 ≤ M → (∀ i, ‖v i‖ ≤ M) → ∀ j, ‖f v j‖ ≤ C * M := by
  refine ⟨∑ j, ∑ i, ‖f (Pi.single i 1) j‖, by positivity, fun v M hM hv j => ?_⟩
  rw [hf v j]
  calc ‖∑ i, v i * f (Pi.single i 1) j‖ ≤ ∑ i, ‖v i * f (Pi.single i 1) j‖ := norm_sum_le _ _
    _ ≤ ∑ i, M * ‖f (Pi.single i 1) j‖ := Finset.sum_le_sum fun i _ => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hv i) (norm_nonneg _)
    _ = (∑ i, ‖f (Pi.single i 1) j‖) * M := by rw [← Finset.mul_sum, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Finset.single_le_sum
        (f := fun j => ∑ i, ‖f (Pi.single i 1) j‖) (fun _ _ => by positivity)
        (Finset.mem_univ j)) hM

namespace Spl

variable {𝕜 : Type} [RCLike 𝕜] {a b : 𝕜} (σ : Spl a b)

theorem exists_toM_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Quat a b) (M : ℝ), 0 ≤ M →
    (∀ i, ‖qc x i‖ ≤ M) → ∀ i j, ‖σ.toM x i j‖ ≤ C * M := by
  obtain ⟨C, hC, H⟩ := exists_linear_bound (𝕜 := 𝕜) (m := Fin 4) (n := Fin 2 × Fin 2)
    (fun v p => σ.toM (qmk v) p.1 p.2) fun v p => by
      obtain ⟨i, j⟩ := p
      fin_cases i <;> fin_cases j <;> simp [toM, qmk, Fin.sum_univ_four] <;> ring
  exact ⟨C, hC, fun x M hM hx i j => H (qc x) M hM hx (i, j)⟩

theorem exists_ofM_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : Matrix (Fin 2) (Fin 2) 𝕜) (M : ℝ), 0 ≤ M →
    (∀ i j, ‖m i j‖ ≤ M) → ∀ i, ‖qc (σ.ofM m) i‖ ≤ C * M := by
  obtain ⟨C, hC, H⟩ := exists_linear_bound (𝕜 := 𝕜) (m := Fin 2 × Fin 2) (n := Fin 4)
    (fun v i => qc (σ.ofM (Matrix.of fun i j => v (i, j))) i) fun v i => by
      fin_cases i <;> simp [ofM, qc, Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring
  exact ⟨C, hC, fun m M hM hm i => H (fun p => m p.1 p.2) M hM (fun p => hm _ _) i⟩

/-- Bounded coordinates give bounded displacement. -/
theorem exists_disp_le (M : ℝ) : ∃ R : ℝ, ∀ g : SL1 a b, (∀ i, ‖qc g.val i‖ ≤ M) →
    disp (σ.equiv g) ≤ R := by
  obtain ⟨C, hC, H⟩ := σ.exists_toM_le
  refine ⟨2 * log (max 1 (C * max M 0)) + 2, fun g hg => disp_le_of_norm_entry_le
    (le_max_left _ _) fun i j => ?_⟩
  exact (H g.val _ (le_max_right _ _) (fun i => (hg i).trans (le_max_left _ _)) i j).trans
    (le_max_right _ _)

/-- Bounded displacement gives bounded coordinates. -/
theorem exists_qc_le (R : ℝ) : ∃ M : ℝ, ∀ g : SL1 a b, disp (σ.equiv g) ≤ R →
    ∀ i, ‖qc g.val i‖ ≤ M := by
  obtain ⟨C, hC, H⟩ := σ.exists_ofM_le
  refine ⟨C * max 0 (2 * exp R), fun g hg i => ?_⟩
  have := H (σ.toM g.val) _ (le_max_left _ _)
    (fun i j => (norm_entry_le_of_disp_le hg i j).trans (le_max_right _ _)) i
  rwa [ofM_toM] at this

end Spl

theorem ArchF.mem_range_toC : ∀ (b : Bool) (z : ℂ), (b = true → z.im = 0) →
    z ∈ (ArchF.toC b).range
  | true, z, h => ⟨z.re, Complex.ext rfl (h rfl).symm⟩
  | false, z, _ => ⟨z, rfl⟩

theorem mem_range_toC {Q : Alg} (w : Q.Inf) (z : ℂ) (h : w.1.IsReal → z.im = 0) :
    z ∈ (ArchF.toC (archB Q w)).range :=
  ArchF.mem_range_toC _ z fun e => h ((archB_eq_true Q).1 e)

/-- The component `G(k) → SL(2, k_w)`. -/
def toGArchAt (Q : Alg) (w : Q.Inf) : Q.G →* SL2 (ArchF (archB Q w)) :=
  (Pi.evalMonoidHom (fun w => SL2 (ArchF (archB Q w))) w).comp (toGArch Q)

@[simp] theorem toGArchAt_apply (Q : Alg) (w : Q.Inf) (g : Q.G) :
    toGArchAt Q w g = toGArch Q g w := rfl

/-! ## Coarse connectedness of the product -/

theorem exists_chain_hInf {ι : Type} [Fintype ι] {A : ι → Bool} (x y : HInf A) {n : ℕ}
    (hn : 0 < n) : ∃ c : ℕ → HInf A, c 0 = x ∧ c n = y ∧
      ∀ i < n, dist (c i) (c (i + 1)) ≤ dist x y / n := by
  choose c h0 h1 hc using fun w => exists_chain (x w).lift (y w).lift hn
  refine ⟨fun i w => Hyp.pt (c w i), funext fun w => by simp [h0], funext fun w => by simp [h1],
    fun i hi => (dist_pi_le_iff (by positivity)).2 fun w => ?_⟩
  rw [Hyp.dist_pt, hc w i hi]
  exact div_le_div_of_nonneg_right (dist_le_pi_dist x y w) (Nat.cast_nonneg _)

end

end QuaternionKernel.Hyperbolic
