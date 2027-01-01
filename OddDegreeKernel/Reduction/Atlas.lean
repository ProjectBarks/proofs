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

public import OddDegreeKernel.Reduction.Trans
public import OddDegreeKernel.Reduction.Chart
public import OddDegreeKernel.Reduction.Perturb
import all OddDegreeKernel.Reduction.Trans
import all OddDegreeKernel.Reduction.Chart

/-! Finitely many charts for the reduced frames. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace Inputs.BB

open Matrix Finset

noncomputable section

variable {n : ℕ}

/-- The inverse of an isometry of the sign form. -/
def ginv (ε : Fin n → Bool) (g : Mat n ℝ) : Mat n ℝ :=
  diagonal (sgn ε) * gᵀ * diagonal (sgn ε)

lemma mul_ginv {ε : Fin n → Bool} {g : Mat n ℝ}
    (hg : pb g (diagonal (sgn ε)) = diagonal (sgn ε)) : g * ginv ε g = 1 := by
  rw [mul_eq_one_comm, ginv, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc gᵀ]
  change _ * pb g _ = _
  rw [hg, sgn_mul_sgn]

lemma ginv_mul {ε : Fin n → Bool} {g : Mat n ℝ}
    (hg : pb g (diagonal (sgn ε)) = diagonal (sgn ε)) : ginv ε g * g = 1 :=
  mul_eq_one_comm.1 (mul_ginv hg)

lemma pb_of_inv {P Q A B : Mat n ℝ} (h : P * Q = 1) (h' : pb P A = B) : pb Q B = A := by
  rw [← h', pb_pb, h, pb_one]

lemma pb_ginv {ε : Fin n → Bool} {g : Mat n ℝ}
    (hg : pb g (diagonal (sgn ε)) = diagonal (sgn ε)) :
    pb (ginv ε g) (diagonal (sgn ε)) = diagonal (sgn ε) := pb_of_inv (mul_ginv hg) hg

lemma bd_ginv {ε : Fin n → Bool} {g : Mat n ℝ} {c : ℝ} (h : Bd c (g - 1)) :
    Bd c (ginv ε g - 1) := by
  have : ginv ε g - 1 = ginv ε (g - 1) := by
    rw [ginv, ginv, transpose_sub, transpose_one, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      sgn_mul_sgn]
  rw [this]
  simpa [ginv] using bd_mul_diag (fun i => (abs_sgn ε i).le)
    (bd_diag_mul' (fun i => (abs_sgn ε i).le) h.tr)

lemma bd_mul_sub_one {g h : Mat n ℝ} {a b : ℝ} (hg : Bd a (g - 1)) (hh : Bd b (h - 1)) :
    Bd (a + b + n * (a * b)) (g * h - 1) := by
  have : g * h - 1 = g - 1 + (h - 1) + (g - 1) * (h - 1) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]; abel
  rw [this]; exact (hg.add hh).add (hg.mul hh)

/-- The radius used for each of the two factors. -/
def rho (n : ℕ) : ℝ := rad n / (n + 2)

lemma rho_pos (n : ℕ) : 0 < rho n := div_pos (rad_pos n) (by positivity)

lemma rho_le (n : ℕ) : rho n ≤ 1 :=
  (div_le_self (rad_pos n).le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])).trans (rad_le n)

lemma nearIso_mul {ε : Fin n → Bool} {g h : Mat n ℝ}
    (hg : pb g (diagonal (sgn ε)) = diagonal (sgn ε))
    (hh : pb h (diagonal (sgn ε)) = diagonal (sgn ε)) (h1 : Bd (rho n) (g - 1))
    (h2 : Bd (rho n) (h - 1)) : NearIso ε (g * h) := by
  refine ⟨by rw [← pb_pb, hg, hh], (bd_mul_sub_one h1 h2).mono ?_⟩
  have a := rho_pos n; have b := rho_le n
  have e : rho n * (n + 2) = rad n := div_mul_cancel₀ _ (by positivity)
  have : (n : ℝ) * (rho n * rho n) ≤ n * rho n := by
    gcongr; exact mul_le_of_le_one_left a.le b
  linarith

lemma mem_chart {ε : Fin n → Bool} {g M : Mat n ℝ} {r : Fin n → ℝ} {X : ℝ}
    (h : Frame (diagonal (sgn ε)) M g ε r) (hn : NearIso ε (ginv ε g)) (hr : Roots (1 / 4) X r)
    (hp : ∏ i, r i = 1) : M ∈ chart ε X := ⟨_, r, hn, hr, hp, (pb_of_inv (mul_ginv h.1) h.2).symm⟩

/-! ### A finite net -/

lemma exists_net (P : Mat n ℝ → Prop) {C η : ℝ} (hη : 0 < η) (hP : ∀ G, P G → Bd C G) :
    ∃ T : Finset (Mat n ℝ), (∀ G ∈ T, P G) ∧ ∀ G, P G → ∃ G₀ ∈ T, Bd η (G - G₀) := by
  classical
  let idx : Mat n ℝ → Fin n → Fin n → ℤ := fun G i j => ⌊G i j / η⌋
  let box : Finset (Fin n → Fin n → ℤ) :=
    Fintype.piFinset fun _ => Fintype.piFinset fun _ => Icc ⌊-C / η⌋ ⌊C / η⌋
  let good : (Fin n → Fin n → ℤ) → Mat n ℝ → Prop := fun b G => P G ∧ idx G = b
  refine ⟨(box.filter fun b => ∃ G, good b G).image fun b => Classical.epsilon (good b),
    fun G hG => ?_, fun G hG => ?_⟩
  · obtain ⟨b, hb, rfl⟩ := mem_image.1 hG
    exact (Classical.epsilon_spec (mem_filter.1 hb).2).1
  have hbox : idx G ∈ box := by
    simp only [box, Fintype.mem_piFinset, mem_Icc, idx]
    intro i j
    have := abs_le.1 (hP G hG i j)
    constructor <;> gcongr
    exacts [this.1, this.2]
  have hex : ∃ G', good (idx G) G' := ⟨G, hG, rfl⟩
  refine ⟨_, mem_image_of_mem _ (mem_filter.2 ⟨hbox, hex⟩), fun i j => ?_⟩
  obtain ⟨-, e⟩ := Classical.epsilon_spec hex
  have e' : ⌊Classical.epsilon (good (idx G)) i j / η⌋ = ⌊G i j / η⌋ := congrFun (congrFun e i) j
  have := Int.abs_sub_lt_one_of_floor_eq_floor e'.symm
  rw [← sub_div, abs_div, abs_of_pos hη, div_lt_one hη] at this
  exact this.le

/-! ### Frames of `A_ν` -/

/-- The inverse of `G` when `pb G (diagonal sgn) = A_ν`. -/
def finv (ν : ℕ) (ε : Fin n → Bool) (G : Mat n ℝ) : Mat n ℝ :=
  anu n ν ℝ * Gᵀ * diagonal (sgn ε)

lemma mul_finv {ν : ℕ} {ε : Fin n → Bool} {G : Mat n ℝ}
    (h : pb G (diagonal (sgn ε)) = anu n ν ℝ) : G * finv ν ε G = 1 := by
  rw [mul_eq_one_comm, finv, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Gᵀ]
  change _ * pb G _ = _
  rw [h, anu_mul_self]

lemma bd_anu (ν : ℕ) : Bd 1 (anu n ν ℝ) := fun i j => by
  rw [anu, castM_apply, Anu_apply]; unfold sg; split_ifs <;> simp

lemma bd_finv (ν : ℕ) (ε : Fin n → Bool) {G : Mat n ℝ} {c : ℝ} (h : Bd c G) :
    Bd (n * c) (finv ν ε G) := by
  simpa [finv] using bd_mul_diag (fun i => (abs_sgn ε i).le) ((bd_anu ν).mul h.tr)

/-- Finitely many charts cover all bounded frames. -/
theorem exists_atlas (ν : ℕ) (ε : Fin n → Bool) {C : ℝ} (hC : 0 ≤ C) :
    ∃ T : Finset (Mat n ℝ), (∀ G ∈ T, pb G (diagonal (sgn ε)) = anu n ν ℝ ∧ Bd C G) ∧
      ∀ G, pb G (diagonal (sgn ε)) = anu n ν ℝ → Bd C G →
        ∃ G₀ ∈ T, Bd (rho n) (G * finv ν ε G₀ - 1) := by
  obtain ⟨T, hT, hcov⟩ := exists_net (fun G => pb G (diagonal (sgn ε)) = anu n ν ℝ ∧ Bd C G)
    (η := rho n / ((n + 1) * (n * C + 1))) (div_pos (rho_pos n) (by positivity)) fun G h => h.2
  refine ⟨T, hT, fun G hG hb => ?_⟩
  obtain ⟨G₀, h0, hcl⟩ := hcov G ⟨hG, hb⟩
  refine ⟨G₀, h0, ?_⟩
  rw [← mul_finv (hT G₀ h0).1, ← Matrix.sub_mul]
  refine (hcl.mul (bd_finv ν ε (hT G₀ h0).2)).mono ?_
  have := rho_pos n
  rw [div_mul_eq_mul_div, mul_div_assoc', div_le_iff₀ (by positivity)]
  have : (n : ℝ) * (n * C) ≤ (n + 1) * (n * C + 1) := by gcongr <;> linarith
  nlinarith

end
end Inputs.BB
