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

public import OddDegreeKernel.Reduction.Free
public import OddDegreeKernel.Reduction.Cover
import all OddDegreeKernel.Reduction.Free
import all OddDegreeKernel.Reduction.Cover

/-! Translates of a pair by unipotent isometries. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace Inputs.BB

open Matrix Finset

noncomputable section

variable {n : ℕ}

lemma abs_det_cast {A : Mat n ℤ} (h : A.det = 1) : |(castM ℝ A).det| = 1 := by
  rw [castM_det, h]; simp

lemma castM_symm (R : Type) [CommRing R] {A : Mat n ℤ} (h : Aᵀ = A) : (castM R A)ᵀ = castM R A := by
  rw [castM_transpose, h]

lemma qr_anu (ν : ℕ) : qr (anu n ν ℚ) = anu n ν ℝ := qr_castM _

lemma Basis'.pb_real {A : Mat n ℤ} {ν d : ℕ} {β : Mat n ℚ} (h : Basis' A ν d β) :
    pb (qr β) (castM ℝ A) = anu n ν ℝ := by rw [← qr_castM, ← qr_pb, h.1, qr_anu]

lemma Basis'.inv_real {A : Mat n ℤ} {ν d : ℕ} {β : Mat n ℚ} (h : Basis' A ν d β) :
    qr β * qr (binv A ν β) = 1 := by rw [← qr_mul, h.inv, qr_one]

lemma Basis'.inv_real' {A : Mat n ℤ} {ν d : ℕ} {β : Mat n ℚ} (h : Basis' A ν d β) :
    qr (binv A ν β) * qr β = 1 := mul_eq_one_comm.1 h.inv_real

lemma Basis'.det_real {A : Mat n ℤ} {ν d : ℕ} {β : Mat n ℚ} (h : Basis' A ν d β) :
    (qr β).det = 1 := by rw [qr_det, h.2.1]; simp

lemma Basis'.mul_left {A γ : Mat n ℤ} {ν d : ℕ} {β : Mat n ℚ} (h : Basis' A ν d β)
    (hγ : Iso A γ) : Basis' A ν d (castM ℚ γ * β) :=
  ⟨by rw [← pb_pb, ← castM_pb, hγ.2, h.1], by rw [det_mul, castM_det, hγ.1, h.2.1]; simp,
    h.2.2.mul_left γ⟩

lemma Iso.adj {A γ : Mat n ℤ} (h : Iso A γ) : γ * γ.adjugate = 1 ∧ γ.adjugate * γ = 1 := by
  rw [mul_adjugate, adjugate_mul, h.1, one_smul]; exact ⟨rfl, rfl⟩

lemma Iso.pb_real {A γ : Mat n ℤ} (h : Iso A γ) : pb (castM ℝ γ) (castM ℝ A) = castM ℝ A := by
  rw [← castM_pb, h.2]

lemma Iso.unimod {A γ B : Mat n ℤ} (h : Iso A γ) (hB : Unimod B) : Unimod (pb γ B) :=
  ⟨isSymm_pb _ hB.1, by rw [det_pb, h.1, hB.2]; simp⟩

lemma Frame.dom {B F : Mat n ℝ} {A₀ : Mat n ℤ} {ε : Fin n → Bool} {r : Fin n → ℝ}
    (h : Frame (castM ℝ A₀) B F ε r) (hA : A₀.det = 1) : Dom A₀ F⁻¹ := by
  refine ⟨abs_det_inv (h.abs_det (abs_det_cast hA)), fun x y => ?_⟩
  rw [bf_eq_inv h.isUnit h.1]
  simpa [len] using abs_bf_diagonal_le (fun i => (abs_sgn ε i).le) (F⁻¹ *ᵥ x) (F⁻¹ *ᵥ y)

lemma Frame.bf_le {A B F : Mat n ℝ} {ε : Fin n → Bool} {r : Fin n → ℝ} (h : Frame A B F ε r)
    {c a b : ℝ} (hc : ∀ i, |r i| ≤ c) {x y : Fin n → ℝ} (hx : len F⁻¹ x ≤ a)
    (hy : len F⁻¹ y ≤ b) : |bf B x y| ≤ n * (c * (a * b)) := by
  rw [bf_eq_inv h.isUnit h.2]
  refine (abs_bf_diagonal_le (c := c) (fun i => by rw [abs_mul, abs_sgn, one_mul]; exact hc i)
    _ _).trans ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have : 0 ≤ c := (abs_nonneg _).trans (hc ⟨0, hn⟩)
  have : 0 ≤ a := (len_nonneg _ _).trans hx
  unfold len at hx hy
  gcongr

/-- `B` has an eigenframe in which the columns of `ξ` are short. -/
def Red (A : Mat n ℤ) (ν : ℕ) (C : ℝ) (ξ : Mat n ℚ) (k : ℕ → ℕ) (r : Fin n → ℝ)
    (B : Mat n ℤ) : Prop :=
  ∃ F ε, Frame (castM ℝ A) (castM ℝ B) F ε r ∧ ∀ j, len F⁻¹ (colv (qr ξ) j) ≤ C * sc ν k j

lemma len_colv_wb {Ψ M N : Mat n ℝ} {c C : ℝ} {σ : Fin n → ℝ} (hσ : ∀ i, 0 < σ i)
    (hN : WB c σ N) (hM : ∀ i, len Ψ (colv M i) ≤ C * σ i) (j : Fin n) :
    len Ψ (colv (M * N) j) ≤ n * (c * C) * σ j := by
  refine (len_colv_mul _ _ _ _).trans ?_
  calc ∑ i, |N i j| * len Ψ (colv M i) ≤ ∑ _i : Fin n, c * C * σ j := sum_le_sum fun i _ => by
        refine (mul_le_mul (hN i j) (hM i) (len_nonneg _ _)
          ((abs_nonneg _).trans (hN i j))).trans (le_of_eq ?_)
        have := (hσ i).ne'
        field_simp
    _ = _ := by simp; ring

/-- Conjugating a unipotent element `≡ 1 mod d²` gives an integral isometry. -/
lemma exists_conj_iso {A : Mat n ℤ} {ν d : ℕ} {ξ : Mat n ℚ} (hξ : Basis' A ν d ξ)
    {u V : Mat n ℤ} (hu : Iso (Anu n ν) u) (hV : u = 1 + ((d * d : ℕ) : ℤ) • V) :
    ∃ δ, Iso A δ ∧ castM ℚ δ * ξ = ξ * castM ℚ u := by
  obtain ⟨Z, hZ⟩ := hξ.2.2
  obtain ⟨W, hW⟩ := hξ.den_inv
  have e : castM ℚ (1 + Z * V * W) = ξ * castM ℚ u * binv A ν ξ := by
    rw [castM_add, castM_mul, castM_mul, castM_one, hZ, hW, hV, castM_add, castM_one, castM_smul,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hξ.inv]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    push_cast; rfl
  refine ⟨_, iso_of_cast ?_ ?_, by rw [e, Matrix.mul_assoc, hξ.inv', Matrix.mul_one]⟩
  · rw [e, det_mul, det_mul, hξ.2.1, hξ.det_inv, castM_det, hu.1]; simp
  · rw [e, ← pb_pb, ← pb_pb, hξ.1, anu, ← castM_pb, hu.2]; exact hξ.pb_inv

/-- Moving a frame by an integral isometry. -/
lemma Frame.move {A δ B : Mat n ℤ} {F : Mat n ℝ} {ε : Fin n → Bool} {r : Fin n → ℝ}
    (h : Frame (castM ℝ A) (castM ℝ B) F ε r) (hδ : Iso A δ) :
    Frame (castM ℝ A) (castM ℝ (pb δ B)) (castM ℝ δ.adjugate * F) ε r ∧
      (castM ℝ δ.adjugate * F)⁻¹ = F⁻¹ * castM ℝ δ := by
  have e1 : castM ℝ δ * castM ℝ δ.adjugate = 1 := by rw [← castM_mul, hδ.adj.1, castM_one]
  have e2 : castM ℝ δ.adjugate * castM ℝ δ = 1 := mul_eq_one_comm.1 e1
  refine ⟨⟨?_, ?_⟩, inv_eq_right_inv ?_⟩
  · have e3 : pb (castM ℝ δ.adjugate) (castM ℝ A) = castM ℝ A := by
      conv_lhs => rw [← hδ.pb_real]
      rw [pb_pb, e1, pb_one]
    rw [← pb_pb, e3, h.1]
  · rw [castM_pb, pb_pb, ← Matrix.mul_assoc, e1, Matrix.one_mul, h.2]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc F, mul_nonsing_inv _ h.isUnit, Matrix.one_mul, e2]

lemma len_mul (Ψ M : Mat n ℝ) (N : Mat n ℝ) (j : Fin n) :
    len (Ψ * M) (colv N j) = len Ψ (colv (M * N) j) := by
  unfold len; rw [← mulVec_mulVec]; rfl

/-- The loss in the number of translates. -/
def loss (n d : ℕ) : ℝ := ((d * d : ℕ) : ℝ) ^ (n * n)

/-- The translates of `B` in its cell. -/
theorem exists_trans {A B γ : Mat n ℤ} {ν d : ℕ} (hν : 2 * ν ≤ n) (hd : d ≠ 0)
    {ξ : Mat n ℚ} (hξ : Basis' A ν d ξ) (hγ : Iso A γ) {k : ℕ → ℕ} {C : ℝ}
    {F : Mat n ℝ} {ε : Fin n → Bool} {r : Fin n → ℝ}
    (hF : Frame (castM ℝ A) (castM ℝ B) F ε r) (hr : Function.Injective r)
    (hlen : ∀ j, len F⁻¹ (colv (qr (castM ℚ γ * ξ)) j) ≤ C * sc ν k j) :
    ∃ T : Finset (Mat n ℤ), wt n ν k ≤ loss n d * T.card ∧
      ∀ B' ∈ T, (∃ δ, Iso A δ ∧ B' = pb δ B) ∧ Red A ν (n * (cayC n * C)) ξ k r B' := by
  classical
  obtain ⟨U, hU, hUs⟩ := exists_unip hν (mul_ne_zero hd hd) k
  have hβ := hξ.mul_left hγ
  set β := castM ℚ γ * ξ with hβdef
  have conj : ∀ u ∈ U, ∃ δ, Iso A δ ∧ castM ℚ δ * ξ = β * castM ℚ u := fun u hu => by
    obtain ⟨a, -, -, V, hV⟩ := hUs u hu
    obtain ⟨δ, hδ, e⟩ := exists_conj_iso hξ a hV
    exact ⟨γ * δ, hγ.mul hδ, by rw [castM_mul, Matrix.mul_assoc, e, hβdef, Matrix.mul_assoc]⟩
  choose! δ hδ hδe using conj
  have hG : Frame (anu n ν ℝ) (pb (qr β) (castM ℝ B)) (qr (binv A ν β) * F) ε r := by
    rw [← hβ.pb_real]
    unfold Frame; rw [pb_pb, pb_pb, ← Matrix.mul_assoc, hβ.inv_real, Matrix.one_mul]; exact hF
  have pull : ∀ u ∈ U, pb (qr ξ) (castM ℝ (pb (δ u) B)) =
      pb (castM ℝ u) (pb (qr β) (castM ℝ B)) := fun u hu => by
    rw [castM_pb, pb_pb, pb_pb, ← qr_castM (δ u), ← qr_castM u, ← qr_mul, ← qr_mul, hδe u hu]
  refine ⟨U.image fun u => pb (δ u) B, ?_, fun B' hB' => ?_⟩
  · rw [card_image_of_injOn]
    · exact hU
    intro u hu v hv e
    have := pull u hu
    simp only at e
    rw [e, pull v hv] at this
    exact eq_of_pb_eq hG hr (hUs u hu).1 (hUs v hv).1 (hUs u hu).2.1 (hUs v hv).2.1 this.symm
  · obtain ⟨u, hu, rfl⟩ := mem_image.1 hB'
    obtain ⟨h1, h2⟩ := hF.move (hδ u hu)
    refine ⟨⟨_, hδ u hu, rfl⟩, _, ε, h1, fun j => ?_⟩
    rw [h2, len_mul, ← qr_castM, ← qr_mul, hδe u hu, qr_mul, qr_castM]
    exact len_colv_wb (sc_pos ν k) (hUs u hu).2.2.1 hlen j

end
end Inputs.BB
