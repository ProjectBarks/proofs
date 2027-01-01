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

public import OddDegreeKernel.DirectCount.Frame
import all OddDegreeKernel.DirectCount.Frame

/-! # One side of the cell count: cells, translates and the cusp -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace DirectPart.A

open Matrix Finset Filter Inputs Inputs.BB

noncomputable section

variable {n : ℕ}

open DirectPart.K (GZ GQ mz mz_mul mz_one det_mz)

/-- The data fixed with one form. -/
structure Side (n : ℕ) where
  A : Mat n ℤ
  ν : ℕ
  d : ℕ
  C : ℝ
  a : ℝ
  Ξ : Finset (Mat n ℚ)
  T : (Fin n → Bool) → Finset (Mat n ℝ)
  S : Setup' A ν d C a Ξ T

lemma exists_side (hodd : Odd n) {A : Mat n ℤ} (hA : Unimod A) {ν : ℕ} (hν : ν ≤ rk n)
    {H : Mat n ℚ} (hH1 : H.det = 1) (hH : act H (castM ℚ A) = castM ℚ (Anu n ν)) :
    ∃ Z : Side n, Z.A = A := by
  obtain ⟨d, C, a, Ξ, T, S⟩ := exists_setup' hodd hA hν hH1 hH
  exact ⟨⟨A, ν, d, C, a, Ξ, T, S⟩, rfl⟩

/-- The translates of `B` in its cell, keeping the isometries. After `exists_trans`. -/
theorem exists_trans' {A B γ : Mat n ℤ} {ν d : ℕ} (hν : 2 * ν ≤ n) (hd : d ≠ 0)
    {ξ : Mat n ℚ} (hξ : Basis' A ν d ξ) (hγ : Iso A γ) {k : ℕ → ℕ} {C : ℝ}
    {F : Mat n ℝ} {ε : Fin n → Bool} {r : Fin n → ℝ}
    (hF : Frame (castM ℝ A) (castM ℝ B) F ε r) (hr : Function.Injective r)
    (hlen : ∀ j, len F⁻¹ (colv (qr (castM ℚ γ * ξ)) j) ≤ C * sc ν k j) :
    ∃ T : Finset (GZ n), wt n ν k ≤ loss n d * T.card ∧
      Set.InjOn (fun δ : GZ n => pb (mz δ) B) T ∧
      ∀ δ ∈ T, Iso A (mz δ) ∧ ∀ j, len (castM ℝ (mz δ⁻¹) * F)⁻¹ (colv (qr ξ) j) ≤
        n * (cayC n * C) * sc ν k j := by
  classical
  obtain ⟨U, hU, hUs⟩ := exists_unip hν (mul_ne_zero hd hd) k
  have hβ := hξ.mul_left hγ
  set β := castM ℚ γ * ξ with hβdef
  have conj : ∀ u ∈ U, ∃ δ, Iso A δ ∧ castM ℚ δ * ξ = β * castM ℚ u := fun u hu => by
    obtain ⟨a, -, -, V, hV⟩ := hUs u hu
    obtain ⟨δ, hδ, e⟩ := exists_conj_iso hξ a hV
    exact ⟨γ * δ, hγ.mul hδ, by rw [castM_mul, Matrix.mul_assoc, e, hβdef, Matrix.mul_assoc]⟩
  choose! δ hδ hδe using conj
  let δ' : Mat n ℤ → GZ n := fun u => if h : u ∈ U then mkZ (δ u) (hδ u h).1 else 1
  have hδ' : ∀ u ∈ U, mz (δ' u) = δ u := fun u hu => by simp only [δ', dif_pos hu]; rfl
  have hG : Frame (anu n ν ℝ) (pb (qr β) (castM ℝ B)) (qr (binv A ν β) * F) ε r := by
    rw [← hβ.pb_real]
    unfold Frame; rw [pb_pb, pb_pb, ← Matrix.mul_assoc, hβ.inv_real, Matrix.one_mul]; exact hF
  have pull : ∀ u ∈ U, pb (qr ξ) (castM ℝ (pb (mz (δ' u)) B)) =
      pb (castM ℝ u) (pb (qr β) (castM ℝ B)) := fun u hu => by
    rw [hδ' u hu, castM_pb, pb_pb, pb_pb, ← qr_castM (δ u), ← qr_castM u, ← qr_mul, ← qr_mul,
      hδe u hu]
  have hinj : Set.InjOn (fun u => pb (mz (δ' u)) B) U := by
    intro u hu v hv e
    have := pull u hu
    simp only at e
    rw [e, pull v hv] at this
    exact eq_of_pb_eq hG hr (hUs u hu).1 (hUs v hv).1 (hUs u hu).2.1 (hUs v hv).2.1 this.symm
  refine ⟨U.image δ', ?_, ?_, fun δ₀ h₀ => ?_⟩
  · rw [card_image_of_injOn fun u hu v hv e => hinj hu hv (by simp only [e])]
    exact hU
  · intro x hx y hy e
    obtain ⟨u, hu, rfl⟩ := mem_image.1 (mem_coe.1 hx)
    obtain ⟨v, hv, rfl⟩ := mem_image.1 (mem_coe.1 hy)
    rw [hinj hu hv e]
  · obtain ⟨u, hu, rfl⟩ := mem_image.1 h₀
    rw [mz_inv, hδ' u hu]
    obtain ⟨-, h2⟩ := hF.move (hδ u hu)
    refine ⟨hδ u hu, fun j => ?_⟩
    rw [h2, len_mul, ← qr_castM, ← qr_mul, hδe u hu, qr_mul, qr_castM]
    exact len_colv_wb (sc_pos ν k) (hUs u hu).2.2.1 hlen j

lemma move' {A B : Mat n ℤ} {δ : GZ n} {F : Mat n ℝ} {ε : Fin n → Bool} {r : Fin n → ℝ}
    (h : Frame (castM ℝ A) (castM ℝ B) F ε r) (hδ : Iso A (mz δ)) :
    Frame (castM ℝ A) (castM ℝ (pb (mz δ) B)) (castM ℝ (mz δ⁻¹) * F) ε r := (h.move hδ).1

lemma det_move (δ : GZ n) {F : Mat n ℝ} (hF : F.det = 1) : (castM ℝ (mz δ⁻¹) * F).det = 1 := by
  rw [det_mul, det_cast1 (det_mz _), hF, one_mul]

/-- A reduced point in a cell. -/
def Pt' (A : Mat n ℤ) (ν : ℕ) (C X : ℝ) (ξ : Mat n ℚ) (k : ℕ → ℕ) (B : Mat n ℤ) : Prop :=
  Unimod B ∧ Admissible (castM ℚ A) (castM ℚ B) ∧ ∃ r, Roots (1 / 8) X r ∧ Red A ν C ξ k r B

/-- The bound in one cusp cell. -/
def cuspB (n ν : ℕ) (θ Kc : ℝ) (c : Cell ν) : ℝ := Kc * alOf c.k 0 ^ (-(2 * θ))

/-- The geometric sum over the cusp cells. -/
def geo (ν : ℕ) (θ : ℝ) : ℝ := (1 - cq ν θ)⁻¹ ^ ν

lemma geo_nonneg (ν : ℕ) {θ : ℝ} (hθ : 0 < θ) : 0 ≤ geo ν θ := by
  refine pow_nonneg (inv_nonneg.2 (sub_nonneg.2 ?_)) _
  exact Real.rpow_le_one_of_one_le_of_nonpos one_le_two
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))

namespace Side

variable (Z : Side n)

/-- The constant after translation. -/
def C' : ℝ := n * (cayC n * Z.C)

/-- A cell with its basis. -/
abbrev Cl : Type := Mat n ℚ × Cell Z.ν

/-- Admissible cells. -/
def Ok (c : Z.Cl) : Prop := c.1 ∈ Z.Ξ ∧ GoodK Z.ν c.2.k

/-- The weight of a cell. -/
def w (c : Z.Cl) : ℝ := wt n Z.ν c.2.k

lemma w_pos (c : Z.Cl) : 0 < Z.w c := wt_pos _ _

/-- The depth of a cell. -/
def al (c : Z.Cl) : ℝ := alOf c.2.k 0

/-- The frame `F` is reduced in the cell `c`. -/
def In (c : Z.Cl) (F : Mat n ℝ) : Prop := ∀ j, len F⁻¹ (colv (qr c.1) j) ≤ Z.C' * sc Z.ν c.2.k j

/-- Assign a cell and translates to a frame. -/
lemma assign (hodd : Odd n) {B : Mat n ℤ} {F : Mat n ℝ} {ε : Fin n → Bool} {r : Fin n → ℝ}
    (hF : Frame (castM ℝ Z.A) (castM ℝ B) F ε r) (hr : Function.Injective r) :
    ∃ (c : Z.Cl) (Tr : Finset (GZ n)), Z.Ok c ∧ Z.w c ≤ loss n Z.d * Tr.card ∧
      Set.InjOn (fun δ : GZ n => pb (mz δ) B) Tr ∧
      ∀ δ ∈ Tr, Iso Z.A (mz δ) ∧ Z.In c (castM ℝ (mz δ⁻¹) * F) := by
  obtain ⟨ξ, hξ, γ, k, hγ, hk, hlen⟩ := Z.S.cover _ (hF.dom Z.S.unimod.2)
  obtain ⟨Tr, hTr, hi, hTrs⟩ :=
    exists_trans' (Z.S.lt hodd).le Z.S.d0 (Z.S.basis ξ hξ) hγ hF hr hlen
  refine ⟨(ξ, fun i => k i), Tr, ?_⟩
  simp only [Ok, w, In, C', cell_k_eq hk]
  exact ⟨⟨hξ, hk⟩, hTr, hi, hTrs⟩

/-- The cusp count for this side. -/
def Cusp (θ : ℝ) : Prop := CuspFor n Z.ν Z.d Z.C' θ

/-- The cusp count for this side at one `X`. -/
def CuspX (θ ε Kc X : ℝ) : Prop := CuspAt n Z.ν Z.d Z.C' (2 * θ) ε Kc X

/-- The constant in front of the cusp sum. -/
def cK (θ Kc : ℝ) : ℝ := loss n Z.d * Z.Ξ.card * Kc * geo Z.ν θ

lemma deep_le (hn : 3 ≤ n) {θ ε Kc X t : ℝ} (hcu : Z.CuspX θ ε Kc X) (hX : 0 ≤ X) (ht : 1 ≤ t)
    {c : Z.Cl} (hc : Z.Ok c) (hdeep : t < Z.al c) (U : Finset (Mat n ℤ))
    (hU : ∀ B ∈ U, Pt' Z.A Z.ν Z.C' X c.1 c.2.k B) :
    U.card * (Z.w c)⁻¹ ≤ cuspB n Z.ν θ (Kc * X ^ ((pairs n : ℝ) + ε)) c.2 := by
  obtain ⟨hξ, hk⟩ := hc
  have h1 : 1 ≤ Z.ν := by
    by_contra h0
    have : Z.al c = 1 := by simp [al, alOf, hk.2 0 (by omega)]
    linarith
  obtain ⟨M, hM⟩ := (Z.S.basis _ hξ).2.2
  exact cusp_cell Z.S.unimod.2 hn Z.S.d0 (Z.S.basis _ hξ) hM hX (by norm_num) hk
    (hcu h1 _ (fun i _ => one_le_alOf _ i) fun i _ => hk.anti (Nat.le_succ i)) U hU

/-- Counting the points in deep cells. -/
lemma deep_count (hn : 3 ≤ n) {θ ε Kc X t : ℝ} (hθ : 0 < θ) (hKc : 0 ≤ Kc)
    (hcu : Z.CuspX θ ε Kc X) (hX : 0 ≤ X) (ht : 1 ≤ t) (S : Finset (Mat n ℤ))
    (hS : Set.InjOn (fun B => (Z.A.adjugate * B).charpoly) S)
    (hassign : ∀ B ∈ S, ∃ (c : Z.Cl) (Tr : Finset (Mat n ℤ)), Z.Ok c ∧ t < Z.al c ∧
      Z.w c ≤ loss n Z.d * Tr.card ∧ ∀ B' ∈ Tr,
        Pt' Z.A Z.ν Z.C' X c.1 c.2.k B' ∧
          (Z.A.adjugate * B').charpoly = (Z.A.adjugate * B).charpoly) :
    (S.card : ℝ) ≤ Z.cK θ Kc * (X ^ ((pairs n : ℝ) + ε) * t ^ (-θ)) := by
  classical
  choose! cell Tr hok hdeep hw hTr using hassign
  have hcard : (S.card : ℝ) ≤ loss n Z.d * ∑ c ∈ S.image cell,
      cuspB n Z.ν θ (Kc * X ^ ((pairs n : ℝ) + ε)) c.2 := by
    rw [card_eq_sum_card_image cell S, Nat.cast_sum, mul_sum]
    refine sum_le_sum fun c hc => ?_
    obtain ⟨B₀, hB₀, rfl⟩ := mem_image.1 hc
    set c := cell B₀
    set S' := S.filter fun B => cell B = c
    have hS' : ∀ B ∈ S', B ∈ S ∧ cell B = c := fun B h => mem_filter.1 h
    have h1 := card_le_trans (n := n) (ν := Z.ν) (d := Z.d) (k := c.2.k) (S := S')
      (T := S'.biUnion Tr) Tr (fun B h => subset_biUnion_of_mem Tr h)
      (fun B h B' h' hne => disjoint_left.2 fun M m m' => hne (hS (hS' B h).1 (hS' B' h').1
        ((hTr B (hS' B h).1 M m).2.symm.trans (hTr B' (hS' B' h').1 M m').2)))
      (fun B h => by rw [← (hS' B h).2]; exact hw B (hS' B h).1)
    refine h1.trans (mul_le_mul_of_nonneg_left
      (Z.deep_le hn hcu hX ht (hok B₀ hB₀) (hdeep B₀ hB₀) _ ?_) (loss_nonneg n _))
    intro M hM
    obtain ⟨B, h, m⟩ := mem_biUnion.1 hM
    change Pt' Z.A Z.ν Z.C' X c.1 c.2.k M; rw [← (hS' B h).2]; exact (hTr B (hS' B h).1 M m).1
  have hsum := sum_cells Z.Ξ (S.image cell)
    (fun c hc => by obtain ⟨B, hB, rfl⟩ := mem_image.1 hc; exact (hok B hB).1)
    (cuspB n Z.ν θ (Kc * X ^ ((pairs n : ℝ) + ε)))
    (M := Kc * X ^ ((pairs n : ℝ) + ε) * (t ^ (-θ) * geo Z.ν θ)) fun u hu => by
      unfold cuspB; rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left (sum_cusp_le hθ ht u fun c hc => ?_) (by positivity)
      obtain ⟨ξ, h⟩ := hu c hc
      obtain ⟨B, hB, e⟩ := mem_image.1 h
      have := (hok B hB).2; have h2 := hdeep B hB
      rw [e] at this h2; exact ⟨this, h2⟩
  refine (hcard.trans (mul_le_mul_of_nonneg_left hsum (loss_nonneg n _))).trans (le_of_eq ?_)
  unfold cK; ring

/-- The constant in front of the sum over all cells. -/
def mK : ℝ := loss n Z.d * (Z.Ξ.card * 2 ^ Z.ν)

lemma mK_nonneg : 0 ≤ Z.mK := mul_nonneg (loss_nonneg n _) (by positivity)

lemma sum_w_le (hodd : Odd n) (cells : Finset Z.Cl) (h : ∀ c ∈ cells, c.1 ∈ Z.Ξ) :
    loss n Z.d * ∑ c ∈ cells, (Z.w c)⁻¹ ≤ Z.mK :=
  mul_le_mul_of_nonneg_left (sum_cells Z.Ξ cells h (fun c => (wt n Z.ν c.k)⁻¹)
    fun u _ => sum_main_le (Z.S.lt hodd) u) (loss_nonneg n _)

end Side

end

end DirectPart.A
