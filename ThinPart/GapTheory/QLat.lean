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

import all Mathlib.LinearAlgebra.Matrix.Cartan.Basic
import all Mathlib.NumberTheory.FLT.Three
import all TauCeti.Analysis.Convex.Body
import all TauCeti.NumberTheory.NumberField.CanonicalEmbedding.SuccessiveMinima
public import ThinPart.GapTheory.QGeo
public import TauCeti.Analysis.Convex.Body

@[expose] public section

set_option linter.all false

/-!
# Short independent vectors and packing through a sublattice
-/

set_option linter.all false
set_option linter.style.openClassical false

namespace GapTheory

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory Metric
  Module Finset Matrix
open scoped Classical Pointwise

noncomputable section

variable {K : Type} [Field K] [NumberField K] {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Integral matrices. -/
def IntM (Z : Matrix κ κ K) : Prop := ∀ i j, IsIntegral ℤ (Z i j)

theorem IntM.mulVec {Z : Matrix κ κ K} (hZ : IntM Z) {v : κ → K} (hv : IntV v) :
    IntV (Z *ᵥ v) := fun i =>
  IsIntegral.sum _ fun j _ => (hZ i j).mul (hv j)

/-- A bound for the entries of a matrix. -/
def msz (L : Matrix κ κ K) : ℝ := ∑ i, sz (L i)

theorem msz_nonneg (L : Matrix κ κ K) : 0 ≤ msz L := sum_nonneg fun _ _ => sz_nonneg _

theorem hs_le_msz (L : Matrix κ κ K) (i j : κ) : hs (L i j) ≤ msz L :=
  (hs_le_sz (L i) j).trans (single_le_sum (f := fun i => sz (L i)) (fun _ _ => sz_nonneg _)
    (mem_univ i))

theorem cnt_pos {r : ℝ} (hr : 0 < r) : 0 < cnt K κ r := by
  have := u1_pos (K := K); unfold cnt; positivity

theorem inv_mul_mulVec {L Z : Matrix κ κ K} (hL : L.det ≠ 0) (hZ : Z.det ≠ 0) (v : κ → K) :
    (L * Z)⁻¹ *ᵥ v = Z⁻¹ *ᵥ (L⁻¹ *ᵥ v) := by rw [Matrix.mul_inv_rev, mulVec_mulVec]

/-- **Packing through a sublattice** with bounded generators. -/
theorem packSub {L Z : Matrix κ κ K} (hL : L.det ≠ 0) (hZ : Z.det ≠ 0) (hZi : IntM Z)
    {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R) (hLC : ∀ i j, hs ((L * Z) i j) ≤ C)
    (F : Finset (κ → K)) (hF : ∀ p ∈ F, sz p ≤ R)
    (hd : ∀ p ∈ F, ∀ q ∈ F, IntV (L⁻¹ *ᵥ (p - q))) :
    F.card * nrm L.det ≤ cnt K κ (2 * (R + cell K κ * C)) := by
  have hLZ : (L * Z).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero hL hZ
  set e := cell K κ * C with he
  set e' := cell K κ * msz L with he'
  have e0 : 0 ≤ e := mul_nonneg cell_nonneg hC
  have e0' : 0 ≤ e' := mul_nonneg cell_nonneg (msz_nonneg L)
  set S := e + R + e' + 1 with hS
  have S0 : 0 < S := by positivity
  obtain ⟨G, hG, hGc⟩ := cover hLZ hC S0.le hLC 0
  let f : (κ → K) × (κ → K) → κ → K := fun p => p.1 + (L * Z) *ᵥ p.2
  let H := (F ×ˢ G).image f
  have hH : H.card * nrm L.det ≤ cnt K κ (2 * S) := by
    refine (pack hL (msz_nonneg L) (R := S + e + R) (by positivity) (hs_le_msz L) H ?_ ?_).trans
      (cnt_mono (by positivity) (by linarith))
    · intro h hh
      obtain ⟨⟨p, g⟩, hpg, rfl⟩ := mem_image.1 hh
      obtain ⟨hp, hg⟩ := mem_product.1 hpg
      have := (hG g hg).2
      rw [sub_zero] at this
      exact (sz_add_le _ _).trans (by linarith [hF p hp])
    · intro h hh h' hh'
      obtain ⟨⟨p, g⟩, hpg, rfl⟩ := mem_image.1 hh
      obtain ⟨⟨p', g'⟩, hpg', rfl⟩ := mem_image.1 hh'
      obtain ⟨hp, hg⟩ := mem_product.1 hpg
      obtain ⟨hp', hg'⟩ := mem_product.1 hpg'
      have : L⁻¹ *ᵥ (f (p, g) - f (p', g')) = L⁻¹ *ᵥ (p - p') + Z *ᵥ (g - g') := by
        simp only [f, ← mulVec_mulVec, mulVec_sub, mulVec_add, inv_mulVec hL]; abel
      rw [this]
      exact (hd p hp p' hp').add (hZi.mulVec ((hG g hg).1.sub (hG g' hg').1))
  have hfib : ∀ h ∈ H, (((F ×ˢ G).filter fun p => f p = h).card : ℝ) * nrm (L * Z).det ≤
      cnt K κ (R + e) := by
    intro h _
    set W := (F ×ˢ G).filter fun p => f p = h
    have inj : Set.InjOn Prod.fst (W : Set ((κ → K) × (κ → K))) := by
      rintro ⟨p, g⟩ hp ⟨p', g'⟩ hp' (rfl : p = p')
      have := (mem_filter.1 hp).2.trans (mem_filter.1 hp').2.symm
      have := congrArg ((L * Z)⁻¹ *ᵥ ·) (add_left_cancel this)
      simp only [inv_mulVec hLZ] at this
      rw [this]
    rw [← card_image_of_injOn inj]
    refine pack hLZ hC hR hLC _ (fun p hp => ?_) fun p hp q hq => ?_
    · obtain ⟨w, hw, rfl⟩ := mem_image.1 hp
      exact hF _ (mem_product.1 (mem_filter.1 hw).1).1
    · obtain ⟨⟨p, g⟩, hw, rfl⟩ := mem_image.1 hp
      obtain ⟨⟨q, g'⟩, hw', rfl⟩ := mem_image.1 hq
      have e1 : p - q = (L * Z) *ᵥ (g' - g) := by
        have := (mem_filter.1 hw).2.trans (mem_filter.1 hw').2.symm
        simp only [f] at this
        rw [mulVec_sub, sub_eq_sub_iff_add_eq_add, this, add_comm]
      change IntV (_ *ᵥ (p - q))
      rw [e1, inv_mulVec hLZ]
      exact (hG _ (mem_product.1 (mem_filter.1 hw').1).2).1.sub
        (hG _ (mem_product.1 (mem_filter.1 hw).1).2).1
  have hsum : (F.card : ℝ) * G.card * nrm (L * Z).det ≤ H.card * cnt K κ (R + e) := by
    have := card_eq_sum_card_image f (F ×ˢ G)
    rw [card_product] at this
    rw [← Nat.cast_mul, this, Nat.cast_sum, sum_mul]
    refine (sum_le_sum hfib).trans ?_
    rw [sum_const, nsmul_eq_mul]
  rw [cnt_mul] at hH ⊢
  have c0 := cnt_pos (K := K) (κ := κ) S0
  have c1 := cnt_nonneg (K := K) (κ := κ) (add_nonneg hR e0)
  have n0 := nrm_nonneg L.det
  refine le_of_mul_le_mul_right ?_ c0
  calc (F.card : ℝ) * nrm L.det * cnt K κ S
      ≤ F.card * nrm L.det * (G.card * nrm (L * Z).det) := by gcongr
    _ = F.card * G.card * nrm (L * Z).det * nrm L.det := by ring
    _ ≤ H.card * cnt K κ (R + e) * nrm L.det := by gcongr
    _ = H.card * nrm L.det * cnt K κ (R + e) := by ring
    _ ≤ ((2 : ℝ) ^ finrank ℚ K) ^ Fintype.card κ * cnt K κ S * cnt K κ (R + e) := by gcongr
    _ = _ := by ring

/-! ### Short independent vectors -/

/-- The basis given by the columns of `L`. -/
def colB {L : Matrix κ κ K} (hL : L.det ≠ 0) : Basis κ K (κ → K) :=
  Basis.ofEquivFun
    { toFun := (L⁻¹ *ᵥ ·)
      invFun := (L *ᵥ ·)
      map_add' := mulVec_add _
      map_smul' := mulVec_smul _
      left_inv := mulVec_inv hL
      right_inv := inv_mulVec hL }

theorem colB_repr {L : Matrix κ κ K} (hL : L.det ≠ 0) (v : κ → K) (i : κ) :
    (colB hL).repr v i = (L⁻¹ *ᵥ v) i := by simp [colB]

theorem det_colB {L : Matrix κ κ K} (hL : L.det ≠ 0) : (Matrix.of ⇑(colB hL)).det = L.det := by
  rw [← det_transpose L]; congr 1; ext i j
  simp [colB, Basis.coe_ofEquivFun]

/-- **Minkowski's second theorem.** If all nonzero vectors of `L (𝓞 K)^κ` have size at least
`η`, there is a full set of independent vectors of size at most `C`. -/
theorem exists_short_basis {L : Matrix κ κ K} (hL : L.det ≠ 0) {η C : ℝ} (hη : 0 < η)
    (hC : 0 < C) (hmin : ∀ z, IntV z → z ≠ 0 → η ≤ sz (L *ᵥ z))
    (h : ((2 : ℝ) ^ finrank ℚ K) ^ Fintype.card κ * nrm L.det ≤
      C ^ finrank ℚ K * (η ^ finrank ℚ K) ^ (Fintype.card κ - 1) * cnt K κ 1) :
    ∃ Z : Matrix κ κ K, IntM Z ∧ Z.det ≠ 0 ∧ ∀ j, sz ((L * Z)ᵀ j) ≤ C := by
  let b := colB hL
  let Λ : Submodule (𝓞 K) (κ → K) := Submodule.span (𝓞 K) (Set.range b)
  have hmem : ∀ x, x ∈ Λ ↔ IntV (L⁻¹ *ᵥ x) := fun x => by
    rw [b.mem_span_iff_repr_mem (𝓞 K)]
    refine forall_congr' fun i => ?_
    rw [colB_repr]
    exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun h => ⟨⟨_, h⟩, rfl⟩⟩
  haveI : Module.Finite (𝓞 K) Λ := Module.Finite.span_of_finite _ (Set.finite_range _)
  haveI : IsZLattice ℝ Λ.mixedImage := Submodule.isZLattice_mixedImage (by
    rw [Submodule.span_span_of_tower, b.span_eq])
  let B := ConvexBody.closedBall (0 : Sp K κ) 1 zero_le_one
  have hB : (0 : Sp K κ) ∈ interior (B : Set (Sp K κ)) :=
    ConvexBody.mem_interior_closedBall_self _ zero_lt_one
  have hcov : ZLattice.covolume Λ.mixedImage = nrm L.det * cov1 K ^ Fintype.card κ := by
    rw [Submodule.covolume_mixedImage_of_pseudoBasis b (J := fun _ => ⊤)
      (fun _ => top_ne_bot) fun x => ?_, det_colB]
    · simp [nrm, cov1]
    · rw [hmem]
      refine forall_congr' fun i => ?_
      rw [colB_repr, IsLocalization.mem_coeSubmodule]
      exact ⟨fun h => ⟨⟨_, h⟩, trivial, rfl⟩, fun ⟨y, _, hy⟩ => hy ▸ y.2⟩
  have hM := Λ.prod_successiveMinimum_pow_mul_measureReal_le_two_pow_mul_covolume volume
    (B := closedBall 0 1) (convex_closedBall _ _) (isCompact_closedBall _ _)
    (fun z hz => by simpa using hz)
  rw [hcov, vol_ball 0 zero_le_one, pow_mul] at hM
  obtain ⟨x, hx, hxB⟩ := Λ.exists_linearIndependent_mem_smul_successiveMinimum hB
  set μ := fun l : Fin (Fintype.card κ) => Λ.successiveMinimum (closedBall 0 1) l with hμ
  have hxs : ∀ l, sz (x l) ≤ μ l := fun l => by
    have := (hxB l).2
    change em (x l) ∈ μ l • closedBall (0 : Sp K κ) 1 at this
    rwa [smul_unitClosedBall_of_nonneg (Submodule.successiveMinimum_nonneg _ _ _),
      mem_closedBall_zero_iff] at this
  have hxi : ∀ l, IntV (L⁻¹ *ᵥ x l) := fun l => (hmem _).1 (hxB l).1
  have hμ0 : ∀ l, η ≤ μ l := fun l => by
    have := hmin _ (hxi l) fun e => hx.ne_zero l (by rw [← mulVec_inv hL (x l), e, mulVec_zero])
    rw [mulVec_inv hL] at this
    exact this.trans (hxs l)
  have hμ1 : ∀ l, μ l ≤ C := fun l => by
    have h1 : μ l ^ finrank ℚ K * (η ^ finrank ℚ K) ^ (Fintype.card κ - 1) ≤
        ∏ l, μ l ^ finrank ℚ K := by
      rw [← mul_prod_erase univ _ (mem_univ l)]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (hη.le.trans (hμ0 l)) _)
      calc (η ^ finrank ℚ K) ^ (Fintype.card κ - 1) = ∏ _l ∈ univ.erase l, η ^ finrank ℚ K := by
            rw [prod_const, card_erase_of_mem (mem_univ l), card_univ, Fintype.card_fin]
        _ ≤ _ := prod_le_prod₀ (fun _ _ => by positivity) fun l _ =>
            pow_le_pow_left₀ hη.le (hμ0 l) _
    have c1 := cnt_pos (K := K) (κ := κ) one_pos
    have h2 : (∏ l, μ l ^ finrank ℚ K) * cnt K κ 1 ≤
        ((2 : ℝ) ^ finrank ℚ K) ^ Fintype.card κ * nrm L.det := by
      refine le_of_mul_le_mul_right ?_ (cov_pow_pos (K := K) (κ := κ))
      rw [mul_assoc, mul_assoc]; exact hM
    have h3 := (mul_le_mul_of_nonneg_right h1 c1.le).trans (h2.trans h)
    have h4 := le_of_mul_le_mul_right (le_of_mul_le_mul_right h3 c1) (by positivity)
    exact le_of_pow_le_pow_left₀ finrank_pos.ne' hC.le h4
  let σ := (Fintype.equivFin κ)
  let Y : Matrix κ κ K := Matrix.of fun j => x (σ j)
  have hY : Y.det ≠ 0 :=
    ((isUnit_iff_isUnit_det _).1 (linearIndependent_row_iff_isUnit.1
      (hx.comp σ σ.injective))).ne_zero
  refine ⟨L⁻¹ * Yᵀ, fun i j => hxi (σ j) i, ?_, fun j => ?_⟩
  · rw [det_mul, det_transpose]; exact mul_ne_zero (det_inv_ne hL) hY
  · rw [← Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hL), Matrix.one_mul]
    exact (hxs _).trans (hμ1 _)

end

end GapTheory
