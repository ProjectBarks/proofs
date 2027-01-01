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

public import OddDegreeKernel.DirectCount.Decomp
import all OddDegreeKernel.DirectCount.Decomp

/-! # Assigning cells and translates on both sides -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace DirectPart.A

open Matrix Finset Filter Inputs Inputs.BB

noncomputable section

variable {n : ℕ}

open DirectPart.K (GZ GQ mz mz_mul mz_one det_mz)

/-- The translate of `γ` by isometries on both sides. -/
def mv (γ δ₁ δ₂ : GZ n) : GZ n := δ₂⁻¹ * γ * δ₁

lemma mz_mv (γ δ₁ δ₂ : GZ n) : mz (mv γ δ₁ δ₂) = (mz δ₂).adjugate * mz γ * mz δ₁ := rfl

lemma pb_mv {B₀ : Mat n ℤ} (γ δ₁ : GZ n) {δ₂ : GZ n} (h : Iso B₀ (mz δ₂)) :
    pb (mz (mv γ δ₁ δ₂)) B₀ = pb (mz δ₁) (pb (mz γ) B₀) := by
  have : pb (mz δ₂).adjugate B₀ = B₀ := by
    conv_lhs => rw [← h.2]
    rw [pb_pb, h.adj.1, pb_one]
  rw [mz_mv, ← pb_pb, ← pb_pb, this]

lemma dual_mv {A B₀ : Mat n ℤ} (hA : A.det = 1) (γ : GZ n) {δ₁ δ₂ : GZ n} (h₁ : Iso A (mz δ₁))
    (h₂ : Iso B₀ (mz δ₂)) : dual A B₀ (mz (mv γ δ₁ δ₂)) = pb (mz δ₂) (dual A B₀ (mz γ)) :=
  dual_move hA _ h₁ h₂

/-- The cells and translates attached to one element. -/
structure Asg (Z W : Side n) where
  c : Z.Cl
  l : W.Cl
  T₁ : Finset (GZ n)
  T₂ : Finset (GZ n)

/-- The properties of an assignment. -/
structure Asg.Ok {Z W : Side n} (hn : 3 ≤ n) {q : ℕ} (Φ : Finset (Mat n (ZMod q))) (X : ℝ)
    (γ : GZ n) (s : Asg Z W) : Prop where
  ok₁ : Z.Ok s.c
  ok₂ : W.Ok s.l
  w₁ : Z.w s.c ≤ loss n Z.d * s.T₁.card
  w₂ : W.w s.l ≤ loss n W.d * s.T₂.card
  i₁ : Set.InjOn (fun δ : GZ n => pb (mz δ) (pb (mz γ) W.A)) s.T₁
  i₂ : Set.InjOn (fun δ : GZ n => pb (mz δ) (dual Z.A W.A (mz γ))) s.T₂
  t₁ : ∀ δ ∈ s.T₁, Iso Z.A (mz δ) ∧ Pt' Z.A Z.ν Z.C' X s.c.1 s.c.2.k (pb (mz δ) (pb (mz γ) W.A))
  t₂ : ∀ δ ∈ s.T₂, Iso W.A (mz δ) ∧
    Pt' W.A W.ν W.C' X s.l.1 s.l.2.k (pb (mz δ) (dual Z.A W.A (mz γ)))
  both : ∀ δ₁ ∈ s.T₁, ∀ δ₂ ∈ s.T₂, castM (ZMod q) (pb (mz (mv γ δ₁ δ₂)) W.A) ∈ Φ ∧
    DirectPart.K.InK hn (radK Z W) X (W.L s.l) (Z.Li s.c) (castM ℝ (mz (mv γ δ₁ δ₂)))

lemma exists_asg (hdeg : Deg n) (hn : 3 ≤ n) (Z W : Side n) {q : ℕ}
    {Φ : Finset (Mat n (ZMod q))} (hΦ : Stable Z.A Φ) {X : ℝ} (hX : 0 < X) (γ : GZ n)
    (hγ : Pt Z.A Φ X (pb (mz γ) W.A)) : ∃ s : Asg Z W, s.Ok hn Φ X γ := by
  obtain ⟨hU, hmem, hadm, r, hr, hcp⟩ := hγ
  have hA := Z.S.unimod
  have hB := W.S.unimod
  have hinj := hr.inj hX (by norm_num)
  obtain ⟨F₀, ε, hF₀⟩ := frame_of_charpoly hA hU hinj hcp
  obtain ⟨F, hF1, hF⟩ := exists_frame1 hdeg.1 (det_cast1 hA.2) hF₀
  have hp := hF.prod_eq (det_cast1 hA.2) (det_cast1 hU.2)
  have hH := frame_dual hA.2 γ hp hF
  have hU' := unimod_dual hA hB (det_mz γ)
  have hadm' := adm_dual hA hB γ hadm
  obtain ⟨c, T₁, hc, w₁, i₁, t₁⟩ := Z.assign hdeg.1 hF hinj
  obtain ⟨l, T₂, hl, w₂, i₂, t₂⟩ := W.assign hdeg.1 hH hinj
  refine ⟨⟨c, l, T₁, T₂⟩, hc, hl, w₁, w₂, i₁, i₂, fun δ hδ => ?_, fun δ hδ => ?_,
    fun δ₁ h₁ δ₂ h₂ => ?_⟩
  · obtain ⟨h, hin⟩ := t₁ δ hδ
    exact ⟨h, h.unimod hU, h.adm hA.2 hU.2 hadm, r, hr, _, ε, move' hF h, hin⟩
  · obtain ⟨h, hin⟩ := t₂ δ hδ
    exact ⟨h, h.unimod hU', h.adm hB.2 hU'.2 hadm', r, hr, _, _, move' hH h, hin⟩
  · obtain ⟨a₁, in₁⟩ := t₁ δ₁ h₁
    obtain ⟨a₂, in₂⟩ := t₂ δ₂ h₂
    refine ⟨by rw [pb_mv γ δ₁ a₂]; exact hΦ.pb a₁ hU hmem, ?_⟩
    have e : dfr (castM ℝ (mz (mv γ δ₁ δ₂))) (castM ℝ (mz δ₁⁻¹) * F) r =
        castM ℝ (mz δ₂⁻¹) * dfr (castM ℝ (mz γ)) F r := by
      rw [mv, mz_mul, mz_mul, castM_mul, castM_mul]
      exact dfr_move (cast_mul_inv ℝ δ₁) r
    refine inK_of hdeg hn hc hl hX hr hp (det_cast1 (det_mz _)) (move' hF a₁) (det_move _ hF1)
      in₁ (B' := castM ℝ (pb (mz δ₂) (dual Z.A W.A (mz γ)))) (ε' := sgn' ε r) ?_ ?_
    · rw [e]; exact move' hH a₂
    · rw [e]; exact in₂

/-! ### Generic counting -/

/-- Counting through pairwise disjoint sets of translates, grouped by cells. -/
lemma count_gen {α β κ : Type} [DecidableEq β] [DecidableEq κ] (S : Finset α) (cell : α → κ)
    (Tr : α → Finset β) (f : β → Polynomial ℤ) (g : α → Polynomial ℤ) (hg : Set.InjOn g S)
    (hf : ∀ a ∈ S, ∀ b ∈ Tr a, f b = g a) (w : κ → ℝ) (hw : ∀ k, 0 < w k) {L M : ℝ}
    (hL : 0 ≤ L) (hTr : ∀ a ∈ S, w (cell a) ≤ L * (Tr a).card)
    (hb : ∀ a ∈ S, ∀ U : Finset β, (∀ b ∈ U, ∃ a' ∈ S, cell a' = cell a ∧ b ∈ Tr a') →
      (U.card : ℝ) ≤ M) :
    (S.card : ℝ) ≤ L * M * ∑ k ∈ S.image cell, (w k)⁻¹ := by
  classical
  rw [card_eq_sum_card_image cell S, Nat.cast_sum, mul_sum]
  refine sum_le_sum fun k hk => ?_
  obtain ⟨a₀, ha₀, rfl⟩ := mem_image.1 hk
  set S' := S.filter fun a => cell a = cell a₀
  have hS' : ∀ a ∈ S', a ∈ S ∧ cell a = cell a₀ := fun a h => mem_filter.1 h
  have hdisj : (S' : Set α).PairwiseDisjoint Tr := fun a h a' h' hne =>
    disjoint_left.2 fun b m m' => hne (hg (hS' a h).1 (hS' a' h').1
      ((hf a (hS' a h).1 b m).symm.trans (hf a' (hS' a' h').1 b m')))
  rw [← div_eq_mul_inv, le_div_iff₀ (hw _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hb a₀ ha₀ (S'.biUnion Tr) fun b hb => ?_) hL)
  · calc (S'.card : ℝ) * w (cell a₀) = ∑ _a ∈ S', w (cell a₀) := by simp
      _ ≤ ∑ a ∈ S', L * (Tr a).card := sum_le_sum fun a h => by
          rw [← (hS' a h).2]; exact hTr a (hS' a h).1
      _ = _ := by rw [card_biUnion hdisj]; push_cast; rw [mul_sum]
  · obtain ⟨a, h, m⟩ := mem_biUnion.1 hb
    exact ⟨a, (hS' a h).1, (hS' a h).2, m⟩

/-- Transport a count along an injective map. -/
lemma count_image {α β : Type} [DecidableEq β] (S : Finset α) (f : α → β) (g : β → Polynomial ℤ)
    (hg : Set.InjOn (fun a => g (f a)) S) {M : ℝ}
    (h : ∀ U : Finset β, (∀ b ∈ U, ∃ a ∈ S, f a = b) → Set.InjOn g U → (U.card : ℝ) ≤ M) :
    (S.card : ℝ) ≤ M := by
  rw [← card_image_of_injOn (f := f) fun a ha a' ha' e => hg ha ha' (congrArg g e)]
  refine h _ (fun b hb => mem_image.1 hb) fun b hb b' hb' e => ?_
  obtain ⟨a, ha, rfl⟩ := mem_image.1 (mem_coe.1 hb)
  obtain ⟨a', ha', rfl⟩ := mem_image.1 (mem_coe.1 hb')
  rw [hg ha ha' e]

end

end DirectPart.A
