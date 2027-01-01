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

public import GapLabelling.Arith.Flow

@[expose] public section

section
/-!
# The area of a cut function in flow form
-/

noncomputable section

namespace GapLabelling.Arith

open MeasureTheory Set Finset GapLabelling.Shared

namespace Arr

set_option linter.unusedSectionVars false

variable {ι : Type*} [DecidableEq ι] {A : Arr ι} {f : ℝ → ℝ → ℤ} {R : ℝ}

variable (A) in
/-- At most two lines meet at any crossing abscissa. -/
def Sep : Prop :=
  ∀ i ∈ A.s, ∀ j ∈ A.s, ∀ k ∈ A.s, ∀ k' ∈ A.s, A.m i ≠ A.m j → A.m k ≠ A.m k' →
    A.xc i j = A.xc k k' → k = i ∨ k = j

lemma xc_comm (i j : ι) : A.xc i j = A.xc j i := by
  unfold xc; rw [← neg_sub (A.c j), ← neg_sub (A.m i), neg_div_neg_eq]

lemma ht_xc {i j : ι} (hm : A.m i ≠ A.m j) : A.ht i (A.xc i j) = A.ht j (A.xc i j) := by
  have := ht_sub i j hm (A.xc i j); rw [sub_self, mul_zero] at this; linarith

variable (A f) in
/-- Flow between two lines. -/
def flow (i j : ι) : ℤ :=
  if i ∈ A.s ∧ j ∈ A.s ∧ A.m i ≠ A.m j then -A.wt f i (A.xc i j) else 0

lemma flow_of {i j : ι} (hi : i ∈ A.s) (hj : j ∈ A.s) (hm : A.m i ≠ A.m j) :
    A.flow f i j = -A.wt f i (A.xc i j) := ite_eq_left ⟨hi, hj, hm⟩

lemma flow_ne {i j : ι} (h : A.flow f i j ≠ 0) : i ∈ A.s ∧ j ∈ A.s ∧ A.m i ≠ A.m j := by
  by_contra hc; exact h (ite_eq_right hc)

lemma Sep.injOn (hA : A.Sep) {i : ι} (hi : i ∈ A.s) :
    Set.InjOn (A.xc i) (A.s.filter fun j => A.m i ≠ A.m j) := by
  intro j hj k hk h
  obtain ⟨hj, hmj⟩ := mem_filter.mp hj
  obtain ⟨hk, hmk⟩ := mem_filter.mp hk
  rcases hA i hi j hj k hk i hi hmj hmk.symm (h.trans (xc_comm i k)) with e | e
  · exact absurd (e ▸ rfl) hmk
  · exact e.symm

lemma Sep.sum_flow {M : Type*} [AddCommGroup M] (hA : A.Sep) (hf : A.Good f R) {i : ι}
    (hi : i ∈ A.s) (g : ℝ → M) (h : ι → M) (hg : ∀ j ∈ A.s, A.m i ≠ A.m j → h j = g (A.xc i j)) :
    ∑ j ∈ A.s, A.flow f i j • h j = -∑ v ∈ A.allCuts, A.wt f i v • g v := by
  rw [← sum_subset (cuts_sub hi) (f := fun v => A.wt f i v • g v) fun v _ hv => by
    have : A.wt f i v = 0 := by by_contra hc; exact hv (hf.wt_ne hi hc)
    simp [this]]
  rw [cuts, sum_image (hA.injOn hi), ← sum_neg_distrib, sum_filter]
  refine sum_congr rfl fun j hj => ?_
  split_ifs with hm
  · rw [flow_of hi hj hm, hg j hj hm, neg_smul]
  · simp [flow, hm]

lemma Sep.flow_sum (hA : A.Sep) (hf : A.Good f R) (i : ι) : ∑ j ∈ A.s, A.flow f i j = 0 := by
  by_cases hi : i ∈ A.s
  · have := hA.sum_flow hf hi (fun _ => (1 : ℤ)) (fun _ => 1) fun _ _ _ => rfl
    simpa [hf.wt_line hi] using this
  · simp [flow, hi]

lemma Sep.flow_anti (hA : A.Sep) (hf : A.Good f R) (i j : ι) : A.flow f i j = -A.flow f j i := by
  by_cases hc : i ∈ A.s ∧ j ∈ A.s ∧ A.m i ≠ A.m j
  · obtain ⟨hi, hj, hm⟩ := hc
    have hij : i ≠ j := fun e => hm (e ▸ rfl)
    rw [flow_of hi hj hm, flow_of hj hi hm.symm, xc_comm j i]
    have := hf.wt_cut (A.xc i j)
    rw [← sum_subset (f := fun k => A.wt f k (A.xc i j)) (s₁ := {i, j})
      (insert_subset hi (singleton_subset_iff.mpr hj)) fun k hk hk' => ?_, sum_pair hij] at this
    · omega
    · by_contra hw
      obtain ⟨k', hk'', e⟩ := mem_image.mp (hf.wt_ne hk hw)
      obtain ⟨hk'', hmk⟩ := mem_filter.mp hk''
      exact hk' (by simpa using hA i hi j hj k hk k' hk'' hm hmk e.symm)
  · rw [show A.flow f i j = 0 from ite_eq_right hc,
      show A.flow f j i = 0 from ite_eq_right fun h => hc ⟨h.2.1, h.1, h.2.2.symm⟩, neg_zero]

/-- An antisymmetric pairing with a symmetric kernel vanishes. -/
lemma sum_anti_symm {M : Type*} [AddCommGroup M] (s : Finset ι) (n : ι → ι → ℤ) (w : ι → ι → M)
    (hn : ∀ i j, n i j = -n j i) (hw : ∀ i ∈ s, ∀ j ∈ s, n i j ≠ 0 → w i j = w j i) :
    (2 : ℤ) • ∑ i ∈ s, ∑ j ∈ s, n i j • w i j = 0 := by
  have : ∑ i ∈ s, ∑ j ∈ s, n i j • w i j = -∑ i ∈ s, ∑ j ∈ s, n i j • w i j := by
    conv_lhs => rw [sum_comm]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j hj => ?_
    by_cases h : n i j = 0
    · rw [hn j i, h]; simp
    · rw [hn j i, hw i hi j hj h, neg_smul]
  rw [two_smul]; nth_rw 1 [this]; exact neg_add_cancel _

/-- Sweep formula in flow form, for any potential differing from `-prim` by a term depending
only on the line and a symmetric term. -/
lemma Sep.integral (hA : A.Sep) (hf : A.Good f R) (P : ι → ι → ℝ) (u : ι → ℝ) (w : ι → ι → ℝ)
    (hw : ∀ i ∈ A.s, ∀ j ∈ A.s, A.m i ≠ A.m j → w i j = w j i)
    (hP : ∀ i ∈ A.s, ∀ j ∈ A.s, A.m i ≠ A.m j →
      P i j = -prim (A.m i) (A.c i) (A.xc i j) + u i + w i j) :
    ∫ x, ∫ y, (f x y : ℝ) = ∑ i ∈ A.s, ∑ j ∈ A.s, (A.flow f i j : ℝ) * P i j := by
  rw [hf.integral]
  have h1 : ∀ i ∈ A.s, ∑ j ∈ A.s, (A.flow f i j : ℝ) * P i j =
      ∑ v ∈ A.allCuts, (A.wt f i v : ℝ) * prim (A.m i) (A.c i) v
        + ∑ j ∈ A.s, A.flow f i j • w i j := by
    intro i hi
    have := hA.sum_flow hf hi (fun v => -prim (A.m i) (A.c i) v + u i)
      (fun j => P i j - w i j) fun j hj hm => by rw [hP i hi j hj hm]; ring
    simp only [zsmul_eq_mul, mul_sub, sum_sub_distrib, mul_add, sum_add_distrib, ← sum_mul,
      mul_neg, sum_neg_distrib, ← Int.cast_sum, hf.wt_line hi] at this ⊢
    push_cast at this
    linarith
  rw [sum_congr rfl h1, sum_add_distrib]
  have h3 := sum_anti_symm A.s (A.flow f) w (hA.flow_anti hf) fun i hi j hj h =>
    hw i hi j hj (flow_ne h).2.2
  rw [zsmul_eq_mul] at h3
  push_cast at h3
  linarith

end Arr

/-! ### The arrangement in the sheared frame -/

def fm (ε : ℝ) (i : Fin 9) : ℝ := -emb (nrm i).1 / fb ε i

def fc (o : Off) (ε : ℝ) (l : Line) : ℝ := lev o l / fb ε l.1

lemma fm_inj {ε : ℝ} (hb : ∀ i, fb ε i ≠ 0) {i j : Fin 9} (h : fm ε i = fm ε j) : i = j := by
  by_contra hij
  apply ndet_ne_zero hij
  unfold fm at h
  rw [div_eq_div_iff (hb i) (hb j)] at h
  unfold fb at h; unfold ndet
  linear_combination -h

lemma frame_eq (ε : ℝ) (p : Pl) : frame ε (p.1 - ε * p.2) p.2 = p := by simp [frame]

lemma frame_inj {ε X Y X' Y' : ℝ} (h : frame ε X Y = frame ε X' Y') : X = X' ∧ Y = Y' := by
  simp only [frame, Prod.mk.injEq] at h
  obtain ⟨h1, rfl⟩ := h
  exact ⟨by linarith, rfl⟩

def arr (o : Off) (ε : ℝ) (hb : ∀ i, fb ε i ≠ 0) (L : Finset Line) : Arr Line where
  s := L
  m l := fm ε l.1
  c := fc o ε
  inj l _ k _ hm hc := by
    have h1 := fm_inj hb hm
    unfold fc at hc
    rw [h1, div_left_inj₀ (hb _)] at hc
    exact Prod.ext h1 (emb_injective (by unfold lev at hc; rw [h1] at hc; linarith))

variable {o : Off} {ε : ℝ} {hb : ∀ i, fb ε i ≠ 0} {L : Finset Line}

lemma side_arr (l : Line) (X Y : ℝ) :
    side o l (frame ε X Y) = fb ε l.1 * (Y - (arr o ε hb L).ht l X) :=
  side_frame o ε l X Y (hb _)

lemma side_arr_zero {l : Line} {X Y : ℝ} :
    side o l (frame ε X Y) = 0 ↔ Y = (arr o ε hb L).ht l X := by
  rw [side_arr (hb := hb) (L := L), mul_eq_zero, sub_eq_zero]; simp [hb]

lemma fam_ne {l k : Line} (h : (arr o ε hb L).m l ≠ (arr o ε hb L).m k) : l.1 ≠ k.1 :=
  fun e => h (by simp only [arr, e])

lemma frame_xc {l k : Line} (h : (arr o ε hb L).m l ≠ (arr o ε hb L).m k) :
    frame ε ((arr o ε hb L).xc l k) ((arr o ε hb L).ht l ((arr o ε hb L).xc l k)) = meet o l k :=
  eq_meet o (fam_ne h) ((side_arr_zero (hb := hb) (L := L)).mpr rfl)
    ((side_arr_zero (hb := hb) (L := L)).mpr (Arr.ht_xc h))

lemma xc_eq {l k : Line} (h : (arr o ε hb L).m l ≠ (arr o ε hb L).m k) :
    (arr o ε hb L).xc l k = (meet o l k).1 - ε * (meet o l k).2 := by
  rw [← frame_xc h]; simp [frame]

lemma ht_frame (l : Line) (X Y : ℝ) (h : side o l (frame ε X Y) = 0) :
    Y = (arr o ε hb L).ht l X := (side_arr_zero (hb := hb) (L := L)).mp h

lemma prim_frame {l k : Line} (h : (arr o ε hb L).m l ≠ (arr o ε hb L).m k) :
    pot o l (meet o l k) =
      -prim ((arr o ε hb L).m l) ((arr o ε hb L).c l) ((arr o ε hb L).xc l k)
      + ((base o l).1 - ε * (base o l).2) * fc o ε l / 2
      + ((meet o l k).1 - ε * (meet o l k).2) * (meet o l k).2 / 2 := by
  rw [← frame_xc h]
  have hb0 := ht_frame (hb := hb) (L := L) l ((base o l).1 - ε * (base o l).2) (base o l).2
    (by rw [frame_eq]; exact side_base o l)
  set X0 := (base o l).1 - ε * (base o l).2
  set X := (arr o ε hb L).xc l k
  have e1 : (base o l).1 = X0 + ε * (base o l).2 := by simp [X0]
  unfold pot
  rw [e1, hb0]
  simp only [frame, prim, Arr.ht, arr]
  ring

/-! ### Main theorem -/

/-- An antisymmetric integer flow on the lines `L`, between non-parallel lines, with zero
divergence. -/
structure IsFlow (L : Finset Line) (n : Line → Line → ℤ) : Prop where
  supp : ∀ l m, n l m ≠ 0 → l ∈ L ∧ m ∈ L ∧ l.1 ≠ m.1
  anti : ∀ l m, n l m = -n m l
  div : ∀ l, ∑ m ∈ L, n l m = 0

/-- **Area formula.** The integral of a cut function is a flow pairing with the potentials. -/
theorem exists_flow (hs : Simple o) {f : Pl → ℤ} (hf : IsCut o f) :
    ∃ (L : Finset Line) (n : Line → Line → ℤ), IsFlow L n ∧
      ∫ p, (f p : ℝ) = ∑ l ∈ L, ∑ m ∈ L, (n l m : ℝ) * pot o l (meet o l m) := by
  obtain ⟨R, hR⟩ := hf.1
  obtain ⟨L, hL⟩ := hf.2
  obtain ⟨ε, hb, hε⟩ := exists_frame o L
  let A := arr o ε hb L
  let g : ℝ → ℝ → ℤ := fun X Y => f (frame ε X Y)
  have hG : A.Good g (|R| + |ε| * |R|) := by
    constructor
    · intro X Y h
      obtain ⟨h1, h2⟩ := hR _ h
      simp only [frame] at h1 h2
      have h2 : |Y| ≤ |R| := h2.trans (le_abs_self R)
      have h1 : |X + ε * Y| ≤ |R| := h1.trans (le_abs_self R)
      have h3 : |ε * Y| ≤ |ε| * |R| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      refine ⟨?_, by linarith [abs_nonneg (ε * Y)]⟩
      have := abs_sub (X + ε * Y) (ε * Y)
      rw [add_sub_cancel_right] at this
      linarith
    · intro X Y X' Y' hne hcmp
      refine hL _ _ fun l hl => ?_
      obtain ⟨n1, n2⟩ := hne l hl
      have hc := hcmp l hl
      rw [side_arr (hb := hb) (L := L), side_arr (hb := hb) (L := L)]
      change (0 ≤ fb ε l.1 * (Y - A.ht l X) ↔ 0 ≤ fb ε l.1 * (Y' - A.ht l X'))
      rcases lt_or_gt_of_ne (hb l.1) with h | h
      · rw [mul_nonneg_iff, mul_nonneg_iff]
        simp only [h.le, not_le.mpr h, true_and, false_and, false_or, sub_nonpos]
        rw [← Arr.lt_iff_le n1.symm, ← Arr.lt_iff_le n2.symm, lt_iff_not_ge (a := Y),
          lt_iff_not_ge (a := Y'), ← Arr.lt_iff_le n1, ← Arr.lt_iff_le n2, hc]
      · rw [mul_nonneg_iff_of_pos_left h, mul_nonneg_iff_of_pos_left h, sub_nonneg, sub_nonneg,
          ← Arr.lt_iff_le n1, ← Arr.lt_iff_le n2, hc]
  have hS : A.Sep := by
    intro i hi j hj k hk k' hk' hij hkk e
    have hij' := fam_ne hij
    have hkk' := fam_ne hkk
    rw [xc_eq hij, xc_eq hkk] at e
    have := hε i hi j hj k hk k' hk' hij' hkk' e
    by_contra hc
    push Not at hc
    exact hs i j k hij' hc.1 hc.2 (this ▸ side_meet_left o hkk')
  refine ⟨L, A.flow g, ⟨fun l m h => ?_, hS.flow_anti hG, hS.flow_sum hG⟩, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := Arr.flow_ne h
    exact ⟨h1, h2, fam_ne h3⟩
  rw [← integral_frame ε, Measure.volume_eq_prod,
    integral_prod _ (by rw [← Measure.volume_eq_prod]; exact IsCut.integrable_frame hf ε)]
  refine hS.integral hG _ (fun l => ((base o l).1 - ε * (base o l).2) * fc o ε l / 2)
    (fun l k => ((meet o l k).1 - ε * (meet o l k).2) * (meet o l k).2 / 2)
    (fun l _ k _ h => by simp only [meet_comm o (fam_ne h)]) fun l _ k _ h => prim_frame h

end GapLabelling.Arith
end
end
