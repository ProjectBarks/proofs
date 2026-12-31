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

public import Fried.Thurston.Rects

/-! The multitwists are affine in the flat charts. -/

@[expose] public section

namespace Fried.Thurston

open Set Filter Topology

noncomputable section
set_option linter.unusedSectionVars false

theorem act_letter_true (r : ℝ) (z : Plane) : act (letter r true) z = (z.1 + r * z.2, z.2) := by
  simp [act, letter]

theorem act_letter_false (r : ℝ) (z : Plane) :
    act (letter r false) z = (z.1, z.2 + -r * z.1) := by
  simp [act, letter, add_comm]

namespace Rects
variable {A B Q : Type} [Fintype Q] [DecidableEq Q] [DecidableEq A] [DecidableEq B]
  {G : Gluing A B Q} {S : Surface} (T : Rects G) (R : Realization G S)

/-- A map given on each rectangle by `M` followed by a translation into another rectangle is
cellwise affine. -/
theorem isAffineBetween {f : S ≃ₜ S} {M : Mat2}
    (hf : ∀ q z, z ∈ Ioo 0 (T.W q) ×ˢ Ioo 0 (T.H q) → ∃ q' t,
      act M z + t ∈ Icc 0 (T.W q') ×ˢ Icc 0 (T.H q') ∧
      ∀ z', z' ∈ Icc 0 (T.W q) ×ˢ Icc 0 (T.H q) →
        act M z' + t ∈ Icc 0 (T.W q') ×ˢ Icc 0 (T.H q') →
        f (T.pt R q z') = T.pt R q' (act M z' + t)) :
    IsAffineBetween R T.shape T.shape f M := by
  intro q q' p r hp hr e
  have hz : G.coord T.shape q p ∈ Ioo 0 (T.W q) ×ˢ Ioo 0 (T.H q) := by
    rw [coord]; exact ⟨mul_mem' (T.W_pos q) hp.1, mul_mem' (T.H_pos q) hp.2⟩
  have hz' := T.coord_mem (q := q) (openSq_sub hp)
  obtain ⟨a, t, ha, h⟩ := hf q _ hz
  have e0 := h _ hz' ha
  rw [pt_coord, e] at e0
  obtain ⟨rfl, e1⟩ := cell_eq_open R hr (T.div_mem2 ha) e0
  have hc : Continuous fun p' => act M (G.coord T.shape q p') + t := by
    have : Continuous (G.coord T.shape q) := by unfold Gluing.coord; fun_prop
    exact ((continuous_act M).comp this).add continuous_const
  let back : Plane → Plane := fun p' =>
    ((act M (G.coord T.shape q p') + t).1 / T.W q', (act M (G.coord T.shape q p') + t).2 / T.H q')
  have hb : Continuous back := by unfold back; fun_prop
  have h0 : back p ∈ openSq := by
    change (_, _) ∈ openSq
    rw [← e1]; exact hr
  refine ⟨t, ?_⟩
  filter_upwards [isOpen_openSq'.mem_nhds hp, hb.continuousAt.eventually_mem
    (isOpen_openSq'.mem_nhds h0)] with p' h1 h2
  have h3 := T.coord_mem (q := q') (openSq_sub h2)
  rw [coord_div] at h3
  refine ⟨back p', h2, ?_, T.coord_div _ _⟩
  rw [← pt_coord]
  exact h _ (T.coord_mem (openSq_sub h1)) h3

theorem twistH_aff : IsAffineBetween R T.shape T.shape ((T.pres R).twistH 1) (letter T.r true) := by
  refine T.isAffineBetween R fun q z hz => ?_
  obtain ⟨⟨a, s⟩, hl, hs, n, hn⟩ := (T.pres R).hor.exists_at q (T.ox q + z.1 + T.r * z.2)
  change G.row a = G.row q at hl
  change T.ox q + z.1 + T.r * z.2 = T.ox a + s + n * (T.r * T.H a) at hn
  change s ∈ Icc 0 (T.W a) at hs
  have hH : T.H a = T.H q := by rw [H, H, hl]
  let t : Plane := (T.ox q - T.ox a - n * (T.r * T.H a), 0)
  have ht : ∀ z' : Plane, act (letter T.r true) z' + t =
      (T.ox q + z'.1 + T.r * z'.2 - (T.ox a + n * (T.r * T.H a)), z'.2) := fun z' => by
    rw [act_letter_true]; ext <;> simp [t]; ring
  refine ⟨a, t, ?_, fun z' h1 h2 => ?_⟩
  · rw [ht, hH]; rw [hH] at hn
    exact ⟨⟨by simp only; linarith [hs.1], by simp only; linarith [hs.2]⟩,
      Ioo_subset_Icc_self hz.2⟩
  · rw [ht] at h2 ⊢
    refine (((T.pres R).desc_pt ((T.pres R).compat_sh 1) h1).trans
      ((T.pres R).sh_one q z')).trans ?_
    exact (T.pres R).hor.dev_eq (p := a) ⟨hl, h2.1, n, by
      change T.ox q + z'.1 + T.r * z'.2 = T.ox a + _ + n * (T.r * T.H a); ring⟩ h1.2

theorem twistV_aff :
    IsAffineBetween R T.shape T.shape ((T.pres R).twistV (-1)) (letter T.r false) := by
  refine T.isAffineBetween R fun q z hz => ?_
  obtain ⟨⟨a, s⟩, hl, hs, n, hn⟩ := (T.pres R).ver.exists_at q (T.oy q + z.2 + -T.r * z.1)
  change G.col a = G.col q at hl
  change T.oy q + z.2 + -T.r * z.1 = T.oy a + s + n * (T.r * T.W a) at hn
  change s ∈ Icc 0 (T.H a) at hs
  have hW : T.W a = T.W q := by rw [W, W, hl]
  let t : Plane := (0, T.oy q - T.oy a - n * (T.r * T.W a))
  have ht : ∀ z' : Plane, act (letter T.r false) z' + t =
      (z'.1, T.oy q + z'.2 + -T.r * z'.1 - (T.oy a + n * (T.r * T.W a))) := fun z' => by
    rw [act_letter_false]; ext <;> simp [t]; ring
  refine ⟨a, t, ?_, fun z' h1 h2 => ?_⟩
  · rw [ht, hW]; rw [hW] at hn
    exact ⟨Ioo_subset_Icc_self hz.1,
      ⟨by simp only; linarith [hs.1], by simp only; linarith [hs.2]⟩⟩
  · rw [ht] at h2 ⊢
    refine (((T.pres R).desc_pt ((T.pres R).compat_sv (-1)) h1).trans
      ((T.pres R).sv_neg_one q z')).trans ?_
    exact (T.pres R).ver.dev_eq (p := a) ⟨hl, h2.2, n, by
      change T.oy q + z'.2 + -T.r * z'.1 = T.oy a + _ + n * (T.r * T.W a); ring⟩ h1.1

theorem twist_aff (b : Bool) :
    IsAffineBetween R T.shape T.shape ((T.pres R).twist b) (letter T.r b) := by
  cases b
  · exact T.twistV_aff R
  · exact T.twistH_aff R

/-- Along a word the derivative, read through `L`, is the conjugate of the word's matrix. -/
theorem word_aff {L L' : Mat2} (hL : 0 < L.det) (h1 : L * L' = 1) (h2 : L' * L = 1)
    (w : List Bool) :
    ChartAff R (Geom.of T.shape T.valid L hL) (Geom.of T.shape T.valid L hL)
      ((T.pres R).word w) (L * thurstonWord T.r w * L') := by
  refine (T.pres R).word_spec (fun g M => ChartAff R (Geom.of T.shape T.valid L hL)
    (Geom.of T.shape T.valid L hL) g (L * M * L')) ?_ (fun g g' M N hg hg' => ?_)
    (fun b => (cellAff_of h2 (T.twist_aff R b)).chartAff) w
  · rw [mul_one, h1]; exact chartAff_refl R _
  · have := ChartAff.trans hg' hg
    rwa [show L * M * L' * (L * N * L') = L * (M * N) * L' by
      simp only [mul_assoc]; rw [← mul_assoc L' L, h2, one_mul]] at this

end Rects
end
end Fried.Thurston
