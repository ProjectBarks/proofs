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

public import Fried.Invariance.Tiles
public import Fried.StretchBound

/-! Under a pseudo-Anosov map with stretch factor `lam`, the intersection numbers of every loop
with the core curves of a realization grow at most like `lam ^ n`. -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Fried.Invariance

open Set Filter Topology
open Fried.Growth (Ed rev crs skel skel_rev cnt)

noncomputable section

variable {A B Q : Type} {G : HalfGluing A B Q} {S : Surface} {R : HalfRealization G S}

lemma anch_vert (u : Cov S) : ∃ x, pr (anch R u) = Growth.vert R x := by
  obtain ⟨T, p, -, rfl⟩ := exists_tpt R u
  obtain ⟨c, hc⟩ := att_tpt T p (att_anch (R := R) (tpt R T p))
  rw [← hc, pr_tpt, Growth.Pc_eq R _ _ ⟨bit_mem _, bit_mem _⟩]
  obtain ⟨_ | _, _ | _⟩ := c
  · exact ⟨(T.1, false), rfl⟩
  · refine ⟨G.up (T.1, false), ?_⟩
    simpa [bit, Growth.vert, Growth.P] using Growth.pt_up R (T.1, false) Growth.mem01
  · refine ⟨G.right (T.1, false), ?_⟩
    simpa [bit, Growth.vert, Growth.P] using Growth.pt_right R (T.1, false) Growth.mem01
  · refine ⟨(T.1, true), ?_⟩
    simp [bit, Growth.vert, Growth.P, HalfRealization.pt, HalfGluing.unturn, turnPt]

/-- Every anchor has a nonempty closed walk of cost `2`. -/
lemma exists_spur (u : Cov S) : ∃ l, l ≠ [] ∧ SW R (anch R u) l (anch R u) ∧
    cost G (fun _ => 1) l = 2 := by
  obtain ⟨x, hx⟩ := anch_vert (R := R) u
  obtain ⟨b, hb⟩ := exists_ends ((skel R).cont (false, x)) (hx.trans (Growth.src_skel R (false, x)).symm)
  have h := Wk.single (Γ := skel R) hb
  exact ⟨_, by simp, h.append (h.reverse (skel_rev R)), by norm_num⟩

lemma length_eq_cost (l : List (Ed Q)) : cost G (fun _ => 1) l = l.length := by
  induction l with
  | nil => simp
  | cons e l ih => simp [ih, add_comm]

lemma sum_cnt [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (l : List (Ed Q)) :
    ∑ v, (cnt G l v : ℝ) = l.length := by
  induction l with
  | nil => simp [cnt]
  | cons e l ih =>
    rw [show e :: l = [e] ++ l from rfl]
    simp only [Growth.cnt_append, Nat.cast_add, Finset.sum_add_distrib, ih]
    simp [cnt, add_comm]

lemma inter_le_cnt [DecidableEq A] [DecidableEq B] {core : A ⊕ B → Loop S} (hc : R.Carries core)
    {c : Loop S} {l : List (Ed Q)} (h : (skel R).Closed l) (hh : c.Homotopic ((skel R).loop l h))
    (v : A ⊕ B) : intersectionNumber c (core v) ≤ cnt G l v :=
  (intersectionNumber_le _ hh).trans ((skel R).crossings_loop_le h (hc v).1
    (fun e => crs G e = v) fun e u hu hm =>
      Growth.crs_of_mem_core R (e := e) (Ico_subset_Icc_self hu) ((hc v).2.le hm))

lemma loopLift_iterate {c : Loop S} {γ : Deck S} {p : ℝ → Cov S} (h : LoopLift c γ p)
    {f : S ≃ₜ S} {T : C(Cov S, Cov S)} (hT : Lifts T f) (n : ℕ) :
    LoopLift (Loop.map (hpow f n) c) ((push T)^[n] γ) fun t => (T : Cov S → Cov S)^[n] (p t) := by
  induction n with
  | zero => exact ⟨h.cont, h.proj, h.close⟩
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact ih.map hT

lemma one_nonneg : ∀ _ : A ⊕ B, (0 : ℝ) ≤ 1 := fun _ => zero_le_one

/-- Intersection numbers with the core curves grow at most like the stretch factor. -/
theorem interGrowsLe_of_isPseudoAnosov [Fintype A] [Fintype B] {core : A ⊕ B → Loop S}
    (hc : R.Carries core) {f : S ≃ₜ S} {lam : ℝ} (hf : IsPseudoAnosov f lam) (c : Loop S) :
    InterGrowsLe f c core lam := by
  classical
  obtain ⟨hl, F, hF⟩ := hf
  obtain ⟨γ, p, hp⟩ := exists_loopLift c
  obtain ⟨T, hT⟩ := exists_lifts (Fried.toC f)
  obtain ⟨A', B', hA, hB, hco⟩ := fd_coarse (F := F) one_pos one_pos (sg R _ one_nonneg)
    (sg_smul _) (sg_loc _)
  set L := fd F one_pos one_pos (p 0) (γ • p 0)
  have hL : 0 ≤ L := Gauge.nonneg _ _ _
  refine ⟨A' * L + B' + 3, Eventually.of_forall fun n => ?_⟩
  have hn := loopLift_iterate hp hT n
  set u := (T : Cov S → Cov S)^[n] (p 0)
  set δ := (push T)^[n] γ
  have h1 : sg R _ one_nonneg u (δ • u) ≤ A' * (lam ^ n * L) + B' := by
    refine (hco _ _).trans ?_
    have := fd_iterate_le one_pos one_pos hl.le hF hT n (p 0) (p 1)
    rw [hn.close, hp.close] at this
    gcongr
  rw [sg_apply, anch_smul] at h1
  obtain ⟨l, hl1, hl2⟩ := exists_sd (w := fun _ => 1)
    (anch_smul (R := R) δ u ▸ reach_all R u (δ • u)) one_pos
  obtain ⟨l', hne, hs, hs2⟩ := exists_spur (R := R) u
  obtain ⟨hcl, q, hq⟩ := (hs.append hl1).loopLift (by simp [hne])
  have hh := hn.homotopic hq
  refine ⟨fun v => ne_top_of_le_ne_top (ENat.natCast_ne_top _) (inter_le_cnt hc hcl hh v), ?_⟩
  have h2 : totalInter f c core n ≤ (l' ++ l).length := by
    rw [← sum_cnt (G := G)]
    refine Finset.sum_le_sum fun v _ => ?_
    exact_mod_cast ENat.toNat_le_of_le_natCast (inter_le_cnt hc hcl hh v)
  rw [← length_eq_cost (G := G), cost_append, hs2] at h2
  have h3 : 1 ≤ lam ^ n := one_le_pow₀ hl.le
  nlinarith

/-- The growth rate of intersection numbers is at most the stretch factor. -/
theorem growthLeStretch : Contract.GrowthLeStretch := by
  rintro a b Q G S R t core w f lam ρ - hc - hf hfg hρ - - ⟨v, k, hk, hge⟩
  obtain ⟨K, hle⟩ := interGrowsLe_of_isPseudoAnosov hc hf (core v)
  refine le_of_pow_le_mul (K := K) (by linarith) (by linarith [hf.1]) hk ?_
  filter_upwards [hge, hle] with n h1 h2
  rw [totalInter_congr hfg] at h2
  exact h1.trans h2.2

end
end Fried.Invariance
