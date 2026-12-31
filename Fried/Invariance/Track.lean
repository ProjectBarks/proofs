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

public import Fried.Invariance.FillWeb

/-! Tracks along the curves of the first family, and the removal of crossings at
non-transverse corners and bigons. -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Fried.Invariance

open Set Filter Topology Metric Function
open Fried.Growth (Fr cl cl_mem cl_eq continuous_cl cat cat_apply continuous_cat'
  exists_int_add mem01 mem11 one_sub_mem one_sub_mem' zpow_succ_apply zpow_add_apply
  zpow_nat_apply halfTurn_halfTurn)
open Fried.NormalForm (Cross Cyc crep coe_crep lift2)

noncomputable section

/-! ### More on splices and webs -/

lemma splice_out {X : Type} {N a b : ℝ} {γ p : ℝ → X} (hN : 0 < N) (hab : a ≤ b) {x : ℝ}
    (hx : x ∈ Ioo b (a + N)) : splice N a b γ p x = γ x := by
  rw [splice, wrap_eq hN ⟨hab.trans hx.1.le, hx.2⟩, if_neg (not_le.2 hx.1)]

/-- Splicing over a larger interval forgets the first splice. -/
lemma splice_splice {X : Type} {N a b a' b' : ℝ} {γ p q : ℝ → X} (ha : a' ≤ a) (hb : b ≤ b') (hab : a ≤ b) (hN : b' < a' + N) :
    splice N a' b' (splice N a b γ p) q = splice N a' b' γ q := by
  have hN0 : 0 < N := by linarith
  funext x
  obtain ⟨m, hm, e⟩ := exists_wrap hN0 a' x
  by_cases h : wrap N a' x ≤ b'
  · simp only [splice, if_pos h]
  have h' := not_le.1 h
  rw [show splice N a' b' (splice N a b γ p) q x = splice N a b γ p x from if_neg h,
    show splice N a' b' γ q x = γ x from if_neg h]
  have key : ∀ (i : ℤ) (y : ℝ), y ∈ Ico a (a + N) → b < y → x = y + i * N →
      splice N a b γ p x = γ x := fun i y hy hb ex => by
    rw [splice, ex, show wrap N a (y + i * N) = wrap N a y by
      rw [wrap, wrap, add_sub_right_comm, add_div, mul_div_cancel_right₀ _ hN0.ne',
        Int.fract_add_intCast], wrap_eq hN0 hy, if_neg (not_le.2 hb)]
  by_cases h2 : wrap N a' x < a + N
  · exact key m _ ⟨by linarith, h2⟩ (by linarith) e
  · have h2 := not_lt.1 h2
    exact key (m + 1) (wrap N a' x - N) ⟨by linarith, by linarith [hm.2]⟩ (by linarith [hm.2])
      (by push_cast; linarith)

lemma not_int_of_mem {x : ℝ} (k : ℤ) (hx : x ∈ Ioo (k : ℝ) (k + 1)) (l : ℤ) : x ≠ l := by
  rintro rfl
  have h1 : k < l := by exact_mod_cast hx.1
  have h2 : l < k + 1 := by exact_mod_cast hx.2
  omega

lemma not_nullhomotopic {X : Type} [TopologicalSpace X] {c d : Loop X} (hc : IsEssential c)
    (h : SameClass c d) (hd : d.Nullhomotopic) : False := by
  obtain ⟨y, hy⟩ := hd
  refine hc.2 ⟨y, ?_⟩
  rcases h with h | h
  · exact h.trans hy
  · exact h.trans (homotopic_rev hy)

namespace Web
variable {Δ : Type} {S : Surface} (W : Web Δ S)

lemma loop_crn (d : Δ) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : W.loop d t = W.crn d t := by
  rcases le_total t 0 with h | h
  · rw [W.crn_nonpos d h, show t = (1 + t) - 1 by ring, W.loop_neg d ⟨by linarith [ht.1], by linarith⟩,
      ← W.opp_nxt_eq, W.edge_opp _ _ ⟨by linarith [ht.1], by linarith⟩]
    congr 1; ring
  · rw [W.crn_nonneg d h, W.loop_zero d ⟨h, ht.2⟩]

lemma len_eq_two {d : Δ} (h : W.step (W.step d) = d) (hne : W.step d ≠ d) : W.len d = 2 :=
  minimalPeriod_eq_prime (p := 2) h hne

lemma two_le_len {d : Δ} (hne : W.step d ≠ d) : (2 : ℝ) ≤ W.len d := by
  have := W.finite
  have h1 := mper_pos W.step d
  have h2 : W.len d ≠ 1 := fun e => hne (minimalPeriod_eq_one_iff_isFixedPt.1 e)
  have : 2 ≤ W.len d := by unfold len at *; omega
  exact_mod_cast this

variable (hF : Fills W.K)
include hF

omit hF in
lemma bpt_add_len (d : Δ) (u : ℝ) : W.bpt d (u + W.len d) = W.bpt d u := by
  rw [bpt, bpt, add_div, div_self (W.len_pos d).ne', circ_add_one]

/-- Cutting a chord out of a track lowers the number of crossings. -/
lemma cut_fewer (d : Δ) {c c' : Loop S} {N : ℕ} {γ γ₁ : Per S N} (T : Track c c' N γ)
    (hc : Injective c) (hc' : Injective c') (hfin : crossings c c' ≠ ⊤)
    (hsub : range c' ⊆ W.K) {a b o : ℝ} (hab : a < b) (hb : b < a + N) (hl : b - a < W.len d)
    (hγ : ∀ x ∈ Icc a b, W.loop d (x + o) = γ₁ x) (h₁ : γ.loop.Homotopic γ₁.loop)
    (hs : ∀ q, splice N a b γ₁ q = splice N a b γ q) (ha : γ₁ a ∉ range c')
    (hb' : γ₁ b ∉ range c') {k₀ : ℤ} (hk : (k₀ : ℝ) ∈ Icc a b) (hk₀ : γ k₀ ∈ range c') :
    intersectionNumber c c' < crossings c c' := by
  obtain ⟨γ', q, e, hh, qa, qb, hq⟩ := W.cut_chord hF d hab hb hl γ₁ hγ
  refine T.fewer hc hc' hfin hab hb (e.trans (hs q)) (h₁.trans hh) (fun x hx => ?_) hk hk₀
  rcases hx.1.eq_or_lt with rfl | h0
  · rwa [qa]
  rcases hx.2.eq_or_lt with rfl | h1
  · rwa [qb]
  exact fun h => hq x ⟨h0, h1⟩ (hsub h)

/-- A corner between two consecutive pieces of a track can be cut. -/
lemma corner_fewer (d : Δ) {c c' : Loop S} {N : ℕ} {γ : Per S N} (T : Track c c' N γ)
    (hc : Injective c) (hc' : Injective c') (hfin : crossings c c' ≠ ⊤)
    (hsub : range c' ⊆ W.K) (hγ : ∀ x ∈ Icc (-(1 / 4) : ℝ) (1 / 4), W.crn d x = γ x)
    (hk₀ : γ 0 ∈ range c') : intersectionNumber c c' < crossings c c' := by
  have hN : (1 : ℝ) ≤ N := Nat.one_le_cast.2 T.pos
  have := W.one_le_len d
  refine W.cut_fewer hF d T hc hc' hfin hsub (a := -(1 / 4)) (b := 1 / 4) (o := 0) (by norm_num)
    (by linarith) (by linarith) (fun x hx => ?_) (.refl _) (fun _ => rfl)
    (fun h => ?_) (fun h => ?_) (k₀ := 0) (by norm_num) (by simpa using hk₀)
  · rw [add_zero, W.loop_crn d ⟨by linarith [hx.1], by linarith [hx.2]⟩, hγ x hx]
  · obtain ⟨l, hl⟩ := T.cross _ h
    exact not_int_of_mem (-1) (by norm_num) l hl
  · obtain ⟨l, hl⟩ := T.cross _ h
    exact not_int_of_mem 0 (by norm_num) l hl

/-- Pushing a track across a bigon and cutting the two corners beyond it. -/
lemma bigon_fewer (d : Δ) {c c' : Loop S} {N : ℕ} {γ : Per S N} (T : Track c c' N γ)
    (hc : Injective c) (hc' : Injective c') (hfin : crossings c c' ≠ ⊤)
    (hsub : range c' ⊆ W.K) (hN : (2 : ℝ) ≤ N) (hbi : W.step (W.step d) = d)
    (hne : W.step d ≠ d)
    (hf : (2 : ℝ) ≤ W.len (W.opp (W.step d)))
    (h0 : ∀ x ∈ Icc (-(1 / 4) : ℝ) 0, W.crn (W.opp (W.step d)) x = γ x)
    (h1 : ∀ x ∈ Icc (0 : ℝ) 1, W.edge d x = γ x)
    (h2 : ∀ x ∈ Icc (0 : ℝ) (1 / 4), W.edge (W.step (W.opp (W.step d))) x = γ (1 + x))
    (hk₀ : γ 0 ∈ range c') : intersectionNumber c c' < crossings c c' := by
  set f := W.opp (W.step d) with hfdef
  have hlen : (W.len d : ℝ) = 2 := by rw [W.len_eq_two hbi hne]; norm_num
  have H := W.phom_cell hF d (a := 0) (b := 1) (p := W.bpt d) (q := fun x => W.bpt d (2 - x))
    (W.continuous_bpt d) ((W.continuous_bpt d).comp (by fun_prop))
    (fun x => (W.norm_bpt d _).le) (fun x => (W.norm_bpt d _).le)
    (by rw [sub_zero, ← W.bpt_add_len d 0, hlen, zero_add]) (by norm_num)
  have H' := H.congr (q' := W.edge f) zero_le_one
    (fun x hx => by rw [W.cell_bpt, W.loop_zero d hx, h1 x hx]) fun x hx => by
      rw [W.cell_bpt, show 2 - x = 1 + (1 - x) by ring, W.loop_one d (one_sub_mem hx), hfdef,
        W.edge_opp _ _ hx]
  have hb1 : (1 : ℝ) < 0 + N := by linarith
  have hN0 : (0 : ℝ) < N := by linarith
  obtain ⟨γ₁, e₁, hh⟩ := H'.cut one_pos hb1 γ
  have out : ∀ x, (x ∈ Ico (-(1 / 4) : ℝ) 0 ∨ x ∈ Ioc (1 : ℝ) (5 / 4)) → γ₁ x = γ x := by
    rintro x (hx | hx)
    · have e : x = (x + N) + ((-1 : ℤ) : ℝ) * N := by push_cast; ring
      rw [e, γ₁.per.int_mul, γ.per.int_mul, e₁]
      exact splice_out hN0 zero_le_one ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · rw [e₁]; exact splice_out hN0 zero_le_one ⟨hx.1, by linarith [hx.2]⟩
  refine W.cut_fewer hF f T hc hc' hfin hsub (a := -(1 / 4)) (b := 5 / 4) (o := 0) (by norm_num)
    (by linarith) (by linarith) (fun x hx => ?_) hh
    (fun q => by rw [e₁]; exact splice_splice (by norm_num) (by norm_num) zero_le_one (by linarith))
    (fun h => ?_) (fun h => ?_) (k₀ := 0) (by norm_num) (by simpa using hk₀)
  · rw [add_zero]
    rcases lt_or_ge x 0 with hx0 | hx0
    · rw [out x (.inl ⟨hx.1, hx0⟩), W.loop_crn f ⟨by linarith [hx.1], by linarith⟩,
        h0 x ⟨hx.1, hx0.le⟩]
    rcases le_or_gt x 1 with hx1 | hx1
    · rw [W.loop_zero f ⟨hx0, hx1⟩, e₁, splice_in hN0 hb1 ⟨hx0, hx1⟩]
    · rw [out x (.inr ⟨hx1, hx.2⟩), show x = 1 + (x - 1) by ring,
        W.loop_one f ⟨by linarith, by linarith [hx.2]⟩, h2 _ ⟨by linarith, by linarith [hx.2]⟩]
  · rw [out _ (.inl (by norm_num))] at h
    obtain ⟨l, hl⟩ := T.cross _ h
    exact not_int_of_mem (-1) (by norm_num) l hl
  · rw [out _ (.inr (by norm_num))] at h
    obtain ⟨l, hl⟩ := T.cross _ h
    exact not_int_of_mem 1 (by norm_num) l hl

end Web

end
end Fried.Invariance
