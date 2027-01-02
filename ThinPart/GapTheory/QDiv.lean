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

public import ThinPart.GapTheory.QDivL
public import ThinPart.Quaternion.Embed.Global

@[expose] public section

set_option linter.all false

/-!
# The supply of labels in a quaternion division algebra
-/

set_option linter.all false
set_option linter.style.openClassical false

namespace GapTheory

open NumberField Module Finset GapTheory.QF
open GapTheory.QF.Algebra (Q Bd bd_iff nadd_le_of nsub_le_of emb Splits norm_eq_of_sub_lt
  exists_sqrt_of_near_one norm_eq_one_of_sq norm_two_le norm_four_le finite_norm_ne_one
  splits_of_units Om)
open GapTheory.QF.Approx (Ctx nv nv_pos crt Itg itg_of_isIntegral itg_coe)
open GapTheory.QF.Approx.Ctx (At InO finite_not_at)
open scoped Classical

noncomputable section

/-- The modulus of the progression of norms. -/
def dmod {F : Type} [CommRing F] (a b : F) : F := 8 * a ^ 2 * b

section Loc

variable {F : Type} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [CharZero F]
  {a b : F}

theorem eq_one_mul' {x y : ℝ} (hx : x ≤ 1) (hy : y ≤ 1) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (h : x * y = 1) : x = 1 ∧ y = 1 :=
  ⟨le_antisymm hx (h ▸ mul_le_of_le_one_right hx0 hy),
    le_antisymm hy (h ▸ mul_le_of_le_one_left hy0 hx)⟩

theorem eq_one_nmul {x y : F} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (h : ‖x * y‖ = 1) :
    ‖x‖ = 1 ∧ ‖y‖ = 1 :=
  eq_one_mul' hx hy (norm_nonneg _) (norm_nonneg _) (norm_mul x y ▸ h)

theorem good_of_norm (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (h : ‖8 * a * b‖ = 1) :
    ‖(2 : F)‖ = 1 ∧ ‖a‖ = 1 ∧ ‖b‖ = 1 := by
  rw [show (8 : F) * a * b = 2 * (2 * 2) * a * b by ring] at h
  obtain ⟨h1, h2⟩ := eq_one_nmul (m1' (m1' norm_two_le (m1' norm_two_le norm_two_le)) ha) hb h
  obtain ⟨h3, h4⟩ := eq_one_nmul (m1' norm_two_le (m1' norm_two_le norm_two_le)) ha h1
  exact ⟨(eq_one_nmul norm_two_le (m1' norm_two_le norm_two_le) h3).1, h4, h2⟩

theorem norm_bad_lt (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (h : ‖8 * a * b‖ ≠ 1) :
    ‖8 * a * b‖ < ‖(4 : F)‖ := by
  have h1 : ‖8 * a * b‖ = ‖(4 : F)‖ * ‖2 * a * b‖ := by
    rw [← norm_mul]; congr 1; ring
  have h2 : ‖2 * a * b‖ ≤ 1 := m1' (m1' norm_two_le ha) hb
  have h4 : 0 < ‖(4 : F)‖ := norm_pos_iff.2 (by norm_num)
  rcases h2.lt_or_eq with h2 | h2
  · exact h1.trans_lt (mul_lt_of_lt_one_right h4 h2)
  · have h5 := (eq_one_nmul (m1' norm_two_le ha) hb h2).1
    have h6 := (eq_one_nmul norm_two_le ha h5).1
    rw [h1, h2, show (4 : F) = 2 * 2 by norm_num, norm_mul, h6] at h
    simp at h

/-- The local target for the real part. -/
def tgt (a : F) : F := if ‖a‖ < 1 then 1 else 0

theorem tgt_le (a : F) : ‖tgt a‖ ≤ 1 := by unfold tgt; split_ifs <;> simp

theorem norm_sub_sq {s : F} (ha : ‖a‖ ≤ 1) (hs : ‖s - tgt a‖ ≤ 1 / 2) : ‖s ^ 2 - a‖ = 1 := by
  unfold tgt at hs
  split_ifs at hs with h
  · have h1 : ‖s‖ = 1 := by
      have := norm_eq_of_sub_lt (x := s) (y := 1) (by rw [norm_one]; linarith)
      rwa [norm_one] at this
    have h2 : ‖s ^ 2‖ = 1 := by rw [norm_pow, h1, one_pow]
    rw [← h2]
    exact norm_eq_of_sub_lt (by rw [sub_sub_cancel_left, norm_neg, h2]; exact h)
  · have h1 : ‖a‖ = 1 := le_antisymm ha (not_lt.1 h)
    rw [sub_zero] at hs
    rw [← h1, ← norm_neg a]
    refine norm_eq_of_sub_lt ?_
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg, h1, norm_pow]
    nlinarith [norm_nonneg s]

/-- Local data at a bad place. -/
theorem bad_loc (ha0 : a ≠ 0) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (h : ‖8 * a * b‖ ≠ 1) {s t : F}
    (hs : ‖s - tgt a‖ ≤ 1 / 2) (ht : ‖t‖ ≤ 1) :
    ‖s ^ 2 - a + dmod a b * t‖ = 1 ∧ ∃ μ : F, ‖μ‖ = 1 ∧ a * μ ^ 2 = a - dmod a b * t := by
  have hlt := norm_bad_lt ha hb h
  have hlt' : ‖8 * a * b * t‖ < ‖(4 : F)‖ := by
    rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) ht).trans_lt hlt
  constructor
  · have h1 := norm_sub_sq ha hs
    rw [← h1]
    refine norm_eq_of_sub_lt ?_
    rw [add_sub_cancel_left, h1, show dmod a b * t = a * (8 * a * b * t) by unfold dmod; ring,
      norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans_lt (hlt'.trans_le norm_four_le)
  · have hd : ‖(1 - 8 * a * b * t) - 1‖ < ‖(4 : F)‖ := by
      rwa [sub_sub_cancel_left, norm_neg]
    obtain ⟨μ, hμ⟩ := exists_sqrt_of_near_one hd
    have h1 : ‖μ‖ = 1 := norm_eq_one_of_sq (by
      rw [hμ, ← norm_one (α := F)]
      exact norm_eq_of_sub_lt (by rw [norm_one]; exact hd.trans_le norm_four_le))
    exact ⟨μ, h1, by rw [hμ, dmod]; ring⟩

theorem not_isSquare_bad {f μ : F} (ha0 : a ≠ 0) (h : ¬ Splits a b) (hμ1 : ‖μ‖ = 1)
    (hμ : a * μ ^ 2 = f) : ¬ IsSquare f := by
  rintro ⟨c, rfl⟩
  have hμ0 : μ ≠ 0 := norm_pos_iff.1 (by rw [hμ1]; exact one_pos)
  exact h (QF.Algebra.splits_of_sq_left ha0 (c := c / μ) (by
    rw [div_pow, div_eq_iff (pow_ne_zero _ hμ0), hμ, sq]))

end Loc

variable {K : Type} [Field K] [NumberField K] {X : Ctx K}

theorem dmod_ne : dmod X.a X.b ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ X.a_ne)) X.b_ne

theorem emb_dmod (v : Place K) (a b : K) : emb v (dmod a b) = dmod (emb v a) (emb v b) := by
  simp [dmod, map_ofNat]

/-- The bad places. -/
def badP (X : Ctx K) : Finset (Place K) :=
  (finite_norm_ne_one (x := 8 * X.a * X.b)
    (mul_ne_zero (mul_ne_zero (by norm_num) X.a_ne) X.b_ne)).toFinset

theorem mem_badP {v : Place K} : v ∈ badP X ↔ ‖8 * emb v X.a * emb v X.b‖ ≠ 1 := by
  simp [badP, map_ofNat]

theorem good_of_notMem {v : Place K} (h : v ∉ badP X) :
    ‖(2 : Kv v)‖ = 1 ∧ ‖emb v X.a‖ = 1 ∧ ‖emb v X.b‖ = 1 :=
  good_of_norm (X.ia v) (X.ib v) (not_not.1 (mt mem_badP.2 h))

theorem splits_of_notMem {v : Place K} (h : v ∉ badP X) : Splits (emb v X.a) (emb v X.b) :=
  have g := good_of_notMem h; splits_of_units g.1 g.2.1 g.2.2

/-- For large `T`, norms in the shell exceed `c` at every real place. -/
theorem exists_real_lt {l : K} (hl : l ≠ 0) (c : K) : ∃ T₀ : ℕ, ∀ (T : ℕ) (ν : K), T₀ ≤ T →
    Shell l T ν → ∀ (w : InfinitePlace K) (hw : w.IsReal),
      InfinitePlace.embedding_of_isReal hw c < InfinitePlace.embedding_of_isReal hw ν := by
  obtain ⟨T₀, hT₀⟩ := exists_nat_ge (2 * hs (c / l ^ 2) + 1)
  refine ⟨T₀, fun T ν hT hν w hw => ?_⟩
  set σ := InfinitePlace.embedding_of_isReal hw
  have habs : ∀ x, w x = |σ x| := fun x => by
    rw [← InfinitePlace.norm_embedding_of_isReal hw, Real.norm_eq_abs]
  have h1 := (le_hs w _).trans hν
  have h2 := le_hs w (c / l ^ 2)
  have h0 := hs_nonneg (c / l ^ 2)
  have hT' : (T₀ : ℝ) ≤ T := by exact_mod_cast hT
  rw [habs] at h1 h2
  simp only [map_sub, map_div₀, map_pow, map_natCast] at h1 h2
  have hl2 : 0 < σ l ^ 2 := by
    have : σ l ≠ 0 := (map_ne_zero σ).2 hl
    positivity
  rw [← div_lt_div_iff_of_pos_right hl2]
  have h3 := (abs_le.1 h1).1
  have h4 := le_abs_self (σ c / σ l ^ 2)
  have h5 : (T : ℝ) ≤ (T : ℝ) ^ 2 := by nlinarith
  linarith

theorem not_isSquare_of (X : Ctx K) {f : K}
    (hfin : ∀ v : Place K, ¬ Splits (emb v X.a) (emb v X.b) → ¬ IsSquare (emb v f))
    (hinf : ∀ (w : InfinitePlace K) (hw : w.IsReal), Om X.a X.b w →
      InfinitePlace.embedding_of_isReal hw f < 0) : ¬ IsSquare f := by
  rintro ⟨c, hc⟩
  obtain ⟨x, y, hxy⟩ : QF.Embed.IsNorm X.a X.b := by
    refine QF.Embed.isNorm_of_forall_lnm X.a_ne X.b_ne ?_
    rintro (v | w)
    · refine QF.Embed.mem_lnmF.2 ?_
      by_contra hn
      exact hfin v (fun ⟨x, y, e⟩ => hn ⟨x, y, e.symm⟩) ⟨emb v c, by rw [hc, map_mul]⟩
    · refine QF.Embed.mem_lnmI.2 ?_
      by_contra hn
      rw [not_or] at hn
      have hw := QF.Embed.isReal_of_not_splitInf hn.1
      have := hinf w hw ⟨hw, QF.Embed.neg_of_not_splitInf hw X.a_ne hn.1,
        QF.Embed.neg_of_not_splitInf hw X.b_ne hn.2⟩
      rw [hc, map_mul] at this
      exact absurd this (not_lt.2 (mul_self_nonneg _))
  exact X.div ⟨x, y, 1, 0⟩ (fun e => one_ne_zero (congrArg (·.imJ) e)) (by
    simp only [nrd]; linear_combination -hxy)

theorem lfam_bad {F : Type} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [CharZero F] {a b s μ ν : F}
    (hν : ‖ν‖ = 1) (hs : ‖s‖ ≤ 1) (hμ1 : ‖μ‖ ≤ 1) (hμ : a * μ ^ 2 = s ^ 2 - ν) :
    LFam ν fun _ => (⟨s, μ, 0, 0⟩ : Q F a b) :=
  lfam_const hν (bd_iff.2 ⟨hs, hμ1, by simp, by simp⟩) (by simp only [nrd]; linear_combination -hμ)

theorem mem_badP_of {v : Place K} (h : ¬ Splits (emb v X.a) (emb v X.b)) : v ∈ badP X :=
  by_contra fun h' => h (splits_of_notMem h')

/-- The labels of one norm. -/
theorem exists_cosets_div (hS : (X.sys ∅).Strong) {s ν : K} (hs : Itg s) (hνI : Itg ν)
    (hν0 : ν ≠ 0)
    (hbad : ∀ v ∈ badP X, nv v ν = 1 ∧ ∃ μ : Kv v, ‖μ‖ = 1 ∧
      emb v X.a * μ ^ 2 = emb v (s ^ 2 - ν))
    (hinf : ∀ (w : InfinitePlace K) (hw : w.IsReal),
      InfinitePlace.embedding_of_isReal hw (s ^ 2 - ν) < 0) :
    ∃ G : Finset X.D, nrm ν ≤ G.card ∧ (∀ x ∈ G, InO x ∧ nrd x = ν) ∧ Sep G := by
  have hfin : ∀ v : Place K, ¬ Splits (emb v X.a) (emb v X.b) →
      ¬ IsSquare (emb v (s ^ 2 - ν)) := fun v hv => by
    obtain ⟨μ, hμ1, hμ⟩ := (hbad v (mem_badP_of hv)).2
    exact not_isSquare_bad ((map_ne_zero _).2 X.a_ne) hv hμ1 hμ
  obtain ⟨x1, x2, x3, hx⟩ := QF.Embed.rep_of_forall_place X.a_ne X.b_ne
    (not_isSquare_of X hfin fun w hw _ => hinf w hw)
    (fun v hv => hfin v fun ⟨x, y, e⟩ => hv ⟨x, y, e.symm⟩) fun w hw _ _ => hinf w hw
  obtain ⟨y, hy⟩ : ∃ y : X.D, nrd y = ν :=
    ⟨⟨s, x1, x2, x3⟩, by simp only [nrd]; linear_combination -hx⟩
  obtain ⟨V, hV⟩ : ∃ V : Finset (Place K), ∀ v ∉ V, At v 1 y ∧ nv v ν = 1 :=
    ⟨(finite_norm_ne_one hν0).toFinset ∪ (finite_not_at y).toFinset, fun v hv => by
      simp only [mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_or, not_not] at hv
      exact ⟨hv.2, hv.1⟩⟩
  have hτ : ∀ v, ∃ τ : Kv v → X.Dv v, LFam (emb v ν) τ := fun v => by
    by_cases hv : v ∈ badP X
    · obtain ⟨h1, μ, hμ1, hμ⟩ := hbad v hv
      rw [map_sub, map_pow] at hμ
      exact ⟨_, lfam_bad h1 (hs v) hμ1.le hμ⟩
    · have g := good_of_notMem hv
      exact exists_lfam g.1 g.2.1 g.2.2 (splits_of_notMem hv) (hνI v) ((map_ne_zero _).2 hν0)
  choose τ hτ using hτ
  exact exists_cosets hS V hνI hν0 hy hV τ fun v _ => hτ v

theorem bad_at {s t ν : K} (hs : ∀ v ∈ badP X, ‖emb v s - tgt (emb v X.a)‖ ≤ 1 / 2)
    (ht : Itg t) (hν : s ^ 2 - X.a + dmod X.a X.b * t = ν) (v : Place K) (hv : v ∈ badP X) :
    nv v ν = 1 ∧ ∃ μ : Kv v, ‖μ‖ = 1 ∧ emb v X.a * μ ^ 2 = emb v (s ^ 2 - ν) := by
  have := bad_loc ((map_ne_zero _).2 X.a_ne) (X.ia v) (X.ib v) (mem_badP.1 hv) (hs v hv) (ht v)
  rw [show s ^ 2 - ν = X.a - dmod X.a X.b * t by rw [← hν]; ring, ← hν]
  simpa only [nv, map_add, map_sub, map_mul, map_pow, emb_dmod] using this

/-- **The supply in the division case.** -/
theorem supply_div' {w : InfinitePlace K} (hw : ¬ Om X.a X.b w) {l : K} (hl : l ≠ 0) :
    Supply X.a X.b l (supE l 1 (dmod X.a X.b) 1) := by
  have hS := Ctx.strong (gamInf_div hw)
  obtain ⟨s, hs⟩ := crt (badP X) (fun v => tgt (emb v X.a)) (fun v _ => tgt_le _)
    (half_pos one_pos)
  have ia := X.ia.isIntegral
  have ib := X.ib.isIntegral
  have si : IsIntegral ℤ (s : K) := s.2
  obtain ⟨T₀, hT₀⟩ := exists_red_div (X := X) hl
  obtain ⟨T₁, hT₁⟩ := exists_real_lt hl ((s : K) ^ 2)
  refine supply_of' hl one_ne_zero (ν₀ := (s : K) ^ 2 - X.a) ((si.pow 2).sub ia)
    (((intOfNat 8).mul (ia.pow 2)).mul ib) dmod_ne one_pos le_rfl (max T₀ T₁)
    fun T hT hT0 F hF => ⟨F, subset_rfl, by simp, fun ν hνF => ?_⟩
  obtain ⟨hνi, hν, t, ht, hνd⟩ := hF ν hνF
  rw [div_one] at hν
  obtain ⟨G, hG1, hG2, hG3⟩ := exists_cosets_div hS (itg_coe s) (itg_of_isIntegral hνi)
    (hν.ne hT0) (bad_at hs (itg_of_isIntegral ht) hνd.symm) fun w hw => by
      rw [map_sub, sub_neg]; exact hT₁ T ν (le_of_max_le_right hT) hν w hw
  refine ⟨G, by rwa [one_mul], fun x hx => ?_, hG3⟩
  obtain ⟨h1, h2⟩ := hG2 x hx
  have h3 : Shell l T (nrd x) := by rw [h2]; exact hν
  exact ⟨⟨oq_of_inO h1, h3, hT₀ T x (le_of_max_le_left hT) hT0 h3⟩, by rw [h2, one_pow, one_mul]⟩

end

end GapTheory
