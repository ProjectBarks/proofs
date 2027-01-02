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

public import SuperApproximation.SumProduct.Param
public import SuperApproximation.SumProduct.Descent

@[expose] public section

set_option linter.all false

namespace SumProduct

open Finset
set_option linter.style.openClassical false
open scoped Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section


open Real (exp log)

/-! # From cardinality to a progression -/

/-- The weight of a place. -/
def wgt (P : Pl) (u : ℕ) : ℝ := u * log P.p

theorem wgt_nonneg (P : Pl) (u : ℕ) : 0 ≤ wgt P u :=
  mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)

theorem mul_lp (P : Pl) (n u : ℕ) : ((P.e * (n * u) : ℕ) : ℝ) * P.lp = n * wgt P u := by
  rw [wgt]; push_cast; rw [← P.e_mul_lp]; ring

/-- The conclusion over places. -/
def OutC {ι Ω : Type} (P : ι → Pl) (u : ι → ℕ) (x : Ω → ∀ i, (P i).L) (deg sz Lw C₁ : ℕ)
    (w₀ : ℝ) : Prop :=
  ∃ (J : Finset ι) (t : ∀ i, (P i).L) (s : ι → ℕ), w₀ ≤ ∑ i ∈ J, wgt (P i) (u i) ∧
    (∀ i ∈ J, (P i).V.D ((P i).e * s i : ℕ) (t i) ∧ ¬ (P i).V.D ((P i).e * (s i + 1) : ℕ) (t i) ∧
      s i + Lw * u i ≤ C₁ * u i) ∧
    ∀ z : ℤ, ∃ w, Ex (Set.range x) deg sz w ∧
      ∀ i ∈ J, (P i).V.D ((P i).e * (s i + Lw * u i) : ℕ) ((z : (P i).L) * t i - w i)

/-- Rounding the depth down to a multiple of `e`. -/
theorem round_depth {e u Lw C₁ : ℕ} (he : 0 < e) {v : ℤ} (hv : 0 ≤ v)
    (hb : v + (e * (Lw * u) : ℕ) ≤ (e * (C₁ * u) : ℕ)) :
    ∃ s : ℕ, ((e * s : ℕ) : ℤ) ≤ v ∧ v + 1 ≤ (e * (s + 1) : ℕ) ∧
      ((e * (s + Lw * u) : ℕ) : ℤ) ≤ v + (e * (Lw * u) : ℕ) ∧ s + Lw * u ≤ C₁ * u := by
  obtain ⟨v, rfl⟩ := Int.eq_ofNat_of_zero_le hv
  have h1 := Nat.mul_div_le v e
  have h2 := Nat.lt_mul_div_succ v he
  have h3 : e * (v / e + Lw * u) ≤ v + e * (Lw * u) := by rw [mul_add]; omega
  refine ⟨v / e, by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3, ?_⟩
  exact Nat.le_of_mul_le_mul_left (h3.trans (by exact_mod_cast hb)) he

theorem reassoc' {L : Type} [Field L] {V : VF L} {b b' b'' : ℤ} {z c t w e : L}
    (hc : V.D b c) (h : V.D b' (z * t - w)) (he : e = c * w) (hb : b'' ≤ b + b') :
    V.D b'' (z * (c * t) - e) := by
  rw [he, show z * (c * t) - c * w = c * (z * t - w) by ring]
  exact V.mul' hc h hb

section
variable {ι Ω : Type} [Fintype ι] [Fintype Ω] {P : ι → Pl} {u : ι → ℕ} {x : Ω → ∀ i, (P i).L}
  {a : ι → ℕ} {ω₀ : Ω} {T : Finset Ω} {I : Finset ι}

theorem outC_of_concl (hT : ∀ ω ∈ T, ∀ i, (P i).V.D (a i) (x ω i - x ω₀ i))
    {deg sz Lw B M C₁ : ℕ} {w₀ : ℝ} (ha : ∀ i ∈ I, a i ≤ (P i).e * (M * u i))
    (hC : deg * M + B ≤ C₁)
    (h : (mkSys P u x a ω₀ T I hT).Concl deg sz Lw w₀ fun i => ((P i).e * (B * u i) : ℕ)) :
    OutC P u x deg sz Lw C₁ w₀ := by
  obtain ⟨J, τ, v, hJ, hv, hz⟩ := h
  have key : ∀ i ∈ J, ∃ s : ℕ, ((P i).e * s : ℕ) ≤ deg * a i + v i ∧
      deg * a i + v i + 1 ≤ ((P i).e * (s + 1) : ℕ) ∧
      (((P i).e * (s + Lw * u i) : ℕ) : ℤ) ≤ deg * a i + (v i + ((P i).e * (Lw * u i) : ℕ)) ∧
      s + Lw * u i ≤ C₁ * u i := fun i hi => by
    obtain ⟨h0, -, hb⟩ := hv i hi
    have hb' : v i + ((P i).e * (Lw * u i) : ℕ) ≤ ((P i).e * (B * u i) : ℕ) := hb
    have h1 : deg * a i + (P i).e * (B * u i) ≤ (P i).e * (C₁ * u i) := by
      calc _ ≤ deg * ((P i).e * (M * u i)) + (P i).e * (B * u i) := by
            gcongr; exact ha i i.2
        _ = (P i).e * ((deg * M + B) * u i) := by ring
        _ ≤ _ := by gcongr
    have h1' : (deg : ℤ) * a i + ((P i).e * (B * u i) : ℕ) ≤ ((P i).e * (C₁ * u i) : ℕ) := by
      exact_mod_cast h1
    obtain ⟨s, s1, s2, s3, s4⟩ := round_depth (u := u i) (Lw := Lw) (C₁ := C₁) (P i).e_pos (v := deg * a i + v i)
      (by positivity) (by linarith)
    exact ⟨s, s1, s2, by linarith, s4⟩
  choose! s hs using key
  have hex : ∀ i ∈ J, (P i).V.Ex (deg * a i + v i) (((P i).V.π ^ (a i : ℤ)) ^ deg * τ i) :=
    fun i hi => (P i).V.ex_mul ((P i).V.ex_pow ((P i).V.ex_zpow (a i)) deg) (hv i hi).2.1
  let t : ∀ i, (P i).L := fun i =>
    if h : i ∈ I then ((P i).V.π ^ (a i : ℤ)) ^ deg * τ ⟨i, h⟩ else 0
  have et : ∀ i : I, t i = ((P i).V.π ^ (a i : ℤ)) ^ deg * τ i := fun i => dite_eq_left i.2
  refine ⟨J.map (Function.Embedding.subtype _), t, ext0 s, ?_,
    forall_mem_map.2 fun i hi => ?_, fun z => ?_⟩
  · rw [sum_map]; exact hJ
  · 
    obtain ⟨s1, s2, -, s4⟩ := hs i hi
    simp only [Function.Embedding.coe_subtype, ext0_coe, et]
    exact ⟨(P i).V.mono (hex i hi).1 s1, fun h => (hex i hi).2 ((P i).V.mono h s2), s4⟩
  · obtain ⟨w, ⟨e, he, hew⟩, hw⟩ := hz z
    refine ⟨e, he, forall_mem_map.2 fun i hi => ?_⟩
    simp only [Function.Embedding.coe_subtype, ext0_coe, et]
    have : e i = ((P i).V.π ^ (a i : ℤ)) ^ deg * w i := hew i
    exact reassoc' ((P i).V.ex_pow ((P i).V.ex_zpow (a i)) deg).1 (hw i hi) this (hs i hi).2.2.1

end


/-- Representatives of the classes modulo `K`, one per class. -/
theorem exists_reps {ι Ω : Type} [Fintype ι] [Fintype Ω] (P : ι → Pl) (x : Ω → ∀ i, (P i).L)
    (hint : ∀ ω i, (P i).V.D 0 (x ω i)) (K : ι → ℕ) :
    ∃ T : Finset Ω, (∀ ω, ∃ ω' ∈ T, ∀ i, (P i).V.D (K i) (x ω i - x ω' i)) ∧
      ∀ ω ∈ T, ∀ ω' ∈ T, (∀ i, (P i).V.D (K i) (x ω i - x ω' i)) → ω = ω' := by
  let f : Ω → ∀ i, (P i).V.Q 0 (K i) := fun ω i => VF.red 0 _ (x ω i)
  have hf : ∀ ω ω', f ω = f ω' ↔ ∀ i, (P i).V.D (K i) (x ω i - x ω' i) := fun ω ω' =>
    funext_iff.trans (forall_congr' fun i => VF.red_eq_iff (hint ω i) (hint ω' i))
  obtain ⟨T, -, hT, himg⟩ := exists_subset_injOn_image_eq_of_surjOn (f := f)
    (s := (univ : Finset Ω)) (t := univ.image f) (by simp [Set.SurjOn])
  refine ⟨T, fun ω => ?_, fun ω h ω' h' e => hT h h' ((hf _ _).2 e)⟩
  have : f ω ∈ T.image f := himg ▸ mem_image_of_mem f (mem_univ ω)
  obtain ⟨ω', h, e⟩ := mem_image.1 this
  exact ⟨ω', h, (hf _ _).1 e.symm⟩


/-- The heaviest class. -/
theorem exists_class {ι : Type} (I : Finset ι) (w : ι → ℝ) (d : ι → ℕ) (D : ℕ)
    (hd : ∀ i, d i ≤ D) :
    ∃ d₀ ≤ D, ∃ I' ⊆ I, (∀ i ∈ I', d i = d₀) ∧ ∑ i ∈ I, w i ≤ (D + 1) * ∑ i ∈ I', w i := by
  obtain ⟨d₀, h0, hmax⟩ := exists_max_image (range (D + 1))
    (fun d₀ => ∑ i ∈ I with d i = d₀, w i) ⟨0, by simp⟩
  refine ⟨d₀, Nat.lt_succ_iff.1 (mem_range.1 h0), _, filter_subset _ _,
    fun i hi => (mem_filter.1 hi).2, ?_⟩
  rw [← sum_fiberwise_of_maps_to (g := d) (t := range (D + 1)) fun i _ =>
    mem_range.2 (Nat.lt_succ_of_le (hd i))]
  simpa using sum_le_sum hmax

/-- The number of distinct points in a box. -/
theorem card_box_le {ι Ω : Type} [Fintype ι] (P : ι → Pl) (x : Ω → ∀ i, (P i).L)
    (K a : ι → ℕ) (ha : ∀ i, a i ≤ K i) (b : ∀ i, (P i).L) (T : Finset Ω)
    (hT : ∀ ω ∈ T, ∀ i, (P i).V.D (a i) (x ω i - b i))
    (hinj : ∀ ω ∈ T, ∀ ω' ∈ T, (∀ i, (P i).V.D (K i) (x ω i - x ω' i)) → ω = ω') :
    (#T : ℝ) ≤ exp (∑ i, (P i).d * (((K i - a i : ℕ) : ℝ) * (P i).lp)) := by
  let f : Ω → ∀ i, (P i).V.Q 0 ((K i - a i : ℕ)) := fun ω i =>
    (P i).V.emb (a i) _ (x ω i - b i)
  have h : #T ≤ Fintype.card (∀ i, (P i).V.Q 0 ((K i - a i : ℕ))) := by
    refine card_le_card_of_injOn f (fun _ _ => mem_univ _) fun ω h ω' h' e => hinj ω h ω' h'
      fun i => ?_
    have := (VF.emb_eq_iff (hT ω h i) (hT ω' h' i)).1 (congrFun e i)
    rw [sub_sub_sub_cancel_right, ← Nat.cast_add, Nat.add_sub_cancel' (ha i)] at this
    exact this
  refine (Nat.cast_le.2 h).trans (le_of_eq ?_)
  rw [Fintype.card_pi, Nat.cast_prod, Real.exp_sum]
  exact prod_congr rfl fun i _ => by rw [(P i).card_Q, Nat.cast_pow, (P i).q_pow_eq]

/-- Places with enough room carry a definite weight. -/
theorem exists_room {ι : Type} [Fintype ι] (P : ι → Pl) (u : ι → ℕ) (a : ι → ℕ) {M kk D : ℕ}
    (hD : ∀ i, (P i).d ≤ D) (ha : ∀ i, a i ≤ (P i).e * (kk * u i)) {r : ℝ}
    (hr : r ≤ ∑ i, (P i).d * ((((P i).e * (kk * u i) - a i : ℕ) : ℝ) * (P i).lp)) :
    ∃ I : Finset ι, (∀ i ∈ I, a i + (P i).e * (M * u i) ≤ (P i).e * (kk * u i)) ∧
      r ≤ D * (M * ∑ i, wgt (P i) (u i) + kk * ∑ i ∈ I, wgt (P i) (u i)) := by
  refine ⟨(univ : Finset ι).filter fun i => a i + (P i).e * (M * u i) ≤ (P i).e * (kk * u i),
    fun i hi => (mem_filter.1 hi).2, hr.trans ?_⟩
  rw [mul_sum, mul_sum, sum_filter, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hlp := (P i).lp_pos.le
  have hdi : ((P i).d : ℝ) ≤ D := by exact_mod_cast hD i
  have h0 : 0 ≤ (((P i).e * (kk * u i) - a i : ℕ) : ℝ) * (P i).lp := by positivity
  refine mul_le_mul hdi ?_ h0 (Nat.cast_nonneg _)
  have hM := mul_nonneg (Nat.cast_nonneg (α := ℝ) M) (wgt_nonneg (P i) (u i))
  split_ifs with h
  · rw [← mul_lp (P i) kk]
    have : (((P i).e * (kk * u i) - a i : ℕ) : ℝ) * (P i).lp ≤
        ((P i).e * (kk * u i) : ℕ) * (P i).lp :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le _ _) hlp
    linarith
  · rw [← mul_lp (P i) M, add_zero]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show _ ≤ _ by omega)) hlp

theorem ln_le {ι : Type} [Fintype ι] (P : ι → Pl) (u : ι → ℕ) (a : ι → ℕ) {kk : ℕ}
    (ha : ∀ i, a i ≤ (P i).e * (kk * u i)) : ln P a ≤ kk * ∑ i, wgt (P i) (u i) := by
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_lp]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha i) (P i).lp_pos.le

theorem OutC.mono {ι Ω : Type} {P : ι → Pl} {u : ι → ℕ} {x : Ω → ∀ i, (P i).L}
    {deg sz sz' Lw C₁ : ℕ} {w₀ w₁ : ℝ} (h : OutC P u x deg sz Lw C₁ w₀) (hs : sz ≤ sz')
    (hw : w₁ ≤ w₀) : OutC P u x deg sz' Lw C₁ w₁ :=
  let ⟨J, t, s, h1, h2, h3⟩ := h
  ⟨J, t, s, hw.trans h1, h2, fun z => let ⟨w, e1, e2⟩ := h3 z; ⟨w, e1.le hs, e2⟩⟩

theorem coreM_pos (k s Lw : ℕ) : 0 < coreM k s Lw :=
  lt_of_lt_of_le (Sys.coreN_pos k s Lw) (Sys.coreN_le k s Lw)

theorem coreFrac_pos (k : ℕ) : 0 < coreFrac k := by unfold coreFrac; positivity

theorem frac_arith {δ D M kk W A B f : ℝ} (hkk : 0 < kk) (hD : 0 ≤ D) (hW : 0 ≤ W) (hf : 0 ≤ f)
    (hA : 0 ≤ A) (hDM : D * M ≤ δ / 4 * kk) (hr : δ / 2 * (kk * W) ≤ D * (M * W + kk * A))
    (hB : A ≤ (D + 1) * B) : f * (δ / (4 * (D + 1))) / (D + 1) * W ≤ f * B := by
  have h1 : δ / 4 * W ≤ (D + 1) * A := by
    refine le_of_mul_le_mul_left ?_ hkk
    nlinarith [mul_le_mul_of_nonneg_right hDM hW, mul_nonneg hkk.le hA]
  have h2 : δ / (4 * (D + 1)) / (D + 1) * W ≤ B := by
    have : δ / (4 * (D + 1)) / (D + 1) * W = δ / 4 * W / ((D + 1) * (D + 1)) := by
      field_simp
    rw [this, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hB (show (0 : ℝ) ≤ D + 1 by positivity)]
  calc _ = f * (δ / (4 * (D + 1)) / (D + 1) * W) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 hf

/-- **Sum-product over places.** -/
theorem outer (D : ℕ) {δ : ℝ} (hδ : 0 < δ) (Lw : ℕ) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ kk C₁ C₂ C₃ : ℕ, 0 < kk ∧ 0 < C₂ ∧
    ∀ {ι Ω : Type} [Fintype ι] [Fintype Ω] (P : ι → Pl) (u : ι → ℕ) (x : Ω → ∀ i, (P i).L),
      Function.Injective (fun i => (P i).p) → (∀ i, (P i).d ≤ D) → (∀ i, 1 ≤ u i) →
      (∀ ω i, (P i).V.D 0 (x ω i)) →
      (∀ B : Finset Ω, (∀ ω, ∃ ω' ∈ B, ∀ i, (P i).V.D ((P i).e * (kk * u i) : ℕ)
        (x ω i - x ω' i)) → exp (δ * kk * ∑ i, wgt (P i) (u i)) ≤ #B) →
      OutC P u x C₂ C₃ Lw C₁ (τ * ∑ i, wgt (P i) (u i)) := by
  obtain ⟨k, s, hk, hkβ, hs⟩ := exists_params D (β := δ / 2) (by positivity)
  set M := coreM k s Lw with hMdef
  have hM : 0 < M := coreM_pos k s Lw
  have hfr := coreFrac_pos k
  obtain ⟨c, hc⟩ := exists_nat_ge (4 * D / δ)
  have hc' : 4 * (D : ℝ) ≤ c * δ := (div_le_iff₀ hδ).1 hc
  set kk := (c + 1) * M with hkk
  have hkk0 : 0 < kk := Nat.mul_pos (by omega) hM
  refine ⟨coreFrac k * (δ / (4 * (D + 1))) / (D + 1), by positivity, kk,
    coreDeg k * kk + coreB k s Lw,
    coreDeg k, ∑ d ∈ range (D + 1), coreW k d, hkk0, by unfold coreDeg; omega, ?_⟩
  intro ι Ω _ _ P u x hp hD hu hint hB
  set W := ∑ i, wgt (P i) (u i) with hW
  have hW0 : 0 ≤ W := sum_nonneg fun i _ => wgt_nonneg _ _
  obtain ⟨T, hT₀, hinj⟩ := exists_reps P x hint fun i => (P i).e * (kk * u i)
  have hTX := hB T hT₀
  have hTne : T.Nonempty := card_pos.1 (by exact_mod_cast (Real.exp_pos _).trans_le hTX)
  obtain ⟨a, ω₀, haK, hω₀, hsize, hnc⟩ := exists_desc P x hint (δ / 2)
    (fun i => (P i).e * (kk * u i)) T hTne
  set T' := box P x T a (x ω₀) with hT'
  have hT : ∀ ω ∈ T', ∀ i, (P i).V.D (a i) (x ω i - x ω₀ i) := fun ω h => ((mem_box P x).1 h).2
  have hω₀' : ω₀ ∈ T' := (mem_box P x).2 ⟨hω₀, fun i => by simpa using (P i).V.zero _⟩
  have hsub : T' ⊆ T := fun ω h => ((mem_box P x).1 h).1
  have hcap := card_box_le P x _ a haK _ T' hT fun ω h ω' h' => hinj ω (hsub h) ω' (hsub h')
  have hln := ln_le P u a haK
  obtain ⟨I₀, hI₀, hroom⟩ := exists_room P u a (M := M) hD haK (r := δ / 2 * (kk * W)) (by
    rw [← Real.exp_le_exp]
    refine le_trans ?_ hcap
    refine le_of_mul_le_mul_left ?_ (Real.exp_pos (δ / 2 * ln P a))
    refine le_trans ?_ (hTX.trans hsize)
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left hln hδ.le])
  obtain ⟨d, hdD, I, hI, hd, hIw⟩ := exists_class I₀ (fun i => wgt (P i) (u i))
    (fun i => (P i).d) D hD
  have haI : ∀ i ∈ I, a i ≤ (P i).e * (kk * u i) := fun i _ => haK i
  have hnc' := nc_mkSys (u := u) (I := I) hT (β := δ / 2)
    (N := fun i => if i ∈ I then (P i).e * (M * u i) else 0) fun n b hn => hnc n b fun i => by
      have h1 := hn i
      have h2 : a i ≤ (P i).e * (kk * u i) := haK i
      show a i + n i ≤ (P i).e * (kk * u i)
      by_cases hi : i ∈ I
      · rw [ite_eq_left hi] at h1
        have := hI₀ i (hI hi)
        omega
      · rw [ite_eq_right hi] at h1; omega
  have : Nonempty T' := ⟨⟨ω₀, hω₀'⟩⟩
  have hcore := Sys.core (Sys.coreH (S := mkSys P u x a ω₀ T' I hT) (by positivity)
    (fun i => hd i i.2) hdD (fun i j h => Subtype.ext (hp h)) (fun i => hu i) hk hkβ hs
    fun n b hn => hnc' n b fun i => by
      simp only [i.2, ↓reduceIte]; exact hn i)
  refine (outC_of_concl hT haI le_rfl hcore).mono
    (single_le_sum (f := coreW k) (fun _ _ => Nat.zero_le _)
      (mem_range.2 (Nat.lt_succ_of_le hdD))) ?_
  have ew : (mkSys P u x a ω₀ T' I hT).wt univ = ∑ i ∈ I, wgt (P i) (u i) :=
    sum_coe_sort I fun i => wgt (P i) (u i)
  rw [ew]
  rw [← hW] at hroom
  exact frac_arith (by exact_mod_cast hkk0) (Nat.cast_nonneg _) hW0 hfr.le
    (sum_nonneg fun i _ => wgt_nonneg _ _) (by rw [hkk]; push_cast; nlinarith) hroom hIw

end

end SumProduct
