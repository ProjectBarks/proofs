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

-- Copied from an earlier Lean development on quaternion groups from the same proof search.

public import ThinPart.Quaternion.Squares.Rank

@[expose] public section

set_option linter.all false

/-!
# A good element in a fresh square class
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open scoped QuadraticAlgebra

namespace GapTheory.QF.Squares

open IsDedekindDomain NumberField InfinitePlace

variable {K : Type} [Field K] [NumberField K] {F : K} [Fact (¬ IsSquare F)] {S : Finset (Pl K)}

/-- The image of the good elements under the logarithmic map. -/
noncomputable def lamG (S : Finset (Pl K)) (F : K) [Fact (¬ IsSquare F)] :
    AddSubgroup (Idx S → ℝ) where
  carrier := {l | ∃ α : QE F, Good S (toQ α) ∧ lam S α = l}
  zero_mem' := ⟨1, good_one, lam_one⟩
  add_mem' := by
    rintro _ _ ⟨α, hα, rfl⟩ ⟨β, hβ, rfl⟩
    exact ⟨α * β, hα.mul hβ, lam_mul (α := α) (β := β) (fun e => ne_zero_of_nm hα.1 (e ▸ rfl))
      (fun e => ne_zero_of_nm hβ.1 (e ▸ rfl))⟩
  neg_mem' := by
    rintro _ ⟨α, hα, rfl⟩
    exact ⟨cjE α, hα.conj, lam_cj α⟩

theorem ne_zero_of_good {α : QE F} (h : Good S (toQ α)) : α ≠ 0 := by
  rintro rfl; exact h.1 nm_zero

theorem lam_mem {α : QE F} (h : Good S (toQ α)) : lam S α ∈ lamG S F := ⟨α, h, rfl⟩

/-! ### Discreteness -/

theorem quoE_cases {α β : QE F} (hα : α ≠ 0) (hβ : β ≠ 0) (h : trq (toQ α) = trq (toQ β)) :
    quoE β = quoE α ∨ quoE β = cjE (quoE α) := by
  have e1 := quoE_add α
  have e2 := quoE_add β
  rw [h, ← e2] at e1
  have : (quoE β - quoE α) * (quoE β - cjE (quoE α)) = 0 := by
    linear_combination (-quoE β) * e1 + quoE_mul_cj hα - quoE_mul_cj hβ
  simpa [sub_eq_zero] using this

/-- Elements with the same trace have finitely many images. -/
theorem finite_fiber (t : K) :
    {l | ∃ α : QE F, α ≠ 0 ∧ trq (toQ α) = t ∧ lam S α = l}.Finite := by
  by_cases h : ∃ α : QE F, α ≠ 0 ∧ trq (toQ α) = t
  · obtain ⟨α, hα, rfl⟩ := h
    refine ((Set.finite_singleton (-lam S α)).insert (lam S α)).subset ?_
    rintro _ ⟨β, hβ, e, rfl⟩
    rcases quoE_cases hα hβ e.symm with e' | e'
    · left; ext i; rw [lam_eq i hβ, e', lam_eq i hα]
    · right; ext i; rw [lam_eq i hβ, e', lv_cj_quoE i hα]; rfl
  · exact Set.finite_empty.subset fun _ ⟨α, hα, e, _⟩ => h ⟨α, hα, e⟩

theorem le_apply_of_wlog {W : InfinitePlace (QE F)} {x : QE F} (hx : x ≠ 0) {C : ℝ}
    (h : wlog W x ≤ C) : W x ≤ Real.exp |C| := by
  rw [← Real.log_le_iff_le_exp (pos_iff.2 hx)]
  have hm : (1 : ℝ) ≤ W.mult := by exact_mod_cast mult_pos
  rw [wlog] at h
  by_cases h0 : 0 ≤ Real.log (W x)
  · nlinarith [le_abs_self C]
  · linarith [abs_nonneg C]

theorem scE_mul (a b : K) : (scE (a * b) : QE F) = scE a * scE b := map_mul _ _ _
theorem scE_pow (a : K) (n : ℕ) : (scE (a ^ n) : QE F) = scE a ^ n := map_pow _ _ _

theorem exists_denom (S : Finset (Pl K)) (C : ℝ) : ∃ D : 𝓞 K, D ≠ 0 ∧
    ∀ p ∈ S, C ≤ ord (abv F p) (scE (up D) : QE F) := by
  classical
  choose π hπ hmem _ using fun p : Pl K => exists_supp p
  set d : 𝓞 K := ∏ p ∈ S, π p
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.2 fun p _ => hπ p
  refine ⟨d ^ ⌈C⌉₊, pow_ne_zero _ hd, fun p hp => ?_⟩
  have h1 : 0 < ord (abv F p) (scE (up d) : QE F) := by
    rw [← up_scO, ord_coe_pos _ (scO_ne_zero hd), abv_above p]
    exact Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem π hp) (hmem p)
  rw [up_pow, scE_pow, ord_pow]
  have h2 : (⌈C⌉₊ : ℤ) ≤ ⌈C⌉₊ * ord (abv F p) (scE (up d) : QE F) :=
    le_mul_of_one_le_right (by positivity) h1
  exact (Nat.le_ceil C).trans (by exact_mod_cast h2)

theorem finite_lamG (C : ℝ) : {l ∈ lamG S F | ∀ i, |l i| ≤ C}.Finite := by
  obtain ⟨D', hD', hDC⟩ := exists_denom (F := F) S C
  set D := up D'
  have hD : D ≠ 0 := coe_ne_zero' hD'
  set B : ℝ := (∑ w : InfinitePlace K, w D) * (2 * Real.exp |C|)
  have hfin := (Embeddings.finite_of_norm_le K ℂ B).biUnion
    fun t _ => finite_fiber (S := S) (F := F) (t / D)
  refine hfin.subset ?_
  rintro _ ⟨⟨α, hα, rfl⟩, hC⟩
  have h0 := ne_zero_of_good hα
  refine Set.mem_biUnion (x := D * trq (toQ α)) ⟨?_, fun φ => ?_⟩ ⟨α, h0, by field_simp, rfl⟩
  · apply isIntegral_iff_up.2
    apply exists_coe_of_intAt
    intro p
    by_cases hp : p ∈ S
    · rw [← (abv_above (F := F) p).intAt_iff, scE_mul, ← quoE_add]
      by_cases hz : scE D * (quoE α + cjE (quoE α)) = (0 : QE F)
      · rw [hz]; exact intAt_zero _
      have hz' := right_ne_zero_of_mul hz
      apply intAt_of_nonneg
      rw [ord_mul _ (scE_ne_zero hD) hz']
      have c1 := abs_le.1 (hC (.inl ⟨p, hp⟩))
      have c2 := lv_cj_quoE (S := S) (.inl ⟨p, hp⟩) h0
      have c3 := lam_eq (S := S) (.inl ⟨p, hp⟩) h0
      have c4 := hDC p hp
      simp only [lv] at c2 c3
      have : -ord (abv F p) (scE D : QE F) ≤ ord (abv F p) (quoE α + cjE (quoE α)) := by
        apply ord_add_ge _ _ _ hz'
        all_goals rw [← Int.cast_le (R := ℝ), Int.cast_neg]; linarith
      omega
    · exact (intAt_coe p D').mul p (hα.2 p hp)
  · rw [← InfinitePlace.apply φ]
    set w := mk φ
    rw [map_mul]
    apply mul_le_mul
    · exact Finset.single_le_sum (f := fun w : InfinitePlace K => w D)
        (fun w _ => apply_nonneg w D) (Finset.mem_univ w)
    · rw [← abvI_sc (F := F) w, ← quoE_add]
      have c1 := abs_le.1 (hC (.inr w))
      have c2 := lv_cj_quoE (S := S) (.inr w) h0
      have c3 := lam_eq (S := S) (.inr w) h0
      simp only [lv] at c2 c3
      have b1 := le_apply_of_wlog (W := abvI F w) (quoE_ne_zero h0) (C := C) (by linarith)
      have b2 := le_apply_of_wlog (W := abvI F w) (cjE_ne_zero (quoE_ne_zero h0)) (C := C)
        (by linarith)
      have := (abvI F w).1.add_le (quoE α) (cjE (quoE α))
      change abvI F w _ ≤ abvI F w _ + abvI F w _ at this
      linarith
    · exact apply_nonneg _ _
    · exact Finset.sum_nonneg fun w _ => apply_nonneg w D

/-! ### Generators -/

/-- An integer of `QE F` whose norm is a unit at `q` has equal valuations above `q`. -/
theorem lam_inl_eq_zero {β : 𝓞 (QE F)} (hβ : β ≠ 0) (q : S)
    (hq : ord q.1 (nm (toQ (up β))) = 0) : lam S (up β) (.inl q) = 0 := by
  have h0 := coe_ne_zero' hβ
  have hn := nmE_ne_zero h0
  have hP := abv_above (F := F) q.1
  have h1 : 0 ≤ ord (abv F q.1) (scE (nm (toQ (up β))) : QE F) :=
    ord_nonneg _ ((hP.intAt_iff _).2 (intAt_of_nonneg _ hq.ge))
  have h2 : 0 ≤ ord (abv F q.1) (scE (nm (toQ (up β)))⁻¹ : QE F) :=
    ord_nonneg _ ((hP.intAt_iff _).2 (intAt_of_nonneg _ (by rw [ord_inv, hq, neg_zero])))
  rw [show (scE (nm (toQ (up β)))⁻¹ : QE F) = (scE (nm (toQ (up β))))⁻¹ from map_inv₀ _ _,
    ord_inv] at h2
  have h3 := ord_add_ord_star (abv F q.1) h0
  have h4 := ord_coe_nonneg (abv F q.1) β
  have h5 := ord_coe_nonneg (abv F q.1) (cj β)
  rw [up_cj] at h5
  have : ord (abv F q.1) (up β) = ord (abv F q.1) (cjE (up β)) := by omega
  simp [lam, lv, this]

theorem exists_gen_fin (p : S) (hp : SplitAt p.1 F) :
    ∃ α : QE F, Good S (toQ α) ∧ lam S α (.inl p) ≠ 0 ∧
      ∀ q : S, q ≠ p → lam S α (.inl q) = 0 := by
  set P := abv F p.1
  have hP : Above P p.1 := abv_above p.1
  obtain ⟨δ, hδ, hδ'⟩ := abv_split hp
  obtain ⟨n, β, hn, hβ, e⟩ := exists_pow_principal P.ne_bot
  have hdvd : ∀ γ ∈ P.asIdeal, β ∣ γ ^ n := fun γ hγ => by
    rw [← Ideal.mem_span_singleton, ← e]; exact Ideal.pow_mem_pow hγ n
  obtain ⟨π, hπ, hπm, hs⟩ := exists_supp p.1
  obtain ⟨-, m, hm⟩ := exists_tr_nm β
  obtain ⟨hm0, hms⟩ := supp_nm hπ hs (hdvd _ ((hP π).2 hπm)) hm
  refine ⟨up β, good_of_supp hm hm0 fun w hw => hms w (fun e => hw (e ▸ p.2)), ?_, fun q hq =>
    lam_inl_eq_zero hβ q (hm ▸ hms q.1 fun e => hq (Subtype.ext e))⟩
  have hβm : β ∈ P.asIdeal := Ideal.pow_le_self hn.ne' (e ▸ Ideal.mem_span_singleton_self β)
  have hcβ : cj β ∉ P.asIdeal := by
    intro h
    obtain ⟨γ, hγ⟩ := hdvd δ hδ
    have : cj δ ^ n = cj β * cj γ := up_inj (by
      rw [up_pow, up_mul, up_cj, up_cj, up_cj, ← map_pow, ← up_pow, hγ, up_mul, map_mul])
    exact hδ' (P.isPrime.mem_of_pow_mem n (this ▸ P.asIdeal.mul_mem_right _ h))
  have h1 := (ord_coe_pos P hβ).2 hβm
  have h2 := (ord_coe_eq_zero P (ne_zero_of_notMem P hcβ)).2 hcβ
  rw [up_cj] at h2
  change (ord P (up β) : ℝ) - ord P (cjE (up β)) ≠ 0
  rw [h2]; simpa using h1.ne'

theorem unit_good (u : (𝓞 (QE F))ˣ) :
    Good S (toQ (up (u : 𝓞 (QE F)))) ∧ ∀ q : S, lam S (up (u : 𝓞 (QE F))) (.inl q) = 0 := by
  obtain ⟨-, m, hm⟩ := exists_tr_nm (u : 𝓞 (QE F))
  obtain ⟨hm0, hms⟩ := supp_nm' one_ne_zero (k := 0) u.isUnit.dvd hm
  have hms' : ∀ w : Pl K, ord w (up m) = 0 := fun w =>
    hms w ((Ideal.ne_top_iff_one _).1 w.isPrime.ne_top)
  exact ⟨good_of_supp hm hm0 fun w _ => hms' w, fun q =>
    lam_inl_eq_zero u.ne_zero q (hm ▸ hms' q.1)⟩

/-- Two independent images of good elements. -/
theorem exists_indep (hS : ∀ p ∈ S, SplitAt p F) (hr : 2 ≤ S.card + nInf F) :
    ∃ a ∈ lamG S F, ∃ b ∈ lamG S F, ∃ i j : Idx S, a i * b j ≠ a j * b i := by
  classical
  have hcard : ∀ [Fintype {w : InfinitePlace K // SplitInf w F}],
      nInf F = Fintype.card {w : InfinitePlace K // SplitInf w F} := Nat.card_eq_fintype_card
  rw [hcard] at hr
  have hne : ∀ {w w' : InfinitePlace K} {W W' : InfinitePlace (QE F)},
      W.comap (algebraMap K (QE F)) = w → W'.comap (algebraMap K (QE F)) = w' → w ≠ w' →
      W ≠ W' := fun h h' hn e => hn (h.symm.trans (e ▸ h'))
  by_cases h2 : 1 < S.card
  · obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 h2
    obtain ⟨α, hα, a1, a2⟩ := exists_gen_fin (S := S) ⟨p, hp⟩ (hS p hp)
    obtain ⟨β, hβ, b1, b2⟩ := exists_gen_fin (S := S) ⟨q, hq⟩ (hS q hq)
    have hne' : (⟨p, hp⟩ : S) ≠ ⟨q, hq⟩ := fun e => hpq (congrArg Subtype.val e)
    exact ⟨_, lam_mem hα, _, lam_mem hβ, .inl ⟨p, hp⟩, .inl ⟨q, hq⟩, by
      rw [a2 _ hne'.symm, zero_mul]; exact mul_ne_zero a1 b1⟩
  by_cases h1 : S.Nonempty
  · obtain ⟨p, hp⟩ := h1
    obtain ⟨α, hα, a1, -⟩ := exists_gen_fin (S := S) ⟨p, hp⟩ (hS p hp)
    obtain ⟨w, hw⟩ : Nonempty {w : InfinitePlace K // SplitInf w F} := by
      rw [← Fintype.card_pos_iff]; have := Finset.card_pos.2 ⟨p, hp⟩; omega
    obtain ⟨u, hu⟩ := exists_unit_gt (cjW_ne (abvI_comap (F := F) w) hw).symm
    obtain ⟨hg, h0⟩ := unit_good (S := S) u
    refine ⟨_, lam_mem hα, _, lam_mem hg, .inl ⟨p, hp⟩, .inr w, ?_⟩
    rw [h0, mul_zero, lam_inr]
    exact mul_ne_zero a1 (sub_ne_zero.2 hu.ne')
  · rw [Finset.not_nonempty_iff_eq_empty] at h1
    subst h1
    rw [Finset.card_empty, zero_add] at hr
    obtain ⟨⟨w, hw⟩, ⟨w', hw'⟩, hww⟩ := Fintype.exists_pair_of_one_lt_card hr
    have hww : w ≠ w' := fun e => hww (Subtype.ext e)
    have c1 := abvI_comap (F := F) w
    have c2 := abvI_comap (F := F) w'
    have c1' := (cjW_comap _).trans c1
    have c2' := (cjW_comap _).trans c2
    obtain ⟨u, v, huv⟩ := exists_units_indep (cjW_ne c1 hw).symm (cjW_ne c2 hw').symm
      (hne c1 c2 hww) (hne c1 c2' hww) (hne c1' c2 hww) (hne c1' c2' hww)
    refine ⟨_, lam_mem (unit_good (S := ∅) u).1, _, lam_mem (unit_good (S := ∅) v).1,
      .inr w, .inr w', ?_⟩
    simpa only [lam_inr] using huv

/-! ### Conclusion -/

theorem half_of_isSquare {α : QE F} (hα : Good S (toQ α)) (h : IsSquare (nm (toQ α))) :
    ∃ l ∈ lamG S F, lam S α = l + l := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨δ, c, hδ, hc, e⟩ := hα.half hn
  have hδ0 : (⟨δ⟩ : QE F) ≠ 0 := ne_zero_of_good hδ
  have e' : (⟨δ⟩ : QE F) * ⟨δ⟩ = scE c * α := toQ.injective e
  refine ⟨_, lam_mem (α := ⟨δ⟩) hδ, ?_⟩
  rw [← lam_mul hδ0 hδ0, e', lam_mul (scE_ne_zero hc) (ne_zero_of_good hα), lam_sc, zero_add]

theorem good_rtE : Good S (toQ (rtE F)) := good_rt F_ne_zero

/-- If at least two places of `S ∪ Inf` split in `K(√F)`, then for every
good `τ` some good `α` has norm outside the group generated by the norms of `√F` and `τ`
modulo squares. -/
theorem exists_fresh (hS : ∀ p ∈ S, SplitAt p F) (hr : 2 ≤ S.card + nInf F) {τ : QF F}
    (hτ : Good S τ) : ∃ α : QF F, Good S α ∧ ¬ IsSquare (nm α) ∧ ¬ IsSquare (nm (α * τ)) ∧
      ¬ IsSquare (nm (α * rt F)) ∧ ¬ IsSquare (nm (α * (τ * rt F))) := by
  obtain ⟨a, ha, b, hb, i, j, hij⟩ := exists_indep hS hr
  set t : QE F := ⟨τ⟩
  have ht : Good S (toQ t) := hτ
  obtain ⟨_, ⟨α, hα, rfl⟩, H⟩ := exists_outside (lamG S F) finite_lamG ha hb hij (lam S t)
  have h0 := ne_zero_of_good hα
  have t0 := ne_zero_of_good ht
  have r0 := ne_zero_of_good (good_rtE (S := S) (F := F))
  refine ⟨toQ α, hα, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨l, hl, e⟩ := half_of_isSquare hα h
    exact (H l hl).1 e
  · obtain ⟨l, hl, e⟩ := half_of_isSquare (α := α * t) (hα.mul ht) h
    exact (H l hl).2 (by rwa [lam_mul h0 t0] at e)
  · obtain ⟨l, hl, e⟩ := half_of_isSquare (α := α * rtE F) (hα.mul good_rtE) h
    exact (H l hl).1 (by rwa [lam_mul h0 r0, lam_rt, add_zero] at e)
  · obtain ⟨l, hl, e⟩ := half_of_isSquare (α := α * (t * rtE F)) (hα.mul (ht.mul good_rtE)) h
    exact (H l hl).2 (by rwa [lam_mul h0 (mul_ne_zero t0 r0), lam_mul t0 r0, lam_rt, add_zero] at e)

end GapTheory.QF.Squares
