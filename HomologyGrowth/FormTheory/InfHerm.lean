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

public import HomologyGrowth.FormTheory.Quat

@[expose] public section

/-!
# Infinite-order elements in types (O), (U) and (C)
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace FormTheory

open Module Submodule HomologyGrowth Shared NumberField MulOpposite

noncomputable section

variable {X : Sp} [Eps X]

theorem h_sig_cases {v : Place X.F} {U : X.Sub} (h : 1 ≤ X.wRealIn U v) :
    ∃ (w : InfinitePlace X.F) (hw : w.IsReal), v = .inl w ∧ 1 ≤ wSig (X.rhoIn U hw) := by
  rcases v with w | w
  · by_cases hw : w.IsReal
    · rw [Sp.wRealIn, dite_eq_left hw] at h; exact ⟨w, hw, rfl, h⟩
    · rw [Sp.wRealIn, dite_eq_right hw] at h; omega
  · simp [Sp.wRealIn] at h

theorem orth_add {x y : X.V} (h : (fm X).h x y = 0) : (fm X).h x y + (fm X).h y x = 0 := by
  rw [h, hyx h, add_zero]

variable {S : Finset (FinPlace X.F)} {Γ : Subgroup X.Grp} {U : X.Sub}

theorem inf_O (hO : X.IsO) (ha : X.h.Aniso) {v : Place X.F} (hv : InS S v)
    (hΓ : X.Arith S Γ) (hU : 1 ≤ X.wt v U) : HasInf Γ U := by
  have hε := hO.2.2.2
  have hc := canon_O X hO
  rcases v with v | v
  · by_cases hr : v.IsReal
    · have : X.wt (.inl v) U = X.wRealIn U (.inl v) := by simp [Sp.wt, hO, hr]
      rw [this, Sp.wRealIn, dite_eq_left hr] at hU
      exact hasInf_sig hε ha hc hΓ hr (Or.inl (surj_O X hO)) hU
    · have : X.wt (.inl v) U = wUnif 2 (X.dim U) := by simp [Sp.wt, hO, hr]
      rw [this] at hU
      exact hasInf_complex hε ha hc hΓ hr (le_of_wUnif hU)
  · have : X.wt (.inr v) U = wUnif 5 (X.dim U) := by simp [Sp.wt, hO]
    rw [this] at hU
    obtain ⟨w, hw, h0, ho⟩ := exists_orth_vecs (toForm_aniso X.h Eps.cases ha) (le_of_wUnif hU)
    exact hasInf_fin hε ha hc hΓ hv (hw 0) (h0 0) (fun i ↦ w i.succ) (fun i ↦ hw _)
      (fun i ↦ h0 _) (fun i ↦ ho _ _ (Fin.succ_ne_zero i).symm)
      (fun i j hij ↦ orth_add (ho _ _ fun h ↦ hij (Fin.succ_injective _ h)))

theorem pure_add {δ : X.Dᵐᵒᵖ} (hδ : (fm X).σ δ = -δ) {x : X.V} {k : X.F}
    (hk : algebraMap X.F X.Dᵐᵒᵖ k = (fm X).h x x) :
    (fm X).h x (δ • x) + (fm X).h (δ • x) x = 0 := by
  rw [Form.smul_left, Form.smul_right, hδ, ← hk, Algebra.commutes, neg_mul, neg_add_cancel]

theorem inf_U (hO : ¬ X.IsO) (hU' : X.IsU) (ha : X.h.Aniso) {v : Place X.F} (hv : InS S v)
    (hΓ : X.Arith S Γ) (hU : 1 ≤ X.wt v U) : HasInf Γ U := by
  have hε := hU'.2.2.2.2
  have hc := canon_U X hU'
  by_cases hsp : Splits X.D v
  · rcases v with v | v <;> simp [Sp.wt, hO, hU', hsp] at hU
  rcases v with v | v
  · have : X.wt (.inl v) U = X.wRealIn U (.inl v) := by simp [Sp.wt, hO, hU', hsp]
    rw [this] at hU
    obtain ⟨w, hw, e, h⟩ := h_sig_cases hU
    cases e
    exact hasInf_sig hε ha hc hΓ hw (Or.inr hsp) h
  · have : X.wt (.inr v) U = wUnif 3 (X.dim U) := by simp [Sp.wt, hO, hU', hsp]
    rw [this] at hU
    obtain ⟨w, hw, h0, ho⟩ := exists_orth_vecs (toForm_aniso X.h Eps.cases ha) (le_of_wUnif hU)
    obtain ⟨e, he⟩ := hU'.2.2.2.1
    obtain ⟨u, hu0, hu⟩ := exists_pure X.ι ⟨_, he⟩
    let δ : X.Dᵐᵒᵖ := op u
    have hδ : (fm X).σ δ = -δ := congrArg op hu
    have hδ0 : ∀ x : X.V, x ≠ 0 → δ • x ≠ 0 := fun x hx ↦
      smul_ne_zero (fun h ↦ hu0 (op_injective h)) hx
    have o : ∀ (i j : Fin 3) (c d : X.Dᵐᵒᵖ), i ≠ j → (fm X).h (c • w i) (d • w j) = 0 :=
      fun i j c d h ↦ by rw [Form.smul_left, Form.smul_right, ho i j h, zero_mul, mul_zero]
    let c : Fin 4 → X.Dᵐᵒᵖ := ![1, δ, 1, δ]
    let n : Fin 4 → Fin 3 := ![1, 1, 2, 2]
    refine hasInf_fin hε ha hc hΓ hv (hw 0) (h0 0) (fun i ↦ c i • w (n i))
      (fun i ↦ U.smul_mem _ (hw _)) (fun i ↦ ?_) (fun i ↦ ?_) (fun i j hij ↦ ?_)
    · fin_cases i
      exacts [by change (1 : X.Dᵐᵒᵖ) • w 1 ≠ 0; rw [one_smul]; exact h0 1, hδ0 _ (h0 1),
        by change (1 : X.Dᵐᵒᵖ) • w 2 ≠ 0; rw [one_smul]; exact h0 2, hδ0 _ (h0 2)]
    · simpa using o 0 (n i) 1 (c i) (by fin_cases i <;> decide)
    · have p1 := pure_add hδ (alg_val hε hc (w 1))
      have p2 := pure_add hδ (alg_val hε hc (w 2))
      by_cases hn : n i = n j
      · fin_cases i <;> fin_cases j <;> simp [c, n] at hij hn ⊢
        exacts [p1, by rw [add_comm]; exact p1, p2, by rw [add_comm]; exact p2]
      · exact orth_add (o _ _ _ _ hn)

/-! ### Type (C) -/

theorem finrank_quat (hq : X.IsQuat) : finrank X.F X.D = 4 := by
  have : Module.Finite X.F X.E := Module.finite_of_finrank_pos (by rw [hq.1]; omega)
  have : Module.Finite X.E X.D := Module.finite_of_finrank_pos (by rw [hq.2.2.1]; omega)
  rw [← finrank_mul_finrank X.F X.E X.D, hq.1, hq.2.2.1]

theorem cen_quat (hq : X.IsQuat) (c : X.D) (h : ∀ d, c * d = d * c) :
    c ∈ Set.range (algebraMap X.F X.D) := by
  obtain ⟨e, rfl⟩ := (Algebra.IsCentral.mem_center_iff X.E).1
    (Subalgebra.mem_center_iff.2 fun y ↦ (h y).symm)
  obtain ⟨a, rfl⟩ := surj_of_finrank_one hq.1 e
  exact ⟨a, IsScalarTower.algebraMap_apply _ _ _ _⟩

theorem moved_quat (hq : X.IsQuat) : ∃ c : X.D, X.ι.toFun c ≠ c := by
  by_contra! h
  have hs : Function.Surjective (Algebra.linearMap X.F X.D) := fun c ↦
    mem_range_of_fixed hq.2.2.2 (h c)
  have := LinearMap.finrank_le_finrank_of_surjective hs
  rw [finrank_quat hq, finrank_self] at this; omega

theorem r1_line_mul {x : X.V} {a : X.F} (ha : algebraMap X.F X.Dᵐᵒᵖ a = (fm X).h x x)
    (ha0 : a ≠ 0) (c d : X.Dᵐᵒᵖ) :
    r1 x x (algebraMap X.F X.Dᵐᵒᵖ a⁻¹ * c) * r1 x x (algebraMap X.F X.Dᵐᵒᵖ a⁻¹ * d) =
      r1 x x (algebraMap X.F X.Dᵐᵒᵖ a⁻¹ * (d * c)) := by
  rw [r1_mul, ← ha]
  congr 1
  rw [mul_assoc _ d, ← Algebra.commutes a d, ← mul_assoc _ _ d, ← map_mul, inv_mul_cancel₀ ha0,
    map_one, one_mul, ← mul_assoc, ← Algebra.commutes, mul_assoc]

/-- The endomorphism acting by `c` on the line through `x` and trivially elsewhere. -/
def onLine (x : X.V) (a : X.F) (c : X.Dᵐᵒᵖ) : EndV X.D X.m :=
  1 + r1 x x (algebraMap X.F X.Dᵐᵒᵖ a⁻¹ * (c - 1))

theorem onLine_mul {x : X.V} {a : X.F} (ha : algebraMap X.F X.Dᵐᵒᵖ a = (fm X).h x x)
    (ha0 : a ≠ 0) (c d : X.Dᵐᵒᵖ) : onLine x a c * onLine x a d = onLine x a (d * c) := by
  simp only [onLine, add_mul, mul_add, one_mul, mul_one, r1_line_mul ha ha0]
  rw [show d * c - 1 = (d - 1) + ((c - 1) + (d - 1) * (c - 1)) by noncomm_ring, mul_add,
    mul_add, r1_add, r1_add]
  abel

theorem onLine_one (x : X.V) (a : X.F) : onLine x a 1 = 1 := by
  rw [onLine, sub_self, mul_zero, r1_zero, add_zero]

/-- The rotation on the line through `x` given by a pure quaternion. -/
def skewLine (hε : X.ε = 1) {x : X.V} (hx : x ∈ U) {a k : X.F}
    (ha : algebraMap X.F X.Dᵐᵒᵖ a = (fm X).h x x) (ha0 : a ≠ 0) (hk0 : k ≠ 0)
    {u w : X.Dᵐᵒᵖ} (hu : (fm X).σ u = -u) (hk : u * u = algebraMap X.F X.Dᵐᵒᵖ k)
    (hw0 : w ≠ 0) (hwu : w * u = -(u * w)) : Skew U k :=
  have hu0 : u ≠ 0 := by rintro rfl; rw [mul_zero] at hk; exact hk0 (by simpa using hk.symm)
  have hsq : r1 x x (algebraMap X.F X.Dᵐᵒᵖ a⁻¹ * u) * r1 x x (algebraMap X.F X.Dᵐᵒᵖ a⁻¹ * u) =
      k • r1 x x (algebraMap X.F X.Dᵐᵒᵖ a⁻¹ * 1) := by
    rw [r1_line_mul ha ha0, hk, ← r1_smul, mul_one, Algebra.commutes]
  { A := r1 x x (algebraMap X.F X.Dᵐᵒᵖ a⁻¹ * u)
    J := onLine x a w
    ne := fun h ↦ by
      have := congrArg (· x) h
      simp only [r1_apply, ← ha, ← mul_assoc, ← map_mul, mul_inv_cancel₀ ha0, map_one, one_mul,
        LinearMap.zero_apply, smul_eq_zero] at this
      rcases this with h | h
      · exact hu0 h
      · rw [h] at ha
        have : algebraMap X.F X.Dᵐᵒᵖ a = 0 := ha.trans ((fm X).zero_left _)
        exact ha0 (by simpa using this)
    c_ne := hk0
    adj := by
      have := adj_r1 x x (algebraMap X.F X.Dᵐᵒᵖ a⁻¹ * u)
      rwa [ε_one hε, one_mul, Form.σ_mul, σ_alg, hu, ← Algebra.commutes, mul_neg, r1_neg] at this
    supp := fun _ ↦ U.smul_mem _ hx
    cube := by
      rw [hsq, smul_mul_assoc, r1_line_mul ha ha0, mul_one]
    J_unit := ⟨⟨onLine x a w, onLine x a w⁻¹,
      by rw [onLine_mul ha ha0, inv_mul_cancel₀ hw0, onLine_one],
      by rw [onLine_mul ha ha0, mul_inv_cancel₀ hw0, onLine_one]⟩, rfl⟩
    J_comm := by
      simp only [onLine, add_mul, mul_add, one_mul, mul_one, r1_line_mul ha ha0, ← r1_add,
        ← r1_neg]
      congr 1
      simp only [mul_sub, sub_mul, mul_one, one_mul, hwu, mul_neg]
      abel }

theorem exists_pure_locSq (hq : X.IsQuat) {v : Place X.F} (hsp : Splits X.D v) :
    ∃ (u : X.D) (k : X.F), X.ι.toFun u = -u ∧ k ≠ 0 ∧ u * u = algebraMap X.F X.D k ∧
      LocSq k v := by
  have hc := hq.2.2.2
  obtain ⟨Q⟩ := nonempty_QB X.ι hc (cen_quat hq) (moved_quat hq)
  have h4 := finrank_quat hq
  suffices ∃ s : Fin 3 → X.F, ∑ i, Q.pw i * (s i * s i) ≠ 0 ∧
      LocSq (∑ i, Q.pw i * (s i * s i)) v by
    obtain ⟨s, h0, hs⟩ := this
    exact ⟨_, _, Q.pure_pure hc s, h0, Q.pure_sq' hc s, hs⟩
  have hsplit : ∀ {L : Type} [Field L] [Algebra X.F L] (t : Fin 4 → L),
      ∑ i, algebraMap X.F L (Q.w i) * (t i * t i) =
        t 0 * t 0 - ∑ i : Fin 3, algebraMap X.F L (Q.pw i) * (t i.succ * t i.succ) := by
    intro L _ _ t
    simp [QB.w, QB.pw, Fin.sum_univ_four, Fin.sum_univ_three]; ring
  rcases v with v | v
  · by_cases hr : v.IsReal
    · obtain ⟨t, ht0, ht⟩ := Q.iso_of_zeroDiv hc h4 (L := v.Completion) hsp
      rw [hsplit] at ht
      let e := InfinitePlace.Completion.ringEquivRealOfIsReal hr
      have he := congrArg e ht
      simp only [e, map_sub, map_mul, map_sum, map_zero, real_algebraMap] at he
      obtain ⟨i, hi⟩ : ∃ i, 0 < InfinitePlace.embedding_of_isReal hr (Q.pw i) := by
        by_contra! hneg
        have n : ∀ i, InfinitePlace.embedding_of_isReal hr (Q.pw i) < 0 := fun i ↦
          lt_of_le_of_ne (hneg i) ((map_ne_zero _).mpr (Q.pw_ne hc i))
        have m : ∀ i : Fin 3, 0 ≤ -(InfinitePlace.embedding_of_isReal hr (Q.pw i) *
            (e (t i.succ) * e (t i.succ))) := fun i ↦
          neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (hneg i) (mul_self_nonneg _))
        have hsum := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ m i
        rw [Finset.sum_neg_distrib] at hsum
        have m3 := mul_self_nonneg (e (t 0))
        have hs0 : ∑ i : Fin 3, -(InfinitePlace.embedding_of_isReal hr (Q.pw i) *
            (e (t i.succ) * e (t i.succ))) = 0 := by
          rw [Finset.sum_neg_distrib]; simp only [e] at hsum ⊢; linarith
        have h00 : e (t 0) * e (t 0) = 0 := by simp only [e] at hsum m3 ⊢; linarith
        rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ m i] at hs0
        apply ht0
        funext i
        refine Fin.cases ((map_eq_zero e).mp (mul_self_eq_zero.mp h00)) (fun i ↦ ?_) i
        have := (mul_eq_zero.mp (neg_eq_zero.mp (hs0 i (Finset.mem_univ i)))).resolve_left
          (n i).ne
        exact (map_eq_zero e).mp (mul_self_eq_zero.mp this)
      refine ⟨Pi.single i 1, ?_⟩
      have : ∑ j, Q.pw j * ((Pi.single i 1 : Fin 3 → X.F) j * (Pi.single i 1 : Fin 3 → X.F) j)
          = Q.pw i := by
        rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]; simp
      rw [this]; exact ⟨Q.pw_ne hc i, locSq_real hr hi.le⟩
    · refine ⟨![1, 0, 0], ?_⟩
      have : ∑ j, Q.pw j * ((![1, 0, 0] : Fin 3 → X.F) j * (![1, 0, 0] : Fin 3 → X.F) j)
          = Q.pw 0 := by simp [Fin.sum_univ_three]
      rw [this]; exact ⟨Q.pw_ne hc 0, locSq_complex hr _⟩
  · obtain ⟨t, ht0, ht⟩ := Q.iso_of_zeroDiv hc h4 (L := v.adicCompletion X.F) hsp
    rw [hsplit] at ht
    obtain ⟨s, hs0, hs⟩ := exists_locSq_of_iso v one_ne_zero (fun i ↦ -Q.pw i)
      (fun i ↦ neg_ne_zero.mpr (Q.pw_ne hc i)) ⟨t 0, fun i ↦ t i.succ, by
        by_contra! h
        apply ht0
        funext i
        exact Fin.cases h.1 (fun i ↦ congrFun h.2 i) i, by
        simp only [map_one, one_mul, map_neg, neg_mul, Finset.sum_neg_distrib]
        rw [← sub_eq_add_neg]; exact ht⟩
    simp only [one_mul, neg_mul, Finset.sum_neg_distrib, neg_neg] at hs0 hs
    exact ⟨s, hs0, hs⟩

theorem inf_C (hO : ¬ X.IsO) (hU' : ¬ X.IsU) (hC : X.IsC) (ha : X.h.Aniso) {v : Place X.F}
    (hv : InS S v) (hΓ : X.Arith S Γ) (hU : 1 ≤ X.wt v U) : HasInf Γ U := by
  have hε := hC.2
  have hc := hC.1.2.2.2
  by_cases hsp : Splits X.D v
  · have : X.wt v U = wUnif 1 (X.dim U) := by simp [Sp.wt, hO, hU', hC, hsp]
    rw [this] at hU
    obtain ⟨x, hx, h0, -⟩ := exists_orth_vecs (toForm_aniso X.h Eps.cases ha) (le_of_wUnif hU)
    obtain ⟨u, k, hu, hk0, hk, hsq⟩ := exists_pure_locSq hC.1 hsp
    have hu0 : u ≠ 0 := by rintro rfl; rw [mul_zero] at hk; exact hk0 (by simpa using hk.symm)
    obtain ⟨w, hw0, -, hwu⟩ := exists_anti X.ι hc (cen_quat hC.1) hu0 hu
    have ha0 := val_ne hε ha hc (h0 0)
    refine (skewLine hε (hx 0) (alg_val hε hc _) ha0 hk0 (u := op u) (w := op w)
      (congrArg op hu) (congrArg op hk) (fun h ↦ hw0 (op_injective h)) ?_).exists_inU ha hΓ hv hsq
    change op (u * w) = op (-(w * u)); rw [hwu, neg_neg]
  · have : X.wt v U = X.wRealIn U v := by simp [Sp.wt, hO, hU', hC, hsp]
    rw [this] at hU
    obtain ⟨w, hw, rfl, h⟩ := h_sig_cases hU
    exact hasInf_sig hε ha hc hΓ hw (Or.inr hsp) h

end

end FormTheory
