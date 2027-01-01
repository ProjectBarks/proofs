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

public import OddDegreeKernel.Reduction.Peel
import all OddDegreeKernel.Reduction.Peel

/-! Reduction of a family of short vectors to hyperbolic form. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace Inputs.BB

open Matrix Finset

noncomputable section

variable {n : ℕ}

variable {A : Mat n ℤ} {c : ℝ} {ℓ : (Fin n → ℤ) → ℝ}

/-- Length bounds for one step. -/
lemma step_len (h : Maj A c ℓ) {v w : Fin n → ℤ} {a b K : ℝ} (hv0 : bf A v v = 0)
    (hv : ℓ v ≤ a) (hw : ℓ w ≤ b) (hK : c * (a * b) ≤ K) :
    ℓ (mate A v w) ≤ 3 * K * b ∧ ∀ x u, ℓ x ≤ u →
      ℓ (proj A v (mate A v w) x) ≤ 8 * K ^ 2 * u := by
  have hc : 0 ≤ c := by linarith [h.one_le]
  have ha : 0 ≤ a := (h.nonneg _).trans hv
  have hb : 0 ≤ b := (h.nonneg _).trans hw
  have hK0 : 0 ≤ K := le_trans (by positivity) hK
  have hm := (h.dom' hv hw).trans hK
  have hm2 : ia (2 * bf A v w) ≤ 2 * K := by
    rw [ia_mul, show ia 2 = 2 by norm_num [ia]]; gcongr
  have hmate : ℓ (mate A v w) ≤ 3 * K * b := by
    refine (h.comb _ _ hw hv hm2 (h.dom' hw hw)).trans ?_
    nlinarith [mul_le_mul_of_nonneg_right hK hb]
  refine ⟨hmate, fun x u hx => ?_⟩
  have hu : 0 ≤ u := (h.nonneg _).trans hx
  have hM : ia (bf A v (mate A v w)) ≤ 2 * K ^ 2 := by
    rw [(mate_spec h.symm hv0).1, ia_mul, sq, ia_mul, show ia 2 = 2 by norm_num [ia]]
    have := mul_le_mul hm hm (ia_nonneg _) hK0
    nlinarith
  have h1 := h.comb _ _ hx hv hM (h.dom' hx hmate)
  have h2 : ℓ (bf A x v • mate A v w) ≤ c * (u * a) * (3 * K * b) := by
    rw [h.smul]; exact mul_le_mul (h.dom' hx hv) hmate (h.nonneg _) (by positivity)
  refine (h.sub _ _).trans ((add_le_add h1 h2).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_right hK (show 0 ≤ K * u by positivity)]

/-- The invariant of the reduction. -/
structure Stage (A : Mat n ℤ) (ℓ : (Fin n → ℤ) → ℝ) (C : ℝ) (s : ℕ) (y : Fin n → Fin n → ℤ)
    (μ : Fin n → ℝ) : Prop where
  le : 2 * s ≤ n
  split : Split A s y
  det : (gram A y).det ≠ 0
  len : ∀ i, ℓ (y i) ≤ μ i
  prod : ∏ i, μ i ≤ C
  pair : ∀ i : Fin n, i.1 < s → 0 < μ i ∧ μ i ≤ 1 ∧ μ i * μ i.rev ≤ C
  mono : ∀ i j : Fin n, i.1 < s → i ≤ j → j.1 + s < n → μ i ≤ μ j

lemma Stage.partner_mid {C : ℝ} {s : ℕ} {y : Fin n → Fin n → ℤ} {μ : Fin n → ℝ}
    (h : Maj A c ℓ) (st : Stage A ℓ C s y μ) {a : Fin n} (ha : ¬ Outer s a) :
    ∃ b, ¬ Outer s b ∧ bf A (y a) (y b) ≠ 0 ∧ c * (μ a * μ b) ≤ c ^ n * C ^ 2 := by
  obtain ⟨b, hb, hK⟩ := h.partner st.det st.len st.prod a
  refine ⟨b, fun hb' => hb ?_, hb, hK⟩
  rw [bf_comm h.symm]
  exact st.split b a hb' fun e => ha (e ▸ outer_rev.2 hb')

lemma Stage.pos {C : ℝ} {s : ℕ} {y : Fin n → Fin n → ℤ} {μ : Fin n → ℝ}
    (h : Maj A c ℓ) (st : Stage A ℓ C s y μ) (a : Fin n) : 0 < μ a := by
  obtain ⟨b, hb, -⟩ := h.partner st.det st.len st.prod a
  refine lt_of_le_of_ne ((h.nonneg _).trans (st.len a)) fun e => ?_
  have := (one_le_abs_int hb).trans (h.dom' (st.len a) (st.len b))
  rw [← e] at this; simp at this; linarith

/-- End of the reduction. -/
lemma finish_stage (n : ℕ) (c C θ : ℝ) (hc : 1 ≤ c) (hC : 1 ≤ C) (hθ : 0 < θ) :
    ∃ D : ℝ, ∀ (A : Mat n ℤ) ℓ s y μ, Maj A c ℓ → Stage A ℓ C s y μ →
      (∀ i, ¬ Outer s i → θ ≤ μ i) → Peeled A ℓ D s y μ := by
  set K := c ^ n * C ^ 2 with hKdef
  have hK : 0 ≤ K := by positivity
  set E := K / θ with hE
  have hE0 : 0 ≤ E := by positivity
  refine ⟨C + c * C + E + c * (E * E), fun A ℓ s y μ h st hmid => ?_⟩
  have hmid' : ∀ i, ¬ Outer s i → μ i ≤ E := fun i hi => by
    obtain ⟨b, hb, -, hbK⟩ := st.partner_mid h hi
    rw [hE, le_div_iff₀ hθ]
    have := (st.pos h i).le
    calc μ i * θ ≤ 1 * (μ i * μ b) := by rw [one_mul]; gcongr; exact hmid b hb
      _ ≤ c * (μ i * μ b) := by have := (st.pos h b).le; gcongr
      _ ≤ K := hbK
  have h1 : 0 ≤ c * C := by positivity
  have h2 : 0 ≤ c * (E * E) := by positivity
  have hout : ∀ i j, Outer s i → ia (bf A (y i) (y j)) ≤ c * C := fun i j hi => by
    by_cases hj : j = i.rev
    · subst hj
      refine (h.dom' (st.len i) (st.len _)).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
      by_cases hi' : i.1 < s
      · exact (st.pair i hi').2.2
      · have : i.rev.1 < s := by
          rw [Fin.val_rev]; unfold Outer at hi; have := i.2; have := st.le; omega
        have := (st.pair _ this).2.2
        rwa [Fin.rev_rev, mul_comm] at this
    · rw [st.split i j hi hj]; simpa [ia]
  refine ⟨st.le, st.split, st.det, st.len, fun i hi => ?_, fun i j hij hj => ?_,
    fun i hi => by linarith [hmid' i hi], fun i j => ?_⟩
  · obtain ⟨a, b, d⟩ := st.pair i hi; exact ⟨a, b, by linarith⟩
  · exact st.mono i j (lt_of_le_of_lt hij hj) hij (by have := st.le; omega)
  · by_cases hi : Outer s i
    · linarith [hout i j hi]
    by_cases hj : Outer s j
    · rw [bf_comm h.symm]; linarith [hout j i hj]
    linarith [h.dom' ((st.len i).trans (hmid' i hi)) ((st.len j).trans (hmid' j hj))]

/-- Move two distinct middle indices to the positions `lo` and `lo.rev`. -/
lemma exists_perm_to {s : ℕ} {lo a b : Fin n} (hlo : ¬ Outer s lo) (ha : ¬ Outer s a)
    (hb : ¬ Outer s b) (hab : a ≠ b) (hne : lo.rev ≠ lo) :
    ∃ e : Equiv.Perm (Fin n), e lo = a ∧ e lo.rev = b ∧ ∀ i, Outer s i → e i = i := by
  set e₁ := Equiv.swap lo a
  set b' := e₁ b
  have hb' : e₁ b' = b := Equiv.swap_apply_self _ _ _
  have hbl : b' ≠ lo := fun h => hab (by rw [← hb', h, Equiv.swap_apply_left])
  have hbo : ¬ Outer s b' := by
    simp only [b', e₁, Equiv.swap_apply_def]
    split_ifs <;> assumption
  refine ⟨e₁ * Equiv.swap lo.rev b', ?_, ?_, fun i hi => ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne.symm hbl.symm,
      Equiv.swap_apply_left]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, hb']
  · have n1 : i ≠ lo := fun e => hlo (e ▸ hi)
    have n2 : i ≠ a := fun e => ha (e ▸ hi)
    have n3 : i ≠ lo.rev := fun e => hlo (outer_rev.1 (e ▸ hi))
    have n4 : i ≠ b' := fun e => hbo (e ▸ hi)
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne n3 n4,
      Equiv.swap_apply_of_ne_of_ne n1 n2]

lemma Stage.perm {C : ℝ} {s : ℕ} {y : Fin n → Fin n → ℤ} {μ : Fin n → ℝ}
    (st : Stage A ℓ C s y μ) {e : Equiv.Perm (Fin n)} (he : ∀ i, Outer s i → e i = i) :
    Stage A ℓ C s (y ∘ e) (μ ∘ e) := by
  have hrev : ∀ i, Outer s i → e i.rev = i.rev := fun i hi => he _ (outer_rev.2 hi)
  have hmid : ∀ i, Outer s (e i) → e i = i := fun i hi => e.injective (he _ hi)
  refine ⟨st.le, fun i j hi hj => ?_, gram_det_perm st.det e, fun i => st.len _, ?_,
    fun i hi => ?_, fun i j hi hij hj => ?_⟩
  · simp only [Function.comp, he i hi]
    exact st.split i _ hi fun h => hj (e.injective (h.trans (hrev i hi).symm))
  · simpa [Function.comp] using (Equiv.prod_comp e μ).trans_le st.prod
  · have : Outer s i := Or.inl hi
    simpa [Function.comp, he i this, hrev i this] using st.pair i hi
  · simp only [Function.comp, he i (Or.inl hi)]
    by_cases hj' : Outer s j
    · rw [he j hj']; exact st.mono i j hi hij hj
    · have : ¬ Outer s (e j) := fun h => hj' (hmid j h ▸ h)
      unfold Outer at this
      exact st.mono i _ hi (show i.1 ≤ (e j).1 by omega) (by omega)

/-- One step of the reduction. -/
lemma step_stage (n : ℕ) (c C θ : ℝ) (hc : 1 ≤ c) (hC : 1 ≤ C) (hθ : θ ≤ 1) (hθc : c * θ ^ 2 < 1) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (A : Mat n ℤ) ℓ s y μ, Maj A c ℓ → Stage A ℓ C s y μ →
      (∃ i, ¬ Outer s i ∧ μ i < θ) → ∃ y' μ', Stage A ℓ D (s + 1) y' μ' := by
  set K := c ^ n * C ^ 2 with hKdef
  have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc) (one_le_pow₀ hC)
  set Γ := 8 * K ^ 2 with hΓ
  have hΓ1 : 1 ≤ Γ := by nlinarith
  have hΓ3 : 3 * K ≤ Γ := by nlinarith
  refine ⟨Γ ^ n * C + Γ * K + C, ?_, fun A ℓ s y μ h st ⟨i₀, hi₀, hlt⟩ => ?_⟩
  · have : 0 ≤ Γ ^ n * C + Γ * K := by positivity
    linarith
  obtain ⟨a, ha, hmin⟩ := exists_min_image (univ.filter fun i => ¬ Outer s i) μ
    ⟨i₀, by simpa using hi₀⟩
  simp only [mem_filter, mem_univ, true_and] at ha hmin
  have haθ : μ a < θ := (hmin i₀ hi₀).trans_lt hlt
  have ha0 := st.pos h a
  have hv : bf A (y a) (y a) = 0 := by
    by_contra hne
    have := (one_le_abs_int hne).trans (h.dom' (st.len a) (st.len a))
    have : 0 ≤ θ := ha0.le.trans haθ.le
    have : c * (μ a * μ a) ≤ c * θ ^ 2 := by rw [sq]; gcongr
    linarith
  obtain ⟨b, hb, hab, hbK⟩ := st.partner_mid h ha
  have hne : a ≠ b := fun e => hab (e ▸ hv)
  have hs : 2 * s + 1 < n := by
    unfold Outer at ha hb; rw [Ne, Fin.ext_iff] at hne; have := a.2; have := b.2; omega
  let lo : Fin n := ⟨s, by omega⟩
  have hlo : lo.1 = s := rfl
  have nlo : ¬ Outer s lo := by unfold Outer; omega
  have nhi : ¬ Outer s lo.rev := by rwa [outer_rev]
  have hlr : lo.rev ≠ lo := by rw [Ne, Fin.ext_iff, Fin.val_rev]; omega
  obtain ⟨e, hea, heb, he⟩ := exists_perm_to nlo ha hb hne hlr
  have st' := st.perm he
  have hmin' : ∀ i, ¬ Outer s i → (μ ∘ e) lo ≤ (μ ∘ e) i := fun i hi => by
    simp only [Function.comp, hea]
    exact hmin _ fun h => hi (e.injective (he _ h) ▸ h)
  rw [← hea] at hv haθ ha0 hab hbK
  rw [← heb] at hab hbK
  change bf A ((y ∘ e) lo) ((y ∘ e) lo) = 0 at hv
  change bf A ((y ∘ e) lo) ((y ∘ e) lo.rev) ≠ 0 at hab
  change (μ ∘ e) lo < θ at haθ
  change 0 < (μ ∘ e) lo at ha0
  change c * ((μ ∘ e) lo * (μ ∘ e) lo.rev) ≤ K at hbK
  clear hea heb he hmin ha hb hne
  generalize y ∘ e = z at *
  generalize μ ∘ e = ν at *
  obtain ⟨hsp, hdet⟩ := stepY_spec h.symm hlo hs st'.split st'.det hv hab
  obtain ⟨L1, L2⟩ := step_len h hv (st'.len lo) (st'.len lo.rev) hbK
  let ν' : Fin n → ℝ := fun i => if Outer s i ∨ i = lo then ν i else Γ * ν i
  have e1 : ∀ i, Outer s i ∨ i = lo → ν' i = ν i := fun i hi => if_pos hi
  have e2 : ∀ i, ¬ (Outer s i ∨ i = lo) → ν' i = Γ * ν i := fun i hi => if_neg hi
  have hle : ∀ i, ν i ≤ ν' i := fun i => by
    by_cases hi : Outer s i ∨ i = lo
    · rw [e1 i hi]
    · rw [e2 i hi]; exact le_mul_of_one_le_left (st'.pos h i).le hΓ1
  have hup : ∀ i, ν' i ≤ Γ * ν i := fun i => by
    by_cases hi : Outer s i ∨ i = lo
    · rw [e1 i hi]; exact le_mul_of_one_le_left (st'.pos h i).le hΓ1
    · rw [e2 i hi]
  have h0 : 0 ≤ Γ ^ n * C := by positivity
  have h1 : 0 ≤ Γ * K := by positivity
  have hold : ∀ i : Fin n, i.1 < s → Outer s i ∧ Outer s i.rev := fun i hi =>
    ⟨Or.inl hi, outer_rev.2 (Or.inl hi)⟩
  refine ⟨_, ν', by omega, hsp, hdet, fun i => ?_, ?_, fun i hi => ?_, fun i j hi hij hj => ?_⟩
  · unfold stepY
    split_ifs with hi hj
    · rw [e1 i hi]; exact st'.len i
    · subst hj; rw [e2 _ hi]
      exact L1.trans (mul_le_mul_of_nonneg_right hΓ3 (st'.pos h _).le)
    · rw [e2 _ hi]; exact L2 _ _ (st'.len i)
  · calc ∏ i, ν' i ≤ ∏ i, Γ * ν i :=
          prod_le_prod₀ (fun i _ => (st'.pos h i).le.trans (hle i)) fun i _ => hup i
      _ = Γ ^ n * ∏ i, ν i := by rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
      _ ≤ Γ ^ n * C := by gcongr; exact st'.prod
      _ ≤ _ := by linarith
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
    · rw [e1 i (Or.inl (hold i hi).1), e1 _ (Or.inl (hold i hi).2)]
      obtain ⟨p, q, r⟩ := st'.pair i hi
      exact ⟨p, q, by linarith⟩
    · obtain rfl : i = lo := Fin.ext hi
      rw [e1 _ (Or.inr rfl), e2 _ (by tauto)]
      refine ⟨ha0, haθ.le.trans hθ, ?_⟩
      have := (st'.pos h lo.rev).le
      have : ν lo * ν lo.rev ≤ K := le_trans (le_mul_of_one_le_left (by positivity) hc) hbK
      calc ν lo * (Γ * ν lo.rev) = Γ * (ν lo * ν lo.rev) := by ring
        _ ≤ Γ * K := by gcongr
        _ ≤ _ := by linarith
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
    · rw [e1 i (Or.inl (hold i hi).1)]
      exact (st'.mono i j hi hij (by omega)).trans (hle j)
    · obtain rfl : i = lo := Fin.ext hi
      rw [e1 _ (Or.inr rfl)]
      refine (hmin' j ?_).trans (hle j)
      have : s ≤ j.1 := hij
      unfold Outer; omega

lemma peel_fuel (n : ℕ) (c : ℝ) (hc : 1 ≤ c) (f : ℕ) (C : ℝ) (hC : 1 ≤ C) :
    ∃ D : ℝ, ∀ (A : Mat n ℤ) ℓ s y μ, Maj A c ℓ → Stage A ℓ C s y μ → n ≤ 2 * (s + f) + 1 →
      ∃ s' y' μ', Peeled A ℓ D s' y' μ' := by
  set θ := 1 / (2 * c) with hθdef
  have hθ : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := by rw [hθdef, div_le_one (by positivity)]; linarith
  have hθc : c * θ ^ 2 < 1 := by
    have : c * θ ^ 2 = θ / 2 := by rw [hθdef]; field_simp
    linarith
  obtain ⟨D₀, hD₀⟩ := finish_stage n c C θ hc hC hθ
  induction f generalizing C D₀ with
  | zero =>
    refine ⟨D₀, fun A ℓ s y μ h st hf => ⟨s, y, μ, hD₀ A ℓ s y μ h st fun i hi => ?_⟩⟩
    by_contra hlt
    obtain ⟨D, -, hD⟩ := step_stage n c C θ hc hC hθ1 hθc
    obtain ⟨_, _, st'⟩ := hD A ℓ s y μ h st ⟨i, hi, not_le.1 hlt⟩
    have := st'.le; omega
  | succ f ih =>
    obtain ⟨D₁, hD₁, hstep⟩ := step_stage n c C θ hc hC hθ1 hθc
    obtain ⟨D₂, hD₂⟩ := finish_stage n c D₁ θ hc hD₁ hθ
    obtain ⟨D₃, hD₃⟩ := ih D₁ hD₁ D₂ hD₂
    refine ⟨max D₀ D₃, fun A ℓ s y μ h st hf => ?_⟩
    by_cases hmid : ∀ i, ¬ Outer s i → θ ≤ μ i
    · exact ⟨s, y, μ, (hD₀ A ℓ s y μ h st hmid).weaken (le_max_left _ _)⟩
    · push Not at hmid
      obtain ⟨y', μ', st'⟩ := hstep A ℓ s y μ h st hmid
      obtain ⟨s', y'', μ'', p⟩ := hD₃ A ℓ (s + 1) y' μ' h st' (by omega)
      exact ⟨s', y'', μ'', p.weaken (le_max_right _ _)⟩

/-- Reduction to hyperbolic form. -/
theorem exists_peeled (n : ℕ) (c : ℝ) (hc : 1 ≤ c) :
    ∃ D : ℝ, ∀ (A : Mat n ℤ) ℓ (y : Fin n → Fin n → ℤ), Maj A c ℓ → (gram A y).det ≠ 0 →
      ∏ i, ℓ (y i) ≤ 1 → ∃ s y' μ, Peeled A ℓ D s y' μ := by
  obtain ⟨D, hD⟩ := peel_fuel n c hc n 1 le_rfl
  refine ⟨D, fun A ℓ y h hG hp => hD A ℓ 0 y (fun i => ℓ (y i)) h
    ⟨by omega, fun i j hi => ?_, hG, fun i => le_rfl, hp, fun i hi => by omega,
      fun i j hi => by omega⟩ (by omega)⟩
  unfold Outer at hi; have := i.2; omega

end
end Inputs.BB
