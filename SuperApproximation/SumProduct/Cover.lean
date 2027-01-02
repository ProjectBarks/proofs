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

public import SuperApproximation.SumProduct.Base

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
open VF (red rep)

/-! # Covering by random dilates -/

/-- Indicator. -/
def ind (Q : Prop) : ℝ := if Q then 1 else 0

theorem ind_nonneg (Q : Prop) : 0 ≤ ind Q := by unfold ind; split_ifs <;> norm_num
theorem ind_pos {Q : Prop} (h : Q) : ind Q = 1 := ite_eq_left h
theorem ind_neg {Q : Prop} (h : ¬ Q) : ind Q = 0 := ite_eq_right h
theorem sum_ind {X : Type*} (s : Finset X) (Q : X → Prop) [DecidablePred Q] : ∑ x ∈ s, ind (Q x) = #(s.filter Q) := by
  rw [← sum_boole]
  exact sum_congr rfl fun x _ => by unfold ind; congr
theorem prod_ind {κ : Type*} (s : Finset κ) (Q : κ → Prop) :
    ∏ j ∈ s, ind (Q j) = ind (∀ j ∈ s, Q j) := by
  by_cases h : ∀ j ∈ s, Q j
  · rw [ind_pos h]; exact prod_eq_one fun j hj => ind_pos (h j hj)
  · rw [ind_neg h]; push Not at h; obtain ⟨j, hj, hq⟩ := h
    exact prod_eq_zero hj (ind_neg hq)

/-- Sums over dependent products of products. -/
theorem sum_pi_prod {κ : Type*} [Fintype κ] [DecidableEq κ] {X : κ → Type*} [∀ j, Fintype (X j)]
    (f : ∀ j, X j → ℝ) : ∑ x : ∀ j, X j, ∏ j, f j (x j) = ∏ j, ∑ a, f j a :=
  (Fintype.prod_sum f).symm

namespace Pl
variable (P : Pl) (N : ℕ) {k : ℕ}

/-- `∑_{s ≤ N, s ≤ v(d)} q^s`. -/
def cw (d : Fin k → P.L) : ℝ := ∑ s ∈ range (N + 1), (P.q : ℝ) ^ s * ind (P.V.DV s d)

theorem le_cw {d : Fin k → P.L} {s : ℕ} (hs : s ≤ N) (h : P.V.DV s d) :
    (P.q : ℝ) ^ s ≤ P.cw N d := by
  have := single_le_sum (f := fun s : ℕ => (P.q : ℝ) ^ s * ind (P.V.DV s d))
    (fun s _ => mul_nonneg (by positivity) (ind_nonneg _)) (mem_range.2 (Nat.lt_succ_of_le hs))
  simpa [ind_pos h, cw] using this

/-- The number of dilates killing `d`. -/
theorem card_kill (d : Fin k → P.L) (hd : P.V.DV 0 d) :
    (∑ ξ : Fin k → P.V.Q 0 N, ind (P.V.D N ((fun j => rep (ξ j)) ⬝ᵥ d))) * (P.q : ℝ) ^ N ≤
      Fintype.card (Fin k → P.V.Q 0 N) * P.cw N d := by
  rw [sum_ind]
  by_cases hN : P.V.DV N d
  · gcongr
    · exact card_le_univ _
    · exact P.le_cw N le_rfl hN
  obtain ⟨v, l, hv0, hvN, hv, hl⟩ := P.V.exists_exv hd hN
  lift v to ℕ using hv0
  have hvN' : v ≤ N := by omega
  have hex : P.V.Ex v (d l) := ⟨hv l, hl⟩
  set K := ({ξ | P.V.D N ((fun j => rep (ξ j)) ⬝ᵥ d)} : Finset (Fin k → P.V.Q 0 N))
  let o : (Fin k → P.V.Q 0 N) → (Fin k → P.V.Q 0 N) := fun ξ => Function.update ξ l 0
  have hsplit : ∀ ξ : Fin k → P.V.Q 0 N,
      (fun j => rep (ξ j)) ⬝ᵥ d = (fun j => rep (o ξ j)) ⬝ᵥ d + (rep (ξ l) - rep (0 : P.V.Q 0 N)) * d l := by
    intro ξ
    rw [dotProduct, dotProduct, ← add_sum_erase _ _ (mem_univ l),
      ← add_sum_erase _ (fun j => rep (o ξ j) * d j) (mem_univ l)]
    have : ∑ j ∈ univ.erase l, rep (o ξ j) * d j = ∑ j ∈ univ.erase l, rep (ξ j) * d j :=
      sum_congr rfl fun j hj => by simp [o, ne_of_mem_erase hj]
    rw [this]; simp only [o, Function.update_self]; ring
  have hfib : #K ≤ P.q ^ v * #(univ.image o) := by
    refine card_le_mul_card_image_of_maps_to (fun ξ _ => mem_image_of_mem o (mem_univ ξ)) _ ?_
    intro a _
    rcases ({ξ ∈ K | o ξ = a}).eq_empty_or_nonempty with h0 | ⟨ξ₀, h₀⟩
    · simp [h0]
    rw [← P.card_Q, ← VF.card_Q_mul hvN' hex |> fun e => (Nat.card_eq_fintype_card.symm.trans e :
      Fintype.card {g : P.V.Q 0 N // P.V.D N (rep g * d l)} = _).trans (Nat.card_eq_fintype_card)]
    have key : ∀ ξ ∈ ({ξ ∈ K | o ξ = a}), P.V.D N (rep (ξ l - ξ₀ l) * d l) := by
      intro ξ hξ
      obtain ⟨h1, h2⟩ := mem_filter.1 hξ
      obtain ⟨h3, h4⟩ := mem_filter.1 h₀
      have h1 := (mem_filter.1 h1).2
      have h3 := (mem_filter.1 h3).2
      rw [hsplit, h2] at h1; rw [hsplit, h4] at h3
      have h5 : P.V.D N (rep (ξ l - ξ₀ l) - (rep (ξ l) - rep (ξ₀ l))) :=
        (VF.red_eq_iff (VF.rep_mem _) (P.V.sub (VF.rep_mem _) (VF.rep_mem _))).1
          (by rw [VF.red_rep, VF.red_sub (VF.rep_mem _) (VF.rep_mem _), VF.red_rep, VF.red_rep])
      convert P.V.add (P.V.sub h1 h3) (P.V.mul' h5 (hd l) (by omega)) using 1
      ring
    rw [← card_univ, ← card_attach]
    exact card_le_card_of_injOn (fun ξ => ⟨ξ.1 l - ξ₀ l, key _ ξ.2⟩) (fun _ _ => mem_univ _)
      fun ξ _ ξ' _ e => by
        have e1 : ξ.1 l = ξ'.1 l := sub_left_injective (congrArg Subtype.val e)
        have e2 : o ξ.1 = o ξ'.1 := (mem_filter.1 ξ.2).2.trans (mem_filter.1 ξ'.2).2.symm
        refine Subtype.ext (funext fun j => ?_)
        by_cases hj : j = l
        · rw [hj, e1]
        · simpa [o, hj] using congrFun e2 j
  have himg : #(univ.image o) * P.q ^ N ≤ Fintype.card (Fin k → P.V.Q 0 N) := by
    rw [← P.card_Q N, ← card_univ (α := P.V.Q 0 N), ← card_product]
    refine card_le_card_of_injOn (fun t => Function.update t.1 l t.2) (fun _ _ => mem_univ _) ?_
    rintro ⟨a, g⟩ ha ⟨a', g'⟩ ha' e
    obtain ⟨ξ, -, rfl⟩ := mem_image.1 (mem_product.1 ha).1
    obtain ⟨ξ', -, rfl⟩ := mem_image.1 (mem_product.1 ha').1
    simp only [o] at e ⊢
    have := congrFun e l
    simp only [Function.update_self] at this
    subst this
    congr 1
    simpa [o] using congrArg o e
  have h1 : #K * P.q ^ N ≤ Fintype.card (Fin k → P.V.Q 0 N) * P.q ^ v :=
    calc _ ≤ P.q ^ v * #(univ.image o) * P.q ^ N := by gcongr
      _ = #(univ.image o) * P.q ^ N * P.q ^ v := by ring
      _ ≤ _ := by gcongr
  calc _ ≤ (Fintype.card (Fin k → P.V.Q 0 N) : ℝ) * (P.q : ℝ) ^ v := by exact_mod_cast h1
    _ ≤ _ := by gcongr; exact P.le_cw N hvN' hv

end Pl

/-- If there are few collisions, the differences of the image fill the group. -/
theorem exists_sub_of_coll {T G : Type*} [Fintype T] [AddCommGroup G] [Fintype G] (f : T → G)
    (h : (∑ t, ∑ t', ind (f t = f t')) * Fintype.card G < 2 * (Fintype.card T : ℝ) ^ 2) (g : G) :
    ∃ t t', f t - f t' = g := by
  let m : G → ℝ := fun g => ∑ t, ind (f t = g)
  have h1 : ∑ g, m g = Fintype.card T := by
    simp only [m]; rw [sum_comm]; simp [ind]
  have h2 : ∑ g, m g ^ 2 = ∑ t, ∑ t', ind (f t = f t') := by
    have : ∀ g, m g ^ 2 = ∑ t, ind (f t = g) * m g := fun g => by rw [sq, ← sum_mul]
    simp only [this]; rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    simp [ind, m, eq_comm]
  let I : Finset G := univ.image f
  have h3 : ∑ g ∈ I, m g = ∑ g, m g := sum_subset (subset_univ _) fun g _ hg =>
    sum_eq_zero fun t _ => ind_neg fun e => hg (e ▸ mem_image_of_mem f (mem_univ t))
  have h4 : ∑ g ∈ I, m g ^ 2 = ∑ g, m g ^ 2 := sum_subset (subset_univ _) fun g _ hg => by
    have : m g = 0 := sum_eq_zero fun t _ => ind_neg fun e => hg (e ▸ mem_image_of_mem f (mem_univ t))
    simp [this]
  have h5 := sq_sum_le_card_mul_sum_sq (s := I) (f := m)
  rw [h3, h4, h1, h2] at h5
  have h6 : Fintype.card G < 2 * #I := by
    by_contra hc
    have hc' : 2 * (#I : ℝ) ≤ Fintype.card G := by exact_mod_cast not_lt.1 hc
    have h0 : 0 ≤ ∑ t, ∑ t', ind (f t = f t') :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => ind_nonneg _
    nlinarith
  obtain ⟨a, ha, b, hb, rfl⟩ : ∃ a ∈ I, ∃ b ∈ I, a - b = g := by
    by_contra hc
    have hd : Disjoint I (I.image (· + g)) := disjoint_left.2 fun a ha _ => by
      obtain ⟨b, hb, rfl⟩ := mem_image.1 ‹_›
      exact hc ⟨_, ha, b, hb, add_sub_cancel_left b g⟩
    have := card_le_univ (I ∪ I.image (· + g))
    rw [card_union_of_disjoint hd, card_image_of_injective _ (add_left_injective g)] at this
    omega
  obtain ⟨t, -, rfl⟩ := mem_image.1 ha
  obtain ⟨t', -, rfl⟩ := mem_image.1 hb
  exact ⟨t, t', rfl⟩

namespace Sys
variable {ι Ω E : Type} [CommRing E] [Fintype ι] [Fintype Ω] (S : Sys ι Ω E) (N : ι → ℕ) (k : ℕ)

/-- The group covered. -/
abbrev G : Type := ∀ i, (S.V i).Q 0 (N i)

/-- Dilates. -/
abbrev Xi : Type := ∀ i, Fin k → (S.V i).Q 0 (N i)

/-- The vector of a tuple. -/
def tv (t : Fin k → Ω) : S.GV k := fun i j => S.y (t j) i

/-- The value of a tuple. -/
def val (ξ : S.Xi N k) (t : Fin k → Ω) : S.G N := fun i => red 0 _ ((fun j => rep (ξ i j)) ⬝ᵥ S.tv k t i)

/-- The bound on the collision energy. -/
def energy (β : ℝ) : ℝ :=
  ∏ i, ∑ s ∈ range (N i + 1), ((S.P i).q : ℝ) ^ s * exp (-(k * β) * (s * (S.P i).lp))

variable {S N k}

theorem tv_int (t : Fin k → Ω) (i : ι) : (S.V i).DV 0 (S.tv k t i) := fun j => S.int _ i

theorem xi_int (ξ : S.Xi N k) (i : ι) : (S.V i).DV 0 fun j => rep (ξ i j) := fun j => VF.rep_mem _

theorem _root_.SumProduct.dot0 {L : Type} [Field L] {V : VF L} {k : ℕ} {a b : Fin k → L}
    (ha : V.DV 0 a) (hb : V.DV 0 b) : V.D 0 (a ⬝ᵥ b) := V.dot ha hb le_rfl

theorem val_eq_iff (ξ : S.Xi N k) (t t' : Fin k → Ω) : S.val N k ξ t = S.val N k ξ t' ↔
    ∀ i, (S.V i).D (N i) ((fun j => rep (ξ i j)) ⬝ᵥ (S.tv k t - S.tv k t') i) := by
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  rw [val, val, VF.red_eq_iff (dot0 (xi_int ξ i) (tv_int t i))
    (dot0 (xi_int ξ i) (tv_int t' i)), Pi.sub_apply, dotProduct_sub]

theorem card_G : (Fintype.card (S.G N) : ℝ) = ∏ i, ((S.P i).q : ℝ) ^ N i := by
  rw [Fintype.card_pi]; push_cast
  exact prod_congr rfl fun i _ => by rw [(S.P i).card_Q]; push_cast; rfl

theorem coll_le (t t' : Fin k → Ω) :
    (∑ ξ : S.Xi N k, ind (S.val N k ξ t = S.val N k ξ t')) * Fintype.card (S.G N) ≤
      Fintype.card (S.Xi N k) * ∏ i, (S.P i).cw (N i) ((S.tv k t - S.tv k t') i) := by
  have e : ∀ ξ : S.Xi N k, ind (S.val N k ξ t = S.val N k ξ t') =
      ∏ i, ind ((S.V i).D (N i) ((fun j => rep (ξ i j)) ⬝ᵥ (S.tv k t - S.tv k t') i)) := fun ξ => by
    rw [prod_ind]; simp [val_eq_iff]
  simp only [e]
  rw [sum_pi_prod (X := fun i => Fin k → (S.V i).Q 0 (N i))
    fun i ξ => ind ((S.V i).D (N i) ((fun j => rep (ξ j)) ⬝ᵥ (S.tv k t - S.tv k t') i)), card_G,
    ← prod_mul_distrib, Fintype.card_pi, Nat.cast_prod, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun i _ => mul_nonneg (sum_nonneg fun _ _ => ind_nonneg _) (by positivity))
    fun i _ => (S.P i).card_kill (N i) _ ((S.V i).dv_sub (tv_int t i) (tv_int t' i))

theorem cw_eq (i : ι) (d : Fin k → (S.P i).L) : (S.P i).cw (N i) d =
    ∑ s : Fin (N i + 1), ((S.P i).q : ℝ) ^ (s : ℕ) * ∏ j, ind ((S.V i).D (s : ℕ) (d j)) := by
  rw [Pl.cw, ← Fin.sum_univ_eq_sum_range]
  simp [prod_ind, VF.DV]

theorem sum_tuple_le {β : ℝ} (h : S.NC β N) (t' : Fin k → Ω) (n : ι → ℕ) (hn : ∀ i, n i ≤ N i) :
    ∑ t : Fin k → Ω, ∏ j, ind (∀ i, (S.V i).D (n i) (S.y (t j) i - S.y (t' j) i)) ≤
      Fintype.card (Fin k → Ω) * exp (-β * S.len n) ^ k := by
  rw [sum_pi_prod (X := fun _ : Fin k => Ω)
    fun j ω => ind (∀ i, (S.V i).D (n i) (S.y ω i - S.y (t' j) i))]
  calc _ ≤ ∏ _j : Fin k, exp (-β * S.len n) * Fintype.card Ω :=
        prod_le_prod₀ (fun j _ => sum_nonneg fun _ _ => ind_nonneg _) fun j _ => by
          rw [sum_ind]; exact h n (S.y (t' j)) hn
    _ = _ := by simp [mul_pow, mul_comm]

theorem sum_cw_le {β : ℝ} (h : S.NC β N) (t' : Fin k → Ω) :
    ∑ t : Fin k → Ω, ∏ i, (S.P i).cw (N i) ((S.tv k t - S.tv k t') i) ≤
      Fintype.card (Fin k → Ω) * S.energy N k β := by
  have e0 : ∀ t : Fin k → Ω, ∏ i, (S.P i).cw (N i) ((S.tv k t - S.tv k t') i) =
      ∑ s : ∀ i, Fin (N i + 1), ∏ i, ((S.P i).q : ℝ) ^ (s i : ℕ) *
        ∏ j, ind ((S.V i).D (s i : ℕ) ((S.tv k t - S.tv k t') i j)) := fun t => by
    simp only [cw_eq]
    exact Fintype.prod_sum _
  have e1 : S.energy N k β = ∑ s : ∀ i, Fin (N i + 1), ∏ i,
      ((S.P i).q : ℝ) ^ (s i : ℕ) * exp (-(k * β) * ((s i : ℕ) * (S.P i).lp)) := by
    rw [energy]
    simp only [← Fin.sum_univ_eq_sum_range]
    exact Fintype.prod_sum _
  simp only [e0]
  rw [sum_comm, e1, mul_sum]
  refine sum_le_sum fun s _ => ?_
  let n : ι → ℕ := fun i => s i
  have hn : ∀ i, n i ≤ N i := fun i => Nat.lt_succ_iff.1 (s i).2
  have e : ∀ t : Fin k → Ω, ∏ i, ((S.P i).q : ℝ) ^ (s i : ℕ) *
      ∏ j, ind ((S.V i).D (s i : ℕ) ((S.tv k t - S.tv k t') i j)) =
      (∏ i, ((S.P i).q : ℝ) ^ (s i : ℕ)) *
        ∏ j, ind (∀ i, (S.V i).D (n i) (S.y (t j) i - S.y (t' j) i)) := fun t => by
    rw [prod_mul_distrib, prod_comm]; simp [prod_ind, n, tv]
  simp only [e]
  rw [← mul_sum, prod_mul_distrib, ← Real.exp_sum]
  have e2 : ∑ i, -(k * β) * ((s i : ℕ) * (S.P i).lp) = k * (-β * S.len n) := by
    rw [len, mul_sum, mul_sum]; exact sum_congr rfl fun i _ => by ring
  rw [e2, Real.exp_nat_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (sum_tuple_le h t' n hn) (prod_nonneg fun _ _ => by positivity)

theorem _root_.SumProduct.exists_avg_lt {X T : Type*} [Fintype X] [Fintype T] (C : X → T → T → ℝ)
    (D : T → T → ℝ) (g b e : ℝ) (hX : (0 : ℝ) < Fintype.card X) (hT : (0 : ℝ) < Fintype.card T)
    (he : e < b)
    (h2 : ∀ t t', (∑ ξ, C ξ t t') * g ≤ Fintype.card X * D t t')
    (h3 : ∀ t', ∑ t, D t t' ≤ Fintype.card T * e) :
    ∃ ξ, (∑ t, ∑ t', C ξ t t') * g < b * (Fintype.card T : ℝ) ^ 2 := by
  by_contra hc
  push Not at hc
  have h1 := sum_le_sum fun ξ (_ : ξ ∈ univ) => hc ξ
  have h4 : ∑ ξ, (∑ t, ∑ t', C ξ t t') * g = ∑ t', ∑ t, (∑ ξ, C ξ t t') * g := by
    simp only [← sum_mul]
    congr 1
    calc ∑ ξ, ∑ t, ∑ t', C ξ t t' = ∑ t, ∑ ξ, ∑ t', C ξ t t' := sum_comm
      _ = ∑ t, ∑ t', ∑ ξ, C ξ t t' := sum_congr rfl fun _ _ => sum_comm
      _ = _ := sum_comm
  have h5 : ∑ t', ∑ t, (∑ ξ, C ξ t t') * g ≤
      ∑ _t' : T, (Fintype.card X : ℝ) * (Fintype.card T * e) :=
    sum_le_sum fun t' _ => (sum_le_sum fun t _ => h2 t t').trans (by
      rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (h3 t') hX.le)
  rw [h4] at h1
  have h6 := h1.trans h5
  simp only [sum_const, card_univ, nsmul_eq_mul] at h6
  have : 0 < (Fintype.card X : ℝ) * (Fintype.card T : ℝ) ^ 2 := by positivity
  nlinarith

/-- **Covering.** There are dilates `ξ` and a section `σ` of `x ↦ ξ ⬝ x`. -/
theorem exists_cover {β : ℝ} (h : S.NC β N) (hE : S.energy N k β < 2) [Nonempty Ω] :
    ∃ (ξ : S.GV k) (σ : S.G N → S.GV k), (∀ i, (S.V i).DV 0 (ξ i)) ∧
      (∀ g i, (S.V i).DV 0 (σ g i)) ∧ (∀ g, S.RlV 1 1 (σ g)) ∧
      ∀ g i, red 0 (N i) (ξ i ⬝ᵥ σ g i) = g i := by
  have hT : (0 : ℝ) < Fintype.card (Fin k → Ω) := by exact_mod_cast Fintype.card_pos
  have hX : (0 : ℝ) < Fintype.card (S.Xi N k) := by exact_mod_cast Fintype.card_pos
  obtain ⟨ξ, hξ⟩ := exists_avg_lt (fun ξ t t' => ind (S.val N k ξ t = S.val N k ξ t')) _
    _ 2 _ hX hT hE (coll_le (S := S) (k := k) (N := N)) (sum_cw_le h)
  choose t t' ht using exists_sub_of_coll _ hξ
  refine ⟨fun i j => rep (ξ i j), fun g => S.tv k (t g) - S.tv k (t' g), xi_int ξ,
    fun g i => (S.V i).dv_sub (tv_int _ i) (tv_int _ i), fun g j => Rl.diff _ _, fun g i => ?_⟩
  conv_rhs => rw [← ht g]
  dsimp only
  rw [Pi.sub_apply, dotProduct_sub, VF.red_sub (dot0 (xi_int ξ i) (tv_int _ i))
    (dot0 (xi_int ξ i) (tv_int _ i))]
  rfl

end Sys

end

end SumProduct
