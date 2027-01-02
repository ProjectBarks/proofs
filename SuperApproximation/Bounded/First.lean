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

public import SuperApproximation.Bounded.Extract

/-!
# Filling the first congruence layer

From a bounded section of the reduction modulo `∏ I` we extract boundedly many elements of
the first layer whose orbits generate the whole layer at most primes of `I`, and then fill
that layer simultaneously at these primes.
-/

@[expose] public section

set_option linter.all false

namespace Expansion

open Finset SuperApproximation Shared
open Real (exp log)
open scoped commutatorElement

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

/-! ### Tools -/

theorem ofFn_mem_ball {Γ : Type*} [Group Γ] {A : Set Γ} {n C : ℕ} {f : Fin n → Γ}
    (h : ∀ i, f i ∈ ball A C) : (List.ofFn f).prod ∈ ball A (n * C) := by
  simpa using prod_mem_ball (List.ofFn f) fun a ha => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha; exact h i

theorem conj_mem_ball {Γ : Type*} [Group Γ] {A : Set Γ} {C D : ℕ} {g h : Γ}
    (hg : g ∈ ball A C) (hh : h ∈ ball A D) : g * h * g⁻¹ ∈ ball A (C + D + C) :=
  mul_mem_ball (mul_mem_ball hg hh) (inv_mem_ball hg)

theorem cprod_mem_ball {Γ : Type*} [Group Γ] {A : Set Γ} {n C : ℕ} {a b : Fin n → Γ}
    (ha : ∀ i, a i ∈ ball A C) (hb : ∀ i, b i ∈ ball A C) :
    cprod a b ∈ ball A (n * (4 * C)) := ofFn_mem_ball fun i => comm_mem_ball (ha i) (hb i)

/-- Choice at the members of a finite set. -/
theorem choose_on {α : Type*} [Nonempty α] (J : Finset ℕ) {P : ℕ → α → Prop}
    (h : ∀ p ∈ J, ∃ a, P p a) : ∃ a : ℕ → α, ∀ p ∈ J, P p (a p) := by
  have : ∀ p, ∃ a, p ∈ J → P p a := fun p => by
    by_cases hp : p ∈ J
    · exact (h p hp).imp fun _ => fun h _ => h
    · exact ⟨Classical.ofNonempty, fun h => absurd h hp⟩
  exact Classical.axiomOfChoice this

/-- Choice of a dependent object at the members of a finite set. -/
theorem choose_on' {α : ℕ → Type*} [∀ p, Inhabited (α p)] (J : Finset ℕ)
    {P : ∀ p, α p → Prop} (h : ∀ p ∈ J, ∃ a, P p a) : ∃ a : ∀ p, α p, ∀ p ∈ J, P p (a p) := by
  have : ∀ p, ∃ a, p ∈ J → P p a := fun p => by
    by_cases hp : p ∈ J
    · exact (h p hp).imp fun _ => fun h _ => h
    · exact ⟨default, fun h => absurd h hp⟩
  exact Classical.axiomOfChoice this

/-! ### Sizes of subgroups of `(ℤ/p)^D` -/

section Size
variable {p D : ℕ}

theorem card_rvec (hp : p ≠ 0) : Nat.card (RVec p D) = p ^ D := by
  simp [Nat.card_fun]

theorem exists_card_sub (hp : p.Prime) (W : AddSubgroup (RVec p D)) :
    ∃ k ≤ D, Nat.card W = p ^ k :=
  (Nat.dvd_prime_pow hp).1 (card_rvec (D := D) hp.ne_zero ▸ W.card_addSubgroup_dvd_card)

theorem mul_card_le_of_lt (hp : p.Prime) {W W' : AddSubgroup (RVec p D)} (h : W < W') :
    p * Nat.card W ≤ Nat.card W' := by
  have := NeZero.mk hp.ne_zero
  obtain ⟨a, -, ha⟩ := exists_card_sub hp W
  obtain ⟨b, -, hb⟩ := exists_card_sub hp W'
  have hlt : Nat.card W < Nat.card W' := by
    refine lt_of_le_of_ne (Nat.le_of_dvd Nat.card_pos (AddSubgroup.card_dvd_of_le h.le))
      fun e => h.ne (AddSubgroup.eq_of_le_of_card_ge h.le e.ge)
  rw [ha, hb] at hlt ⊢
  rw [← pow_succ']
  exact Nat.pow_le_pow_right hp.pos ((Nat.pow_lt_pow_iff_right hp.one_lt).1 hlt)

theorem log_card_sub_le (hp : p.Prime) (W : AddSubgroup (RVec p D)) :
    log (Nat.card W) ≤ D * log p := by
  obtain ⟨k, hk, e⟩ := exists_card_sub hp W
  rw [e, Nat.cast_pow, Real.log_pow]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) (Real.log_natCast_nonneg _)

theorem log_card_sub_add_le (hp : p.Prime) {W W' : AddSubgroup (RVec p D)} (h : W < W') :
    log (Nat.card W) + log p ≤ log (Nat.card W') := by
  have := NeZero.mk hp.ne_zero
  rw [add_comm, ← Real.log_mul (Nat.cast_ne_zero.2 hp.ne_zero)
    (Nat.cast_ne_zero.2 Nat.card_pos.ne')]
  exact Real.log_le_log (mul_pos (Nat.cast_pos.2 hp.pos) (Nat.cast_pos.2 Nat.card_pos)) (by exact_mod_cast mul_card_le_of_lt hp h)

theorem log_card_sub_mono (hp : p.Prime) {W W' : AddSubgroup (RVec p D)} (h : W ≤ W') :
    log (Nat.card W) ≤ log (Nat.card W') := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  · linarith [log_card_sub_add_le hp h, Real.log_natCast_nonneg p]

end Size

/-! ### Mixing modulo `p` -/

section Mix
variable {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} (M : Model q₀ d Ω)

theorem cprod_mem_commutator {G : Type*} [Group G] {n : ℕ} (a b : Fin n → G) :
    cprod a b ∈ commutator G :=
  list_prod_mem fun c hc => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hc
    exact Subgroup.commutator_mem_commutator trivial trivial

/-- The parameters for mixing. -/
theorem mix_params {κ : ℝ} (hκ : 0 < κ) (D : ℕ) : ∃ (e r p₀ : ℕ), 0 < e ∧ ∀ p : ℕ, p₀ < p →
    8 * exp (log p / e) ^ 3 ≤ (p : ℝ) ^ κ ∧ ((p ^ D : ℕ) : ℝ) ≤ exp (log p / e) ^ r := by
  obtain ⟨e, he, hκe⟩ := exists_nat_ge_div 4 hκ
  have he' : (0 : ℝ) < e := Nat.cast_pos.2 he
  obtain ⟨N, hN⟩ := exists_le_mul_log (log 8) (τ := 1 / e) (by positivity)
  refine ⟨e, e * D, N, he, fun p hp => ⟨?_, ?_⟩⟩
  · rw [rpow_exp (lt_of_le_of_lt (Nat.zero_le _) hp), ← Real.exp_nat_mul,
      ← Real.exp_log (show (0 : ℝ) < 8 by norm_num), ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 := hN p hp.le
    have h2 : 4 / e ≤ κ := by rw [div_le_iff₀ he']; linarith
    have h3 := mul_le_mul_of_nonneg_right h2 (Real.log_natCast_nonneg p)
    have : (1 / e : ℝ) * log p + (3 : ℕ) * (log p / e) = 4 / e * log p := by push_cast; ring
    linarith
  · rw [← Real.exp_nat_mul, Nat.cast_pow, ← Real.rpow_natCast, rpow_exp (lt_of_le_of_lt
      (Nat.zero_le _) hp)]
    refine le_of_eq (congrArg _ ?_)
    push_cast; field_simp

/-- The number of growth rounds needed to fill a layer. -/
theorem exists_mix (hS : StrongC) (hFa : FactorsC) (hQ : QuasiC) (hGo : GowersC) :
    ∃ r p₀ : ℕ, ∀ p, p.Prime → ¬ p ∣ q₀ → p₀ < p → ∃ K : ℝ, 0 ≤ K ∧
      Mixes (mquot M p).G K ∧ ((p ^ M.𝔤.D : ℕ) : ℝ) ≤ K ^ r := by
  obtain ⟨C, p₁, hC⟩ := exists_width_one M hS hFa
  obtain ⟨κ, hκ, hQ⟩ := hQ q₀ d Ω M
  obtain ⟨p₂, hQ⟩ := hQ 1
  obtain ⟨e, r, p₃, -, hpar⟩ := mix_params hκ M.𝔤.D
  refine ⟨r, max p₁ (max p₂ p₃), fun p hp hq hlt => ?_⟩
  obtain ⟨h1, h23⟩ := max_lt_iff.1 hlt
  obtain ⟨h2, h3⟩ := max_lt_iff.1 h23
  have hm := prime_mem_moduli hp hq
  obtain ⟨hK, hr⟩ := hpar p h3
  have hcomm : commutator (mquot M p).G = ⊤ := eq_top_iff.2 fun x _ => by
    obtain ⟨g, rfl⟩ := (mquot M p).surj x
    obtain ⟨a, b, e⟩ := hC {p} (by simpa [PSet] using ⟨hp, hq, h1⟩) g
    rw [prod_singleton] at e
    rw [← (mquot_eq_iff M hm _ _).2 e, map_cprod]
    exact cprod_mem_commutator _ _
  have hbot : (M.ker p).map (mquot M p).π = ⊥ :=
    (Subgroup.map_eq_bot_iff _).2 fun g hg => (mquot_eq_one M hm g).2 hg
  have hqr := hQ p hp hq h2 _ (mquot M p).π (M.ker p) (mquot M p).surj hcomm le_rfl
    (by rw [hbot]; exact bot_le) (by rw [hbot]; simp)
  exact ⟨_, (Real.exp_pos _).le, mixes_of_quasirandom hGo
    (Real.rpow_pos_of_pos (Nat.cast_pos.2 hp.pos) _) hqr (Real.exp_pos _) hK, hr⟩

end Mix

/-! ### Amplification across primes -/

section Model
variable {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} (M : Model q₀ d Ω)

open Classical in
/-- The invariant subgroup of the first layer generated by the vectors of `u`. -/
def gen1 (p : ℕ) {t : ℕ} (u : Fin t → gen Ω) : AddSubgroup (RVec p M.𝔤.D) :=
  if G : Good M p then G.act.ospan fun i => lvec M p 1 (u i) else ⊥

variable {M}

theorem Good.gen1_eq {p : ℕ} (G : Good M p) {t : ℕ} (u : Fin t → gen Ω) :
    gen1 M p u = G.act.ospan fun i => lvec M p 1 (u i) := dite_eq_left G

theorem Good.mem_gen1 {p : ℕ} (G : Good M p) {t : ℕ} (u : Fin t → gen Ω) (i : Fin t) :
    lvec M p 1 (u i) ∈ gen1 M p u := by
  have := G.neZero
  rw [G.gen1_eq, ← G.act.one (lvec M p 1 (u i))]
  exact GAct.mem_ospan (fun i => lvec M p 1 (u i)) 1 i

theorem Good.gen1_le {p : ℕ} (G : Good M p) {t t' : ℕ} {u : Fin t → gen Ω}
    {u' : Fin t' → gen Ω} (h : ∀ i, lvec M p 1 (u i) ∈ gen1 M p u') :
    gen1 M p u ≤ gen1 M p u' := by
  have := G.neZero
  rw [G.gen1_eq] at h ⊢
  rw [G.gen1_eq]
  exact GAct.ospan_le h

/-- The product selected by `b`. -/
def bprod {Γ : Type*} [Group Γ] {m : ℕ} (v : Fin m → Γ) (b : Fin m → Bool) : Γ :=
  (List.ofFn fun i => if b i then v i else 1).prod

theorem lv_bprod {p j m : ℕ} (G : Good M p) (hj : 1 ≤ j) {v : Fin m → gen Ω}
    {x : Fin m → RVec p M.𝔤.D} (h : ∀ i, Lv M p j (v i) (x i)) (b : Fin m → Bool) :
    Lv M p j (bprod v b) (bsum x b) :=
  Lv.ofFn_prod G hj fun i => by
    split_ifs
    exacts [h i, Lv.one G]

/-- `u` consists of `t` elements of `ker (∏ I)` of length at most `C`. -/
def Seeds (M : Model q₀ d Ω) (I : Finset ℕ) (A : Set (gen Ω)) (C t : ℕ) : Type :=
  {u : Fin t → gen Ω // ∀ i, u i ∈ ball A C ∧ u i ∈ M.ker (∏ p ∈ I, p)}

open Classical in
/-- The primes at which the seeds do not generate the first layer. -/
def unfin (M : Model q₀ d Ω) (I : Finset ℕ) {t : ℕ} (u : Fin t → gen Ω) : Finset ℕ :=
  {p ∈ I | gen1 M p u ≠ ⊤}

theorem mem_unfin {I : Finset ℕ} {t p : ℕ} {u : Fin t → gen Ω} :
    p ∈ unfin M I u ↔ p ∈ I ∧ gen1 M p u ≠ ⊤ := by
  classical
  exact mem_filter

/-- The potential. -/
def pot1 (M : Model q₀ d Ω) (I : Finset ℕ) {t : ℕ} (u : Fin t → gen Ω) : ℝ :=
  ∑ p ∈ I, log (Nat.card (gen1 M p u))

namespace ESet
variable {C p₀ : ℕ} {I : Finset ℕ} (E : ESet M C p₀ I)
include E

/-- One round of amplification. -/
theorem round {sec : (mquot M (∏ p ∈ I, p)).G → gen Ω}
    (hs : ∀ x, (mquot M (∏ p ∈ I, p)).π (sec x) = x) {A : Set (gen Ω)} {C₀ t m : ℕ} (hm : 2000 ≤ m)
    (hb : ∀ x, sec x ∈ ball A C₀) (s : Seeds M I A (m * (C₀ + C₀ + C₀)) t) :
    ∃ s' : Seeds M I A (m * (C₀ + C₀ + C₀)) (t + 1),
      unfin M I s'.1 ⊆ unfin M I s.1 ∧
      pot1 M I s.1 + 1 / 4 * ∑ p ∈ unfin M I s.1, log p ≤ pot1 M I s'.1 := by
  classical
  have hdef : ∀ z, sdef sec z ∈ M.ker (∏ p ∈ I, p) := fun z =>
    (mquot_eq_one M E.pset.moduli _).1 (sdef_mem_ker hs z)
  have hlv : ∀ p ∈ I, ∀ z, Lv M p 1 (sdef sec z) (lvec M p 1 (sdef sec z)) := fun p hp z =>
    (E.good p hp).lv_one ((E.pset.mem_ker _).1 (hdef z) p hp)
  let Q := (mquot M (∏ p ∈ I, p)).G
  obtain ⟨ω, hω⟩ := Calculus.exists_weight_ge (Ω := (Fin m → Q × Q) × (Fin m → Bool))
    (unfin M I s.1) (fun p => log p) (fun _ _ => Real.log_natCast_nonneg _)
    (fun ω p => bsum (fun i => lvec M p 1 (sdef sec (ω.1 i))) ω.2 ∉ gen1 M p s.1) (1 / 4)
    fun p hp => by
      obtain ⟨hp, hne⟩ := mem_unfin.1 hp
      have G := E.good p hp
      refine quarter_le_bsum (fun z => lvec M p 1 (sdef sec z)) _ (by omega) ?_
      refine le_trans ?_ (Nat.mul_le_mul_right _ hm)
      convert E.freq hp hs (W := gen1 M p s.1) (by rw [G.gen1_eq]; exact G.invSub_ospan _) hne
  set g := bprod (fun i => sdef sec (ω.1 i)) ω.2 with hg
  have hgb : g ∈ ball A (m * (C₀ + C₀ + C₀)) := ofFn_mem_ball fun i => by
    split_ifs
    · exact mul_mem_ball (mul_mem_ball (hb _) (hb _)) (inv_mem_ball (hb _))
    · exact one_mem_ball
  have hgk : g ∈ M.ker (∏ p ∈ I, p) := list_prod_mem fun c hc => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hc
    split_ifs
    exacts [hdef _, one_mem _]
  let u' : Fin (t + 1) → gen Ω := Fin.cons g s.1
  have hle : ∀ p ∈ I, gen1 M p s.1 ≤ gen1 M p u' := fun p hp =>
    (E.good p hp).gen1_le fun i => (E.good p hp).mem_gen1 u' i.succ
  refine ⟨⟨u', Fin.cases ⟨hgb, hgk⟩ s.2⟩, fun p hp => ?_, ?_⟩
  · obtain ⟨hp, hne⟩ := mem_unfin.1 hp
    exact mem_unfin.2 ⟨hp, fun e => hne (top_le_iff.1 (e ▸ hle p hp))⟩
  refine (add_le_add_right hω _).trans ?_
  rw [← le_sub_iff_add_le', pot1, pot1, ← sum_sub_distrib]
  refine le_trans (sum_le_sum fun p hp => ?_) (sum_le_sum_of_subset_of_nonneg
    (fun p hp => (mem_unfin.1 (mem_filter.1 hp).1).1) fun p hp _ =>
      sub_nonneg.2 (log_card_sub_mono (E.good p hp).prime (hle p hp)))
  have hpI := (mem_unfin.1 (mem_filter.1 hp).1).1
  have G := E.good p hpI
  rw [le_sub_iff_add_le']
  refine log_card_sub_add_le G.prime (lt_of_le_not_ge (hle p hpI) fun h' =>
    (mem_filter.1 hp).2 (h' ?_))
  have := G.mem_gen1 u' 0
  rwa [show lvec M p 1 (u' 0) = _ from (lv_bprod G le_rfl (fun i => hlv p hpI (ω.1 i))
    ω.2).lvec_eq G le_rfl] at this

/-- After `T` rounds the seeds generate the first layer at most primes. -/
theorem seeds {sec : (mquot M (∏ p ∈ I, p)).G → gen Ω}
    (hs : ∀ x, (mquot M (∏ p ∈ I, p)).π (sec x) = x) {A : Set (gen Ω)} {C₀ m T : ℕ}
    (hm : 2000 ≤ m) (hb : ∀ x, sec x ∈ ball A C₀) {θ : ℝ} (hθ : 0 < θ)
    (hT : 4 * (M.𝔤.D : ℝ) < T * θ) :
    ∃ s : Seeds M I A (m * (C₀ + C₀ + C₀)) T, lsum (unfin M I s.1) ≤ θ * lsum I := by
  let s₀ : Seeds M I A (m * (C₀ + C₀ + C₀)) 0 := ⟨Fin.elim0, fun i => i.elim0⟩
  rcases (lsum_nonneg I).eq_or_lt with h0 | h0
  · refine ⟨⟨fun _ => 1, fun _ => ⟨one_mem_ball, one_mem _⟩⟩, ?_⟩
    rw [← h0, mul_zero, h0]
    exact lsum_mono fun p hp => (mem_unfin.1 hp).1
  refine iterate_gain I (fun p => log p) (fun _ _ => Real.log_natCast_nonneg _) s₀
    (fun _ s => unfin M I s.1) (fun _ _ p hp => (mem_unfin.1 hp).1)
    (fun _ s => pot1 M I s.1) (M := M.𝔤.D * lsum I) (by norm_num)
    (sum_nonneg fun _ _ => Real.log_natCast_nonneg _) (fun _ s => ?_)
    (fun _ s => E.round hs hm hb s) T ?_
  · rw [lsum, mul_sum]
    exact sum_le_sum fun p hp => log_card_sub_le (E.good p hp).prime _
  · have := mul_lt_mul_of_pos_right hT h0
    linarith

end ESet

/-- Every choice of vectors in the `j`-th layer at the primes of `J` is realized by one
element of `ball A C`. -/
def LFill (M : Model q₀ d Ω) (J : Finset ℕ) (j : ℕ) (A : Set (gen Ω)) (C : ℕ) : Prop :=
  ∀ x : ∀ p, RVec p M.𝔤.D, ∃ g ∈ ball A C, ∀ p ∈ J, Lv M p j g (x p)

theorem LFill.mono {J J' : Finset ℕ} {j C C' : ℕ} {A : Set (gen Ω)} (h : LFill M J j A C)
    (hJ : J' ⊆ J) (hC : C ≤ C') : LFill M J' j A C' := fun x =>
  let ⟨g, hg, hx⟩ := h x; ⟨g, ball_le hC hg, fun p hp => hx p (hJ hp)⟩

/-- The realization of a block. -/
def blk {Γ : Type*} [Group Γ] {t : ℕ} (u : Fin t → Γ) (c : Fin t → Γ × Γ) : Γ :=
  (List.ofFn fun i => ((c i).1 * u i * (c i).1⁻¹) * ((c i).2 * (u i)⁻¹ * (c i).2⁻¹)).prod

theorem blk_mem_ball {Γ : Type*} [Group Γ] {A : Set Γ} {t C D : ℕ} {u : Fin t → Γ}
    {c : Fin t → Γ × Γ} (hu : ∀ i, u i ∈ ball A D) (hc : ∀ i, (c i).1 ∈ ball A C ∧
      (c i).2 ∈ ball A C) : blk u c ∈ ball A (t * (C + D + C + (C + D + C))) :=
  ofFn_mem_ball fun i => mul_mem_ball (conj_mem_ball (hc i).1 (hu i))
    (conj_mem_ball (hc i).2 (inv_mem_ball (hu i)))

theorem lv_blk {p t : ℕ} (G : Good M p) {u : Fin t → gen Ω}
    (hu : ∀ i, Lv M p 1 (u i) (lvec M p 1 (u i))) (c : Fin t → gen Ω × gen Ω) :
    Lv M p 1 (blk u c) (G.act.bval (fun i => lvec M p 1 (u i)) fun i =>
      ((mquot M p).π (c i).1, (mquot M p).π (c i).2)) := by
  refine Lv.ofFn_prod G le_rfl fun i => ?_
  simp only [G.act_apply, sub_eq_add_neg, ← ract_neg]
  exact ((hu i).conj G _).mul G le_rfl (((hu i).inv G le_rfl).conj G _)

/-- Gluing blocks across primes. -/
theorem ESet.lfill_blk {C p₀ : ℕ} {I : Finset ℕ} (E : ESet M C p₀ I)
    {sec : (mquot M (∏ p ∈ I, p)).G → gen Ω}
    (hs : ∀ x, (mquot M (∏ p ∈ I, p)).π (sec x) = x) {A : Set (gen Ω)} {C₀ C₁ t N : ℕ}
    (hb : ∀ x, sec x ∈ ball A C₀) (s : Seeds M I A C₁ t) {J : Finset ℕ} (hJ : J ⊆ I)
    (hfill : ∀ p (hp : p ∈ J) (x : RVec p M.𝔤.D), ∃ c : Fin N → Fin t →
      (mquot M p).G × (mquot M p).G,
      ∑ k, (E.good p (hJ hp)).act.bval (fun i => lvec M p 1 (s.1 i)) (c k) = x) :
    LFill M J 1 A (N * (t * (C₀ + C₁ + C₀ + (C₀ + C₁ + C₀)))) := by
  intro x
  obtain ⟨c, hc⟩ := choose_on J (P := fun p (c : Fin N → Fin t → gen Ω × gen Ω) =>
    ∀ G : Good M p, ∑ k, G.act.bval (fun i => lvec M p 1 (s.1 i))
      (fun i => ((mquot M p).π (c k i).1, (mquot M p).π (c k i).2)) = x p) fun p hp => by
    obtain ⟨c, hc⟩ := hfill p hp (x p)
    exact ⟨fun k i => (Function.surjInv (mquot M p).surj (c k i).1,
      Function.surjInv (mquot M p).surj (c k i).2), fun _ => by
        simpa only [Function.surjInv_eq] using hc⟩
  obtain ⟨g, hg⟩ := exists_mcrt_pi M E.strong (E.pset.sub hJ) 1
    (ι := Fin N × Fin t × Bool) fun p i =>
      cond i.2.2 (c p i.1 i.2.1).1 (c p i.1 i.2.1).2
  let g' := fun i => sec ((mquot M (∏ p ∈ I, p)).π (g i))
  have hg' : ∀ p ∈ J, ∀ i, (mquot M p).π (cond i.2.2 (c p i.1 i.2.1).1
      (c p i.1 i.2.1).2) = (mquot M p).π (g' i) := fun p hp i => by
    have G := E.good p (hJ hp)
    refine (mquot_eq_iff M G.mod _ _).2 ?_
    have h1 := G.mem_ker_one.1 (hg p hp i)
    have h2 := (E.pset.mem_ker _).1 ((mquot_eq_iff M E.pset.moduli (g i) (g' i)).1
      (hs _).symm) p (hJ hp)
    simpa [mul_assoc] using mul_mem h1 h2
  refine ⟨(List.ofFn fun k => blk s.1 fun i => (g' (k, i, true), g' (k, i, false))).prod,
    ofFn_mem_ball fun k => blk_mem_ball (fun i => (s.2 i).1) fun i => ⟨hb _, hb _⟩,
    fun p hp => ?_⟩
  have G := E.good p (hJ hp)
  have hu : ∀ i, Lv M p 1 (s.1 i) (lvec M p 1 (s.1 i)) := fun i =>
    G.lv_one ((E.pset.mem_ker _).1 (s.2 i).2 p (hJ hp))
  rw [← hc p hp G]
  refine Lv.ofFn_prod G le_rfl fun k => ?_
  have e1 : ∀ i, (mquot M p).π (c p k i).1 = (mquot M p).π (g' (k, i, true)) :=
    fun i => hg' p hp (k, i, true)
  have e2 : ∀ i, (mquot M p).π (c p k i).2 = (mquot M p).π (g' (k, i, false)) :=
    fun i => hg' p hp (k, i, false)
  simp only [e1, e2]
  exact lv_blk G hu fun i => (g' (k, i, true), g' (k, i, false))

/-- Filling the first layer from seeds. -/
theorem ESet.lfill_one {C p₀ : ℕ} {I : Finset ℕ} (E : ESet M C p₀ I)
    {sec : (mquot M (∏ p ∈ I, p)).G → gen Ω}
    (hs : ∀ x, (mquot M (∏ p ∈ I, p)).π (sec x) = x) {A : Set (gen Ω)} {C₀ C₁ t r n : ℕ}
    (hb : ∀ x, sec x ∈ ball A C₀) (s : Seeds M I A C₁ t)
    (hmix : ∀ p ∈ I, ∃ K : ℝ, 0 ≤ K ∧ Mixes (mquot M p).G K ∧ ((p ^ M.𝔤.D : ℕ) : ℝ) ≤ K ^ r)
    (h : Fin n → gen Ω) (hh : ∀ p ∈ I, ∀ x : RVec p M.𝔤.D,
      ∃ y : Fin n → RVec p M.𝔤.D, ∑ k, (ract M p (h k) (y k) - y k) = x) :
    LFill M (I \ unfin M I s.1) 1 A
      (n * (6 * 13 ^ r) * (t * (C₀ + C₁ + C₀ + (C₀ + C₁ + C₀)))) := by
  refine E.lfill_blk hs hb s sdiff_subset fun p hp x => ?_
  have hpI := (mem_sdiff.1 hp).1
  have G := E.good p hpI
  have := G.neZero
  obtain ⟨K, hK0, hK, hKr⟩ := hmix p hpI
  have htop : gen1 M p s.1 = ⊤ := by
    by_contra hne; exact (mem_sdiff.1 hp).2 (mem_unfin.2 ⟨hpI, hne⟩)
  rw [G.gen1_eq] at htop
  exact GAct.exists_fill (ρ := G.act) hK hK0
    (by rwa [← Nat.card_eq_fintype_card, card_rvec G.prime.ne_zero])
    (fun k => (mquot M p).π (h k)) (fun x => by
      simpa only [GAct.sh, G.act_apply] using hh p hpI x) htop x

end Model

end

end Expansion
