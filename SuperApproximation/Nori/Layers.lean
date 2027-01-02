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

public import SuperApproximation.Nori.Reduction

/-!
# The layers of the congruence filtration at large primes

If `g` has order dividing `p` modulo `p`, then `g ^ p ≡ 1 + p log g` modulo `p²`, for every
lift `g`. The logarithms span the Lie algebra, so the first layer is full in every subgroup
covering the reduction. Deeper layers follow by commutators.
-/

@[expose] public section

set_option linter.all false

namespace StrongApprox

open Finset Matrix Filter
open SuperApproximation (red gen)
open Shared (QMat QVec LieModel redM Model moduli KCovers pow_mem_moduli)
open Expansion (Dv sA smod sqm adG cv zlift cv_zlift Lv LayS SVec ZVec RVec mker_normal
  mker_anti prime_mem_moduli)
open scoped commutatorElement

noncomputable section

/-! ### The `p`-th power of a lift of a unipotent element -/

section Binom
variable {p : ℕ} [hp : Fact p.Prime]

/-- `C(p, k+1) / p`. -/
def chq (p k : ℕ) : ℕ := p.choose (k + 1) / p

theorem mul_chq {k : ℕ} (hk : k + 1 < p) : p * chq p k = p.choose (k + 1) :=
  Nat.mul_div_cancel' (hp.out.dvd_choose_self k.succ_ne_zero hk)

theorem choose_pred {k : ℕ} (hk : k < p) : (((p - 1).choose k : ℕ) : ZMod p) = (-1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := Nat.choose_succ_succ' (p - 1) k
    rw [Nat.sub_add_cancel hp.out.one_le, ← mul_chq hk] at h
    have h' := congrArg (Nat.cast : ℕ → ZMod p) h
    rw [Nat.cast_mul, ZMod.natCast_self, zero_mul, Nat.cast_add, ih (by omega)] at h'
    rw [pow_succ, mul_neg_one]
    linear_combination -h'

theorem chq_cast {k : ℕ} (hk : k + 1 < p) :
    (chq p k : ZMod p) = (-1) ^ (k + 1 + 1) / ((k + 1 : ℕ) : ZMod p) := by
  have h := Nat.add_one_mul_choose_eq (p - 1) k
  rw [Nat.sub_add_cancel hp.out.one_le, ← mul_chq hk, mul_assoc] at h
  have h' := congrArg (Nat.cast : ℕ → ZMod p) (Nat.eq_of_mul_eq_mul_left hp.out.pos h)
  rw [choose_pred (by omega), Nat.cast_mul] at h'
  have hne : ((k + 1 : ℕ) : ZMod p) ≠ 0 := fun h0 =>
    Nat.not_dvd_of_pos_of_lt k.succ_pos hk ((ZMod.natCast_eq_zero_iff _ _).1 h0)
  rw [eq_div_iff hne, ← h']
  ring

/-- The quotient `((1 + X)^p - 1 - X^p) / p`. -/
def pq {A : Type*} [Ring A] (p : ℕ) (X : A) : A := ∑ k ∈ range (p - 1), chq p k • X ^ (k + 1)

theorem one_add_pow_eq {A : Type*} [Ring A] (X : A) :
    (X + 1) ^ p - 1 - p • pq p X = X ^ p := by
  rw [(Commute.one_right X).add_pow, sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one]
  have hn : range p = range (p - 1 + 1) := by rw [Nat.sub_add_cancel hp.out.one_le]
  have : ∑ k ∈ range p, X ^ k * (1 : A) ^ (p - k) * (p.choose k : A) = 1 + p • pq p X := by
    rw [pq, smul_sum, hn, sum_range_succ', add_comm]
    congr 1
    · simp
    refine sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    rw [one_pow, mul_one, smul_smul, mul_chq (by omega), ← nsmul_eq_mul']
  rw [this, one_pow, mul_one]
  abel

theorem dv_pow_of_le {A : Type*} [Ring A] {X : A} {m n k : ℕ} (h : Dv m (X ^ n)) (hk : n ≤ k) :
    Dv m (X ^ k) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add]; exact h.mul_right _

theorem dv_pow_sub_pq {A : Type*} [Ring A] {a : A} {D : ℕ} (hD : D + D ≤ p)
    (h : Dv p ((a - 1) ^ D)) : Dv (p * p) (a ^ p - 1 - p • pq p (a - 1)) := by
  have := one_add_pow_eq (p := p) (a - 1)
  rw [sub_add_cancel] at this
  rw [this]
  exact dv_pow_of_le (pow_add (a - 1) D D ▸ h.mul h) hD

theorem map_pq {A : Type*} [Ring A] {D : ℕ} (φ : A →+* Mat D (ZMod p)) (hD : D ≤ p) {a : A}
    (h : (φ a - 1) ^ D = 0) : φ (pq p (a - 1)) = lg (φ a) := by
  have h1 : lg (φ a) = ∑ k ∈ range (p - 1),
      ((-1 : ZMod p) ^ (k + 1 + 1) / ((k + 1 : ℕ) : ZMod p)) • (φ a - 1) ^ (k + 1) := by
    have h2 : lg (φ a) = ∑ i ∈ range (p - 1 + 1),
        ((-1 : ZMod p) ^ (i + 1) / i) • (φ a - 1) ^ i :=
      sum_subset (range_subset_range.2 (by omega)) fun i _ hi => by
        rw [pow_eq_zero_of_le (not_lt.1 (mem_range.not.1 hi)) h, smul_zero]
    rw [h2, sum_range_succ']
    simp
  rw [h1, pq, map_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [map_nsmul, map_pow, map_sub, map_one, ← Nat.cast_smul_eq_nsmul (ZMod p),
    chq_cast (by rw [mem_range] at hk; omega)]

end Binom

/-! ### Logarithms span -/

/-- The logarithms of the elements of order `p` in `G` lie in `𝔤` and span it. -/
def LogsAt (𝔤 : LieModel) (p : ℕ) [Fact p.Prime] (G : Set (Mat 𝔤.D (ZMod p))) : Prop :=
  (∀ u ∈ unipM G, 𝔤.adMod p (lgM 𝔤 u) = lg u) ∧
    ∀ x, x ∈ Submodule.span (ZMod p) (logsM 𝔤 G)

open UP in
theorem large_logs (𝔤 : LieModel) : Large fun p => ∀ [Fact p.Prime],
    ∀ G, PairM 𝔤 1 G G → CritM 𝔤 1 G → LogsAt 𝔤 p G :=
  large_of_up fun W => by
  have h1 : W.Ev fun n => ∀ G, PairM 𝔤 1 G G → CritM 𝔤 1 G → LogsAt 𝔤 (W.p n) G :=
    ev_all fun G => ev_imp.1 fun h => ev_imp.1 fun hC => by
      obtain ⟨he, -, hG, -, hn, hsp⟩ := pair_up (e := fun _ => 1) h
      have hS := core_up he (h.mono fun _ h => h.grpH) hG hG hn hsp
        (crit_iff (e := fun _ => 1) |>.2 hC)
      refine ev_and.1 ⟨ev_allM (A := fun n => unipM (G n)) fun a ha => ?_, ev_all fun x => ?_⟩
      · obtain ⟨ha, hn⟩ := mem_unip.1 ha
        obtain ⟨hx, hE, -⟩ := AutE.unip he (hG ha) hn
        rw [← m_eq, m_ad, v_lg, m_lg]
        conv_rhs => rw [← hE]
        exact (lg_ex hx).symm
      · refine mem_span_v.1 ?_
        rw [S_logs]
        have := hS (W.v x)
        rwa [m_one', one_mulVec] at this
  exact h1.mono fun _ h {_} => h

/-! ### The model -/

variable {q₀ d p : ℕ} {Ω : Finset (GL (Fin d) ℚ)} {M : Model q₀ d Ω}

theorem smod_adG {q : ℕ} (hq : q.Coprime q₀) (x : SVec q₀ M.𝔤.D) :
    smod hq (adG M.𝔤 x) = adG M.𝔤 (Expansion.rv q x) := Expansion.map_adG _ _ _

/-- The `p`-th power of a lift of an element of order `p`. -/
theorem lv_pow [Fact p.Prime] (hm : p ∈ moduli q₀) (hD : M.𝔤.D + M.𝔤.D ≤ p)
    (hL : LogsAt M.𝔤 p (Set.range (rd M p))) {g : gen Ω} (hg : rd M p g ^ p = 1) :
    Lv M p 1 (g ^ p) (lgM M.𝔤 (rd M p g)) := by
  have e : rd M p g = smod hm.2 (sA M g) := rd_apply hm.2 g
  have h1 := hL.1 _ ⟨⟨g, rfl⟩, hg⟩
  have h2 := nil_of_pow_p hg
  refine ⟨cv (zlift (lgM M.𝔤 (rd M p g))), (Expansion.rv_cv _).trans (cv_zlift _), ?_⟩
  rw [e] at h1 h2
  have h3 : Dv p ((sA M g - 1) ^ M.𝔤.D) := (Expansion.dv_iff_smod hm _).2 (by
    rw [map_pow, map_sub, map_one]; exact h2)
  have h4 : Dv p (pq p (sA M g - 1) - adG M.𝔤 (cv (zlift (lgM M.𝔤 (smod hm.2 (sA M g)))))) :=
    (Expansion.dv_iff_smod hm _).2 (by
      rw [map_sub, map_pq _ (by omega) h2, smod_adG, Expansion.rv_cv, cv_zlift, adG_eq, h1,
        sub_self])
  rw [e, LayS, pow_one, map_pow]
  have := (dv_pow_sub_pq hD h3).add (h4.smul_smul p)
  rwa [smul_sub, sub_add_sub_cancel] at this

theorem lv_one (hm : p ∈ moduli q₀) {j : ℕ} : Lv M p j 1 0 :=
  ⟨0, Expansion.rv_zero hm.2, LayS.one⟩

theorem lv_mul (hm : p ∈ moduli q₀) {j : ℕ} (hj : 1 ≤ j) {g g' : gen Ω} {x y : RVec p M.𝔤.D}
    (h : Lv M p j g x) (h' : Lv M p j g' y) : Lv M p j (g * g') (x + y) := by
  obtain ⟨x, rfl, h⟩ := h; obtain ⟨y, rfl, h'⟩ := h'
  exact ⟨_, Expansion.rv_add hm.2 _ _, h.mul (Expansion.dvd_pow_of_pos hj) h'⟩

theorem lv_inv (hm : p ∈ moduli q₀) {j : ℕ} (hj : 1 ≤ j) {g : gen Ω} {x : RVec p M.𝔤.D}
    (h : Lv M p j g x) : Lv M p j g⁻¹ (-x) := by
  obtain ⟨x, rfl, h⟩ := h
  exact ⟨_, Expansion.rv_neg hm.2 _, h.inv (Expansion.dvd_pow_of_pos hj)⟩

theorem lv_comm (hm : p ∈ moduli q₀) {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) {g g' : gen Ω}
    {x y : RVec p M.𝔤.D} (h : Lv M p j g x) (h' : Lv M p k g' y) :
    Lv M p (j + k) ⁅g, g'⁆ (Expansion.brk M x y) := by
  obtain ⟨x, rfl, h⟩ := h; obtain ⟨y, rfl, h'⟩ := h'
  refine ⟨_, ?_, pow_add p j k ▸ h.comm (Expansion.dvd_pow_of_pos hj)
    (Expansion.dvd_pow_of_pos hk) h'⟩
  rw [Expansion.rv_mulVec hm.2, Expansion.brk, Expansion.map_adG]; rfl

/-- The vectors of the `j`-th layer coming from `H`. -/
def layV (hm : p ∈ moduli q₀) {j : ℕ} (hj : 1 ≤ j) (H : Subgroup (gen Ω)) :
    Submodule (ZMod p) (RVec p M.𝔤.D) :=
  AddSubgroup.toZModSubmodule p
    { carrier := {x | ∃ g ∈ H, Lv M p j g x}
      zero_mem' := ⟨1, one_mem _, lv_one hm⟩
      add_mem' := fun ⟨a, ha, h⟩ ⟨b, hb, h'⟩ => ⟨a * b, mul_mem ha hb, lv_mul hm hj h h'⟩
      neg_mem' := fun ⟨a, ha, h⟩ => ⟨a⁻¹, inv_mem ha, lv_inv hm hj h⟩ }

/-- The first layer is full in every subgroup covering the reduction. -/
theorem fills_one [Fact p.Prime] (hm : p ∈ moduli q₀) (hD : M.𝔤.D + M.𝔤.D ≤ p)
    (hL : LogsAt M.𝔤 p (Set.range (rd M p))) {H : Subgroup (gen Ω)}
    (hH : KCovers (M.ker p) H) (x : RVec p M.𝔤.D) : ∃ g ∈ H, Lv M p 1 g x := by
  refine (Submodule.span_le (p := layV hm le_rfl H)).2 ?_ (hL.2 x)
  rintro _ ⟨_, ⟨⟨g, rfl⟩, hg⟩, rfl⟩
  obtain ⟨a, ha, hag⟩ := hH g
  rw [← (rd_eq_iff hm a g).2 hag] at hg ⊢
  exact ⟨a ^ p, pow_mem ha _, lv_pow hm hD hL hg⟩

theorem red_of_layS {j : ℕ} (hp : p ∈ moduli q₀) {g : gen Ω} {z : ZVec M.𝔤.D}
    (h : LayS M (p ^ j) p g (cv z)) :
    red (p ^ (j + 1)) (M.ρ g) = redM (p ^ (j + 1)) (1 + ((p : ℚ) ^ j) • M.𝔤.ad (cv z)) := by
  have hm : p ^ (j + 1) ∈ moduli q₀ := ⟨pow_pos hp.1 _, hp.2.pow_left _⟩
  have e : (1 + ((p : ℚ) ^ j) • M.𝔤.ad (cv z)) =
      sqm q₀ _ (1 + (p ^ j) • adG M.𝔤 (cv z : SVec q₀ M.𝔤.D)) := by
    rw [map_add, map_one, map_nsmul, Expansion.sqm_adG, Expansion.sqv_cv,
      ← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_pow]
  rw [e, Expansion.redM_sqm hm.2, Expansion.red_eq_mred M hm.2, Expansion.mred_apply,
    Expansion.smod_eq_iff hm, pow_succ, ← sub_sub]
  exact h

theorem layS_of_lv {j : ℕ} (hp : p ∈ moduli q₀) {g : gen Ω} {z : ZVec M.𝔤.D}
    (h : Lv M p j g (cv z)) : LayS M (p ^ j) p g (cv z) := by
  obtain ⟨y, hy, h⟩ := h
  rw [← Expansion.rv_cv (q₀ := q₀) z, Expansion.rv_eq_iff hp] at hy
  have : Dv p (adG M.𝔤 (y - cv z)) := (Expansion.ldM_iff_dv hp _).1 (by
    rw [Expansion.sqm_adG, Expansion.sqv_sub]; exact Expansion.ldM_ad _ hy)
  rw [map_sub] at this
  have := Dv.add h (this.smul_smul (p ^ j))
  rwa [smul_sub, sub_add_sub_cancel] at this

theorem exists_lv' (hm : p ∈ moduli q₀) (hin : ∀ Y : QMat M.𝔤.D, Expansion.LdM p 1 Y →
    (∀ i, Expansion.LdM p p (Expansion.ddef M.𝔤 Y (Expansion.eb i))) →
    ∃ z : ZVec M.𝔤.D, Expansion.LdM p p (Y - M.𝔤.ad (cv z))) {g : gen Ω}
    (hg : g ∈ M.ker p) : ∃ x, Lv M p 1 g x := by
  obtain ⟨Y, hY⟩ := (Expansion.mem_mker_dv M hm g).1 hg
  obtain ⟨z, hz⟩ := hin (sqm q₀ _ Y) (fun a b => Expansion.Ld.of_sint hm.2 (Y a b).2) fun i => by
    have := (Expansion.ldM_iff_dv hm _).2 (Expansion.ddef_of_eq M hm.1 hY i)
    simp only [map_sub, map_mul, Expansion.sqm_adG, Expansion.sqv_mulVec, Expansion.sqv_cv,
      Expansion.cv_eb] at this
    exact this
  refine ⟨cv z, cv z, Expansion.rv_cv z, ?_⟩
  rw [LayS, pow_one, hY, ← smul_sub]
  refine Dv.smul_smul _ ((Expansion.ldM_iff_dv hm _).1 ?_)
  rwa [map_sub, Expansion.sqm_adG, Expansion.sqv_cv]

/-- The layers at large primes. -/
theorem layers : Shared.LayersC := by
  intro q₀ d Ω M
  obtain ⟨N, hN, hI⟩ := Expansion.exists_inner M.𝔤
  obtain ⟨n, p₁, a, ha⟩ := Expansion.exists_brk M
  obtain ⟨p₀, H⟩ := large_red_elim (M := M) (P := fun p => ∀ [Fact p.Prime],
    LogsAt M.𝔤 p (Set.range (rd M p)) ∧ M.𝔤.D + M.𝔤.D ≤ p)
    (((large_logs M.𝔤).and (Large.gt (M.𝔤.D + M.𝔤.D))).mono fun p _ h _ hr _ =>
      ⟨h.1 _ hr.pair hr.crit, h.2.le⟩)
  refine ⟨max (max N p₁) p₀, fun p hp hq hlt => ?_⟩
  simp only [max_lt_iff] at hlt
  have : Fact p.Prime := ⟨hp⟩
  have hm := prime_mem_moduli hp hq
  obtain ⟨hL, hD⟩ := H p hp hq hlt.2
  obtain ⟨-, hin⟩ := hI p hp.pos (Expansion.coprime_of_lt hp hN hlt.1.1)
  have h1 : ∀ x, ∃ g, Lv M p 1 g x := fun x =>
    let ⟨g, _, hg⟩ := fills_one (H := ⊤) hm hD hL (fun g => ⟨g, trivial, by simp⟩) x; ⟨g, hg⟩
  have hfull : ∀ j, 1 ≤ j → ∀ x, ∃ g, Lv M p j g x := fun j hj => by
    induction j, hj using Nat.le_induction with
    | base => exact h1
    | succ j hj ih =>
      intro x
      obtain ⟨y, rfl⟩ := ha p hp hlt.1.2 x
      have : ∑ k, Expansion.brk M (cv (a k)) (y k) ∈ layV hm (Nat.le_add_left 1 j) ⊤ :=
        Submodule.sum_mem _ fun k _ => by
          obtain ⟨b, hb⟩ := ih (cv (a k))
          obtain ⟨c, hc⟩ := h1 (y k)
          exact ⟨_, trivial, lv_comm hm hj le_rfl hb hc⟩
      obtain ⟨g, -, hg⟩ := this
      exact ⟨g, hg⟩
  refine ⟨fun j hj x hx => ?_, fun H hH g => ?_⟩
  · obtain ⟨z, rfl⟩ : ∃ z : ZVec M.𝔤.D, cv z = x :=
      ⟨fun i => (x i).num, funext fun i => Shared.num_cast (hx i)⟩
    obtain ⟨g, hg⟩ := hfull j hj (cv z)
    have := layS_of_lv hm hg
    exact ⟨g, (Expansion.mem_mker_dv M (pow_mem_moduli hp hq j) g).2 this.dv, red_of_layS hm this⟩
  · obtain ⟨b, hb, hbg⟩ := hH g
    obtain ⟨x, hx⟩ := exists_lv' hm hin hbg
    obtain ⟨c, hc, hc'⟩ := fills_one hm hD hL hH x
    have := layS_of_lv hm (z := 0) (by simpa using lv_mul hm le_rfl (lv_inv hm le_rfl hc') hx)
    refine ⟨b * c, mul_mem hb hc, ?_⟩
    rw [_root_.mul_inv_rev, mul_assoc, Expansion.mem_mker_dv M (pow_mem_moduli hp hq 2)]
    simpa [LayS, sq] using this

end

end StrongApprox
