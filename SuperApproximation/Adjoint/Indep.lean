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

public import SuperApproximation.Bounded.Layer

/-!
# Independence of small and large primes

The derived series of a fixed normal subgroup of finite index maps onto the reductions
modulo powers of large primes.
-/

@[expose] public section

set_option linter.all false

namespace Calculus.Ad

open Finset
open SuperApproximation (gen)
open Shared (Model Strong LayersC KCovers moduli pow_mem_moduli)
open Expansion (mker_normal mker_anti mker_crt mker_comm prime_mem_moduli Good Lv RVec ract brk
  exists_goodPrime exists_brk exists_shift Decomp atPlaces_cquot exists_of_indep
  exists_of_sup_top kcovers_iff_sup mfam cv)
open scoped commutatorElement

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section Abstract
variable {Γ : Type} [Group Γ] {ι : Type}

/-- The derived series of a subgroup. -/
def der (H : Subgroup Γ) : ℕ → Subgroup Γ
  | 0 => H
  | t + 1 => ⁅der H t, der H t⁆

theorem covers_mono {K K' D D' : Subgroup Γ} (h : KCovers K D) (hK : K ≤ K') (hD : D ≤ D') :
    KCovers K' D' := fun g => let ⟨a, ha, hg⟩ := h g; ⟨a, hD ha, hK hg⟩

theorem comm_congr {K : Subgroup Γ} [K.Normal] {a a' b b' : Γ} (ha : a⁻¹ * a' ∈ K)
    (hb : b⁻¹ * b' ∈ K) : ⁅a, b⁆⁻¹ * ⁅a', b'⁆ ∈ K := by
  rw [← QuotientGroup.eq]
  change QuotientGroup.mk' K _ = QuotientGroup.mk' K _
  rw [map_commutatorElement, map_commutatorElement]
  exact congrArg₂ _ (QuotientGroup.eq.2 ha) (QuotientGroup.eq.2 hb)

theorem mul_mem_sup' {D K : Subgroup Γ} {a b : Γ} (ha : a ∈ D) (hb : a⁻¹ * b ∈ K) :
    b ∈ D ⊔ K := by
  have := Subgroup.mul_mem_sup ha hb
  rwa [mul_inv_cancel_left] at this

theorem comm_covers₂ {K D D' : Subgroup Γ} [K.Normal] (hD : KCovers K D) (hD' : KCovers K D')
    (hK : KCovers K (⁅(⊤ : Subgroup Γ), (⊤ : Subgroup Γ)⁆ : Subgroup Γ)) :
    KCovers K (⁅D, D'⁆ : Subgroup Γ) := by
  rw [kcovers_iff_sup] at *
  rw [eq_top_iff, ← hK]
  refine sup_le (Subgroup.commutator_le.2 fun a _ b _ => ?_) le_sup_right
  obtain ⟨a', ha', k, hk, rfl⟩ := exists_of_sup_top hD a
  obtain ⟨b', hb', l, hl, rfl⟩ := exists_of_sup_top hD' b
  exact mul_mem_sup' (Subgroup.commutator_mem_commutator ha' hb')
    (comm_congr (a := a') (a' := a' * k) (b := b') (b' := b' * l) (by simpa using hk)
      (by simpa using hl))

/-- A normal subgroup covering two independent perfect quotients covers their product. -/
theorem covers_inf {A B E : Subgroup Γ} [A.Normal] [B.Normal] [E.Normal]
    (hA : KCovers A E) (hB : KCovers B E) (hAB : B ⊔ A = ⊤)
    (hK : KCovers A (⁅(⊤ : Subgroup Γ), (⊤ : Subgroup Γ)⁆ : Subgroup Γ)) :
    KCovers (A ⊓ B) E := by
  have key : ⁅(⊤ : Subgroup Γ), (⊤ : Subgroup Γ)⁆ ≤ E ⊓ B ⊔ A :=
    Subgroup.commutator_le.2 fun a _ b _ => by
      obtain ⟨a', ha', k, hk, rfl⟩ := exists_of_sup_top (kcovers_iff_sup.1 hA) a
      obtain ⟨b', hb', l, hl, rfl⟩ := exists_of_sup_top hAB b
      exact mul_mem_sup' (D := E ⊓ B)
        ⟨Subgroup.commutator_le_left E ⊤ (Subgroup.commutator_mem_commutator ha' trivial),
          Subgroup.commutator_le_right ⊤ B (Subgroup.commutator_mem_commutator trivial hb')⟩
        (comm_congr (a := a') (a' := a' * k) (b := b') (b' := b' * l) (by simpa using hk)
          (by simpa using hl))
  have htop : E ⊓ B ⊔ A = ⊤ := top_le_iff.1 (by
    rw [← kcovers_iff_sup.1 hK]; exact sup_le key le_sup_right)
  intro g
  obtain ⟨x, hx, y, hy, rfl⟩ := exists_of_sup_top (kcovers_iff_sup.1 hB) g
  obtain ⟨w, hw, l, hl, rfl⟩ := exists_of_sup_top htop y
  exact ⟨x * w, mul_mem hx hw.1, by simpa using (⟨hl, (B.mul_mem_cancel_left hw.2).1 hy⟩ :
    l ∈ A ⊓ B)⟩

theorem der_normal (H : Subgroup Γ) [H.Normal] : ∀ t, (der H t).Normal
  | 0 => ‹H.Normal›
  | t + 1 => have := der_normal H t; inferInstanceAs (⁅der H t, der H t⁆).Normal

theorem der_covers {K H : Subgroup Γ} [K.Normal] (hH : KCovers K H)
    (hK : KCovers K (⁅(⊤ : Subgroup Γ), (⊤ : Subgroup Γ)⁆ : Subgroup Γ)) :
    ∀ t, KCovers K (der H t)
  | 0 => hH
  | t + 1 => comm_covers₂ (der_covers hH hK t) (der_covers hH hK t) hK

/-- Covering a finite family of independent perfect quotients. -/
theorem covers_iInf {K : ι → Subgroup Γ} [∀ i, (K i).Normal] {E : Subgroup Γ} [E.Normal]
    (S : Finset ι) (hE : ∀ i ∈ S, KCovers (K i) E)
    (hK : ∀ i ∈ S, KCovers (K i) (⁅(⊤ : Subgroup Γ), (⊤ : Subgroup Γ)⁆ : Subgroup Γ))
    (hind : ∀ i ∈ S, ∀ T ⊆ S, i ∉ T → (⨅ j ∈ T, K j) ⊔ K i = ⊤) :
    KCovers (⨅ j ∈ S, K j) E := by
  classical
  induction S using Finset.induction_on with
  | empty => exact fun g => ⟨1, one_mem _, by simp⟩
  | insert i T hi ih =>
    have hT := subset_insert i T
    have : (⨅ j ∈ T, K j).Normal := ⟨fun g hg x => by
      simp only [Subgroup.mem_iInf] at hg ⊢
      exact fun j hj => (inferInstance : (K j).Normal).conj_mem _ (hg j hj) x⟩
    rw [Finset.iInf_insert]
    exact covers_inf (hE i (mem_insert_self _ _))
      (ih (fun j hj => hE j (hT hj)) (fun j hj => hK j (hT hj))
        fun j hj U hU => hind j (hT hj) U (hU.trans hT))
      (hind i (mem_insert_self _ _) T hT hi) (hK i (mem_insert_self _ _))

end Abstract

variable {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} {M : Model q₀ d Ω}

/-- Every vector of the `j`-th layer comes from `D`. -/
def FillsL (M : Model q₀ d Ω) (p j : ℕ) (D : Subgroup (gen Ω)) : Prop :=
  ∀ x : RVec p M.𝔤.D, ∃ g ∈ D, Lv M p j g x

theorem prod_mem_ofFn {Γ : Type} [Group Γ] {n : ℕ} {K : Subgroup Γ} {f : Fin n → Γ}
    (hf : ∀ k, f k ∈ K) : (List.ofFn f).prod ∈ K := list_prod_mem fun _ h => by
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 h; exact hf k

theorem covers_succ {p j : ℕ} (G : Good M p) (hj : 1 ≤ j) {D : Subgroup (gen Ω)}
    (h : KCovers (M.ker (p ^ j)) D) (hF : FillsL M p j D) : KCovers (M.ker (p ^ (j + 1))) D := by
  intro g
  obtain ⟨a, ha, hg⟩ := h g
  obtain ⟨x, hx⟩ := G.exists_lv hj hg
  obtain ⟨b, hb, hx'⟩ := hF x
  exact ⟨a * b, mul_mem ha hb, by
    rw [mul_inv_rev, mul_assoc]; exact (hx'.mem_iff G hj hx).2 rfl⟩

theorem fillsL_of_covers {p j : ℕ} (G : Good M p) (hj : 1 ≤ j) {D : Subgroup (gen Ω)}
    (h : KCovers (M.ker (p ^ (j + 1))) D) : FillsL M p j D := fun x => by
  obtain ⟨g, hg⟩ := G.full j hj x
  obtain ⟨a, ha, hag⟩ := h g
  exact ⟨a, ha, hg.congr G hj (by simpa using inv_mem hag)⟩

theorem covers_all {p : ℕ} (G : Good M p) {D : Subgroup (gen Ω)}
    (h : KCovers (M.ker p) D) (hF : ∀ j, 1 ≤ j → FillsL M p j D) (n : ℕ) :
    KCovers (M.ker (p ^ n)) D := by
  suffices ∀ n, KCovers (M.ker (p ^ (n + 1))) D from
    covers_mono (this n) (mker_anti M (G.pmod _) (pow_dvd_pow p n.le_succ)) le_rfl
  intro n
  induction n with
  | zero => simpa using h
  | succ n ih => exact covers_succ G n.succ_pos ih (hF _ n.succ_pos)

/-- Modulo a large prime: a normal subgroup of small index and the commutator subgroup
cover the reduction. -/
theorem covers_prime {p₀ p : ℕ} (hSt : Strong M p₀) (hp : p.Prime) (hq : ¬ p ∣ q₀)
    (h0 : p₀ < p) {H : Subgroup (gen Ω)} [H.Normal] (he : H.index ≠ 0) (hlt : H.index < p) :
    KCovers (M.ker p) H ∧
      KCovers (M.ker p) (⁅(⊤ : Subgroup (gen Ω)), (⊤ : Subgroup (gen Ω))⁆ : Subgroup (gen Ω)) := by
  classical
  obtain ⟨Dc, hpr, hF, hker⟩ := Expansion.exists_decomp M hSt (J := {p}) (by simpa using ⟨hp, hq, h0⟩)
  have hker' : (⨅ i ∈ (univ : Finset (Fin Dc.n)), (Dc.F i).π.ker) ≤ M.ker p := fun g hg => by
    have := (hker {p} subset_rfl g).2 fun i _ => by
      simp only [Subgroup.mem_iInf] at hg; exact hg i (mem_univ i)
    simpa using this
  have hS : ∀ i, IsSimpleGroup (Dc.F i).G ∧ (∃ g h : (Dc.F i).G, g * h ≠ h * g) ∧
      p ≤ Fintype.card (Dc.F i).G := fun i => by
    obtain ⟨x, hx, e⟩ := hF i
    have hi : Dc.pr i = p := mem_singleton.1 (hpr i)
    rw [e]
    have := atPlaces_cquot M hSt.simple (p := Dc.pr i) (hi ▸ hp) (hi ▸ hq) (hi ▸ h0) hx
    exact ⟨this.1, this.2.1, hi ▸ this.2.2⟩
  have cov : ∀ i (D : Subgroup (gen Ω)), D.map (Dc.F i).π = ⊤ → KCovers (Dc.F i).π.ker D :=
    fun i D hD g => by
      obtain ⟨a, ha, e⟩ := Subgroup.mem_map.1 (hD ▸ Subgroup.mem_top ((Dc.F i).π g))
      exact ⟨a, ha, by simp [MonoidHom.mem_ker, e]⟩
  have hC : ∀ i ∈ (univ : Finset (Fin Dc.n)), KCovers (Dc.F i).π.ker
      (⁅(⊤ : Subgroup (gen Ω)), (⊤ : Subgroup (gen Ω))⁆ : Subgroup (gen Ω)) := fun i _ => by
    obtain ⟨_, ⟨g, h, hgh⟩, _⟩ := hS i
    have := Subgroup.Normal.map (H := ⁅(⊤ : Subgroup (gen Ω)), (⊤ : Subgroup (gen Ω))⁆)
      inferInstance _ (Dc.F i).surj
    refine cov i _ ((IsSimpleGroup.eq_bot_or_eq_top_of_normal
      ((⁅(⊤ : Subgroup (gen Ω)), (⊤ : Subgroup (gen Ω))⁆ : Subgroup (gen Ω)).map
        (Dc.F i).π)).resolve_left fun hb => hgh ?_)
    obtain ⟨g, rfl⟩ := (Dc.F i).surj g
    obtain ⟨h, rfl⟩ := (Dc.F i).surj h
    have : (Dc.F i).π ⁅g, h⁆ ∈ (⁅(⊤ : Subgroup (gen Ω)), (⊤ : Subgroup (gen Ω))⁆ :
        Subgroup (gen Ω)).map (Dc.F i).π :=
      Subgroup.mem_map_of_mem _ (Subgroup.commutator_mem_commutator trivial trivial)
    rwa [hb, Subgroup.mem_bot, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
      at this
  have hind : ∀ i ∈ (univ : Finset (Fin Dc.n)), ∀ T ⊆ (univ : Finset (Fin Dc.n)), i ∉ T →
      (⨅ j ∈ T, (Dc.F j).π.ker) ⊔ (Dc.F i).π.ker = ⊤ := fun i _ T _ hi => by
    rw [← kcovers_iff_sup]
    intro g
    obtain ⟨u, hu⟩ := Dc.surj (Function.update 1 i ((Dc.F i).π g))
    refine ⟨u, ?_, ?_⟩
    · change u ∈ (⨅ j ∈ T, (Dc.F j).π.ker)
      simp only [Subgroup.mem_iInf, MonoidHom.mem_ker]
      intro j hj
      have := congrFun hu j
      simpa [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))] using this
    · have := congrFun hu i
      simp only [Function.update_self] at this
      simp [MonoidHom.mem_ker, this]
  refine ⟨covers_mono (covers_iInf univ (fun i _ => ?_) hC hind) hker' le_rfl,
    covers_mono (covers_iInf univ hC hC hind) hker' le_rfl⟩
  obtain ⟨_, _, hc⟩ := hS i
  have := Subgroup.Normal.map (H := H) inferInstance _ (Dc.F i).surj
  refine cov i _ ((IsSimpleGroup.eq_bot_or_eq_top_of_normal (H.map (Dc.F i).π)).resolve_left
    fun hb => ?_)
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero he) (H.index_map_dvd (Dc.F i).surj)
  rw [hb, Subgroup.index_bot, Nat.card_eq_fintype_card] at this
  omega

/-- A set of large primes. -/
def Big (q₀ p₀ : ℕ) (J : Finset ℕ) : Prop := ∀ p ∈ J, p.Prime ∧ ¬ p ∣ q₀ ∧ p₀ < p

theorem big_moduli {p₀ : ℕ} {J : Finset ℕ} (hJ : Big q₀ p₀ J) (n : ℕ) :
    (∏ r ∈ J, r ^ n) ∈ moduli q₀ := ⟨prod_pos fun r hr => pow_pos (hJ r hr).1.pos _,
    Nat.Coprime.prod_left fun r hr => (pow_mem_moduli (hJ r hr).1 (hJ r hr).2.1 n).2⟩

theorem crt_big {p₀ p : ℕ} (hSt : Strong M p₀) {T : Finset ℕ} (hT : Big q₀ p₀ T)
    (hp : p.Prime ∧ ¬ p ∣ q₀ ∧ p₀ < p) (hpT : p ∉ T) (k n : ℕ) :
    M.ker (∏ r ∈ T, r ^ k) ⊔ M.ker (p ^ n) = ⊤ := by
  refine hSt.crt _ (big_moduli hT k) _ (pow_mem_moduli hp.1 hp.2.1 n)
    (Nat.Coprime.prod_left fun r hr => Nat.Coprime.pow _ _
      ((Nat.coprime_primes (hT r hr).1 hp.1).2 fun e => hpT (e ▸ hr))) fun r hr => ?_
  obtain ⟨hr1, hr2, -⟩ := Nat.mem_primeFactors.1 hr
  rcases hr1.dvd_mul.1 hr2 with hr2 | hr2
  · obtain ⟨t, ht, hd⟩ := (hr1.prime.dvd_finsetProd_iff _).1 hr2
    rw [(Nat.prime_dvd_prime_iff_eq hr1 (hT t ht).1).1 (hr1.dvd_of_dvd_pow hd)]
    exact (hT t ht).2.2
  · rw [(Nat.prime_dvd_prime_iff_eq hr1 hp.1).1 (hr1.dvd_of_dvd_pow hr2)]
    exact hp.2.2

/-- The derived series of `⁅H, ker (∏ F ^ k)⁆` covers the reductions modulo powers of large
primes outside `F`. -/
theorem exists_indep_cover (hSt : Shared.StrongC) (hL : LayersC) :
    ∃ p₀ : ℕ, ∀ (H : Subgroup (gen Ω)) [H.Normal] [H.FiniteIndex] (F J : Finset ℕ) (k : ℕ),
      Big q₀ p₀ F → Big q₀ p₀ J → Disjoint F J → (∀ p ∈ J, H.index < p) → ∀ t n : ℕ,
      KCovers (⨅ p ∈ J, M.ker (p ^ n)) (der ⁅H, M.ker (∏ r ∈ F, r ^ k)⁆ t) := by
  obtain ⟨p₀, hSt⟩ := hSt q₀ d Ω M
  obtain ⟨p₁, hG⟩ := exists_goodPrime M hL
  obtain ⟨r, p₂, a, ha⟩ := exists_brk M
  obtain ⟨r', p₃, h, hh⟩ := exists_shift M
  refine ⟨max (max p₀ p₁) (max p₂ p₃), fun H _ _ F J k hF hJ' hFJ hHJ t n => ?_⟩
  have he : H.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  have hF' : Big q₀ p₀ F := fun p hp => ⟨(hF p hp).1, (hF p hp).2.1,
    (max_lt_iff.1 (max_lt_iff.1 (hF p hp).2.2).1).1⟩
  have := mker_normal M (big_moduli hF k)
  set H' := ⁅H, M.ker (∏ r ∈ F, r ^ k)⁆
  have hJ : ∀ p ∈ J, p.Prime ∧ ¬ p ∣ q₀ ∧ (p₀ < p ∧ p₁ < p) ∧ (p₂ < p ∧ p₃ < p) ∧
      H.index < p := fun p hp => by
    obtain ⟨h1, h2, h3⟩ := hJ' p hp
    simp only [max_lt_iff] at h3
    exact ⟨h1, h2, h3.1, h3.2, hHJ p hp⟩
  have one : ∀ p ∈ J,
      KCovers (M.ker (p ^ n)) (der H' t) ∧
      KCovers (M.ker (p ^ n)) (⁅(⊤ : Subgroup (gen Ω)), (⊤ : Subgroup (gen Ω))⁆ :
        Subgroup (gen Ω)) := fun p hpJ => by
    obtain ⟨hp, hq, ⟨h0, h1⟩, ⟨h2, h3⟩, h4⟩ := hJ p hpJ
    have G := hG p hp hq h1
    obtain ⟨cH, cC⟩ := covers_prime hSt hp hq h0 he h4
    have := mker_normal M (G.pmod n)
    have hbr : ∀ j, 1 ≤ j → FillsL M p j H := fun j hj => by
      induction j, hj using Nat.le_induction with
      | base => exact fillsL_of_covers G le_rfl (G.nosplit H cH)
      | succ j hj ih =>
        intro x
        obtain ⟨y, rfl⟩ := ha p hp h2 x
        choose b hb hb' using fun k => ih (cv (a k))
        choose c hc hc' using fun k => fillsL_of_covers G le_rfl (G.nosplit H cH) (y k)
        exact ⟨_, prod_mem_ofFn fun k => mul_mem (mul_mem (mul_mem (hb k) (hc k))
          (inv_mem (hb k))) (inv_mem (hc k)),
          Lv.ofFn_prod G (by omega) fun k => (hb' k).comm G hj le_rfl (hc' k)⟩
    have hsh : ∀ j, 1 ≤ j → FillsL M p j ⁅(⊤ : Subgroup (gen Ω)), (⊤ : Subgroup (gen Ω))⁆ :=
      fun j hj x => by
        obtain ⟨y, rfl⟩ := hh p hp hq h3 x
        choose c hc using fun k => G.full j hj (y k)
        exact ⟨_, prod_mem_ofFn fun k => Subgroup.commutator_mem_commutator (H₁ := ⊤)
          (H₂ := ⊤) trivial trivial, Lv.ofFn_prod G hj fun k => (hc k).shift G hj (h k)⟩
    have cC' := covers_all G cC hsh n
    have cF : KCovers (M.ker (p ^ n)) (M.ker (∏ r ∈ F, r ^ k)) := kcovers_iff_sup.2
      (crt_big hSt hF' ⟨hp, hq, h0⟩ (fun h => disjoint_left.1 hFJ h hpJ) k n)
    exact ⟨der_covers (comm_covers₂ (covers_all G cH hbr n) cF cC') cC' t, cC'⟩
  have := der_normal H' t
  let K : ℕ → Subgroup (gen Ω) := fun p => (mfam M).ext (p ^ n)
  have hK : ∀ p ∈ J, K p = M.ker (p ^ n) := fun p hp =>
    (mfam M).ext_eq (pow_mem_moduli (hJ p hp).1 (hJ p hp).2.1 n)
  refine covers_mono (covers_iInf (K := K) J (fun p hp => hK p hp ▸ (one p hp).1)
    (fun p hp => hK p hp ▸ (one p hp).2) fun p hp T hT hpT => ?_)
    (iInf₂_mono fun p hp => (hK p hp).le) le_rfl
  rw [hK p hp]
  have hT' : Big q₀ p₀ T := fun r hr => ⟨(hJ r (hT hr)).1, (hJ r (hT hr)).2.1,
    (hJ r (hT hr)).2.2.1.1⟩
  have hB := big_moduli hT' n
  have hcrt := crt_big hSt hT' ⟨(hJ p hp).1, (hJ p hp).2.1, (hJ p hp).2.2.1.1⟩ hpT n n
  refine top_le_iff.1 (hcrt ▸ sup_le_sup_right (le_iInf₂ fun r hr => ?_) _)
  rw [hK r (hT hr)]
  exact mker_anti M hB (dvd_prod_of_mem (fun r => r ^ n) hr)

/-- The derived series of a subgroup of depth `16` at `p` gets deeper. -/
theorem der_le_ker {p : ℕ} (hp : p.Prime) (hq : ¬ p ∣ q₀) {H : Subgroup (gen Ω)}
    (hH : H ≤ M.ker (p ^ 16)) (t : ℕ) : der H t ≤ M.ker (p ^ (16 + t)) := by
  induction t with
  | zero => exact hH
  | succ t ih =>
    refine Subgroup.commutator_le.2 fun a ha b hb => ?_
    have hm := pow_mem_moduli hp hq (16 + t)
    have := mker_comm M hm hm (ih ha) (ih hb)
    rw [← pow_add] at this
    exact mker_anti M (pow_mem_moduli hp hq _) (pow_dvd_pow p (by omega)) this

end Calculus.Ad
