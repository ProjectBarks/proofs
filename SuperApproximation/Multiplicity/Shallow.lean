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

public import SuperApproximation.Adjoint.Good
public import SuperApproximation.Nori.Quasi
public import SuperApproximation.Nori.Layers
public import SuperApproximation.Adjoint.OpenMain
public import SuperApproximation.Multiplicity.Link

/-!
# Witnesses at large primes
-/

@[expose] public section

set_option linter.all false

namespace StrongApprox.Mu

open Finset Matrix Filter
open SuperApproximation (gen)
open Shared (LieModel Model moduli Linked KCovers pow_mem_moduli prime_of_mem_pf)
open Expansion (Lv Good RVec cv mker_normal mker_fin mker_anti)
open Calculus.Ad (der comm_covers₂ covers_mono exists_indep_cover der_le_ker
  prod_mem_moduli fact_le_self smallP mem_smallP smallP_spec big_moduli fillsL_of_covers FillsL)
open scoped commutatorElement

noncomputable section

/-! ### Every unipotent element is rich -/

def RichAll {D : ℕ} (p : ℕ) (G : Set (Mat D (ZMod p))) : Prop :=
  ∀ u ∈ unipM G, ∀ t : ZMod p, t ≠ 0 → ∃ g ∈ G, g * u = u ^ (t ^ 2).val * g

open UP in
theorem large_rich_all (𝔤 : LieModel) : Large fun p => ∀ [Fact p.Prime],
    ∀ G, PairM 𝔤 1 G G → CritM 𝔤 1 G → RichAll p G :=
  large_of_up fun W => by
  have h1 : W.Ev fun n => ∀ G, PairM 𝔤 1 G G → CritM 𝔤 1 G → RichAll (W.p n) G :=
    ev_all fun G => ev_imp.1 fun h => ev_imp.1 fun hC => ev_allM (A := fun n => unipM (G n))
      fun a ha => ev_all fun t => ev_imp.1 fun ht => by
    obtain ⟨he, hGG, hG, -⟩ := pair_up (e := fun _ => 1) h
    have hfull : ∀ y, Nil y → W.m _ (fun _ => 1) *ᵥ y = y → E y ∈ W.SM G := fun y hy hye =>
      SM_mono (full_pair (e := fun _ => 1) h (crit_iff (e := fun _ => 1) |>.2 hC))
        (mem_unip.2 ⟨by rw [SM_autE]; exact hy.mem_autE he hye, ex_sub_pow hy⟩)
    obtain ⟨haG, hn⟩ := mem_unip.1 ha
    obtain ⟨hxn, hE, hxe⟩ := AutE.unip he (hG haG) hn
    by_cases hx0 : Lg (W.m _ a) = 0
    · rw [hx0, E_zero] at hE
      filter_upwards [m_one.1 hE.symm, h] with n h1 h2
      exact ⟨1, h2.grpG.one, by simp [h1]⟩
    obtain ⟨g, hg, hga⟩ := exists_scale he hGG hfull hxn hx0 hxe (t := W.π t)
      fun h0 => ht.and (zero_iff.1 h0) |>.exists.elim fun _ h => h.1 h.2
    obtain ⟨g, hg, rfl⟩ := hg
    have : W.Ev fun n => g n * a n = ex ((t n ^ 2) • lg (a n)) * g n := by
      rw [← m_eq, m_mul, m_mul, m_ex, m_smul, m_lg, ← hE, E, lg_ex hxn, ← map_smul,
        show W.π (fun n => t n ^ 2) = W.π t ^ 2 from map_pow _ _ _]
      exact hga
    filter_upwards [hg, ev_ex_pow hn, this] with n hg hpow this
    exact ⟨g n, hg, by rw [← hpow, ZMod.natCast_zmod_val, this]⟩
  exact h1.mono fun _ h {_} => h

/-! ### Abstract lemmas -/

section Abs
variable {Γ : Type} [Group Γ] {N K D : Subgroup Γ} {u : Γ} {p : ℕ}

/-- Richness with conjugating elements in `D`. -/
def RichD (p : ℕ) (K D : Subgroup Γ) (u : Γ) : Prop :=
  u ^ p ∈ K ∧ ∀ t : ZMod p, t ≠ 0 → ∃ g ∈ D, (g * u)⁻¹ * (u ^ (t ^ 2).val * g) ∈ K

theorem RichD.of_richK [K.Normal] (hD : KCovers K D) (h : RichK p K u) : RichD p K D u :=
  ⟨h.1, fun t ht => by
    obtain ⟨g, hg⟩ := h.2 t ht
    obtain ⟨x, hx, hxg⟩ := hD g
    refine ⟨x, hx, ?_⟩
    rw [← QuotientGroup.eq] at hg hxg ⊢
    simpa [hxg] using hg⟩

theorem central_mk [N.Normal] (hc : ∀ z ∈ K, ∀ h, ⁅z, h⁆ ∈ N) {z : Γ} (hz : z ∈ K) :
    QuotientGroup.mk' N z ∈ Subgroup.center (Γ ⧸ N) := Subgroup.mem_center_iff.2 fun h => by
  obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective N h
  rw [eq_comm, ← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement]
  exact (QuotientGroup.eq_one_iff _).2 (hc z hz h)

theorem comm_congr_c [N.Normal] (hc : ∀ z ∈ K, ∀ h, ⁅z, h⁆ ∈ N) {a a' b b' : Γ}
    (ha : a⁻¹ * a' ∈ K) (hb : b⁻¹ * b' ∈ K) : ⁅a, b⁆⁻¹ * ⁅a', b'⁆ ∈ N := by
  rw [← QuotientGroup.eq]
  change QuotientGroup.mk' N _ = QuotientGroup.mk' N _
  rw [← mul_inv_cancel_left a a', ← mul_inv_cancel_left b b', map_commutatorElement,
    map_commutatorElement, map_mul (QuotientGroup.mk' N) a, map_mul (QuotientGroup.mk' N) b,
    comm_mul_central (central_mk hc ha) (central_mk hc hb)]

/-- Lifting richness through a central extension of exponent `e`. -/
theorem wit_rich [Fact p.Prime] [N.Normal] {N' F : Subgroup Γ} {e m : ℕ}
    (hN : ∀ g ∈ D, g ∈ N → g ∈ N') (hc : ∀ z ∈ K, ∀ h, ⁅z, h⁆ ∈ N)
    (he : ∀ z ∈ K, z ^ e ∈ N) (hu : u ∈ D) (h : RichD p K D u) (hF : u ^ e ∉ F)
    (hm : m ≤ (sqs p).card) : Wit N' F D m := by
  set π := QuotientGroup.mk' N
  have hπ : ∀ g, π g = 1 ↔ g ∈ N := fun g => QuotientGroup.eq_one_iff g
  have hue : u ^ e ∈ D := pow_mem hu e
  refine Or.inr (Or.inr ⟨p, _, u ^ e, hue, hN _ (pow_mem hue p) ?_, fun t ht => ?_, hF, hm⟩)
  · rw [← pow_mul, mul_comm, pow_mul]; exact he _ h.1
  obtain ⟨g, hgD, hg⟩ := h.2 t ht
  refine ⟨g, hgD, hN _ (mul_mem (inv_mem (mul_mem hgD hue)) (mul_mem (pow_mem hue _) hgD))
    ((hπ _).1 ((hom_eq_iff _ _ _).1 ?_))⟩
  set z := π ((g * u)⁻¹ * (u ^ (t ^ 2).val * g)) with hzdef
  have hcz : ∀ v, Commute v z := fun v => Subgroup.mem_center_iff.1 (central_mk hc hg) v
  have hz1 : z ^ e = 1 := by rw [hzdef, ← map_pow]; exact (hπ _).2 (he _ hg)
  have e1 : π u ^ (t ^ 2).val * π g = π g * π u * z := by
    rw [hzdef, ← map_pow, ← map_mul, ← map_mul, ← map_mul, mul_inv_cancel_left]
  have e2 : π u ^ (t ^ 2).val = π g * π u * (π g)⁻¹ * z := by
    rw [mul_assoc (π g * π u), (hcz _).eq, ← mul_assoc, ← e1, mul_inv_cancel_right]
  have e3 := congrArg (· ^ e) e2
  simp only [(hcz _).mul_pow, hz1, mul_one, conj_pow] at e3
  rw [map_mul, map_mul, map_pow, map_pow, map_pow, ← pow_mul, mul_comm e, pow_mul, e3,
    inv_mul_cancel_right]

/-- If `D ≤ F ⊔ K` and `K` is central modulo `N`, then `⁅D, D⁆ ≤ F`. -/
theorem comm_le_of_central [N.Normal] {F : Subgroup Γ} (hc : ∀ z ∈ K, ∀ h, ⁅z, h⁆ ∈ N)
    (hNF : ∀ g ∈ D, g ∈ N → g ∈ F) (h : ∀ a ∈ D, ∃ f ∈ F ⊓ D, f⁻¹ * a ∈ K) : ⁅D, D⁆ ≤ F :=
  Subgroup.commutator_le.2 fun a ha b hb => by
    obtain ⟨f, hf, hfa⟩ := h a ha
    obtain ⟨f', hf', hfb⟩ := h b hb
    have := hNF _ (mul_mem (inv_mem (comm_mem hf.2 hf'.2)) (comm_mem ha hb))
      (comm_congr_c hc hfa hfb)
    simpa only [mul_inv_cancel_left] using mul_mem (comm_mem hf.1 hf'.1) this

theorem comm_covers_c [N.Normal] (hc : ∀ z ∈ K, ∀ h, ⁅z, h⁆ ∈ N) (hD : KCovers K D)
    (hK : KCovers N (⁅(⊤ : Subgroup Γ), (⊤ : Subgroup Γ)⁆ : Subgroup Γ)) :
    KCovers N (⁅D, D⁆ : Subgroup Γ) := by
  have : (⁅(⊤ : Subgroup Γ), (⊤ : Subgroup Γ)⁆ : Subgroup Γ) ≤ ⁅D, D⁆ ⊔ N :=
    Subgroup.commutator_le.2 fun a _ b _ => by
      obtain ⟨x, hx, hxa⟩ := hD a
      obtain ⟨y, hy, hyb⟩ := hD b
      exact Calculus.Ad.mul_mem_sup' (Subgroup.commutator_mem_commutator hx hy)
        (comm_congr_c hc hxa hyb)
  exact kcovers_iff.2 (top_le_iff.1 ((kcovers_iff.1 hK).ge.trans (sup_le this le_sup_right)))

theorem exists_not_mem
 {A B : Subgroup Γ} (h : ¬ A ≤ B) : ∃ g ∈ A, g ∉ B := by
  by_contra hc; push Not at hc; exact h fun g hg => hc g hg

theorem der_le (H : Subgroup Γ) : ∀ t, der H t ≤ H
  | 0 => le_rfl
  | t + 1 => (Subgroup.commutator_le_self _).trans (der_le H t)

end Abs

/-! ### One large prime -/

variable {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} {M : Model q₀ d Ω}

/-- What is used at a large prime. -/
structure BigAt (M : Model q₀ d Ω) (p : ℕ) [Fact p.Prime] : Prop where
  red : RedAt M p
  good : Good M p
  logs : LogsAt M.𝔤 p (Set.range (rd M p))
  dim : M.𝔤.D + M.𝔤.D ≤ p
  rich : RichAll p (Set.range (rd M p))
  brk : ∃ (r : ℕ) (a : Fin r → RVec p M.𝔤.D), ∀ x, ∃ y : Fin r → RVec p M.𝔤.D,
    ∑ k, Expansion.brk M (a k) (y k) = x

variable (M) in
theorem exists_bigAt : ∃ p₀ : ℕ, ∀ p : ℕ, p.Prime → ¬ p ∣ q₀ → p₀ < p →
    ∃ _ : Fact p.Prime, BigAt M p := by
  obtain ⟨p₁, hG⟩ := Expansion.exists_goodPrime M layers
  obtain ⟨r, p₂, a, ha⟩ := Expansion.exists_brk M
  obtain ⟨p₀, H⟩ := large_red_elim (M := M) (P := fun p => ∀ [Fact p.Prime], RedAt M p ∧
    LogsAt M.𝔤 p (Set.range (rd M p)) ∧ M.𝔤.D + M.𝔤.D ≤ p ∧
    RichAll p (Set.range (rd M p)))
    ((((large_logs M.𝔤).and (large_rich_all M.𝔤)).and (Large.gt (M.𝔤.D + M.𝔤.D))).mono
      fun p _ h _ hr _ => ⟨hr, h.1.1 _ hr.pair hr.crit, h.2.le, h.1.2 _ hr.pair hr.crit⟩)
  refine ⟨max (max p₀ p₁) p₂, fun p hp hq hlt => ?_⟩
  simp only [max_lt_iff] at hlt
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨h1, h2, h3, h4⟩ := H p hp hq hlt.1.1
  exact ⟨_, h1, hG p hp hq hlt.1.2, h2, h3, h4, ⟨r, fun k => cv (a k), ha p hp hlt.2⟩⟩

theorem lv_npow {p j : ℕ} (G : Good M p) (hj : 1 ≤ j) {g : gen Ω} {x : RVec p M.𝔤.D}
    (h : Lv M p j g x) (k : ℕ) : Lv M p j (g ^ k) (k • x) := by
  induction k with
  | zero => simpa using Lv.one G
  | succ k ih => rw [pow_succ, succ_nsmul]; exact ih.mul G hj h

/-- The setting at one large prime. -/
structure Ctx (J : ℕ → Subgroup (gen Ω)) (p n : ℕ) (N D F : Subgroup (gen Ω)) : Prop where
  cov : KCovers (J (p ^ n)) (⁅D, D⁆ : Subgroup (gen Ω))
  fix : ∀ g ∈ D, g ∈ J (p ^ n) → g ∈ N
  le : N ≤ F
  act : ¬ D ⊓ J (p ^ (n - 1)) ≤ F

section Prime
variable {c B p n : ℕ} [hp : Fact p.Prime] {J : ℕ → Subgroup (gen Ω)} (hL : Linked M c B J)
  (hB : BigAt M p) {D F N : Subgroup (gen Ω)} (hC : Ctx J p n N D F)
include hL hB hC

theorem Ctx.covK {j : ℕ} (hj : j ≤ n) : KCovers (M.ker (p ^ j)) D :=
  covers_mono hC.cov ((j_le' hL hp.out hB.good.ndvd).trans (k_anti hp.out hB.good.ndvd hj))
    (Subgroup.commutator_le_self D)

theorem Ctx.cov1 (hn : 1 ≤ n) : KCovers (M.ker p) D := by
  simpa using hC.covK hL hB hn

theorem Ctx.fills {j : ℕ} (hj : 1 ≤ j) (hjn : j + 1 ≤ n) : FillsL M p j D :=
  fillsL_of_covers hB.good hj (hC.covK hL hB hjn)

theorem Ctx.rich {u : gen Ω} (hn : 1 ≤ n) (hu : rd M p u ^ p = 1) :
    RichD p (M.ker p) D u :=
  have := mker_normal M hB.red.mod
  RichD.of_richK (hC.cov1 hL hB hn) (richK_of (rd M p) (fun g => (mem_ker_rd hB.red.mod g).2) hu
    fun t ht => let ⟨_, ⟨g, rfl⟩, hg⟩ := hB.rich _ ⟨⟨u, rfl⟩, hu⟩ t ht; ⟨g, hg⟩)

theorem Ctx.lift {g : gen Ω} (hn : 1 ≤ n) (hg : rd M p g ^ p = 1) :
    ∃ u ∈ D, rd M p u = rd M p g ∧ rd M p u ^ p = 1 :=
  let ⟨u, hu, hug⟩ := hC.cov1 hL hB hn g
  have e := (rd_eq_iff hB.red.mod u g).2 hug
  ⟨u, hu, e, e ▸ hg⟩

theorem Ctx.wit {u : gen Ω} (hu : u ∈ D) (h : RichD p (M.ker (p ^ n)) D u)
    (hF : u ^ B.factorial ∉ F) : Wit N F D (sqs p).card :=
  have := hL.fam.choose_spec.normal _ (hB.good.pmod n)
  wit_rich hC.fix (fun _ hz => j_comm hL hp.out hB.good.ndvd hz)
    (fun _ hz => j_pow hL hp.out hB.good.ndvd hz) hu h hF le_rfl

/-- If the vectors coming from `F` fill the last layer, that layer acts trivially. -/
theorem Ctx.false {j : ℕ} (hj : 1 ≤ j) (hjn : j + 1 = n)
    (hV : FillsL M p j (D ⊓ J (p ^ j) ⊓ F)) : False := by
  subst hjn
  refine hC.act fun g ⟨hg, hgJ⟩ => ?_
  have hq := hB.good.ndvd
  obtain ⟨x, hx⟩ := hB.good.exists_lv hj (j_le' hL hp.out hq hgJ)
  obtain ⟨w, hw, hwx⟩ := hV x
  have h1 := hC.le (hC.fix _ (mul_mem (inv_mem hw.1.1) hg) (j_agree hL hp.out hq hj
    (mul_mem (inv_mem hw.1.2) hgJ) ((hwx.mem_iff hB.good hj hx).2 rfl)))
  simpa using mul_mem hw.2 h1

omit hL hB hC in
theorem cop_fact (hBp : B < p) : p.Coprime B.factorial :=
  hp.out.coprime_iff_not_dvd.2 fun h => absurd (hp.out.dvd_factorial.1 h) (not_le.2 hBp)

theorem Ctx.one (hBp : B < p) (hn : n = 1) : Wit N F D (sqs p).card := by
  subst hn
  by_cases hex : ∃ u ∈ D, rd M p u ^ p = 1 ∧ u ^ B.factorial ∉ F
  · obtain ⟨u, hu, hup, hF⟩ := hex
    exact hC.wit hL hB hu (by rw [pow_one]; exact hC.rich hL hB le_rfl hup) hF
  push Not at hex
  exfalso
  have := mker_normal M hB.red.mod
  have := hL.fam.choose_spec.normal _ (hB.good.pmod 1)
  have hcov : KCovers (M.ker p) ((F ⊓ D : Subgroup (gen Ω)) : Set (gen Ω)) :=
    kcovers_rd hB.red.mod (hB.red.sub_rd (mgrp_image _ _) fun v hv => by
      obtain ⟨g, rfl⟩ := hB.red.full hv
      obtain ⟨u, hu, e, hup⟩ := hC.lift hL hB le_rfl hv.2
      have : u ∈ (F ⊓ D) ⊔ M.ker p := mem_of_pow_coprime (cop_fact hBp)
        (Subgroup.mem_sup_right (hC.rich hL hB le_rfl hup).1)
        (Subgroup.mem_sup_left ⟨hex u hu hup, pow_mem hu _⟩)
      obtain ⟨f, hf, k, hk, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 this
      exact ⟨f, hf, by rw [← e, map_mul, (mem_ker_rd hB.red.mod k).1 hk, mul_one]⟩)
  have hsub : ⁅D, D⁆ ≤ F := comm_le_of_central (N := J (p ^ 1)) (K := M.ker p)
    (fun _ hz => j_comm hL hp.out hB.good.ndvd (by rwa [pow_one])) (fun g hg h => hC.le (hC.fix g hg h))
    fun a _ => let ⟨f, hf, h⟩ := hcov a; ⟨f, hf, h⟩
  refine hC.act fun g hg => ?_
  obtain ⟨a, ha, hag⟩ := hC.cov g
  have haD := Subgroup.commutator_le_self D ha
  simpa using mul_mem (hsub ha) (hC.le (hC.fix _ (mul_mem (inv_mem haD) hg.1) hag))

theorem Ctx.two (hBp : B < p) (hn : n = 2) : Wit N F D (sqs p).card := by
  subst hn
  have G := hB.good
  have hlv : ∀ {g}, rd M p g ^ p = 1 → Lv M p 1 (g ^ p) (lgM M.𝔤 (rd M p g)) :=
    lv_pow hB.red.mod hB.dim hB.logs
  by_cases hex : ∃ u ∈ D, rd M p u ^ p = 1 ∧ (u ^ p) ^ B.factorial ∉ F
  · obtain ⟨u, hu, hup, hF⟩ := hex
    refine hC.wit hL hB (pow_mem hu p) ⟨pow_mem_ker_succ (j := 0) G.pmod ((hlv hup).mem G),
      fun t ht => ?_⟩ hF
    obtain ⟨g, hg, hgt⟩ := (hC.rich hL hB one_le_two hup).2 t ht
    set k := (t ^ 2).val
    have e : rd M p (g * u * g⁻¹) = rd M p (u ^ k) := by
      rw [map_mul, (rd_eq_iff hB.red.mod _ _).2 hgt, ← map_mul, mul_inv_cancel_right]
    have h1 : rd M p (u ^ k) ^ p = 1 := by rw [map_pow, ← pow_mul, mul_comm, pow_mul, hup, one_pow]
    have h2 := hlv (e ▸ h1)
    rw [e, conj_pow] at h2
    have h3 := hlv h1
    rw [← pow_mul, mul_comm k, pow_mul] at h3
    refine ⟨g, hg, ?_⟩
    have := (h2.mem_iff G le_rfl h3).2 rfl
    rwa [show (g * u ^ p * g⁻¹)⁻¹ * (u ^ p) ^ k =
      g * ((g * u ^ p)⁻¹ * ((u ^ p) ^ k * g)) * g⁻¹ by group,
      (mker_normal M (G.pmod 2)).mem_comm_iff, inv_mul_cancel_left] at this
  push Not at hex
  refine (hC.false hL hB le_rfl rfl fun x => ?_).elim
  refine (Submodule.span_le (p := layV hB.red.mod le_rfl (D ⊓ J (p ^ 1) ⊓ F))).2 ?_ (hB.logs.2 x)
  rintro _ ⟨_, ⟨⟨g, rfl⟩, hg⟩, rfl⟩
  obtain ⟨u, hu, e, hup⟩ := hC.lift hL hB one_le_two hg
  rw [← e]
  have hne : ((B.factorial : ℕ) : ZMod p) ≠ 0 := fun h =>
    hp.out.coprime_iff_not_dvd.1 (cop_fact hBp) ((ZMod.natCast_eq_zero_iff _ _).1 h)
  refine (Submodule.smul_mem_iff _ hne).1 ⟨(u ^ p) ^ B.factorial, ⟨⟨pow_mem (pow_mem hu p) _,
    j_pow hL hp.out G.ndvd ((hlv hup).mem G)⟩, hex u hu hup⟩, ?_⟩
  rw [Nat.cast_smul_eq_nsmul]
  exact lv_npow G le_rfl (hlv hup) _

theorem Ctx.three {j : ℕ} (hn : j + 1 + 1 + 1 = n) : Wit N F D (sqs p).card := by
  subst hn
  have G := hB.good
  have hq := G.ndvd
  obtain ⟨g, ⟨hg, hgJ⟩, hgF⟩ := exists_not_mem hC.act
  obtain ⟨x, hx⟩ := G.exists_lv (j := j + 1 + 1) (by omega) (j_le' hL hp.out hq hgJ)
  obtain ⟨r, a, ha⟩ := hB.brk
  obtain ⟨y, rfl⟩ := ha x
  choose b hb hbx using fun k => hC.fills hL hB (j := j + 1) (by omega) (by omega) (a k)
  choose e he hey using fun k => hC.fills hL hB (j := 1) le_rfl (by omega) (y k)
  have hzJ : ∀ k, ⁅b k, e k⁆ ∈ D ⊓ J (p ^ (j + 1 + 1)) := fun k => ⟨comm_mem (hb k) (he k),
    j_comm₂ hL hp.out hq (by omega) ((hbx k).mem G) ((hey k).mem G) le_rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, ⁅b k, e k⁆ ∉ F := by
    by_contra hc; push Not at hc
    have hw := prod_mem hzJ
    have hwx := Lv.ofFn_prod G (j := j + 1 + 1) (by omega) fun k =>
      (hbx k).comm G (by omega) le_rfl (hey k)
    have h1 := hC.le (hC.fix _ (mul_mem (inv_mem hw.1) hg) (j_agree hL hp.out hq (by omega)
      (mul_mem (inv_mem hw.2) hgJ) ((hwx.mem_iff G (by omega) hx).2 rfl)))
    exact hgF (by simpa using mul_mem (prod_mem hc) h1)
  exact wit_heis hL hp.out hq (n := j + 1 + 1 + 1) (t := 0) (by omega)
    (fun g hg => hC.fix g (Subgroup.commutator_le_self D hg)) (hb k) (he k) ((hbx k).mem G)
    ((hey k).mem G) (by omega) (by omega) (by simpa using hk)
    ((card_le_univ _).trans (by simp))

end Prime

variable {c B : ℕ} {J : ℕ → Subgroup (gen Ω)}

/-- Witnesses at large primes. -/
theorem exists_shallow (hL : Linked M c B J) : ∃ P : ℕ,
    ∀ q ∈ moduli q₀, ∀ p ∈ q.primeFactors, P < p →
      ∃ (D : Subgroup (gen Ω)) (m : ℕ), D ≤ loc M.ker q p ∧ p ≤ 3 * m ∧
        ∀ F, Acts J q p F → Wit (J q) F D m := by
  obtain ⟨p₁, hBig⟩ := exists_bigAt M
  obtain ⟨p₂, hInd⟩ := exists_indep_cover (M := M) strong layers
  obtain ⟨_, hfam⟩ := hL.fam
  set P₀ := max (max p₁ p₂) (max (max c B) 3)
  set S₀ := smallP q₀ P₀
  have hm₀ := prod_mem_moduli S₀ (fun _ => 16) smallP_spec
  set H₀ := M.ker (∏ t ∈ S₀, t ^ 16)
  have : H₀.Normal := mker_normal M hm₀
  have : H₀.FiniteIndex := mker_fin M hm₀
  refine ⟨max P₀ H₀.index, fun q hq p hpq hlt => ?_⟩
  obtain ⟨hlt0, hlt1⟩ := max_lt_iff.1 hlt
  obtain ⟨⟨h1, h2⟩, ⟨hc, hBp⟩, h3⟩ := (by simpa only [P₀, max_lt_iff] using hlt0 :
    (p₁ < p ∧ p₂ < p) ∧ (c < p ∧ B < p) ∧ 3 < p)
  obtain ⟨hpr, hq₀⟩ := prime_of_mem_pf hq hpq
  obtain ⟨_, hB⟩ := hBig p hpr hq₀ h1
  set n := q.factorization p with hn
  set I := (q.primeFactors.erase p).filter (P₀ < ·)
  have hI : Calculus.Ad.Big q₀ p₂ I := fun s hs =>
    have := prime_of_mem_pf hq (mem_of_mem_erase (mem_filter.1 hs).1)
    ⟨this.1, this.2, lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) (mem_filter.1 hs).2⟩
  have := mker_normal M (big_moduli hI q)
  set D₀ := der ⁅H₀, M.ker (∏ r ∈ I, r ^ q)⁆ q
  set D := ⁅D₀, D₀⁆
  have hDloc : D₀ ≤ loc M.ker q p := fun g hg => mem_loc.2 fun s hs hne => by
    obtain ⟨hs1, hs2⟩ := prime_of_mem_pf hq hs
    by_cases hs0 : P₀ < s
    · have hsI : s ∈ I := mem_filter.2 ⟨mem_erase.2 ⟨hne, hs⟩, hs0⟩
      exact k_anti hs1 hs2 (fact_le_self q s) (mker_anti M (big_moduli hI q)
        (dvd_prod_of_mem (fun r => r ^ q) hsI) (Subgroup.commutator_le_right _ _ (der_le _ q hg)))
    · exact k_anti hs1 hs2 ((fact_le_self q s).trans (Nat.le_add_left _ _))
        (der_le_ker hs1 hs2 ((Subgroup.commutator_le_left _ _).trans (mker_anti M hm₀
          (dvd_prod_of_mem (fun t => t ^ 16) (mem_smallP.2 ⟨not_lt.1 hs0, hs1, hs2⟩)))) q hg)
  have hcov0 : KCovers (M.ker (p ^ n)) D := covers_mono (hInd H₀ I {p} q hI
    (by simpa [Calculus.Ad.Big] using ⟨hpr, hq₀, h2⟩) (by simp [I]) (by simpa using hlt1)
    (q + 1) n) (iInf₂_le p (mem_singleton_self p)) le_rfl
  have hmod := hB.good.pmod n
  have := mker_normal M hmod
  have := hfam.normal _ hmod
  have hperf : KCovers (J (p ^ n)) (⁅(⊤ : Subgroup (gen Ω)), (⊤ : Subgroup (gen Ω))⁆ :
      Subgroup (gen Ω)) := kcovers_iff.2 (hL.perfect p n hpr hq₀
    (Nat.not_dvd_of_pos_of_lt hL.c_mem.1 hc) (kcovers_iff.1 (covers_mono hcov0 le_rfl
      (Subgroup.commutator_mono le_top le_top))))
  have hcovJ : KCovers (J (p ^ n)) D := covers_mono (comm_covers_c
    (fun _ hz => j_comm hL hpr hq₀ hz) hcov0 hperf) le_rfl (Subgroup.commutator_le_self D)
  refine ⟨D, (sqs p).card, (Subgroup.commutator_le_self D₀).trans hDloc, ?_, fun F ⟨hF, hact⟩ => ?_⟩
  · have := le_two_mul_card_sqs p; omega
  have hfix : ∀ g ∈ D, g ∈ J (p ^ n) → g ∈ J q := fun g hg =>
    mem_of_comm_loc hL hq (Subgroup.commutator_mono hDloc hDloc hg)
  have hact' : ¬ D ⊓ J (p ^ (n - 1)) ≤ F := fun hsub => by
    obtain ⟨g, ⟨hgl, hgj⟩, hgF⟩ := exists_not_mem hact
    obtain ⟨a, ha, hag⟩ := hcovJ g
    have hal : a ∈ loc J q p := Subgroup.commutator_le.2 (fun _ hx y _ => comm_loc hL hq hx y)
      (Subgroup.commutator_mono hDloc hDloc ha)
    have haj : a ∈ J (p ^ (n - 1)) := by
      have := (J (p ^ (n - 1))).mul_mem hgj ((J _).inv_mem (j_anti hL hpr hq₀ (Nat.sub_le n 1) hag))
      simpa using this
    have := mul_mem (hsub ⟨ha, haj⟩) (hF (mem_of_loc hfam hq (Subgroup.mul_mem _ (Subgroup.inv_mem _ hal) hgl) hag))
    rw [mul_inv_cancel_left] at this
    exact hgF this
  have hC : Ctx J p n (J q) D F := ⟨comm_covers₂ hcovJ hcovJ hperf, hfix, hF, hact'⟩

  have hn0 : 0 < n := Shared.fact_pos hpq
  rcases hn' : n with _ | _ | _ | j
  · omega
  · exact hC.one hL hB hBp hn'
  · exact hC.two hL hB hBp hn'
  · exact hC.three hL hB hn'.symm

end

end StrongApprox.Mu
