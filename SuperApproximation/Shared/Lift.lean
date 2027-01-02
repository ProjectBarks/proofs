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

public import SuperApproximation.Shared.Ladder
public import SuperApproximation.Expansion.Transfer

/-!
# From growth in the model to super-approximation

Growth passes from a family of kernels to a finer family whose relative index is
subpolynomial. The machine of `SuperApproximation.Expansion.Tower` then gives a uniform gap, which descends to
the reductions in the given embedding.
-/

@[expose] public section

set_option linter.all false

namespace Shared

open Finset SuperApproximation
open Real (exp log)

set_option linter.unusedSectionVars false

noncomputable section

theorem mem_moduli_of_dvd {q₀ q r : ℕ} (hq : q ∈ moduli q₀) (hr : r ∣ q) : r ∈ moduli q₀ :=
  ⟨Nat.pos_of_dvd_of_pos hr hq.1, Nat.Coprime.coprime_dvd_left hr hq.2⟩

theorem mul_mem_moduli {q₀ q r : ℕ} (hq : q ∈ moduli q₀) (hr : r ∈ moduli q₀) :
    q * r ∈ moduli q₀ := ⟨Nat.mul_pos hq.1 hr.1, Nat.Coprime.mul_left hq.2 hr.2⟩

theorem pow_mem_moduli {q₀ p : ℕ} (hp : p.Prime) (h : ¬ p ∣ q₀) (n : ℕ) : p ^ n ∈ moduli q₀ :=
  ⟨pow_pos hp.pos n, Nat.Coprime.pow_left n (hp.coprime_iff_not_dvd.2 h)⟩

theorem prime_of_mem_pf {q₀ q p : ℕ} (hq : q ∈ moduli q₀) (hp : p ∈ q.primeFactors) :
    p.Prime ∧ ¬ p ∣ q₀ := by
  obtain ⟨h1, h2, -⟩ := Nat.mem_primeFactors.1 hp
  exact ⟨h1, h1.coprime_iff_not_dvd.1 (Nat.Coprime.coprime_dvd_left h2 hq.2)⟩

theorem ppow_dvd_self {q p : ℕ} : p ^ q.factorization p ∣ q := Nat.ordProj_dvd q p

/-! ### `B ^ ω(q)` is subpolynomial -/

theorem log_eq_sum (q : ℕ) : log q = ∑ p ∈ q.primeFactors, (q.factorization p : ℝ) * log p :=
  Real.log_nat_eq_sum_factorization q

theorem log_le_weight {q p : ℕ} (hp : p ∈ q.primeFactors) :
    log p ≤ (q.factorization p : ℝ) * log p :=
  le_mul_of_one_le_left (Real.log_natCast_nonneg p) (by exact_mod_cast fact_pos hp)

/-- The number of prime factors is `o(log q)`. -/
theorem exists_card_pf_le {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ q : ℕ, (#q.primeFactors : ℝ) ≤ K + ε * log q := by
  set N := ⌈exp (1 / ε)⌉₊ with hN
  refine ⟨N, Nat.cast_nonneg _, fun q => ?_⟩
  have h1 : ∀ p ∈ q.primeFactors, (1 : ℝ) ≤
      (if p < N then 1 else 0) + ε * ((q.factorization p : ℝ) * log p) := fun p hp => by
    have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Nat.prime_of_mem_primeFactors hp).pos
    have hw := log_le_weight hp
    have := mul_nonneg hε.le ((Real.log_natCast_nonneg p).trans hw)
    split_ifs with h
    · linarith
    · have h2 : exp (1 / ε) ≤ p := (Nat.le_ceil _).trans (by exact_mod_cast not_lt.1 h)
      rw [← Real.le_log_iff_exp_le hp0, div_le_iff₀' hε] at h2
      nlinarith
  have h3 := sum_le_sum h1
  rw [sum_add_distrib, ← mul_sum, ← log_eq_sum, sum_boole, sum_const, nsmul_one] at h3
  refine h3.trans (add_le_add ?_ le_rfl)
  exact_mod_cast (card_le_card (t := range N) fun p hp => mem_range.2 (mem_filter.1 hp).2).trans
    (card_range N).le

/-- For large `q`, `K ≤ τ log q`. -/
theorem exists_le_mul_log (K : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ N : ℕ, ∀ q : ℕ, N ≤ q → K ≤ τ * log q := by
  refine ⟨⌈exp (K / τ)⌉₊ + 1, fun q hq => ?_⟩
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.2 (by omega)
  have : exp (K / τ) ≤ q := (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_of_succ_le hq))
  rwa [← Real.le_log_iff_exp_le hq0, div_le_iff₀' hτ] at this

theorem exists_pow_card_le (B : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ N : ℕ, ∀ q : ℕ, N ≤ q → (B : ℝ) ^ #q.primeFactors ≤ exp (τ * log q) := by
  have hB : (1 : ℝ) ≤ (B : ℝ) + 1 := by simp
  have hl := Real.log_nonneg hB
  set L := log ((B : ℝ) + 1) + 1 with hL
  have hL0 : 0 < L := by linarith
  obtain ⟨K, -, H⟩ := exists_card_pf_le (ε := τ / (2 * L)) (by positivity)
  obtain ⟨N, hN⟩ := exists_le_mul_log (L * K) (half_pos hτ)
  refine ⟨N, fun q hq => ?_⟩
  calc (B : ℝ) ^ #q.primeFactors ≤ exp L ^ #q.primeFactors := by
        gcongr
        calc (B : ℝ) ≤ (B : ℝ) + 1 := by linarith
          _ = exp (log ((B : ℝ) + 1)) := (Real.exp_log (by linarith)).symm
          _ ≤ exp L := Real.exp_le_exp.2 (by linarith)
    _ = exp (#q.primeFactors * L) := (Real.exp_nat_mul _ _).symm
    _ ≤ _ := by
      refine Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_right (H q) hL0.le).trans ?_)
      have : (K + τ / (2 * L) * log q) * L = L * K + τ / 2 * log q := by field_simp
      linarith [hN q hq]

/-! ### Passing growth to a finer family -/

section Finer

variable {Γ : Type} [Group Γ] {F : Set ℕ} {K J : ℕ → Subgroup Γ} {N : ℕ}

theorem relIndex_ne_zero' {H L : Subgroup Γ} [H.FiniteIndex] : H.relIndex L ≠ 0 :=
  fun h => Subgroup.FiniteIndex.index_ne_zero (Subgroup.index_eq_zero_of_relIndex_eq_zero h)

/-- A bound on relative indices at prime powers multiplies over the prime factors. -/
theorem relIndex_le_pow (hJ : KFam F J N) (hK : ∀ q ∈ F, ∀ r, r ∣ q → K q ≤ K r) {B : ℕ}
    (hB : ∀ p n : ℕ, p.Prime → 1 ≤ n → p ^ n ∈ F → (J (p ^ n)).relIndex (K (p ^ n)) ≤ B)
    {q : ℕ} (hq : q ∈ F) : (J q).relIndex (K q) ≤ B ^ #q.primeFactors := by
  have key : ∀ S : Finset ℕ, S ⊆ q.primeFactors →
      (⨅ p ∈ S, J (p ^ q.factorization p)).relIndex (K q) ≤ B ^ #S := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | insert p S hp ih =>
      intro hS
      rw [Finset.iInf_insert, card_insert_of_notMem hp, pow_succ']
      have hpf := hS (mem_insert_self p S)
      have hd : p ^ q.factorization p ∣ q := ppow_dvd_self
      have hf := hJ.mem_of_dvd hq hd
      have := hJ.fin _ hf
      refine Subgroup.relIndex_inf_le.trans (Nat.mul_le_mul ?_ (ih ((subset_insert _ _).trans hS)))
      exact (Subgroup.relIndex_le_of_le_right (hK q hq _ hd) relIndex_ne_zero').trans
        (hB p _ (Nat.prime_of_mem_primeFactors hpf) (fact_pos hpf) hf)
  have hfin : (⨅ p ∈ q.primeFactors, J (p ^ q.factorization p)).relIndex (K q) ≠ 0 := by
    have := hJ.fin q hq
    exact fun h => relIndex_ne_zero' (H := J q) (L := K q)
      (Subgroup.relIndex_eq_zero_of_le_left
        (le_iInf₂ fun p _ => hJ.anti q hq _ ppow_dvd_self) h)
  refine (Subgroup.relIndex_le_of_le_left (fun g hg => hJ.mem_of_ppow hq fun p hp => ?_)
    hfin).trans (key _ subset_rfl)
  exact Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hg p) hp

/-- Growth passes to a finer family of kernels of subpolynomial relative index. -/
theorem KGrowth.finer {Ω : Finset Γ} (hJ : KFam F J N) (hle : ∀ q ∈ F, J q ≤ K q) {B : ℕ}
    (hB : ∀ q ∈ F, (J q).relIndex (K q) ≤ B ^ #q.primeFactors) (h : KGrowth Ω F K) :
    KGrowth Ω F J := by
  intro τ hτ
  obtain ⟨ε, hε, C, N₀, H⟩ := h (τ / 2) (half_pos hτ)
  obtain ⟨N₁, hN₁⟩ := exists_pow_card_le B (half_pos hτ)
  refine ⟨ε, hε, C, max N₀ N₁, fun q hq hN A hA => ?_⟩
  have hq0 := hJ.pos q hq
  have := hJ.fin q hq
  have h1 := H q hq (le_of_max_le_left hN) A hA
  have h2 : ((J q).relIndex (K q) : ℝ) ≤ exp (τ / 2 * log q) :=
    le_trans (by exact_mod_cast hB q hq) (hN₁ q (le_of_max_le_right hN))
  rw [rpow_exp hq0] at h1 ⊢
  rw [← Subgroup.relIndex_mul_index (hle q hq), Nat.cast_mul, ← mul_assoc]
  refine le_trans ?_ (h1.trans (kcard_le_kcard_of_le (hle q hq)))
  gcongr
  calc exp (-τ * log q) * (J q).relIndex (K q) ≤ exp (-τ * log q) * exp (τ / 2 * log q) := by
        gcongr
    _ = _ := by rw [← exp_add']; congr 2; ring

end Finer

/-! ### The machine over a family of kernels -/

section Machine

open Expansion (FQuot Tower quotBy Gap push)

variable {Γ : Type} [Group Γ] {F : Set ℕ} {K : ℕ → Subgroup Γ} {N : ℕ}

open Classical in
/-- The kernels of a family, extended by `⊤`. -/
def KFam.ext (_ : KFam F K N) (q : ℕ) : Subgroup Γ := if q ∈ F then K q else ⊤

theorem KFam.ext_eq (hF : KFam F K N) {q : ℕ} (hq : q ∈ F) : hF.ext q = K q := ite_eq_left hq

instance KFam.ext_normal (hF : KFam F K N) (q : ℕ) : (hF.ext q).Normal := by
  unfold KFam.ext; split_ifs with h
  exacts [hF.normal q h, inferInstance]

instance KFam.ext_fin (hF : KFam F K N) (q : ℕ) : (hF.ext q).FiniteIndex := by
  unfold KFam.ext; split_ifs with h
  exacts [hF.fin q h, inferInstance]

/-- The tower of quotients of a family of kernels. -/
def KFam.tower (hF : KFam F K N) : Tower Γ :=
  Expansion.kerTower F hF.pos hF.dvd_mem hF.ext fun q hq r hr => by
    rw [hF.ext_eq hq, hF.ext_eq (hF.mem_of_dvd hq hr)]; exact hF.anti q hq r hr

theorem KFam.tower_ker (hF : KFam F K N) {q : ℕ} (hq : q ∈ F) :
    (hF.tower.quot q).π.ker = K q := (QuotientGroup.ker_mk' _).trans (hF.ext_eq hq)

theorem KFam.tower_card (hF : KFam F K N) {q : ℕ} (hq : q ∈ F) :
    Fintype.card (hF.tower.quot q).G = (K q).index := by
  rw [← hF.tower_ker hq, Subgroup.index_ker,
    MonoidHom.range_eq_top.2 (hF.tower.quot q).surj, Subgroup.card_top,
    Nat.card_eq_fintype_card]

theorem KFam.tower_kcard (hF : KFam F K N) {q : ℕ} (hq : q ∈ F) (A : Set Γ) :
    (((hF.tower.quot q).π '' A).ncard : ℝ) = kcard (K q) A := by
  rw [← hF.ext_eq hq]; rfl


/-- A gap descends along a surjection. -/
theorem gap_comp {G H : Type} [Fintype G] [Group G] [DecidableEq G] [Fintype H] [Group H]
    [DecidableEq H] {Ω : Finset Γ} (hΩ : Ω.Nonempty) (π : Γ →* G) (φ : G →* H)
    (hφ : Function.Surjective φ) {c : ℝ} (hG : Gap (push Ω π) c) :
    Gap (push Ω (φ.comp π)) c := by
  intro g hg
  have hk := Expansion.card_elts_pos φ.ker
  have := hG (fun x => g (φ x)) (by rw [Expansion.sum_comp_hom φ hφ, hg, mul_zero])
  rw [(Expansion.isProb_push hΩ _).sum_eq] at this ⊢
  have e1 : Expansion.ip (Expansion.avg (push Ω π) fun x => g (φ x)) (fun x => g (φ x)) =
      #(Expansion.elts φ.ker) * Expansion.ip (Expansion.avg (push Ω (φ.comp π)) g) g := by
    rw [Expansion.ip, Expansion.ip, ← Expansion.sum_comp_hom φ hφ]
    simp [Expansion.avg_push]
  have e2 : Expansion.nsq (fun x => g (φ x)) = #(Expansion.elts φ.ker) * Expansion.nsq g :=
    Expansion.sum_comp_hom φ hφ fun y => g y ^ 2
  rw [e1, e2, mul_left_comm] at this
  exact le_of_mul_le_mul_left this hk

theorem gap_of_ker_le {G H : Type} [Fintype G] [Group G] [DecidableEq G] [Fintype H] [Group H]
    [DecidableEq H] {Ω : Finset Γ} (hΩ : Ω.Nonempty) (π : Γ →* G) (hπ : Function.Surjective π)
    (σ : Γ →* H) (hσ : Function.Surjective σ) (h : π.ker ≤ σ.ker) {c : ℝ}
    (hG : Gap (push Ω π) c) : Gap (push Ω σ) c := by
  obtain ⟨φ, rfl⟩ := Expansion.exists_lift π hπ σ h
  exact gap_comp hΩ π φ (fun y => let ⟨g, hg⟩ := hσ y; ⟨π g, hg⟩) hG

/-- The machine over a family of kernels. -/
theorem KFam.gap (hF : KFam F K N) {Ω : Finset Γ} (hΩ : Ω.Nonempty) (hs : ∀ g ∈ Ω, g⁻¹ ∈ Ω)
    (hgen : Subgroup.closure (Ω : Set Γ) = ⊤) {δ : ℝ} (hδ : 0 < δ) (hM : KMult F K δ)
    (hG : KGrowth Ω F K) : ∃ c : ℝ, 0 < c ∧ ∀ q ∈ F,
      ∀ (H : Type) [Fintype H] [Group H] [DecidableEq H] (σ : Γ →* H),
        Function.Surjective σ → K q ≤ σ.ker → Gap (push Ω σ) c := by
  obtain ⟨q₁, hM⟩ := hM
  have hM' : hF.tower.MultBound δ := ⟨q₁, fun q hq h1 E hE hR hn => by
    refine hM q hq h1 _ (hF.tower.quot q).π ⟨(hF.tower.quot q).surj, fun g => ?_⟩ E hE
      (fun f hf => ⟨(hn f hf).1, fun r hr x => ?_⟩) fun f hf s => hR s f hf
    · rw [← MonoidHom.mem_ker, hF.tower_ker hq]; rfl
    · obtain ⟨hr1, hr2⟩ := Nat.mem_properDivisors.1 hr
      have := (hn f hf).2 r hr1 hr2.ne x
      have e : (hF.tower.quot q).π '' (K r : Set Γ) =
          (Expansion.elts (hF.tower.ker q r) : Set _) := by
        ext y
        rw [mem_coe, Expansion.mem_elts, Tower.ker, hF.tower_ker (hF.mem_of_dvd hq hr1)]; rfl
      rw [e, finsum_mem_coe_finset]; exact this⟩
  have hG' : hF.tower.Growth Ω := fun τ hτ => by
    obtain ⟨ε, hε, C, N₀, H⟩ := hG τ hτ
    refine ⟨ε, hε, C, N₀, fun q hq hN A n hA hn hm => ?_⟩
    rw [hF.tower_card hq, hF.tower_kcard hq]
    exact H q hq hN A ⟨hA, n, hn, by rwa [Expansion.walk_eq_walkMass]⟩
  obtain ⟨c, hc, H⟩ := Tower.gap_of_growth hΩ hs hgen hδ hM' N
    (fun q hq => (hF.tower_card hq).trans_le (hF.size q hq)) hG'
  exact ⟨c, hc, fun q hq H' _ _ _ σ hσ hle => gap_of_ker_le hΩ _ (hF.tower.quot q).surj σ hσ
    (by rwa [hF.tower_ker hq]) (H q hq)⟩

end Machine

/-- Super-approximation from growth and multiplicity over a family of kernels refining the
congruence kernels. -/
theorem superApprox_of_kgrowth {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} (hv : Valid q₀ Ω)
    {K : ℕ → Subgroup (gen Ω)} {N c : ℕ} (hF : KFam (moduli q₀) K N) (hc : c ∈ moduli q₀)
    (hK : ∀ q ∈ moduli q₀, ∀ g ∈ K (q * c), Orig q g) {δ : ℝ} (hδ : 0 < δ)
    (hM : KMult (moduli q₀) K δ) (hG : KGrowth (gens Ω) (moduli q₀) K) : SuperApprox q₀ Ω := by
  obtain ⟨-, hΩ, hs⟩ := hv
  rcases Ω.eq_empty_or_nonempty with rfl | hne
  · exact Expansion.superApprox_empty
  have hne' : (gens Ω).Nonempty := Expansion.gens_nonempty hne
  obtain ⟨γ, hγ, H⟩ := hF.gap hne' (Expansion.inv_mem_gens hs) Expansion.closure_gens hδ hM hG
  refine Expansion.superApprox_of_gap hΩ hne hγ fun q _ hq => ?_
  have hq' : q ∈ moduli q₀ := ⟨NeZero.pos q, hq⟩
  exact H _ (mul_mem_moduli hq' hc) _ (Expansion.proj hΩ hq) (Expansion.proj_surjective hΩ hq)
    fun g hg => Subtype.ext (Units.ext (hK q hq' g hg))

theorem lift : LiftC := by
  intro q₀ d Ω M c B J hL δ hδ hM hG
  obtain ⟨N, hJ⟩ := hL.fam
  have hanti : ∀ q ∈ moduli q₀, ∀ r, r ∣ q → M.ker q ≤ M.ker r := fun q hq r hr g hg =>
    (M.mem_ker r (mem_moduli_of_dvd hq hr) g).2
      (Expansion.red_eq_one_of_dvd hq.2 hr (M.int g) ((M.mem_ker q hq g).1 hg))
  refine superApprox_of_kgrowth M.valid hJ hL.c_mem (fun q hq g hg => ?_) hδ hM
    (hG.finer hJ (fun q hq g hg => ((hL.mem q hq g).1 hg).1) (B := max B 1)
      fun q hq => relIndex_le_pow hJ hanti (fun p n hp hn hf => ?_) hq)
  · have := ((hL.mem _ (mul_mem_moduli hq hL.c_mem) g).1 hg).2
    rwa [Nat.gcd_eq_right (dvd_mul_left c q), Nat.mul_div_cancel _ hL.c_mem.1] at this
  · have hpq : ¬ p ∣ q₀ :=
      hp.coprime_iff_not_dvd.1 (Nat.Coprime.coprime_dvd_left (dvd_pow_self p (by omega)) hf.2)
    by_cases hpc : p ∣ c
    · rw [Subgroup.relIndex_eq_one.2 ((hL.small p hp hpc).2 n)]; exact le_max_right _ _
    · exact (hL.bound p n hp hpq hpc).trans (le_max_left _ _)

end

end Shared
