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

public import SuperApproximation.Return.Definitions
public import SuperApproximation.PerfectMult.Local

/-!
# The multiplicity bound for perfect congruence towers
-/

@[expose] public section

set_option linter.all false

namespace ProductTheory.Ret

open Finset Module Shared
open StrongApprox (Keeps KeepsG fixK Fan commute_act)
open scoped commutatorElement

noncomputable section

/-! ### Numerics -/

/-- The least `m` with `p ≤ m ^ L`. -/
def rootUp (p L : ℕ) (hL : 0 < L) : ℕ := Nat.find (⟨p, Nat.le_self_pow hL.ne' p⟩ : ∃ m, p ≤ m ^ L)

theorem le_rootUp (p L : ℕ) (hL : 0 < L) : p ≤ rootUp p L hL ^ L :=
  Nat.find_spec (⟨p, Nat.le_self_pow hL.ne' p⟩ : ∃ m, p ≤ m ^ L)

theorem rootUp_le {p L d : ℕ} (hL : 0 < L) (h : p ≤ d ^ L) : rootUp p L hL ≤ d :=
  Nat.find_min' _ h

theorem exists_num {κ : ℝ} (hκ : 0 < κ) : ∃ L P₀ : ℕ, 0 < L ∧ ∀ p d : ℕ, P₀ ≤ p → 1 ≤ d →
    ((p : ℝ) ^ κ ≤ 2 * (d : ℝ) ^ 2 ∨ p ≤ d) → p ≤ d ^ L := by
  obtain ⟨L, hL, hLκ⟩ := exists_nat_ge_div 4 hκ
  obtain ⟨P₀, hP⟩ := exists_le_mul_log (Real.log 4) (half_pos hκ)
  refine ⟨L, max P₀ 1, hL, fun p d hp hd h => ?_⟩
  rcases h with h | h
  · have hp0 : 0 < p := lt_of_lt_of_le one_pos (le_of_max_le_right hp)
    have h4 : (4 : ℝ) ≤ Real.exp (κ / 2 * Real.log p) := by
      rw [← Real.exp_log (show (0 : ℝ) < 4 by norm_num)]
      exact Real.exp_le_exp.2 (hP p (le_of_max_le_left hp))
    rw [rpow_exp hp0, show κ * Real.log p = (κ / 2 + κ / 2) * Real.log p by ring, exp_add'] at h
    have h5 : Real.exp (κ / 2 * Real.log p) ≤ (d : ℝ) ^ 2 := by nlinarith
    have h6 : (p : ℝ) ≤ (d : ℝ) ^ L := by
      have h7 : (p : ℝ) ^ 2 ≤ ((d : ℝ) ^ L) ^ 2 := by
        calc (p : ℝ) ^ 2 = Real.exp (2 * Real.log p) := by
              rw [show (2 : ℝ) * Real.log p = (2 : ℕ) * Real.log p by norm_num, Real.exp_nat_mul,
                Real.exp_log (Nat.cast_pos.2 hp0)]
          _ ≤ Real.exp (L * (κ / 2 * Real.log p)) := by
              refine Real.exp_le_exp.2 ?_
              have := mul_le_mul_of_nonneg_right hLκ (Real.log_natCast_nonneg p)
              linarith
          _ = Real.exp (κ / 2 * Real.log p) ^ L := Real.exp_nat_mul _ _
          _ ≤ ((d : ℝ) ^ 2) ^ L := by gcongr
          _ = _ := by ring
      exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h7
    exact_mod_cast h6
  · exact h.trans (Nat.le_self_pow hL.ne' d)

/-! ### Splitting off a prime -/

theorem split_spec {q p : ℕ} (hp : p ∈ q.primeFactors) :
    p ^ q.factorization p * (q / p ^ q.factorization p) = q ∧
    p.Coprime (q / p ^ q.factorization p) ∧
    q / p ∈ q.properDivisors ∧
    p ^ (q.factorization p - 1) ∣ q / p ∧ q / p ^ q.factorization p ∣ q / p := by
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hq0 := Nat.pos_of_ne_zero (Nat.mem_primeFactors.1 hp).2.2
  have hd := Nat.dvd_of_mem_primeFactors hp
  have e : p * (q / p) = q := Nat.mul_div_cancel' hd
  have hc := Nat.coprime_ordCompl hpr hq0.ne'
  refine ⟨Nat.ordProj_mul_ordCompl_eq_self q p, hc,
    Nat.mem_properDivisors.2 ⟨Nat.div_dvd_of_dvd hd, Nat.div_lt_self hq0 hpr.one_lt⟩, ?_, ?_⟩
  · refine Nat.dvd_of_mul_dvd_mul_left hpr.pos ?_
    rw [e, ← pow_succ', Nat.sub_add_cancel (fact_pos hp)]
    exact Nat.ordProj_dvd q p
  · exact hc.symm.dvd_of_dvd_mul_left (e.symm ▸ Nat.ordCompl_dvd q p)

theorem dvd_compl {q p p' : ℕ} (hp : p ∈ q.primeFactors) (hp' : p' ∈ q.primeFactors)
    (hne : p ≠ p') : p' ^ q.factorization p' ∣ q / p ^ q.factorization p :=
  Nat.dvd_ordCompl_of_dvd_not_dvd (Nat.ordProj_dvd q p') fun h => hne
    ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hp')).1
      ((Nat.prime_of_mem_primeFactors hp).dvd_of_dvd_pow h))

/-! ### The bound -/

variable {Γ : Type} [Group Γ] {q₀ N c s : ℕ} {K : ℕ → Subgroup Γ} {κ : ℝ}

/-- The exponent from which the deep argument applies. -/
def thr (c b s p : ℕ) : ℕ := 12 * (c.factorization p + b + s + 4)

open Classical in
/-- The local factor and the ignored weight at `p`. -/
def locM (c b s L P₀ : ℕ) (hL : 0 < L) (p n : ℕ) : ℕ × ℕ :=
  if thr c b s p ≤ n then (p ^ (n / 6 + 1), 1)
  else if ¬ p ∣ c ∧ P₀ ≤ p then (rootUp p L hL, 1)
  else (1, p ^ thr c b s p)

theorem le_locM (c b s L P₀ : ℕ) (hL : 0 < L) {p : ℕ} (hp : 0 < p) (n : ℕ) :
    p ^ n ≤ (locM c b s L P₀ hL p n).2 * (locM c b s L P₀ hL p n).1 ^ (6 + L * thr c b s p) := by
  unfold locM
  split_ifs with h1 h2
  · rw [one_mul, ← pow_mul]
    exact Nat.pow_le_pow_right hp (le_trans (by omega) (Nat.mul_le_mul_left _ (Nat.le_add_right 6 _)))
  · rw [one_mul]
    calc p ^ n ≤ (rootUp p L hL ^ L) ^ n := Nat.pow_le_pow_left (le_rootUp p L hL) n
      _ ≤ _ := by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero fun e => by
          have := le_rootUp p L hL; rw [e, zero_pow hL.ne'] at this; omega)
          ((Nat.mul_le_mul_left L (not_le.1 h1).le).trans (Nat.le_add_left _ _))
  · simpa using Nat.pow_le_pow_right hp (not_le.1 h1).le

theorem weight_le (c b s L P₀ : ℕ) (hL : 0 < L) (hc : 0 < c) (I : Finset ℕ)
    (hI : ∀ p ∈ I, p.Prime) (n : ℕ → ℕ) :
    ∏ p ∈ I, (locM c b s L P₀ hL p (n p)).2 ≤
      ∏ p ∈ (c.primeFactors ∪ range P₀).filter Nat.Prime, p ^ thr c b s p := by
  set S := (c.primeFactors ∪ range P₀).filter Nat.Prime
  have key : ∀ p ∈ I, (locM c b s L P₀ hL p (n p)).2 ≤ if p ∈ S then p ^ thr c b s p else 1 := by
    intro p hp
    have h1' : 1 ≤ if p ∈ S then p ^ thr c b s p else 1 := by
      split_ifs
      exacts [Nat.one_le_pow _ _ (hI p hp).pos, le_rfl]
    unfold locM
    by_cases h1 : thr c b s p ≤ n p
    · rw [if_pos h1]; exact h1'
    rw [if_neg h1]
    by_cases h2 : ¬ p ∣ c ∧ P₀ ≤ p
    · rw [if_pos h2]; exact h1'
    have h3 : p ∈ S := by
      refine mem_filter.2 ⟨?_, hI p hp⟩
      rw [mem_union, Nat.mem_primeFactors, mem_range]
      by_cases h : p ∣ c
      · exact Or.inl ⟨hI p hp, h, hc.ne'⟩
      · exact Or.inr (by omega)
    rw [if_neg h2, if_pos h3]
  calc _ ≤ _ := prod_le_prod key
    _ = ∏ p ∈ I.filter (· ∈ S), p ^ thr c b s p := (prod_filter _ _).symm
    _ ≤ _ := prod_le_prod_of_subset_of_one_le (fun p hp => (mem_filter.1 hp).2) fun p hp _ =>
        Nat.one_le_pow _ _ (mem_filter.1 hp).2.pos

theorem thr_le {c b s p : ℕ} (h : ¬ p ∣ c) : thr c b s p = thr 1 b s 1 := by
  simp [thr, Nat.factorization_eq_zero_of_not_dvd h]

/-- The exponents below which the hypotheses at large primes are needed. -/
def shalN (a b s : ℕ) : ℕ := thr 1 (b + a) s 1

/-- A more flexible form of `PerfTower'`.
* `comm`, `pow`, `root`, `gen` are the fields of `Shared.DeepTower`, with one depth `a`
  at every prime.
* `indep`: below depth `b + c_p` the factor at `p` is independent of the other primes.
* `shal`, `full`: at primes not dividing `c` and exponents below `shalN a b s`, the
  reduction is perfect with a normal `p`-subgroup `P` such that `Γ ⧸ P` is quasirandom
  (`ShalAt`, see `shalAt_of` and `quasiOn_of_central`), and the factor at `p` is fully
  independent of the other primes. The latter holds when the group is deep at the primes
  dividing `c`. -/
structure GenTower (q₀ : ℕ) (K : ℕ → Subgroup Γ) (N c s a b : ℕ) (κ : ℝ) : Prop where
  fam : KFam (moduli q₀) K N
  c_mem : c ∈ moduli q₀
  κ_pos : 0 < κ
  comm : ∀ p i j : ℕ, p.Prime → ¬ p ∣ q₀ → 1 ≤ i → 1 ≤ j →
    ⁅K (p ^ i), K (p ^ j)⁆ ≤ K (p ^ (i + j))
  pow : ∀ p j : ℕ, p.Prime → ¬ p ∣ q₀ → 1 ≤ j → ∀ g ∈ K (p ^ j), g ^ p ∈ K (p ^ (j + 1))
  root : ∀ p j : ℕ, p.Prime → ¬ p ∣ q₀ → a + c.factorization p ≤ j →
    ∀ h ∈ K (p ^ (j + 1)), ∃ g ∈ K (p ^ j), (g ^ p)⁻¹ * h ∈ K (p ^ (j + 2))
  gen : ∀ p i j n : ℕ, p.Prime → ¬ p ∣ q₀ → a + c.factorization p ≤ i →
    a + c.factorization p ≤ j → K (p ^ (i + j + s)) ≤ ⁅K (p ^ i), K (p ^ j)⁆ ⊔ K (p ^ n)
  indep : ∀ p n r : ℕ, p.Prime → ¬ p ∣ q₀ → r ∈ moduli q₀ → p.Coprime r →
    K (p ^ (b + c.factorization p)) ≤ K r ⊔ K (p ^ n)
  shal : ∀ p n : ℕ, p.Prime → ¬ p ∣ q₀ → ¬ p ∣ c → 1 ≤ n → n < shalN a b s →
    ShalAt (K (p ^ n)) p ((p : ℝ) ^ κ)
  full : ∀ p n r : ℕ, p.Prime → ¬ p ∣ q₀ → ¬ p ∣ c → n < shalN a b s → r ∈ moduli q₀ →
    p.Coprime r → ⊤ ≤ K r ⊔ K (p ^ n)

theorem at_gen {a b : ℕ} (T : GenTower q₀ K N c s a b κ) {p : ℕ} (hp : p.Prime)
    (hq : ¬ p ∣ q₀) : At K p (max 2 (a + c.factorization p)) s where
  prime := hp
  two := le_max_left _ _
  normal j := T.fam.normal _ (pow_mem_moduli hp hq j)
  anti i j h := T.fam.anti _ (pow_mem_moduli hp hq j) _ (pow_dvd_pow p h)
  comm i j := T.comm p i j hp hq
  pow j := T.pow p j hp hq
  root j hj := T.root p j hp hq (le_of_max_le_right hj)
  gen i j n hi hj := T.gen p i j n hp hq (le_of_max_le_right hi) (le_of_max_le_right hj)

/-- Quasirandomness of the quotient by `K` in complex form. -/
theorem quasiOn_of_quot {K : Subgroup Γ} [K.Normal] [K.FiniteIndex] {m : ℝ}
    (h : ∀ (G : Type) [Group G] [Fintype G] (π : Γ →* G), Presents (K : Set Γ) π →
      Quasirandom G m) : QuasiOn K m :=
  let Q := Expansion.quotBy K
  have hπ : Presents (K : Set Γ) Q.π := ⟨Q.surj, fun g => QuotientGroup.eq_one_iff g⟩
  quasiOn_of (G := Q.G) hπ (h Q.G Q.π hπ)

/-- Quasirandomness of `Γ ⧸ P` from quasirandomness of perfect central extensions, in the
form of `QuasiC` with `A = M.ker p`: the image of `A` in `Γ ⧸ P` is central of size at
most `B`. -/
theorem quasiOn_of_central {A P : Subgroup Γ} [P.Normal] [P.FiniteIndex] {B : ℕ} {m : ℝ}
    (hperf : commutator Γ ⊔ P = ⊤) (hc : ∀ g ∈ A, ∀ h, ⁅g, h⁆ ∈ P)
    (hB : P.relIndex A ≤ B)
    (hq : ∀ (G : Type) [Group G] [Fintype G] (π : Γ →* G) (N : Subgroup Γ),
      Function.Surjective π → commutator G = ⊤ → A ≤ N →
      (N.map π) ≤ Subgroup.center G → Nat.card (N.map π) ≤ B → Quasirandom G m) :
    QuasiOn P m := by
  intro M _ _ _ τ hP g hg
  have : (kerE τ).FiniteIndex := Subgroup.finiteIndex_of_le hP
  let Q := Expansion.quotBy (kerE τ)
  have hker : Q.π.ker = kerE τ := QuotientGroup.ker_mk' _
  refine quasiOn_of (G := Q.G) (N := kerE τ) (π := Q.π)
    ⟨Q.surj, fun g => QuotientGroup.eq_one_iff g⟩ (hq Q.G Q.π A Q.surj ?_ le_rfl ?_ ?_) M τ
    le_rfl g hg
  · have := congrArg (Subgroup.map Q.π) hperf
    rwa [Subgroup.map_sup, Subgroup.map_top_of_surjective _ Q.surj,
      (Subgroup.map_eq_bot_iff P).2 (hker ▸ hP), sup_bot_eq, commutator_def,
      Subgroup.map_commutator, Subgroup.map_top_of_surjective _ Q.surj] at this
  · rintro _ ⟨z, hz, rfl⟩
    refine Subgroup.mem_center_iff.2 fun x => ?_
    obtain ⟨h, rfl⟩ := Q.surj x
    have : ⁅z, h⁆ ∈ Q.π.ker := hker ▸ hP (hc z hz h)
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at this
    exact this.symm
  · rw [← Subgroup.relIndex_ker, hker]
    exact (Subgroup.relIndex_le_of_le_left hP
      (ne_zero_of_dvd_ne_zero Subgroup.index_ne_zero (Subgroup.relIndex_dvd_index_of_normal P A))).trans hB

/-- `ShalAt` at exponent `n` from data modulo `p` and the field `pow`. -/
theorem shalAt_of {p n : ℕ}
    (hpow' : ∀ j, 1 ≤ j → ∀ g ∈ K (p ^ j), g ^ p ∈ K (p ^ (j + 1)))
    (hanti : ∀ i j, i ≤ j → K (p ^ j) ≤ K (p ^ i)) {P : Subgroup Γ} {m : ℝ}
    (hperf : commutator Γ ⊔ K (p ^ n) = ⊤) (hP : P.Normal)
    (hpow : ∀ g ∈ P, ∃ k, g ^ p ^ k ∈ K (p ^ 1)) (hq : QuasiOn P m) :
    ShalAt (K (p ^ n)) p m := by
  refine ⟨hperf, P, hP, fun g hg => ?_, hq⟩
  obtain ⟨k, hk⟩ := hpow g hg
  have key : ∀ i, g ^ p ^ (k + i) ∈ K (p ^ (i + 1)) := fun i => by
    induction i with
    | zero => exact hk
    | succ i ih => rw [← add_assoc, pow_succ p (k + i), pow_mul]; exact hpow' _ (by omega) _ ih
  exact ⟨k + n, hanti _ _ n.le_succ (key n)⟩

/-- The local fan. -/
theorem loc_fan {a b L P₀ : ℕ} (T : GenTower q₀ K N c s a b κ) (hL : 0 < L)
    (hnum : ∀ p d : ℕ, P₀ ≤ p → 1 ≤ d → ((p : ℝ) ^ κ ≤ 2 * (d : ℝ) ^ 2 ∨ p ≤ d) → p ≤ d ^ L)
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Γ →* End ℂ V} {R : Subgroup Γ} {p n : ℕ} (hp : p.Prime) (hq : ¬ p ∣ q₀)
    (hn : 1 ≤ n) (hloc : Loc ρ K R p n)
    (hI : K (p ^ (b + c.factorization p)) ≤ R ⊔ K (p ^ n))
    (hI' : ¬ p ∣ c → n < shalN a b s → ⊤ ≤ R ⊔ K (p ^ n))
    {W : Submodule ℂ V} (hW : W ≠ ⊥) (hR : KeepsG ρ R W) :
    FanO ρ R W (locM c (b + a) s L P₀ hL p n).1 := by
  have A := at_gen T hp hq
  unfold locM
  split_ifs with h1 h2
  · unfold thr at h1
    exact fanO_of (hloc.deep A (a := n / 3 + 1) (t := n / 6) (by omega) (by omega) (by omega)
      ((A.anti _ _ (by omega)).trans hI) hW hR)
  · obtain ⟨hc, hP⟩ := h2
    rw [thr_le hc] at h1
    have := T.fam.fin _ (pow_mem_moduli hp hq n)
    exact hloc.shal A (hI' hc (not_le.1 h1)) (T.shal p n hp hq hc hn (not_le.1 h1))
      (fun d hd h => rootUp_le hL (hnum p d hP hd h)) hW hR
  · exact fanO_of (Fan.one hW)

/-- The multiplicity bound in the flexible form. -/
theorem GenTower.mult {a b : ℕ} (T : GenTower q₀ K N c s a b κ) :
    ∃ δ : ℝ, 0 < δ ∧ KMult (moduli q₀) K δ := by
  obtain ⟨L, P₀, hL, hnum⟩ := exists_num T.κ_pos
  set E := 6 + L * thr 1 (b + a) s 1 with hE
  set B := ∏ p ∈ (c.primeFactors ∪ range P₀).filter Nat.Prime, p ^ thr c (b + a) s p with hB
  refine ⟨1 / (2 * E), by positivity, max (B ^ 2) 1, fun q hq hqB G _ _ π hπ F hF0 hnew hinv => ?_⟩
  have hq0 : 0 < q := hq.1
  let ρ : Γ →* End ℂ (cplx F) := (cact hinv).comp π
  let R : ℕ → Subgroup Γ := fun p => K (q / p ^ q.factorization p)
  have hmem : ∀ r, r ∣ q → r ∈ moduli q₀ := fun r hr => mem_moduli_of_dvd hq hr
  have hkill : K q ≤ kerE ρ := fun g hg => mem_kerE.2 (by
    change cact hinv (π g) = 1; rw [(hπ.2 g).2 hg, map_one])
  have hloc : ∀ p ∈ q.primeFactors, Loc ρ K (R p) p (q.factorization p) := fun p hp => by
    obtain ⟨e, hc, hd, h1, h2⟩ := split_spec hp
    have hqd := hmem _ (Nat.mem_properDivisors.1 hd).1
    refine ⟨T.fam.normal _ (hmem _ (Nat.ordCompl_dvd q p)), fun g hg => hkill ?_, fun w hw => ?_⟩
    · have := T.fam.crt _ (hmem _ (Nat.ordProj_dvd q p)) _ (hmem _ (Nat.ordCompl_dvd q p))
        (hc.pow_left _) ⟨hg.2, hg.1⟩
      rwa [e] at this
    · have := (T.fam.normal _ hqd).map π hπ.1
      refine eq_zero_of_fixed hinv (N := (K (q / p)).map π) (fun f hf x => (hnew f hf).2 _ hd x) w ?_
      rintro _ ⟨g, hg, rfl⟩
      exact hw g ⟨T.fam.anti _ hqd _ h2 hg, T.fam.anti _ hqd _ h1 hg⟩
  have hprod := prod_le_finrank' ρ q.primeFactors R
    (fun p => (locM c (b + a) s L P₀ hL p (q.factorization p)).1)
    (fun p hp p' hp' hne g hg h hh => commute_act (mem_kerE.1 (hkill (T.fam.mem_of_ppow hq
      fun r hr => by
        have := T.fam.normal _ (hmem _ (Nat.ordProj_dvd q r))
        by_cases e : p = r
        · subst e
          exact Subgroup.commutator_le_right ⊤ _
            (Subgroup.commutator_mem_commutator (Subgroup.mem_top g)
              (T.fam.anti _ (hmem _ (Nat.ordCompl_dvd q p')) _ (dvd_compl hp' hp hne.symm) hh))
        · exact Subgroup.commutator_le_left _ ⊤
            (Subgroup.commutator_mem_commutator
              (T.fam.anti _ (hmem _ (Nat.ordCompl_dvd q p)) _ (dvd_compl hp hr e) hg)
              (Subgroup.mem_top h))))))
    (fun p hp W hW hR => by
      obtain ⟨hpr, hpq⟩ := prime_of_mem_pf hq hp
      exact loc_fan T hL hnum hpr hpq (fact_pos hp) (hloc p hp)
        (T.indep p _ _ hpr hpq (hmem _ (Nat.ordCompl_dvd q p)) (split_spec hp).2.1)
        (fun hc hn => T.full p _ _ hpr hpq hc hn (hmem _ (Nat.ordCompl_dvd q p))
          (split_spec hp).2.1) hW hR)
    ⊤ (have := Submodule.nontrivial_iff_ne_bot.2 (cplx_ne_bot hF0); top_ne_bot)
    fun _ _ _ _ _ _ => trivial
  rw [finrank_top] at hprod
  have hpr : ∀ p ∈ q.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hmain : q ≤ B * finrank ℝ F ^ E := by
    calc q = ∏ p ∈ q.primeFactors, p ^ q.factorization p :=
          (Nat.prod_factorization_pow_eq_self hq0.ne').symm
      _ ≤ ∏ p ∈ q.primeFactors, (locM c (b + a) s L P₀ hL p (q.factorization p)).2 *
            (locM c (b + a) s L P₀ hL p (q.factorization p)).1 ^ E := prod_le_prod fun p hp => ?_
      _ = _ := prod_mul_distrib
      _ ≤ _ := by
        rw [prod_pow]
        exact Nat.mul_le_mul (weight_le c (b + a) s L P₀ hL T.c_mem.1 _ hpr _)
          (Nat.pow_le_pow_left (hprod.trans (finrank_cplx_le F)) _)
    by_cases h1 : thr c (b + a) s p ≤ q.factorization p
    · simp only [locM, if_pos h1, one_mul, ← pow_mul]
      exact Nat.pow_le_pow_right (hpr p hp).pos
        (le_trans (by omega) (Nat.mul_le_mul_left _ (Nat.le_add_right 6 _)))
    · by_cases hc : p ∣ c
      · simp only [locM, if_neg h1, hc, not_true_eq_false, false_and, if_false, one_pow, mul_one]
        exact Nat.pow_le_pow_right (hpr p hp).pos (not_le.1 h1).le
      · have := le_locM c (b + a) s L P₀ hL (hpr p hp).pos (q.factorization p)
        rwa [thr_le hc] at this
  have hsq : q ≤ finrank ℝ F ^ (2 * E) := by
    have h3 : B ^ 2 ≤ q := le_of_max_le_left hqB
    refine Nat.le_of_mul_le_mul_left ?_ hq0
    calc q * q ≤ (B * finrank ℝ F ^ E) * (B * finrank ℝ F ^ E) := Nat.mul_le_mul hmain hmain
      _ = B ^ 2 * finrank ℝ F ^ (2 * E) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h3
  have hF1 : 0 < finrank ℝ F := Submodule.one_le_finrank_iff.2 hF0
  rw [rpow_exp hq0, ← Real.exp_log (Nat.cast_pos.2 hF1), Real.exp_le_exp, one_div,
    inv_mul_le_iff₀ (by positivity)]
  have := Real.log_le_log (Nat.cast_pos.2 hq0) (Nat.cast_le (α := ℝ).2 hsq)
  rwa [Nat.cast_pow, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at this

/-- `PerfTower'` is a special case of `GenTower`. -/
theorem PerfTower'.toGen {b : ℕ} (T : PerfTower' q₀ K N c s κ)
    (hind : ∀ p n r : ℕ, p.Prime → ¬ p ∣ q₀ → r ∈ moduli q₀ → p.Coprime r →
      K (p ^ dep c b p) ≤ K r ⊔ K (p ^ n)) : GenTower q₀ K N c s 2 b κ where
  fam := T.fam
  c_mem := T.c_mem
  κ_pos := T.κ_pos
  comm := T.comm
  pow := T.pow
  root := T.root
  gen := T.gen
  indep p n r hp hq hr hc := ((at_of T.toPerfTower hp hq).anti _ _ (by
    unfold dep; split_ifs <;> omega)).trans (hind p n r hp hq hr hc)
  shal p n hp hq hc _ _ := by
    have h1 : p ∈ moduli q₀ := by simpa using pow_mem_moduli hp hq 1
    have := T.fam.fin _ h1
    have := T.fam.normal _ h1
    have A := at_of T.toPerfTower hp hq
    exact shalAt_of A.pow A.anti (T.perfect p n hp hq hc) (A.normal 1) (fun g hg => ⟨0, by simpa using hg⟩)
      (by rw [pow_one]; exact quasiOn_of_quot (T.quasi p hp hq hc))
  full p n r hp hq hc _ hr hcr := by
    have := hind p n r hp hq hr hcr
    rwa [dep, if_neg hc, pow_zero, T.top] at this

/-- **The multiplicity bound** for perfect congruence towers with independent primes. -/
theorem perfMult : PerfMultC' := fun _ _ _ _ _ _ _ _ T =>
  let ⟨_, hind⟩ := T.indep
  (PerfTower'.toGen T hind).mult

end

end ProductTheory.Ret
