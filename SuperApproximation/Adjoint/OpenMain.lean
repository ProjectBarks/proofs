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

public import SuperApproximation.Adjoint.Open
public import SuperApproximation.Adjoint.Indep

/-!
# Uniform openness of the closure of the adjoint model
-/

@[expose] public section

set_option linter.all false

namespace Calculus.Ad

open Finset Matrix
open SuperApproximation (gen InSInt)
open Shared (QMat QVec PMat toP IntM IntV LieModel Model pexp plog DvdS moduli pow_mem_moduli)
open Expansion (mker_fin mker_normal mker_anti)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

variable {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} (M : Model q₀ d Ω)

/-- Elements of depth `n s` at every `s ∈ I`. -/
def kerOn (I : Finset ℕ) (n : ℕ → ℕ) : Subgroup (gen Ω) := ⨅ s ∈ I, M.ker (s ^ n s)

variable {M} {I : Finset ℕ} {n : ℕ → ℕ} {g : gen Ω}

theorem mem_kerOn : g ∈ kerOn M I n ↔ ∀ s ∈ I, g ∈ M.ker (s ^ n s) := by simp only [kerOn, Subgroup.mem_iInf]

theorem dpG_of_kerOn (hI : ∀ s ∈ I, s.Prime ∧ ¬ s ∣ q₀) (hg : g ∈ kerOn M I n) {s : ℕ}
    [Fact s.Prime] (hs : s ∈ I) : DpG s M (n s) g :=
  (mem_ker_iff (hI s hs).2 _).1 (mem_kerOn.1 hg s hs)

theorem mem_kerOn_of (hI : ∀ s ∈ I, s.Prime ∧ ¬ s ∣ q₀)
    (h : ∀ s ∈ I, ∀ [Fact s.Prime], DpG s M (n s) g) : g ∈ kerOn M I n :=
  mem_kerOn.2 fun s hs => have : Fact s.Prime := ⟨(hI s hs).1⟩
    (mem_ker_iff (hI s hs).2 _).2 (h s hs)

/-- Raising a deep element to a multiple of `s^k`. -/
theorem dpG_pow_of_dvd {s : ℕ} [Fact s.Prime] (hg : DpG s M 16 g) {k u : ℕ} (hu : s ^ k ∣ u) :
    DpG s M k (g ^ u) := by
  obtain ⟨w, rfl⟩ := hu
  refine (dpG_of_lgP (b := k + 16) (by omega) (hg.two.pow (by omega) _) ?_).mono (by omega)
  rw [lgP_pow hg.two]
  exact dp_nat_pow_smul k w (dp_lgP (by omega) hg)

theorem dvd_rad_pow {s : ℕ} (hs : s ∈ I) (k : ℕ) : s ^ k ∣ (∏ t ∈ I, t ^ 1) ^ k :=
  pow_dvd_pow_of_dvd ((dvd_pow_self s one_ne_zero).trans (dvd_prod_of_mem (fun t => t ^ 1) hs)) k

theorem fact_le_self (q s : ℕ) : q.factorization s ≤ q := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  · exact (Nat.factorization_lt s hq.ne').le

theorem le_fact_of_dvd {s k c : ℕ} (hs : s.Prime) (hc : c ≠ 0) (h : s ^ k ∣ c) :
    k ≤ c.factorization s := (hs.pow_dvd_iff_le_factorization hc).1 h

/-- `Steps` with a larger starting depth. -/
theorem Steps.mono {p : ℕ} [Fact p.Prime] {K : Subgroup (gen Ω)} {a a' ℓ : ℕ}
    (h : Steps p M K a ℓ) (ha : a ≤ a') : Steps p M K a' ℓ := fun b hb => h b (ha.trans hb)

theorem dv_of_dvdS {p a : ℕ} [Fact p.Prime] (hq : ¬ p ∣ q₀) {x : QVec M.𝔤.D} (hx : IntV x)
    (h : ∀ i, DvdS q₀ (p ^ a) (x i)) : Dv a (vp p x) := fun i =>
  (dvdS_iff_ds hq (Shared.sint_of_den (hx i)) a).1 (h i)

/-- The small primes. -/
theorem exists_small (S : Finset ℕ) (hS : ∀ s ∈ S, s.Prime ∧ ¬ s ∣ q₀) :
    ∃ ℓ : ℕ → ℕ, ∀ s ∈ S, ∀ [Fact s.Prime], ∀ u : ℕ, u.Coprime s → ∀ K : Subgroup (gen Ω),
      (∀ g ∈ M.ker (∏ t ∈ S, t ^ 16), g ^ u ∈ K) → Steps s M K (16 + 2 * ℓ s) (ℓ s) := by
  have hm := prod_mem_moduli S (fun _ => 16) hS
  have : ∀ s, ∃ ℓ : ℕ, s ∈ S → ∀ [Fact s.Prime], ∀ u : ℕ, u.Coprime s →
      ∀ K : Subgroup (gen Ω), (∀ g ∈ M.ker (∏ t ∈ S, t ^ 16), g ^ u ∈ K) →
        Steps s M K (16 + 2 * ℓ) ℓ := fun s => by
    by_cases hs : s ∈ S
    · have : Fact s.Prime := ⟨(hS s hs).1⟩
      obtain ⟨ℓ, hℓ⟩ := exists_steps_small (M := M) (hS s hs).2 (mker_normal M hm) (mker_fin M hm)
        fun g hg => mem_ker_of_dvd hm (dvd_prod_of_mem (fun t => t ^ 16) hs) hg (hS s hs).2
      exact ⟨ℓ, fun _ _ => hℓ⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose ℓ hℓ using this
  exact ⟨ℓ, hℓ⟩

/-- Moving an element into the kernel at the other large primes. -/
theorem exists_crt_lift {p₀ : ℕ} (hSt : Shared.Strong M p₀) {p : ℕ} [hp : Fact p.Prime]
    (hq : ¬ p ∣ q₀) (hp₀ : p₀ < p) (hI : ∀ s ∈ I, s.Prime ∧ ¬ s ∣ q₀ ∧ p₀ < s ∧ s ≠ p)
    (j : ℕ) (g : gen Ω) (hg : DpG p M j g) :
    ∃ g' ∈ kerOn M I n, DpG p M j g' ∧ DpG p M (j + 1 : ℕ) (g'⁻¹ * g) := by
  have hI' : ∀ s ∈ I, s.Prime ∧ ¬ s ∣ q₀ := fun s hs => ⟨(hI s hs).1, (hI s hs).2.1⟩
  have hA := pow_mem_moduli hp.out hq (j + 1)
  have hB := prod_mem_moduli I (fun s => n s + 1) hI'
  have hco : (p ^ (j + 1)).Coprime (∏ s ∈ I, s ^ (n s + 1)) :=
    (coprime_prod_primes hp.out fun s hs => ⟨(hI s hs).1, (hI s hs).2.2.2⟩).symm.pow_left _
  have htop := hSt.crt _ hA _ hB hco fun s hs => by
    rw [Nat.primeFactors_mul hA.1.ne' hB.1.ne', Nat.primeFactors_prime_pow (by omega) hp.out,
      mem_union, mem_singleton] at hs
    rcases hs with rfl | hs
    · exact hp₀
    · obtain ⟨t, ht, hst⟩ := (Prime.dvd_finsetProd_iff (Nat.prime_of_mem_primeFactors hs).prime
        _).1 (Nat.dvd_of_mem_primeFactors hs)
      rw [(Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hs) (hI t ht).1).1
        ((Nat.prime_of_mem_primeFactors hs).dvd_of_dvd_pow hst)]
      exact (hI t ht).2.2.1
  have := mker_normal M hA
  obtain ⟨g', hg', k, hk, rfl⟩ := Subgroup.mem_sup_of_normal_right.1
    (show g ∈ M.ker (∏ s ∈ I, s ^ (n s + 1)) ⊔ M.ker (p ^ (j + 1)) by
      rw [sup_comm, htop]; trivial)
  have hk' := (mem_ker_iff hq _).1 hk
  refine ⟨g', mem_kerOn.2 fun s hs => mker_anti M hB
    ((pow_dvd_pow s (Nat.le_succ _)).trans (dvd_prod_of_mem (fun s => s ^ (n s + 1)) hs)) hg',
    ?_, by rwa [inv_mul_cancel_left]⟩
  have := hg.mul (by omega) ((hk'.mono (b := j) (by omega)).inv hq)
  rwa [mul_inv_cancel_right] at this

end

end Calculus.Ad

namespace Calculus

open Finset Calculus.Ad
open Shared (moduli pow_mem_moduli)
open Expansion (mker_fin mker_normal)

/-- **Openness of the closure.** -/
theorem openness (hStC : Shared.StrongC) (hLC : Shared.LayersC) : Shared.OpenC := by
  intro q₀ d Ω M
  obtain ⟨p₀, hSt⟩ := hStC q₀ d Ω M
  obtain ⟨p₁, hL⟩ := hLC q₀ d Ω M
  obtain ⟨N, hN, hun⟩ := exists_den_un M.𝔤
  obtain ⟨p₂, hInd⟩ := exists_indep_cover (M := M) hStC hLC
  set B₀ := max (max p₀ p₁) (max N p₂)
  set S₀ := smallP q₀ B₀
  have hm₀ := prod_mem_moduli S₀ (fun _ => 16) smallP_spec
  set H₀ := M.ker (∏ t ∈ S₀, t ^ 16)
  have : H₀.Normal := mker_normal M hm₀
  have : H₀.FiniteIndex := mker_fin M hm₀
  set B := max B₀ H₀.index
  set S := smallP q₀ B
  have hS : ∀ s ∈ S, s.Prime ∧ ¬ s ∣ q₀ := smallP_spec
  have hm := prod_mem_moduli S (fun _ => 16) hS
  set H := M.ker (∏ t ∈ S, t ^ 16)
  have : H.Normal := mker_normal M hm
  have : H.FiniteIndex := mker_fin M hm
  have hH : ∀ s ∈ S, ∀ [Fact s.Prime], ∀ g ∈ H, DpG s M 16 g := fun s hs _ g hg =>
    mem_ker_of_dvd hm (dvd_prod_of_mem (fun t => t ^ 16) hs) hg (hS s hs).2
  obtain ⟨ℓ, hℓ⟩ := exists_small (M := M) S hS
  have hC1 := prod_mem_moduli S (fun s => 2 * ℓ s) hS
  set c := ∏ s ∈ S, s ^ (2 * ℓ s)
  have hc : c ≠ 0 := hC1.1.ne'
  refine ⟨c, Nat.pos_of_ne_zero hc, fun q hq x hx hxd => ?_⟩
  set n : ℕ → ℕ := fun s => q.factorization s
  set a : ℕ → ℕ := fun s => 16 + c.factorization s
  have hP : ∀ s ∈ q.primeFactors, s.Prime ∧ ¬ s ∣ q₀ := fun s hs =>
    ⟨Nat.prime_of_mem_primeFactors hs, not_dvd_of_mem hq (Nat.prime_of_mem_primeFactors hs)
      (Nat.dvd_of_mem_primeFactors hs)⟩
  set J := q.primeFactors.filter (· ∈ S)
  set L := q.primeFactors.filter (· ∉ S)
  have hJ : ∀ s ∈ J, s.Prime ∧ ¬ s ∣ q₀ := fun s hs => hP s (mem_filter.1 hs).1
  have hLp : ∀ s ∈ L, s.Prime ∧ ¬ s ∣ q₀ := fun s hs => hP s (mem_filter.1 hs).1
  have hLB : ∀ s ∈ L, B < s := fun s hs => by
    by_contra h; exact (mem_filter.1 hs).2 (mem_smallP.2 ⟨not_lt.1 h, hLp s hs⟩)
  set m : ℕ → ℕ := fun s => max (n s) (a s)
  have hm' : ∀ s, m s ≤ q + c + 16 := fun s =>
    max_le ((fact_le_self q s).trans (by omega)) (by have := fact_le_self c s; simp only [a]; omega)
  have hma : ∀ s, ∀ [Fact s.Prime], ∀ g, DpG s M (m s) g → DpG s M (a s) g := fun s _ g h =>
    h.mono (by exact_mod_cast le_max_right _ _)
  have hmn : ∀ s, ∀ [Fact s.Prime], ∀ g, DpG s M (m s) g → DpG s M (n s) g := fun s _ g h =>
    h.mono (by exact_mod_cast le_max_left _ _)
  -- small primes
  obtain ⟨g, -, hgJ⟩ := assemble (M := M) (H := ⊤) (x := x) (n := n) (m := m)
    (fun _ => le_max_left _ _) J hJ 1 (fun _ _ _ => DpG.one _) fun p hp _ g₀ hg₀ => by
    have hpS := (mem_filter.1 hp).2
    have hI : ∀ s ∈ J.erase p, s.Prime ∧ ¬ s ∣ q₀ := fun s hs => hJ s (mem_of_mem_erase hs)
    have ha : 16 + 2 * ℓ p ≤ a p := Nat.add_le_add_left (le_fact_of_dvd (hJ p hp).1 hc
      (dvd_prod_of_mem (fun s => s ^ (2 * ℓ s)) hpS)) _
    have hst := hℓ p hpS ((∏ t ∈ J.erase p, t ^ 1) ^ (q + c + 16))
      ((coprime_prod_primes (hJ p hp).1 fun s hs => ⟨(hI s hs).1, ne_of_mem_erase hs⟩).pow_left _)
      (kerOn M (J.erase p) m) fun g hg => mem_kerOn_of hI fun s hs _ =>
        dpG_pow_of_dvd (hH s (mem_filter.1 (mem_of_mem_erase hs)).2 g hg)
          ((pow_dvd_pow s (hm' s)).trans (dvd_rad_pow hs _))
    obtain ⟨h, hh, hnear⟩ := near_of_steps (hJ p hp).2 (hst.mono ha) ha
      (dv_of_dvdS (hJ p hp).2 hx (hxd p (mem_filter.1 hp).1)) (hma p g₀ hg₀) (n p)
    exact ⟨h, trivial, fun {_} => hnear, fun s hs hne _ =>
      dpG_of_kerOn hI hh (mem_erase.2 ⟨hne, hs⟩)⟩
  -- large primes
  have hB : ∀ s ∈ L, (p₀ < s ∧ p₁ < s) ∧ N < s ∧ p₂ < s := fun s hs => by
    simpa only [B₀, max_lt_iff] using (max_lt_iff.1 (hLB s hs)).1
  obtain ⟨g', -, hgL⟩ := assemble (M := M) (H := ⊤) (x := x) (n := n) (m := m)
    (fun _ => le_max_left _ _) L hLp 1 (fun _ _ _ => DpG.one _) fun p hp _ g₀ hg₀ => by
    obtain ⟨⟨hp₀, hp₁⟩, hpN, -⟩ := hB p hp
    have hpN : N.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd fun h =>
      absurd (Nat.le_of_dvd hN h) (not_le.2 hpN)
    have hI : ∀ s ∈ L.erase p, s.Prime ∧ ¬ s ∣ q₀ := fun s hs => hLp s (mem_of_mem_erase hs)
    have ha : 16 + 2 * (1 : ℕ).factorization p ≤ a p := by simp [a]
    have hst := steps_large (hLp p hp).2 (hL p (hLp p hp).1 (hLp p hp).2 hp₁).1
      (fun i x hx => by simpa [hpN] using hun p i x hx) one_ne_zero
      (K := kerOn M (L.erase p) m) (R := kerOn M (L.erase p) m) (fun g hg => pow_mem hg _)
      (exists_crt_lift (n := m) hSt (hLp p hp).2 hp₀ fun s hs =>
        ⟨(hI s hs).1, (hI s hs).2, (hB s (mem_of_mem_erase hs)).1.1, ne_of_mem_erase hs⟩)
    obtain ⟨h, hh, hnear⟩ := near_of_steps (hLp p hp).2 (hst.mono ha) ha
      (dv_of_dvdS (hLp p hp).2 hx (hxd p (mem_filter.1 hp).1)) (hma p g₀ hg₀) (n p)
    exact ⟨h, trivial, fun {_} => hnear, fun s hs hne _ =>
      dpG_of_kerOn hI hh (mem_erase.2 ⟨hne, hs⟩)⟩
  -- gluing
  have hB₀ : ∀ s, B₀ < s → (p₀ < s ∧ p₁ < s) ∧ N < s ∧ p₂ < s := fun s hs => by
    simpa only [B₀, max_lt_iff] using hs
  have hF : Big q₀ p₂ (S \ S₀) := fun s hs => by
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hs
    exact ⟨(hS s h1).1, (hS s h1).2, (hB₀ s (not_le.1 fun h => h2 (mem_smallP.2 ⟨h, hS s h1⟩))).2.2⟩
  obtain ⟨k, hk, hkg⟩ := hInd H₀ (S \ S₀) L 16 hF
    (fun s hs => ⟨(hLp s hs).1, (hLp s hs).2, (hB s hs).2.2⟩)
    (disjoint_left.2 fun s hs hsL => (mem_filter.1 hsL).2 (mem_sdiff.1 hs).1)
    (fun s hs => (max_lt_iff.1 (hLB s hs)).2) q q (g⁻¹ * g')
  refine ⟨g * k, fun p hpq hpd => ?_⟩
  have hp : p ∈ q.primeFactors := Nat.mem_primeFactors.2 ⟨hpq.out, hpd, hq.1.ne'⟩
  rw [deep_iff, ← tp_eq, ← tp_eq, ← adq_vp, ← gP_apply]
  by_cases hS' : p ∈ S
  · have := mker_normal M (big_moduli hF 16)
    have hkp : k ∈ M.ker (p ^ (16 + q)) := der_le_ker hpq.out (hP p hp).2 (by
      by_cases h0 : p ∈ S₀
      · exact (Subgroup.commutator_le_left _ _).trans
          (Expansion.mker_anti M hm₀ (dvd_prod_of_mem (fun t => t ^ 16) h0))
      · exact (Subgroup.commutator_le_right _ _).trans
          (Expansion.mker_anti M (big_moduli hF 16)
            (dvd_prod_of_mem (fun t => t ^ 16) (mem_sdiff.2 ⟨hS', h0⟩)))) q hk
    exact Near.mul (hP p hp).2 (hgJ p (mem_filter.2 ⟨hp, hS'⟩))
      (((mem_ker_iff (hP p hp).2 _).1 hkp).mono (by have := fact_le_self q p; omega))
  · have hpL : p ∈ L := mem_filter.2 ⟨hp, hS'⟩
    simp only [Subgroup.mem_iInf] at hkg
    have := inv_mem (hkg p hpL)
    rw [show (k⁻¹ * (g⁻¹ * g'))⁻¹ = g'⁻¹ * (g * k) by group] at this
    have := Near.mul (hP p hp).2 (hgL p hpL) (((mem_ker_iff (hP p hp).2 _).1 this).mono
      (b := n p) (by exact_mod_cast fact_le_self q p))
    rwa [mul_inv_cancel_left] at this

end Calculus
