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

public import SuperApproximation.Shared.Kernels

/-!
# Divisors built prime by prime, and families of kernels
-/

@[expose] public section

set_option linter.all false

namespace Shared

open Finset
open scoped commutatorElement

noncomputable section

/-- `∏_{p ∣ q} p ^ f (v_p q)`. -/
def ppow (q : ℕ) (f : ℕ → ℕ) : ℕ := ∏ p ∈ q.primeFactors, p ^ f (q.factorization p)

theorem ppow_ne_zero (q : ℕ) (f : ℕ → ℕ) : ppow q f ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero

theorem ppow_pos (q : ℕ) (f : ℕ → ℕ) : 0 < ppow q f := Nat.pos_of_ne_zero (ppow_ne_zero q f)

theorem fact_ppow (q : ℕ) (f : ℕ → ℕ) (p : ℕ) :
    (ppow q f).factorization p = if p ∈ q.primeFactors then f (q.factorization p) else 0 := by
  unfold ppow
  rw [Nat.factorization_prod_apply fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero]
  split_ifs with h
  · rw [Finset.sum_eq_single p]
    · exact Nat.factorization_pow_self (Nat.prime_of_mem_primeFactors h)
    · intro r hr hne
      rw [Nat.factorization_pow, (Nat.prime_of_mem_primeFactors hr).factorization]
      simp [hne]
    · exact fun h' => absurd h h'
  · refine Finset.sum_eq_zero fun r hr => ?_
    rw [Nat.factorization_pow, (Nat.prime_of_mem_primeFactors hr).factorization]
    have : r ≠ p := fun e => h (e ▸ hr)
    simp [this]

theorem mem_pf_ppow {q p : ℕ} {f : ℕ → ℕ} :
    p ∈ (ppow q f).primeFactors ↔ p ∈ q.primeFactors ∧ f (q.factorization p) ≠ 0 := by
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, fact_ppow]
  split_ifs with h <;> simp [h]

theorem ppow_mul (q : ℕ) (f g : ℕ → ℕ) : ppow q f * ppow q g = ppow q fun m => f m + g m := by
  simp [ppow, pow_add, Finset.prod_mul_distrib]

theorem ppow_pow (q : ℕ) (f : ℕ → ℕ) (k : ℕ) : ppow q f ^ k = ppow q fun m => f m * k := by
  simp [ppow, pow_mul, Finset.prod_pow]

theorem ppow_le {q : ℕ} {f g : ℕ → ℕ} (h : ∀ p ∈ q.primeFactors,
    f (q.factorization p) ≤ g (q.factorization p)) : ppow q f ≤ ppow q g :=
  Finset.prod_le_prod fun p hp =>
    Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos (h p hp)

theorem ppow_dvd {q : ℕ} {f g : ℕ → ℕ} (h : ∀ p ∈ q.primeFactors,
    f (q.factorization p) ≤ g (q.factorization p)) : ppow q f ∣ ppow q g :=
  Finset.prod_dvd_prod_of_dvd _ _ fun p hp => pow_dvd_pow p (h p hp)

theorem ppow_id {q : ℕ} (hq : q ≠ 0) : ppow q id = q := Nat.prod_factorization_pow_eq_self hq

theorem ppow_zero (q : ℕ) : ppow q (fun _ => 0) = 1 := by simp [ppow]

theorem ppow_congr {q : ℕ} {f g : ℕ → ℕ} (h : ∀ m, f m = g m) : ppow q f = ppow q g := by
  rw [funext h]

theorem fact_pos {q p : ℕ} (hp : p ∈ q.primeFactors) : 0 < q.factorization p :=
  Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hp)

/-- The part of `q` supported on primes with exponent in `P`. -/
def part (q : ℕ) (P : ℕ → Prop) [DecidablePred P] : ℕ := ppow q fun m => if P m then m else 0

section Part

variable {q : ℕ} {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]

theorem part_mul_part (hq : q ≠ 0) : part q P * part q (fun m => ¬ P m) = q := by
  unfold part
  rw [ppow_mul, ppow_congr (g := id) fun m => by by_cases h : P m <;> simp [h], ppow_id hq]

theorem part_add (h : ∀ m, ¬ (P m ∧ Q m)) :
    part q P * part q Q = part q fun m => P m ∨ Q m := by
  unfold part
  rw [ppow_mul]
  refine ppow_congr fun m => ?_
  have := h m
  by_cases h1 : P m <;> by_cases h2 : Q m <;> simp_all

theorem part_congr (h : ∀ m, P m ↔ Q m) : part q P = part q Q :=
  ppow_congr fun m => by simp [h m]

theorem part_dvd (hq : q ≠ 0) : part q P ∣ q := ⟨_, (part_mul_part hq).symm⟩

theorem mem_pf_part {p : ℕ} :
    p ∈ (part q P).primeFactors ↔ p ∈ q.primeFactors ∧ P (q.factorization p) := by
  unfold part
  rw [mem_pf_ppow]
  refine and_congr_right fun hp => ?_
  have := (fact_pos hp).ne'
  split_ifs <;> simp_all

theorem fact_part {p : ℕ} (hp : p ∈ (part q P).primeFactors) :
    (part q P).factorization p = q.factorization p := by
  obtain ⟨h1, h2⟩ := mem_pf_part.1 hp
  unfold part
  rw [fact_ppow, ite_eq_left h1, ite_eq_left h2]

theorem coprime_part (h : ∀ m, ¬ (P m ∧ Q m)) : (part q P).Coprime (part q Q) := by
  refine Nat.coprime_of_dvd fun p hp h1 h2 => ?_
  have a1 := (mem_pf_part.1 (Nat.mem_primeFactors.2 ⟨hp, h1, ppow_ne_zero _ _⟩)).2
  have a2 := (mem_pf_part.1 (Nat.mem_primeFactors.2 ⟨hp, h2, ppow_ne_zero _ _⟩)).2
  exact h _ ⟨a1, a2⟩

theorem exact_part (hq : q ≠ 0) : ExactDvd (part q P) q := by
  refine ⟨part_dvd hq, ?_⟩
  have : q / part q P = part q fun m => ¬ P m :=
    Nat.div_eq_of_eq_mul_right (ppow_pos _ _) (part_mul_part hq).symm
  rw [this]
  exact coprime_part fun m h => h.2 h.1

end Part

/-! ### Families of kernels -/

namespace KFam

variable {Γ : Type} [Group Γ] {F : Set ℕ} {K : ℕ → Subgroup Γ} {M : ℕ} (hF : KFam F K M)
include hF

theorem mem_of_dvd {q r : ℕ} (hq : q ∈ F) (h : r ∣ q) : r ∈ F := hF.dvd_mem q hq r h

theorem index_le {q : ℕ} (hq : q ∈ F) : ((K q).index : ℝ) ≤ (q : ℝ) ^ M := by
  exact_mod_cast hF.size q hq

theorem ker_mul {a b : ℕ} (h : a * b ∈ F) (hc : a.Coprime b) : K a ⊓ K b ≤ K (a * b) :=
  hF.crt a (hF.mem_of_dvd h (dvd_mul_right a b)) b (hF.mem_of_dvd h (dvd_mul_left b a)) hc

theorem index_mul_le {a b : ℕ} (h : a * b ∈ F) (hc : a.Coprime b) :
    ((K (a * b)).index : ℝ) ≤ (K a).index * (K b).index := by
  have := hF.fin a (hF.mem_of_dvd h (dvd_mul_right a b))
  have := hF.fin b (hF.mem_of_dvd h (dvd_mul_left b a))
  exact index_le_mul (hF.ker_mul h hc)

/-- Membership in `K q` is tested at the prime powers dividing `q`. -/
theorem mem_of_ppow {q : ℕ} (hq : q ∈ F) {g : Γ}
    (h : ∀ p ∈ q.primeFactors, g ∈ K (p ^ q.factorization p)) : g ∈ K q := by
  have key : ∀ S : Finset ℕ, S ⊆ q.primeFactors → g ∈ K (∏ p ∈ S, p ^ q.factorization p) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      have h1 : 1 ∈ F := hF.mem_of_dvd hq (one_dvd q)
      have : (K 1).index = 1 := by
        have := hF.fin 1 h1
        have h2 := hF.size 1 h1
        have h3 := Subgroup.index_pos (H := K 1)
        rw [one_pow] at h2; omega
      rw [prod_empty, Subgroup.index_eq_one.1 this]; trivial
    | insert p S hp ih =>
      intro hS
      rw [prod_insert hp]
      have hd : p ^ q.factorization p * ∏ p ∈ S, p ^ q.factorization p ∣ q := by
        rw [← prod_insert (f := fun p => p ^ q.factorization p) hp]
        conv_rhs => rw [← ppow_id (hF.pos q hq).ne']
        exact Finset.prod_dvd_prod_of_subset _ _ _ hS
      refine hF.ker_mul (hF.mem_of_dvd hq hd) ?_ ⟨h p (hS (mem_insert_self _ _)),
        ih ((subset_insert _ _).trans hS)⟩
      refine Nat.Coprime.prod_right fun r hr => Nat.Coprime.pow _ _ ?_
      exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors (hS (mem_insert_self _ _)))
        (Nat.prime_of_mem_primeFactors (hS (mem_insert_of_mem hr)))).2 fun e => hp (e ▸ hr)
  have := key _ subset_rfl
  rwa [show (∏ p ∈ q.primeFactors, p ^ q.factorization p) = q from ppow_id (hF.pos q hq).ne']
    at this

/-- One round of commutators doubles every exponent of `a`, capped by `l`. -/
theorem comm_double (hc : KComm F K) {l : ℕ} (hl : l ∈ F) (f : ℕ → ℕ)
    (hf : ∀ p ∈ l.primeFactors, 1 ≤ f (l.factorization p) ∧ f (l.factorization p) ≤ l.factorization p)
    {g h : Γ} (hg : g ∈ K (ppow l f)) (hh : h ∈ K (ppow l f)) :
    ⁅g, h⁆ ∈ K (ppow l fun m => min m (2 * f m)) := by
  have hl0 := (hF.pos l hl).ne'
  have hd : ∀ f' : ℕ → ℕ, (∀ p ∈ l.primeFactors, f' (l.factorization p) ≤ l.factorization p) →
      ppow l f' ∣ l := fun f' h' => by
    have := ppow_dvd (g := id) h'; rwa [ppow_id hl0] at this
  have ha := hF.mem_of_dvd hl (hd f fun p hp => (hf p hp).2)
  have hb := hF.mem_of_dvd hl (hd (fun m => min m (2 * f m)) fun p _ => min_le_left _ _)
  refine hF.mem_of_ppow hb fun p hp => ?_
  obtain ⟨hp', -⟩ := mem_pf_ppow.1 hp
  have hpr := Nat.prime_of_mem_primeFactors hp'
  rw [fact_ppow, ite_eq_left hp']
  have h1 : p ^ f (l.factorization p) ∣ ppow l f := by
    rw [hpr.pow_dvd_iff_le_factorization (ppow_ne_zero _ _), fact_ppow, ite_eq_left hp']
  have h2 : p ^ min (l.factorization p) (2 * f (l.factorization p)) ∈ F :=
    hF.mem_of_dvd hl ((hpr.pow_dvd_iff_le_factorization hl0).2 (min_le_left _ _))
  exact hc p _ _ hpr (hf p hp').1 (min_le_right _ _) h2 g (hF.anti _ ha _ h1 hg) h
    (hF.anti _ ha _ h1 hh)

end KFam

end

end Shared
