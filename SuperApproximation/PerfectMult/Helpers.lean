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

public import SuperApproximation.PerfectMult.Local

/-!
# Helpers for building a `GenTower`

Covering one window of layers by a normal subgroup gives covering at every depth, which
lifts independence and perfectness from a fixed exponent to all exponents. Full
independence at a large prime reduces to moduli coprime to `c` when the group is deep at
the primes dividing `c`.
-/

@[expose] public section

set_option linter.all false

namespace ProductTheory.Ret

open Shared Finset
open scoped commutatorElement

variable {Γ : Type} [Group Γ] {q₀ N c s p c₀ : ℕ} {K : ℕ → Subgroup Γ}

/-- The tower at one prime from the fields of `Shared.DeepTower`. -/
theorem at_deep (hF : KFam (moduli q₀) K N) {a : ℕ}
    (comm : ∀ p i j : ℕ, p.Prime → ¬ p ∣ q₀ → 1 ≤ i → 1 ≤ j →
      ⁅K (p ^ i), K (p ^ j)⁆ ≤ K (p ^ (i + j)))
    (pow : ∀ p j : ℕ, p.Prime → ¬ p ∣ q₀ → 1 ≤ j → ∀ g ∈ K (p ^ j), g ^ p ∈ K (p ^ (j + 1)))
    (root : ∀ p j : ℕ, p.Prime → ¬ p ∣ q₀ → a ≤ j →
      ∀ h ∈ K (p ^ (j + 1)), ∃ g ∈ K (p ^ j), (g ^ p)⁻¹ * h ∈ K (p ^ (j + 2)))
    (gen : ∀ p i j n : ℕ, p.Prime → ¬ p ∣ q₀ → a ≤ i → a ≤ j →
      K (p ^ (i + j + s)) ≤ ⁅K (p ^ i), K (p ^ j)⁆ ⊔ K (p ^ n))
    (hp : p.Prime) (hq : ¬ p ∣ q₀) : At K p (max 2 a) s where
  prime := hp
  two := le_max_left _ _
  normal j := hF.normal _ (pow_mem_moduli hp hq j)
  anti i j h := hF.anti _ (pow_mem_moduli hp hq j) _ (pow_dvd_pow p h)
  comm i j := comm p i j hp hq
  pow j := pow p j hp hq
  root j hj := root p j hp hq (le_of_max_le_right hj)
  gen i j n hi hj := gen p i j n hp hq (le_of_max_le_right hi) (le_of_max_le_right hj)

theorem sup_le_sup_trans {A B C D : Subgroup Γ} (h : A ≤ B ⊔ C) (h' : C ≤ B ⊔ D) :
    A ≤ B ⊔ D := h.trans (sup_le le_sup_left h')

namespace At
variable (A : At K p c₀ s) {R : Subgroup Γ} [R.Normal]
include A

/-- One layer further down, by commutators. -/
theorem step {i j : ℕ} (hi : c₀ ≤ i) (hj : c₀ ≤ j)
    (h : K (p ^ i) ≤ R ⊔ K (p ^ (i + s + 1))) :
    K (p ^ (i + j + s)) ≤ R ⊔ K (p ^ (i + j + s + 1)) := by
  have h2 := A.two
  have := A.normal (i + s + 1)
  have := A.normal (i + j + s + 1)
  refine (A.gen i j (i + j + s + 1) hi hj).trans (sup_le (Subgroup.commutator_le.2 fun x hx y hy => ?_) le_sup_right)
  obtain ⟨x', hx', k, hk, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 (h hx)
  rw [comm_mul_left']
  exact mul_mem (Subgroup.mem_sup_right ((A.normal _).conj_mem _
    (A.comm_le (n := i + j + s + 1) (by omega) (by omega) (by omega) hk hy) x'))
    (Subgroup.mem_sup_left (Subgroup.commutator_le_left R ⊤
      (Subgroup.commutator_mem_commutator hx' trivial)))

/-- If a normal subgroup `R` covers the layers from `i` to `i + s + 1`, it covers every
layer below `i + c₀ + s`. -/
theorem lift {i : ℕ} (hi : c₀ ≤ i) (h : K (p ^ i) ≤ R ⊔ K (p ^ (i + s + 1))) (n : ℕ) :
    K (p ^ (i + c₀ + s)) ≤ R ⊔ K (p ^ n) := by
  have key : ∀ m, K (p ^ (i + c₀ + s)) ≤ R ⊔ K (p ^ (i + (c₀ + m) + s)) := fun m => by
    induction m with
    | zero => exact le_sup_right
    | succ m ih =>
      exact sup_le_sup_trans ih (by
        rw [show i + (c₀ + (m + 1)) + s = i + (c₀ + m) + s + 1 by omega]
        exact A.step hi (Nat.le_add_right _ _) h)
  exact (key n).trans (sup_le_sup_left (A.anti _ _ (by omega)) _)

/-- Covering modulo `p ^ (i + c₀ + s)` lifts to every exponent. -/
theorem lift_top {i : ℕ} (hi : c₀ ≤ i) (h : ⊤ ≤ R ⊔ K (p ^ (i + c₀ + s))) (n : ℕ) :
    ⊤ ≤ R ⊔ K (p ^ n) :=
  sup_le_sup_trans h (A.lift hi (le_top.trans (h.trans (sup_le_sup_left
    (A.anti _ _ (by have := A.two; omega)) _))) n)

end At

/-- The derived series. -/
def dser (H : Subgroup Γ) : ℕ → Subgroup Γ
  | 0 => H
  | t + 1 => ⁅dser H t, dser H t⁆

theorem dser_le (H : Subgroup Γ) : ∀ t, dser H t ≤ H
  | 0 => le_rfl
  | t + 1 => (Subgroup.commutator_le_self _).trans (dser_le H t)

/-- The derived series of a subgroup covering a perfect quotient still covers it. -/
theorem dser_sup {H N : Subgroup Γ} [N.Normal] (hH : ⊤ ≤ H ⊔ N)
    (hperf : commutator Γ ⊔ N = ⊤) : ∀ t, ⊤ ≤ dser H t ⊔ N
  | 0 => hH
  | t + 1 => by
    refine hperf.ge.trans (sup_le (Subgroup.commutator_le.2 fun a _ b _ => ?_) le_sup_right)
    obtain ⟨a', ha', ea⟩ := exists_lift (dser_sup hH hperf t) (Subgroup.mem_top a)
    obtain ⟨b', hb', eb⟩ := exists_lift (dser_sup hH hperf t) (Subgroup.mem_top b)
    have := Subgroup.mul_mem_sup (Subgroup.commutator_mem_commutator ha' hb')
      (cg_iff.1 (Cg.comm ea eb))
    rwa [mul_inv_cancel_left] at this

/-- The derived series gets deeper in a congruence tower. -/
theorem dser_deep (hF : KFam (moduli q₀) K N) (hp : p.Prime) (hq : ¬ p ∣ q₀)
    {H : Subgroup Γ} (hH : H ≤ K (p ^ 1)) : ∀ t, dser H t ≤ K (p ^ (t + 1))
  | 0 => hH
  | t + 1 => Subgroup.commutator_le.2 fun a ha b hb =>
    hF.anti _ (pow_mem_moduli hp hq _) _ (pow_dvd_pow p (by omega))
      (hF.comm p (t + 1) hp (by omega) (pow_mem_moduli hp hq _) a
        (dser_deep hF hp hq hH t ha) b (dser_deep hF hp hq hH t hb))

/-- The part of `r` supported on the primes not dividing `c`. -/
def bigPart (c r : ℕ) : ℕ := ∏ l ∈ r.primeFactors.filter (¬ · ∣ c), l ^ r.factorization l

theorem bigPart_dvd (c : ℕ) {r : ℕ} (hr : r ≠ 0) : bigPart c r ∣ r := by
  conv_rhs => rw [← ppow_id hr]
  exact prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)

theorem not_dvd_of_mem_bigPart {r l : ℕ} (hl : l ∈ (bigPart c r).primeFactors) : ¬ l ∣ c := by
  obtain ⟨l', hl', h⟩ := ((Nat.prime_of_mem_primeFactors hl).prime.dvd_finsetProd_iff _).1
    (Nat.dvd_of_mem_primeFactors hl)
  obtain ⟨h1, h2⟩ := mem_filter.1 hl'
  rwa [← (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hl)
    (Nat.prime_of_mem_primeFactors h1)).1 ((Nat.prime_of_mem_primeFactors hl).dvd_of_dvd_pow h)]
    at h2

/-- `GenTower.full` reduces to moduli whose primes do not divide `c`, provided the group
lies in `K l` at every prime `l` dividing `c`. -/
theorem full_of_big (hF : KFam (moduli q₀) K N) (hsmall : ∀ l, l.Prime → l ∣ c → K (l ^ 1) = ⊤)
    {N' : Subgroup Γ} [N'.Normal] (hperf : commutator Γ ⊔ N' = ⊤) {r : ℕ}
    (hr : r ∈ moduli q₀) (h : ⊤ ≤ K (bigPart c r) ⊔ N') : ⊤ ≤ K r ⊔ N' := by
  refine (dser_sup h hperf r).trans (sup_le_sup_right (fun g hg => hF.mem_of_ppow hr
    fun l hl => ?_) _)
  obtain ⟨hl1, hl2⟩ := prime_of_mem_pf hr hl
  by_cases hc : l ∣ c
  · have hle : r.factorization l ≤ r := (Nat.lt_pow_self hl1.one_lt).le.trans
      (Nat.le_of_dvd hr.1 (Nat.ordProj_dvd r l))
    exact hF.anti _ (pow_mem_moduli hl1 hl2 _) _ (pow_dvd_pow l (hle.trans r.le_succ))
      (dser_deep hF hl1 hl2 (by rw [hsmall l hl1 hc]; exact le_top) r hg)
  · exact hF.anti _ (mem_moduli_of_dvd hr (bigPart_dvd c hr.1.ne')) _
      (dvd_prod_of_mem (fun l => l ^ r.factorization l) (mem_filter.2 ⟨hl, hc⟩))
      (dser_le _ r hg)

end ProductTheory.Ret
