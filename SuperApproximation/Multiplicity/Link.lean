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

public import SuperApproximation.Multiplicity.Fan
public import SuperApproximation.Nori.Strong

/-!
# Witnesses for fans and the joint kernels
-/

@[expose] public section

set_option linter.all false

namespace StrongApprox.Mu

open Finset
open SuperApproximation (gen)
open Shared (Model moduli KFam Linked pow_mem_moduli prime_of_mem_pf)
open Expansion (mker_normal mker_anti mker_comm mfam)
open scoped commutatorElement

noncomputable section

section Wit
variable {Γ : Type} [Group Γ]

/-- Witnesses in `D` for a fan of size `m`, when `N` acts trivially and `F` is the set of
elements acting trivially on the given subspace. -/
def Wit (N F D : Subgroup Γ) (m : ℕ) : Prop :=
  m ≤ 1 ∨
  (∃ (p t k : ℕ) (x y : Γ), p.Prime ∧ x ∈ D ∧ y ∈ D ∧ ⁅x, ⁅x, y⁆⁆ ∈ N ∧ ⁅y, ⁅x, y⁆⁆ ∈ N ∧
    ⁅x, y⁆ ^ p ^ k ∈ N ∧ ⁅x, y⁆ ^ p ^ t ∉ F ∧ m ≤ p ^ (t + 1)) ∨
  (∃ (p : ℕ) (_ : Fact p.Prime) (u : Γ), u ∈ D ∧ u ^ p ∈ N ∧
    (∀ t : ZMod p, t ≠ 0 → ∃ g ∈ D, (g * u)⁻¹ * (u ^ (t ^ 2).val * g) ∈ N) ∧
    u ∉ F ∧ m ≤ (sqs p).card)

theorem Wit.fan {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Γ →* Module.End ℂ V} {N D : Subgroup Γ} {W : Submodule ℂ V} {m : ℕ}
    (hN : ∀ g ∈ N, ρ g = 1) (hW : W ≠ ⊥) (hD : KeepsG ρ D W) (h : Wit N (fixK ρ W) D m) :
    Fan ρ D W m := by
  rcases h with h | ⟨p, t, k, x, y, hp, hx, hy, h1, h2, h3, h4, h5⟩ | ⟨p, _, u, hu, h1, h2, h3, h4⟩
  · exact (Fan.one hW).mono h
  · exact (fan_heis hp hD ⟨hx, hy, hN _ h1, hN _ h2, k, hN _ h3⟩ h4).mono h5
  · exact (fan_rich hD ⟨hu, hN _ h1, fun t ht => let ⟨g, hg, e⟩ := h2 t ht
      ⟨g, hg, (hom_eq_iff _ _ _).2 (hN _ e)⟩⟩ h3).mono h4

theorem comm_mem {D : Subgroup Γ} {x y : Γ} (hx : x ∈ D) (hy : y ∈ D) : ⁅x, y⁆ ∈ D :=
  Subgroup.commutator_le_self D (Subgroup.commutator_mem_commutator hx hy)

theorem prod_mem {r : ℕ} {K : Subgroup Γ} {f : Fin r → Γ} (hf : ∀ k, f k ∈ K) :
    (List.ofFn f).prod ∈ K := Calculus.Ad.prod_mem_ofFn hf

/-- The elements in `K (s ^ q_s)` for every prime `s ≠ p` dividing `q`. -/
def loc (K : ℕ → Subgroup Γ) (q p : ℕ) : Subgroup Γ :=
  ⨅ s ∈ q.primeFactors.erase p, K (s ^ q.factorization s)

variable {K : ℕ → Subgroup Γ} {q p s : ℕ} {g : Γ}

theorem mem_loc : g ∈ loc K q p ↔ ∀ s ∈ q.primeFactors, s ≠ p → g ∈ K (s ^ q.factorization s) := by
  simp only [loc, Subgroup.mem_iInf, mem_erase, and_imp]
  exact ⟨fun h s hs hne => h s hne hs, fun h s hne hs => h s hs hne⟩

theorem loc_normal (h : ∀ s ∈ q.primeFactors, (K (s ^ q.factorization s)).Normal) :
    (loc K q p).Normal := ⟨fun _ hg x => mem_loc.2 fun s hs hne =>
  (h s hs).conj_mem _ (mem_loc.1 hg s hs hne) x⟩

theorem mem_of_loc {F : Set ℕ} {N : ℕ} (hF : KFam F K N) (hq : q ∈ F) (hg : g ∈ loc K q p)
    (hp : g ∈ K (p ^ q.factorization p)) : g ∈ K q :=
  hF.mem_of_ppow hq fun s hs => by
    by_cases e : s = p
    · exact e ▸ hp
    · exact mem_loc.1 hg s hs e

/-- `q / p` is a proper divisor divisible by the other prime powers. -/
theorem div_mem (hp : p ∈ q.primeFactors) : q / p ∈ q.properDivisors ∧
    p ^ (q.factorization p - 1) ∣ q / p ∧
    ∀ s ∈ q.primeFactors, s ≠ p → s ^ q.factorization s ∣ q / p := by
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hq0 := Nat.pos_of_ne_zero (Nat.mem_primeFactors.1 hp).2.2
  have hd := Nat.dvd_of_mem_primeFactors hp
  have e : p * (q / p) = q := Nat.mul_div_cancel' hd
  refine ⟨Nat.mem_properDivisors.2 ⟨Nat.div_dvd_of_dvd hd, Nat.div_lt_self hq0 hpr.one_lt⟩, ?_,
    fun s hs hne => ?_⟩
  · refine Nat.dvd_of_mul_dvd_mul_left hpr.pos ?_
    rw [e, ← pow_succ', Nat.sub_add_cancel (Shared.fact_pos hp)]
    exact Nat.ordProj_dvd q p
  · have hc : (s ^ q.factorization s).Coprime p :=
      ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hs) hpr).2 hne).pow_left _
    exact hc.dvd_of_dvd_mul_left (e.symm ▸ Nat.ordProj_dvd q s)

end Wit

/-! ### The joint kernels -/

variable {q₀ d c B : ℕ} {Ω : Finset (GL (Fin d) ℚ)} {M : Model q₀ d Ω}
  {J : ℕ → Subgroup (gen Ω)} (hL : Linked M c B J) {p n a b : ℕ} {g h : gen Ω}

include hL in
theorem j_le {q : ℕ} (hq : q ∈ moduli q₀) : J q ≤ M.ker q := fun g hg => ((hL.mem q hq g).1 hg).1

section Prime
variable (hp : p.Prime) (hq : ¬ p ∣ q₀)
include hL hp hq

theorem j_anti (hab : a ≤ b) : J (p ^ b) ≤ J (p ^ a) :=
  let ⟨_, hF⟩ := hL.fam; hF.anti _ (pow_mem_moduli hp hq b) _ (pow_dvd_pow p hab)

theorem j_le' : J (p ^ n) ≤ M.ker (p ^ n) := j_le hL (pow_mem_moduli hp hq n)

omit hL in
theorem k_anti (hab : a ≤ b) : M.ker (p ^ b) ≤ M.ker (p ^ a) :=
  mker_anti M (pow_mem_moduli hp hq b) (pow_dvd_pow p hab)

omit hL in
theorem k_comm (hg : g ∈ M.ker (p ^ a)) (hh : h ∈ M.ker (p ^ b)) (hn : n ≤ a + b) :
    ⁅g, h⁆ ∈ M.ker (p ^ n) :=
  k_anti hp hq hn (pow_add p a b ▸ mker_comm M (pow_mem_moduli hp hq a)
    (pow_mem_moduli hp hq b) hg hh)

/-- Commutators with elements of `ker (p^n)` lie in `J (p^n)`. -/
theorem j_comm (hg : g ∈ M.ker (p ^ n)) (h : gen Ω) : ⁅g, h⁆ ∈ J (p ^ n) := by
  by_cases hc : p ∣ c
  · have := mker_normal M (pow_mem_moduli hp hq n)
    exact (hL.small p hp hc).2 n _
      (Subgroup.commutator_le_left _ ⊤ (Subgroup.commutator_mem_commutator hg trivial))
  · exact hL.central p n hp hq hc g hg h

theorem j_comm' (hh : h ∈ M.ker (p ^ n)) (g : gen Ω) : ⁅g, h⁆ ∈ J (p ^ n) := by
  rw [← commutatorElement_inv]; exact inv_mem (j_comm hL hp hq hh g)

theorem j_agree (ha : 1 ≤ a) (hg : g ∈ J (p ^ a)) (hk : g ∈ M.ker (p ^ n)) : g ∈ J (p ^ n) := by
  by_cases hc : p ∣ c
  · exact (hL.small p hp hc).2 n g hk
  rcases le_total n a with hn | hn
  · exact j_anti hL hp hq hn hg
  induction n, hn using Nat.le_induction with
  | base => exact hg
  | succ n hn ih =>
    exact hL.agree p n hp hq hc (ha.trans hn) ⟨ih (k_anti hp hq n.le_succ hk), hk⟩

/-- A commutator of elements of depths `a ≥ 1` and `b`. -/
theorem j_comm₂ (ha : 1 ≤ a) (hg : g ∈ M.ker (p ^ a)) (hh : h ∈ M.ker (p ^ b)) (hn : n ≤ a + b) :
    ⁅g, h⁆ ∈ J (p ^ n) :=
  j_agree hL hp hq ha (j_comm hL hp hq hg h) (k_comm hp hq hg hh hn)

theorem j_pow (hg : g ∈ M.ker (p ^ n)) : g ^ B.factorial ∈ J (p ^ n) := by
  by_cases hc : p ∣ c
  · exact pow_mem ((hL.small p hp hc).2 n g hg) _
  obtain ⟨_, hF⟩ := hL.fam
  have := hF.fin _ (pow_mem_moduli hp hq n)
  exact (Subgroup.pow_mem_of_relIndex_ne_zero_of_dvd Shared.relIndex_ne_zero' hg
    fun m hm hle => Nat.dvd_factorial hm (hle.trans (hL.bound p n hp hq hc))).1

theorem j_pow_pow (ha : 1 ≤ a) (hg : g ∈ J (p ^ a)) (k : ℕ) : g ^ p ^ k ∈ J (p ^ (a + k)) := by
  refine j_agree hL hp hq ha (pow_mem hg _) ?_
  have hk := j_le' hL hp hq hg
  clear hg
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  induction k with
  | zero => simpa using hk
  | succ k ih =>
    rw [pow_succ p k, pow_mul]
    rw [show a + 1 + (k + 1) = a + k + 1 + 1 by omega]
    exact pow_mem_ker_succ (j := a + k) (pow_mem_moduli hp hq)
      (by rw [show a + k + 1 = a + 1 + k by omega]; exact ih)

/-- A Heisenberg witness from elements of depths `a` and `b`. -/
theorem wit_heis {N F D : Subgroup (gen Ω)} {x y : gen Ω} {t m : ℕ} (ha : 1 ≤ a)
    (hN : ∀ g ∈ ⁅D, D⁆, g ∈ J (p ^ n) → g ∈ N) (hx : x ∈ D) (hy : y ∈ D)
    (hxa : x ∈ M.ker (p ^ a)) (hyb : y ∈ M.ker (p ^ b)) (h1 : n ≤ a + (a + b))
    (h2 : n ≤ b + (a + b)) (ht : ⁅x, y⁆ ^ p ^ t ∉ F) (hm : m ≤ p ^ (t + 1)) : Wit N F D m := by
  have hz := k_comm hp hq hxa hyb le_rfl
  have hzD := Subgroup.commutator_mem_commutator hx hy
  have hJ := j_comm₂ hL hp hq ha hxa hyb le_rfl
  exact Or.inr (Or.inl ⟨p, t, n, x, y, hp, hx, hy,
    hN _ (Subgroup.commutator_mem_commutator hx (comm_mem hx hy)) (j_comm₂ hL hp hq ha hxa hz h1),
    hN _ (Subgroup.commutator_mem_commutator hy (comm_mem hx hy)) (j_agree hL hp hq (by omega) (j_comm' hL hp hq hz y)
      (k_comm hp hq hyb hz h2)),
    hN _ (pow_mem hzD _) (j_anti hL hp hq (Nat.le_add_left _ _) (j_pow_pow hL hp hq (by omega) hJ n)),
    ht, hm⟩)

end Prime

include hL in
/-- Commutators of elements trivial modulo the other prime powers. -/
theorem comm_loc {q : ℕ} (hq : q ∈ moduli q₀) (hg : g ∈ loc M.ker q p) (h : gen Ω) :
    ⁅g, h⁆ ∈ loc J q p := mem_loc.2 fun s hs hne =>
  j_comm hL (prime_of_mem_pf hq hs).1 (prime_of_mem_pf hq hs).2 (mem_loc.1 hg s hs hne) h

include hL in
/-- The hypothesis of `wit_heis` for the joint kernel. -/
theorem mem_of_comm_loc {q : ℕ} (hq : q ∈ moduli q₀) (hg : g ∈ ⁅loc M.ker q p, loc M.ker q p⁆)
    (hJ : g ∈ J (p ^ q.factorization p)) : g ∈ J q :=
  let ⟨_, hF⟩ := hL.fam
  mem_of_loc hF hq (Subgroup.commutator_le.2 (fun _ hx y _ => comm_loc hL hq hx y) hg) hJ

/-- The setting of one prime: `F` contains `J q` but not all of the elements that are trivial
modulo `q / p`. -/
def Acts (J : ℕ → Subgroup (gen Ω)) (q p : ℕ) (F : Subgroup (gen Ω)) : Prop :=
  J q ≤ F ∧ ¬ loc J q p ⊓ J (p ^ (q.factorization p - 1)) ≤ F

end

end StrongApprox.Mu
