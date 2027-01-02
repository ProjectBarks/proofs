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

public import SuperApproximation.Shared.Lift
public import SuperApproximation.Shared.PerfectTower

/-!
# Heisenberg witnesses at large exponents in a perfect congruence tower
-/

@[expose] public section

set_option linter.all false

namespace ProductTheory.Ret

open Shared
open scoped commutatorElement

variable {Γ : Type} [Group Γ]

/-! ### Identities modulo a normal subgroup -/

section Mod
variable {N : Subgroup Γ} [N.Normal]

/-- Congruence modulo `N`. -/
abbrev Cg (N : Subgroup Γ) [N.Normal] (a b : Γ) : Prop :=
  (QuotientGroup.mk a : Γ ⧸ N) = QuotientGroup.mk b

theorem cg_iff {a b : Γ} : Cg N a b ↔ a⁻¹ * b ∈ N := QuotientGroup.eq

theorem cg_comm {a b : Γ} (h : ⁅a, b⁆ ∈ N) :
    Commute (QuotientGroup.mk a : Γ ⧸ N) (QuotientGroup.mk b) :=
  commutatorElement_eq_one_iff_commute.1 ((QuotientGroup.eq_one_iff _).2 h)

theorem Cg.comm {a a' b b' : Γ} (h : Cg N a a') (h' : Cg N b b') : Cg N ⁅a, b⁆ ⁅a', b'⁆ :=
  congrArg₂ (fun x y : Γ ⧸ N => ⁅x, y⁆) h h'

theorem Cg.pow {a a' : Γ} (h : Cg N a a') (k : ℕ) : Cg N (a ^ k) (a' ^ k) :=
  congrArg (fun x : Γ ⧸ N => x ^ k) h

theorem Cg.mem_iff {F : Subgroup Γ} (hF : N ≤ F) {a b : Γ} (h : Cg N a b) : a ∈ F ↔ b ∈ F := by
  have := hF (cg_iff.1 h)
  exact ⟨fun ha => by simpa using mul_mem ha this,
    fun hb => by simpa using mul_mem hb (inv_mem this)⟩

end Mod

theorem comm_pow_left {G : Type} [Group G] {x y : G} (hx : Commute x ⁅x, y⁆) (k : ℕ) :
    ⁅x ^ k, y⁆ = ⁅x, y⁆ ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : ∀ a b c : G, ⁅a * b, c⁆ = a * ⁅b, c⁆ * a⁻¹ * ⁅a, c⁆ := fun a b c => by
      simp only [commutatorElement_def]; group
    rw [pow_succ', e, ih, (hx.pow_right k).eq, mul_inv_cancel_right, pow_succ]

theorem comm_mul_left' {G : Type} [Group G] (a b c : G) :
    ⁅a * b, c⁆ = a * ⁅b, c⁆ * a⁻¹ * ⁅a, c⁆ := by
  simp only [commutatorElement_def]; group

/-! ### One prime -/

variable {q₀ N c s p : ℕ} {K : ℕ → Subgroup Γ} {κ : ℝ}

/-- The tower at one prime. -/
structure At (K : ℕ → Subgroup Γ) (p c₀ s : ℕ) : Prop where
  prime : p.Prime
  two : 2 ≤ c₀
  normal : ∀ j, (K (p ^ j)).Normal
  anti : ∀ i j, i ≤ j → K (p ^ j) ≤ K (p ^ i)
  comm : ∀ i j, 1 ≤ i → 1 ≤ j → ⁅K (p ^ i), K (p ^ j)⁆ ≤ K (p ^ (i + j))
  pow : ∀ j, 1 ≤ j → ∀ g ∈ K (p ^ j), g ^ p ∈ K (p ^ (j + 1))
  root : ∀ j, c₀ ≤ j → ∀ h ∈ K (p ^ (j + 1)), ∃ g ∈ K (p ^ j), (g ^ p)⁻¹ * h ∈ K (p ^ (j + 2))
  gen : ∀ i j n, c₀ ≤ i → c₀ ≤ j → K (p ^ (i + j + s)) ≤ ⁅K (p ^ i), K (p ^ j)⁆ ⊔ K (p ^ n)

theorem at_of (T : PerfTower q₀ K N c s κ) (hp : p.Prime) (hq : ¬ p ∣ q₀) :
    At K p (2 + c.factorization p) s where
  prime := hp
  two := Nat.le_add_right _ _
  normal j := T.fam.normal _ (pow_mem_moduli hp hq j)
  anti i j h := T.fam.anti _ (pow_mem_moduli hp hq j) _ (pow_dvd_pow p h)
  comm i j := T.comm p i j hp hq
  pow j := T.pow p j hp hq
  root j := T.root p j hp hq
  gen i j n := T.gen p i j n hp hq

namespace At
variable {c₀ : ℕ} (A : At K p c₀ s)
include A

theorem pow_pow {j : ℕ} (hj : 1 ≤ j) {g : Γ} (hg : g ∈ K (p ^ j)) (k : ℕ) :
    g ^ p ^ k ∈ K (p ^ (j + k)) := by
  induction k with
  | zero => simpa using hg
  | succ k ih => rw [pow_succ, pow_mul]; exact A.pow (j + k) (by omega) _ ih

theorem comm_le {i j n : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hn : n ≤ i + j) {x y : Γ}
    (hx : x ∈ K (p ^ i)) (hy : y ∈ K (p ^ j)) : ⁅x, y⁆ ∈ K (p ^ n) :=
  A.anti _ _ hn (A.comm i j hi hj (Subgroup.commutator_mem_commutator hx hy))

/-- Exact `p`-th roots. -/
theorem root' {j : ℕ} (hj : c₀ ≤ j) {h : Γ} (hh : h ∈ K (p ^ (j + 1))) (k : ℕ) :
    ∃ g ∈ K (p ^ j), (g ^ p)⁻¹ * h ∈ K (p ^ (j + 1 + k)) := by
  have h2 := A.two
  induction k with
  | zero => exact ⟨1, one_mem _, by simpa using hh⟩
  | succ k ih =>
    obtain ⟨g, hg, hg'⟩ := ih
    obtain ⟨u, hu, hu'⟩ := A.root (j + k) (by omega) _ (by rwa [add_right_comm] at hg')
    refine ⟨g * u, mul_mem hg (A.anti _ _ (Nat.le_add_right _ _) hu), ?_⟩
    have := A.normal (j + k + 2)
    have hc := cg_comm (A.comm_le (n := j + k + 2) (by omega) (by omega) (by omega) hg hu)
    have e : Cg (K (p ^ (j + k + 2))) ((g * u) ^ p) h := by
      have e2 := cg_iff.2 hu'
      unfold Cg at e2 ⊢
      simp only [QuotientGroup.mk_pow, QuotientGroup.mk_mul, QuotientGroup.mk_inv] at e2 ⊢
      rw [hc.mul_pow, e2, mul_inv_cancel_left]
    rw [show j + 1 + (k + 1) = j + k + 2 by omega]
    exact cg_iff.1 e

/-- Exact `p ^ t`-th roots. -/
theorem root_pow {a : ℕ} (ha : c₀ ≤ a) (t n : ℕ) {h : Γ} (hh : h ∈ K (p ^ (a + t))) :
    ∃ x ∈ K (p ^ a), (x ^ p ^ t)⁻¹ * h ∈ K (p ^ n) := by
  induction t generalizing h with
  | zero => exact ⟨h, hh, by simp⟩
  | succ t ih =>
    obtain ⟨g, hg, hg'⟩ := A.root' (j := a + t) (by omega) hh n
    obtain ⟨x, hx, hx'⟩ := ih hg
    have := A.normal (n)
    refine ⟨x, hx, cg_iff.1 ?_⟩
    rw [pow_succ, pow_mul]
    exact ((cg_iff.2 hx').pow p).trans (cg_iff.2 (A.anti _ _ (Nat.le_add_left _ _) hg'))

/-- A Heisenberg witness. -/
theorem witness {a t n : ℕ} (ha : c₀ ≤ a) (h3 : n ≤ a + (a + a)) (hn : a + t + a + s < n)
    {F : Subgroup Γ} (hF : K (p ^ n) ≤ F) (hF' : ¬ K (p ^ (n - 1)) ≤ F) :
    ∃ x ∈ K (p ^ a), ∃ y ∈ K (p ^ a), ⁅x, y⁆ ^ p ^ t ∉ F := by
  have h2 := A.two
  have := A.normal (n)
  have hgen : ¬ ⁅K (p ^ (a + t)), K (p ^ a)⁆ ≤ F := fun h =>
    hF' ((A.anti _ _ (by omega)).trans ((A.gen (a + t) a n (by omega) ha).trans (sup_le h hF)))
  rw [Subgroup.commutator_le] at hgen
  push Not at hgen
  obtain ⟨h, hh, y, hy, hz⟩ := hgen
  obtain ⟨x, hx, hx'⟩ := A.root_pow ha t n hh
  refine ⟨x, hx, y, hy, fun hmem => hz ?_⟩
  have hxy := A.comm_le (n := a + a) (by omega) (by omega) le_rfl hx hy
  have hc := cg_comm (A.comm_le (n := n) (by omega) (by omega) h3 hx hxy)
  have e : Cg (K (p ^ n)) ⁅h, y⁆ (⁅x, y⁆ ^ p ^ t) :=
    (Cg.comm (b' := y) (Eq.symm (cg_iff.2 hx')) rfl).trans
      (comm_pow_left (x := (QuotientGroup.mk x : Γ ⧸ K (p ^ n))) (y := y) hc (p ^ t))
  exact (e.mem_iff hF).2 hmem

end At

end ProductTheory.Ret
