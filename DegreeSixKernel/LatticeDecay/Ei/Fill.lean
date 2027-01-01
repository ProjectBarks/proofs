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

public import DegreeSixKernel.Imports
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-!
# Successive approximation in a filtered group

`F r` is a decreasing filtration of a group by subgroups and `vec` a coordinate in a filtered
module `L r`, additive modulo level `2r - κ`. If finitely many elements of `F r` have
coordinates spanning `π (L (r + δ))` modulo `L (r + δ + 1)` and `δ + κ + 1 < r`, the group
they generate is dense in `F (r + δ)`.
-/

set_option autoImplicit false

namespace LatticeDecay.Ei

/-- A filtered group with an approximately additive coordinate. -/
structure Filt (G M : Type) [Group G] [AddCommGroup M] where
  m : ℕ
  r0 : ℕ
  κ : ℕ
  F : ℕ → Subgroup G
  L : ℕ → AddSubgroup M
  vec : G → M
  π : M →+ M
  F_anti : Antitone F
  L_anti : Antitone L
  smul_mem : ∀ r y, y ∈ L r → m • y ∈ L (r + 1)
  div : ∀ r y, y ∈ L (r + 1) → ∃ z ∈ L r, m • z = y
  vec_mem : ∀ r g, r0 ≤ r → g ∈ F r → vec g ∈ L r
  mem_F : ∀ r g, g ∈ F r0 → vec g ∈ L r → g ∈ F r
  vec_one : vec 1 = 0
  /-- The coordinate is fixed by `π` up to an error of level `s ≤ 2r - κ`. -/
  vec_π : ∀ r s g, r0 ≤ r → s + κ ≤ r + r → g ∈ F r → vec g - π (vec g) ∈ L s
  /-- Additivity of the coordinate up to an error of level `s ≤ 2r - κ`. -/
  vec_mul : ∀ r s g h, r0 ≤ r → s + κ ≤ r + r → g ∈ F r → h ∈ F r →
    vec (g * h) - (vec g + vec h) ∈ L s

namespace Filt

variable {G M : Type} [Group G] [AddCommGroup M] (P : Filt G M)

/-- Every element of `π (L s)` is congruent modulo `L (s + 1)` to a combination of the
`Y i`. -/
def Spans {ι : Type} [Fintype ι] (Y : ι → M) (s : ℕ) : Prop :=
  ∀ y ∈ P.L s, ∃ a : ι → ℤ, P.π y - ∑ i, a i • Y i ∈ P.L (s + 1)

variable {P} {ι : Type} [Fintype ι]

theorem pow_smul_mem {r : ℕ} {y : M} (hy : y ∈ P.L r) (t : ℕ) : P.m ^ t • y ∈ P.L (r + t) := by
  induction t with
  | zero => simpa using hy
  | succ t ih => rw [pow_succ', mul_smul]; exact P.smul_mem _ _ ih

theorem pow_div {r : ℕ} (t : ℕ) {y : M} (hy : y ∈ P.L (r + t)) : ∃ z ∈ P.L r, P.m ^ t • z = y := by
  induction t generalizing y with
  | zero => exact ⟨y, hy, by simp⟩
  | succ t ih =>
    obtain ⟨z, hz, rfl⟩ := P.div _ _ hy
    obtain ⟨w, hw, rfl⟩ := ih hz
    exact ⟨w, hw, by rw [pow_succ', mul_smul]⟩

theorem vec_inv {r s : ℕ} {g : G} (hr : P.r0 ≤ r) (hs : s + P.κ ≤ r + r) (hg : g ∈ P.F r) :
    P.vec g⁻¹ + P.vec g ∈ P.L s := by
  have := neg_mem (P.vec_mul r s _ _ hr hs (inv_mem hg) hg)
  rwa [inv_mul_cancel, P.vec_one, zero_sub, neg_neg] at this

theorem vec_pow {r s : ℕ} {g : G} (hr : P.r0 ≤ r) (hs : s + P.κ ≤ r + r) (hg : g ∈ P.F r)
    (a : ℕ) : P.vec (g ^ a) - a • P.vec g ∈ P.L s := by
  induction a with
  | zero => simp [P.vec_one]
  | succ a ih =>
    have := add_mem (P.vec_mul r s _ _ hr hs (pow_mem hg a) hg) ih
    rw [pow_succ, succ_nsmul]
    convert this using 1
    abel

theorem vec_zpow {r s : ℕ} {g : G} (hr : P.r0 ≤ r) (hs : s + P.κ ≤ r + r) (hg : g ∈ P.F r)
    (a : ℤ) : P.vec (g ^ a) - a • P.vec g ∈ P.L s := by
  cases a with
  | ofNat a => simpa using vec_pow hr hs hg a
  | negSucc a =>
    rw [zpow_negSucc, negSucc_zsmul]
    have := sub_mem (vec_inv hr hs (pow_mem hg (a + 1))) (vec_pow hr hs hg (a + 1))
    convert this using 1
    abel

/-- Raising to `m ^ t` multiplies the coordinate by `m ^ t`. -/
theorem vec_pow_pow {r s : ℕ} {g : G} (hr : P.r0 ≤ r) (hs : s + 1 + P.κ ≤ r + r) (hrs : r + 1 ≤ s)
    (hg : g ∈ P.F r) (t : ℕ) :
    g ^ P.m ^ t ∈ P.F (r + t) ∧ P.vec (g ^ P.m ^ t) - P.m ^ t • P.vec g ∈ P.L (s + t) := by
  induction t with
  | zero => simpa using hg
  | succ t ih =>
    obtain ⟨h1, h2⟩ := ih
    have e1 := vec_pow (hr.trans (Nat.le_add_right r t)) (s := s + t + 1) (by omega) h1 P.m
    have e2 := add_mem e1 (P.smul_mem _ _ h2)
    rw [← pow_mul, ← pow_succ] at *
    have e3 : P.vec (g ^ P.m ^ (t + 1)) - P.m ^ (t + 1) • P.vec g ∈ P.L (s + (t + 1)) := by
      rw [pow_succ' P.m t, mul_smul]
      rw [pow_succ' P.m t] at e2
      convert e2 using 1
      rw [smul_sub]; abel
    refine ⟨P.mem_F _ _ (P.F_anti hr (pow_mem hg _)) ?_, e3⟩
    have := add_mem (P.L_anti (show r + (t + 1) ≤ s + (t + 1) by omega) e3)
      (pow_smul_mem (P.vec_mem r g hr hg) (t + 1))
    simpa using this

/-- Realize a combination of coordinates by a product. -/
theorem exists_prod {r s : ℕ} (hr : P.r0 ≤ r) (hs : s + P.κ ≤ r + r) (H : Subgroup G)
    (h : ι → G) (hH : ∀ i, h i ∈ H) (hF : ∀ i, h i ∈ P.F r) (a : ι → ℤ) :
    ∃ x ∈ H, x ∈ P.F r ∧ P.vec x - ∑ i, a i • P.vec (h i) ∈ P.L s := by
  classical
  suffices ∀ S : Finset ι, ∃ x ∈ H, x ∈ P.F r ∧
      P.vec x - ∑ i ∈ S, a i • P.vec (h i) ∈ P.L s from this _
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, one_mem _, by simp [P.vec_one]⟩
  | insert i S hi ih =>
    obtain ⟨x, hx, hxF, hxe⟩ := ih
    refine ⟨x * h i ^ a i, mul_mem hx (zpow_mem (hH i) _), mul_mem hxF (zpow_mem (hF i) _), ?_⟩
    have := add_mem (add_mem (P.vec_mul r s _ _ hr hs hxF (zpow_mem (hF i) (a i))) hxe)
      (vec_zpow hr hs (hF i) (a i))
    rw [Finset.sum_insert hi]
    convert this using 1
    abel

/-- Spanning passes to deeper levels along approximate multiples. -/
theorem Spans.shift {s : ℕ} {Y Y' : ι → M} (h : P.Spans Y s) (t : ℕ)
    (hY : ∀ i, Y' i - P.m ^ t • Y i ∈ P.L (s + 1 + t)) : P.Spans Y' (s + t) := by
  intro y hy
  obtain ⟨z, hz, rfl⟩ := pow_div t hy
  obtain ⟨a, ha⟩ := h z hz
  refine ⟨a, ?_⟩
  have h1 := pow_smul_mem ha t
  have h2 : ∑ i, a i • (Y' i - P.m ^ t • Y i) ∈ P.L (s + 1 + t) :=
    sum_mem fun i _ => zsmul_mem (hY i) _
  rw [show s + t + 1 = s + 1 + t by omega]
  convert sub_mem h1 h2 using 1
  simp only [map_nsmul, smul_sub, Finset.smul_sum, Finset.sum_sub_distrib, smul_comm (P.m ^ t)]
  abel

/-- **Successive approximation.** -/
theorem fill {r δ : ℕ} (hr : P.r0 ≤ r) (hδ : δ + P.κ + 1 < r) (H : Subgroup G) (h : ι → G)
    (hH : ∀ i, h i ∈ H) (hF : ∀ i, h i ∈ P.F r) (hS : P.Spans (fun i => P.vec (h i)) (r + δ))
    {g : G} (hg : g ∈ P.F (r + δ)) (e : ℕ) : ∃ x ∈ H, x⁻¹ * g ∈ P.F e := by
  have step : ∀ t, ∀ g ∈ P.F (r + δ + t), ∃ x ∈ H, x⁻¹ * g ∈ P.F (r + δ + t + 1) := by
    intro t g hg
    have hpow := fun i => vec_pow_pow (s := r + δ + 1) hr (by omega) (by omega) (hF i) t
    have hS' := hS.shift (Y' := fun i => P.vec (h i ^ P.m ^ t)) t fun i => (hpow i).2
    have hrt : P.r0 ≤ r + δ + t := by omega
    obtain ⟨a, ha⟩ := hS' _ (P.vec_mem _ _ hrt hg)
    obtain ⟨x, hx, hxF, hxe⟩ := exists_prod (s := r + δ + t + 1) (r := r + t) (by omega)
      (by omega) H (fun i => h i ^ P.m ^ t) (fun i => pow_mem (hH i) _) (fun i => (hpow i).1) a
    refine ⟨x, hx, ?_⟩
    have hg' : g ∈ P.F (r + t) := P.F_anti (by omega) hg
    refine P.mem_F _ _ (P.F_anti (by omega) (mul_mem (inv_mem hxF) hg')) ?_
    have := sub_mem (add_mem (add_mem (add_mem (P.vec_mul (r + t) (r + δ + t + 1) _ _
      (by omega) (by omega) (inv_mem hxF) hg') ha)
      (vec_inv (s := r + δ + t + 1) (by omega) (by omega) hxF))
      (P.vec_π _ (r + δ + t + 1) _ hrt (by omega) hg)) hxe
    convert this using 1
    abel
  have : ∀ t, ∃ x ∈ H, x⁻¹ * g ∈ P.F (r + δ + t) := by
    intro t
    induction t with
    | zero => exact ⟨1, one_mem _, by simpa using hg⟩
    | succ t ih =>
      obtain ⟨x, hx, hxg⟩ := ih
      obtain ⟨y, hy, hyg⟩ := step t _ hxg
      exact ⟨x * y, mul_mem hx hy, by rw [mul_inv_rev, mul_assoc]; exact hyg⟩
  obtain ⟨x, hx, hxg⟩ := this e
  exact ⟨x, hx, P.F_anti (Nat.le_add_left _ _) hxg⟩

end Filt

end LatticeDecay.Ei
end
