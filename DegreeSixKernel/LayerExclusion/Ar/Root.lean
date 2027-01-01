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
public import DegreeSixKernel.LayerExclusion.Ar.Base
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Approximate roots of nearby cubics -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false

namespace LayerExclusion.Ar

noncomputable section
open NumberField IsDedekindDomain WithZero DegreeSixKernel KernelCore KernelCore.MN KernelCore.AM KernelCore.Ob

open CubicSupply.Ar

/-- The derivative of `g` at `z`. -/
def dvA {R : Type*} [Ring R] (g : Cub) (z : R) : R := 3 * z ^ 2 - 2 * g.a * z + g.b

theorem Irr.dv_ne {L : Type} [Field L] [NumberField L] {w : Pl L} {g : Cub}
    (hw : Irr (prm w) g) {u : 𝓞 L}
    (hu : CubicSupply.Ar.cub ((-g.a : ℤ) : 𝓞 L) g.b ((-g.c : ℤ) : 𝓞 L) u = 0) :
    red w (z3 u g.b (-2 * g.a) 3) ≠ 0 := by
  intro h
  obtain ⟨h1, h2, h3⟩ := indep_red hw hu h
  have hp : prm w = 3 := (Nat.prime_dvd_prime_iff_eq (prm_prime w) Nat.prime_three).1
    (Int.natCast_dvd_natCast.1 h3)
  have h3' : (3 : ZMod (prm w)) = 0 := by exact_mod_cast zmod_zero.2 h3
  have h1' : (g.b : ZMod (prm w)) = 0 := zmod_zero.2 h1
  replace h2 := zmod_zero.2 h2
  have h2' : (g.a : ZMod (prm w)) = 0 := by
    push_cast at h2; linear_combination h2 + (g.a : ZMod (prm w)) * h3'
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have key : ∀ (p : ℕ) [Fact p.Prime], p = 3 → ∀ c : ZMod p, c ^ 3 = c := by
    rintro p _ rfl c; exact ZMod.pow_card c
  refine hw.ne (g.c : ZMod (prm w)) ?_
  unfold ev
  rw [h1', h2', key _ hp]; ring

section
variable {L : Type} [Field L] [NumberField L] {m k : ℕ}

theorem sm_ev (g : Cub) {z : L} (hz : Sm m 0 z) : Sm m 0 (ev g z) :=
  (((hz.pow 3).sub ((sm_intCast _).mul (hz.pow 2))).add ((sm_intCast _).mul hz)).sub
    (sm_intCast _)

theorem sm_dv (g : Cub) {z : L} (hz : Sm m 0 z) : Sm m 0 (dvA g z) :=
  (((sm_ofNat 3).mul (hz.pow 2)).sub (((sm_ofNat 2).mul (sm_intCast _)).mul hz)).add
    (sm_intCast _)

theorem sm_of_dvd {x : ℤ} (h : ((m ^ k : ℕ) : ℤ) ∣ x) : Sm m k (x : L) := by
  obtain ⟨y, rfl⟩ := h
  push_cast
  exact (sm_pow_self m k).mul_right (sm_intCast y)

theorem sm_ev_sub {f g : Cub} (h : f.Cong (m ^ k) g) {z : L} (hz : Sm m 0 z) :
    Sm m k (ev f z - ev g z) := by
  have e : ev f z - ev g z = -(((f.a - g.a : ℤ) : L) * z ^ 2) + ((f.b - g.b : ℤ) : L) * z -
      ((f.c - g.c : ℤ) : L) := by unfold ev; push_cast; ring
  rw [e]
  exact ((((sm_of_dvd h.1).mul_right (hz.pow 2)).neg).add
    ((sm_of_dvd h.2.1).mul_right hz)).sub (sm_of_dvd h.2.2)

/-- Iterated Newton steps with a fixed inverse slope `t`. -/
theorem newtonA (g : Cub) {u t : L} (hk : k ≠ 0) (hu : Sm m 0 u)
    (ht : ∀ v : Pl L, Abv m v → vl v (dvA g (u : L)) = 1 ∧ t * dvA g u = 1)
    (h0 : Sm m k (ev g u)) (n : ℕ) :
    ∃ ρ : L, Sm m k (ρ - u) ∧ Sm m (k + n) (ev g ρ) := by
  have hti : Sm m 0 t := fun v hv ↦ by
    have := congrArg (vl v) (ht v hv).2
    rw [map_mul, (ht v hv).1, mul_one, map_one] at this
    rw [this, pow_zero]
  induction n with
  | zero => exact ⟨u, by simpa using sm_zero m k, h0⟩
  | succ n ih =>
    obtain ⟨ρ, hρ, he⟩ := ih
    have hρ0 : Sm m 0 ρ := by simpa using (hρ.mono (Nat.zero_le k)).add hu
    set δ := -(t * ev g ρ) with hδ
    have hδs : Sm m (k + n) δ := (hti.mul_left he).neg
    have hδk : Sm m k δ := hδs.mono (Nat.le_add_right _ _)
    refine ⟨ρ + δ, by rw [add_sub_right_comm]; exact hρ.add hδk, ?_⟩
    have hslope : Sm m k (dvA g ρ - dvA g (u : L)) := by
      rw [show dvA g ρ - dvA g u = (ρ - u) * (3 * (ρ + u) - 2 * g.a) by unfold dvA; ring]
      exact hρ.mul_right (((sm_ofNat 3).mul (hρ0.add hu)).sub ((sm_ofNat 2).mul (sm_intCast _)))
    have hsq : Sm m k (δ * (3 * ρ - g.a + δ)) :=
      hδk.mul_right ((((sm_ofNat 3).mul hρ0).sub (sm_intCast _)).add (hδs.mono (Nat.zero_le _)))
    intro v hv
    have e : ev g (ρ + δ) = δ * ((dvA g ρ - dvA g (u : L)) + δ * (3 * ρ - g.a + δ)) := by
      have := (ht v hv).2
      unfold dvA at *
      rw [hδ]; unfold ev at *
      linear_combination (-(ρ ^ 3 - g.a * ρ ^ 2 + g.b * ρ - g.c)) * this
    rw [e]
    exact (hδs.mul (hslope.add hsq)).mono (by omega) v hv

end

theorem exists_rootA (S : Md) : ∃ b : ℕ,
    ∀ (g : Cub) (L : Type) [Field L] [NumberField L] (u : 𝓞 L), Inert S.m g → IsField L g u →
    ∀ (k : ℕ) (g' : Cub), g'.Cong (S.m ^ (k + b + 1)) g →
    ∀ n : ℕ, ∃ ρ : L, Sm S.m k (ρ - u) ∧ Sm S.m n (ev g' ρ) := by
  refine ⟨0, fun g L _ _ u hg hu k g' hc n ↦ ?_⟩
  have F := cf_of (noRoot_of S hg) hu
  have hdv : dvA g (u : L) = ((z3 u g.b (-2 * g.a) 3 : 𝓞 L) : L) := by
    rw [coe_z3]; unfold dvA el; push_cast; ring
  have hunit : ∀ v : Pl L, Abv S.m v → vl v (dvA g (u : L)) = 1 := fun v hv ↦ by
    rw [hdv]; exact red_unit ((irr_of hg (prm_prime v) (abvW.1 hv)).dv_ne F.rt)
  have hne : dvA g (u : L) ≠ 0 := fun h ↦ by
    obtain ⟨v, hv⟩ := S.ex (K := L)
    have := hunit v hv; simp [h] at this
  have h0 : Sm S.m (k + 1) (ev g' (u : L)) := by
    have := sm_ev_sub hc (sm_int (m := S.m) u)
    rwa [F.evL, sub_zero] at this
  obtain ⟨ρ, h1, h2⟩ := newtonA (L := L) g' (u := (u : L)) (t := (dvA g' (u : L))⁻¹) (Nat.succ_ne_zero k)
    (sm_int u) (fun v hv ↦ by
      have hd : Sm S.m (k + 1) (dvA g' (u : L) - dvA g (u : L)) := by
        rw [show dvA g' (u : L) - dvA g (u : L) = -(2 * (((g'.a - g.a : ℤ) : L) * u)) +
          ((g'.b - g.b : ℤ) : L) by unfold dvA; push_cast; ring]
        exact ((sm_ofNat 2).mul_left ((sm_of_dvd hc.1).mul_right (sm_int u))).neg.add
          (sm_of_dvd hc.2.1)
      have hlt : vl v (dvA g' (u : L) - dvA g (u : L)) < vl v (dvA g (u : L)) := by
        rw [hunit v hv]; exact (hd v hv).trans_lt (pow_lt_one' hv (Nat.succ_ne_zero k))
      have h1 : vl v (dvA g' (u : L)) = 1 := by
        rw [Valuation.map_eq_of_sub_lt _ hlt, hunit v hv]
      exact ⟨h1, inv_mul_cancel₀ fun h ↦ by simp [h] at h1⟩) h0 n
  exact ⟨ρ, h1.mono (Nat.le_succ k), h2.mono (Nat.le_add_left _ _)⟩

end

end LayerExclusion.Ar
end
