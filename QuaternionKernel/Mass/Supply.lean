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

public import QuaternionKernel.Mass.Adapt
public import QuaternionKernel.Iface.Weights

/-!
# Proposition 19 over the shared interfaces

Lemma 11 is evaluated at the tree clock `W.clock T`.
-/

@[expose] public section

namespace QuaternionKernel.Mass

set_option linter.unusedSectionVars false

open Real Filter NumberField Ideal

variable {Z : Setup}

open Classical in
/-- Extending a function on `Inf` by zero. -/
noncomputable def extInf (R : Z.Inf → ℝ) (w : InfinitePlace Z.k) : ℝ :=
  if h : Z.Om w then 0 else R ⟨w, h⟩

theorem extInf_apply (R : Z.Inf → ℝ) (w : Z.Inf) : extInf R w.1 = R w := by
  simp [extInf, w.2]

theorem archOf_sq (R : Z.Inf → ℝ) :
    archOf (cfgOf Z.Om (extInf R)) ^ 2 = exp (∑ w : Z.Inf, (w.1.mult : ℝ) * R w) := by
  classical
  rw [archOf_eq, ← exp_nat_mul]
  congr 1
  have e := Finset.sum_subtype (F := inferInstance) (p := fun w => ¬ Z.Om w)
    (Finset.univ.filter fun w => ¬ Z.Om w) (by simp) fun w => (w.mult : ℝ) * extInf R w
  simp only [extInf_apply] at e
  rw [← e, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : Z.Om w <;> simp [hw]; ring

theorem ord4_eq {K : Type} [Field K] [NumberField K] (v : Pl K) : ord4 v = 2 * ord v 2 := by
  have e : (4 : K) = ((4 : 𝓞 K) : K) := (map_ofNat (algebraMap (𝓞 K) K) 4).symm
  rw [ord4, ordv, e, v.valuation_of_algebraMap, val_four, WithZero.log_exp, neg_neg,
    Int.toNat_natCast]

theorem isGen_iff {j : Z.Tv → ℕ} {A : 𝓞 Z.k} : IsGen Z.S j A ↔ GenAt Z j A := by
  simp only [IsGen, GenAt, ord4_eq]

/-- **Lemma 11** at the tree clock. -/
theorem farIn_of (h11 : FarGen Z) (W : WalkClock Z) :
    Nonempty (FarIn Z.S fun T => treeDens Z.S (W.clock T)) := by
  obtain ⟨c, a, t₀, hc, ha, h⟩ := h11
  refine nonempty_farIn Z.S W.clock (fun T => ⟨W.le_clock T, W.clock_le T⟩) Z.S.card
    (θ := log (12 / 11)) hc ha (log_pos (by norm_num)) ?_
  filter_upwards [eventually_ge_atTop t₀] with t ht
  obtain ⟨j, A, hA, hj, hji⟩ := h t ht
  refine ⟨j, A, isGen_iff.2 hA, hj, fun i => ⟨(hji i).2.1, ?_⟩⟩
  rw [mul_comm (log _), exp_nat_mul, exp_log (by norm_num)]
  exact (hji i).2.2

/-- The windows at time `T`. -/
noncomputable def winAt (W : WalkClock Z) (T : ℕ) (w : Z.Inf) : ℝ := W.R w T

/-- The windows on all archimedean places. -/
noncomputable def winAll (W : WalkClock Z) (T : ℕ) : InfinitePlace Z.k → ℝ := extInf (winAt W T)

theorem archOm_eq (W : WalkClock Z) (T : ℕ) :
    archOm Z.toAlg W.R T = 1 / ((T : ℝ) ^ Fintype.card Z.Inf *
      exp (∑ w : Z.Inf, (w.1.mult : ℝ) * winAt W T w)) := by
  rw [archOm, Finset.prod_div_distrib, ← exp_sum, Finset.prod_const, Finset.card_univ,
    Finset.sum_neg_distrib, exp_neg]
  simp only [winAt]; ring

theorem exists_walk_of (hred : Z.Reduced Z.S) (h11 : FarGen Z) (W : WalkClock Z)
    {B : Fixed Z} {m : ℕ} {Qv : Finset (Place Z.k)} (hQ : B.AdmSet m Qv) :
    Nonempty (Walk (pls B hQ) (WalkOK Z.S Z.Om (winAll W)) W.dens) := by
  obtain ⟨Fi⟩ := farIn_of h11 W
  refine exists_walk (pls B hQ) Fi Z.Om (fun _ h => h.1) (nonempty_of_reduced hred)
    (winAll W) (archOm Z.toAlg W.R) (Fintype.card Z.Inf) W.c₂_pos (le_max_right W.C 0)
    one_pos ?_
  filter_upwards [eventually_ge_atTop W.T₀] with T hT
  refine ⟨fun w hw => ?_, by rw [winAll, archOf_sq, archOm_eq]⟩
  rw [winAll, extInf_apply _ ⟨w, hw⟩]
  exact ⟨(W.R_mem T hT _).1, (W.R_mem T hT _).2.trans (mul_le_mul_of_nonneg_right
    (le_max_left _ _) (Nat.cast_nonneg _))⟩

theorem Fam.Mem.inWindow {P : Pls Z.k} {Φ : Fam P} {z : 𝓞 Z.k} (hm : Φ.Mem z)
    {W : WalkClock Z} {T : ℕ} (hc : Φ.B.cfg = cfgOf Z.Om (winAll W T)) :
    W.InWindow T (Φ.tr z) := fun w _ hτ => by
  have := hm.window (hc ▸ cfgOf_some w.2) hτ
  rwa [winAll, extInf_apply] at this

/-- **Proposition 19** over the shared interfaces. -/
theorem supplyFor (hred : Z.Reduced Z.S) (hsq : SqCriteria Z.k) (hcl : ClassBound Z.k)
    (h11 : FarGen Z) {B : Fixed Z} (hd : B.δ.Deepens) (h5 : B.ShallowUnit)
    {m : ℕ} (h10 : B.CleanCount m) (W : WalkData Z) (h17 : OrbitalMass B W)
    {Qv : Finset (Place Z.k)} (hQ : B.AdmSet m Qv) : SupplyFor W.μ Qv := by
  obtain ⟨W'⟩ := exists_walk_of hred h11 W.toWalkClock hQ
  obtain ⟨Lv⟩ := nonempty_levels' B hQ
  obtain ⟨Cl⟩ := nonempty_cleanIn (hQ := hQ) h10
  obtain ⟨κ, T₀, hκ, h17⟩ := h17
  have ho : OrbBound (pls B hQ) (WalkOK Z.S Z.Om (winAll W.toWalkClock)) W.dens (FitsLev B)
      Fam.CleanMem W.μ (GoodSet Qv) trOf := by
    refine ⟨κ, hκ, ?_⟩
    filter_upwards [eventually_ge_atTop T₀] with T hT l j Φ z ⟨hgen, hj, hc⟩ hfit hm _ hcln
      L _ _ _ E hE
    obtain ⟨x, y, v, hv, hu, hsh⟩ := hm.shallow hsq h5 hd hc hcln
    rw [FitsLev, mul_comm] at hfit
    obtain ⟨S, hS, hmass⟩ := h17 T hT l j Φ.A Φ.c z (isGen_iff.1 hgen) hj hfit
      (hm.member hsq hc hcln) (hm.inWindow hc) L (hE ▸ E.toIsQuad)
    refine ⟨S, fun g hg => ?_, hmass⟩
    obtain ⟨h1, h2, h3⟩ := hS g hg
    obtain ⟨s, hs1, hs2⟩ := h3 x y hu
    exact ⟨⟨h1, s, hs1.symm, v, hv, by rw [Shallow, hs2]; exact hsh⟩, h2⟩
  obtain ⟨O⟩ := nonempty_orbIn W.weights (clsBound_of hcl) ho
  exact fun C₁ _ => supply_abstract W.weights W' Lv Cl O C₁

end QuaternionKernel.Mass
