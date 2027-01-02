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

public import HomologyGrowth.CheapRebuilding.Circle

@[expose] public section

/-!
# Cheapness of infinite cyclic groups
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.openClassical false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option maxHeartbeats 400000

namespace CheapRebuilding

noncomputable section
open Classical Finsupp
variable {G : Type} [Group G]

/-- Differential of the standard resolution of `⟨a⟩`. -/
def cycF (a : G) : Mp (G × Bool) (G × Bool) :=
  fext (Act.free G Bool) fun b => if b then bs (a, false) - bs (1, false) else 0

theorem cycF_eq (a : G) : cycF a = cycD (· * a) := mp_ext fun ⟨g, b⟩ => by
  cases b <;> simp [cycF, fext_bs, cycD_t, cycD_f, Act.free]

theorem evM_cycF {Ω : Type} (a : G) (A : Act G Ω) : evM A (cycF a) = cycD (stp A a⁻¹) :=
  mp_ext fun ⟨ω, b⟩ => by
    cases b <;> simp [evM_bs, cycF, fext_one, ev_bs, cycD_t, cycD_f, A.one, stp]

def cycXd (a : G) : Mp (Option (G × Bool)) (Option (G × Bool)) :=
  lin fun o => o.elim 0 fun x => if x.2 then push some (cycF a (bs x)) else bs none

/-- The augmented standard resolution. -/
abbrev cycX (a : G) : Cx G :=
  ⟨Option (G × Bool), (Act.free G Bool).opt, fun o => o.elim 0 fun x => cycDeg x.2, cycXd a⟩

namespace Cx

theorem cycX_n (a : G) : cycXd a (bs none) = 0 := by simp [cycXd]
theorem cycX_f (a g : G) : cycXd a (bs (some (g, false))) = bs none := by simp [cycXd]
theorem cycX_t (a g : G) : cycXd a (bs (some (g, true))) =
    bs (some (g * a, false)) - bs (some (g, false)) := by simp [cycXd, cycF_eq, cycD_t]

theorem cycX_good (a : G) : (cycX a).Good where
  cx := isCx_of (fun o => by
      rcases o with _ | ⟨g, _ | _⟩
      · rw [cycX_n]; exact ⟨fun _ => rfl, fun _ e => by cases e⟩
      · rw [cycX_f]; exact ⟨fun e => absurd e (by simp [cycDeg]), fun r e => (hm_bs (cycX a).deg none).cast
          (Nat.succ.inj e)⟩
      · rw [cycX_t]; exact ⟨fun e => absurd e (by simp [cycDeg]), fun r e => Hm.cast (r := 1)
          ((hm_bs (cycX a).deg (some (g * a, false))).sub (hm_bs (cycX a).deg (some (g, false))))
          (Nat.succ.inj e)⟩)
    (fun o => by
      change cycXd a (cycXd a (bs o)) = 0
      rcases o with _ | ⟨g, _ | _⟩ <;> simp only [cycX_n, cycX_f, cycX_t, map_zero, map_sub, sub_self])
  inv g o := by rcases o with _ | ⟨g, _ | _⟩ <;> rfl
  eqv := eqv_of fun k o => by
    rcases o with _ | ⟨g, _ | _⟩
    · change cycXd a (bs none) = _; rw [cycX_n, map_zero]
    · change cycXd a (bs (some (k * g, false))) = _
      rw [cycX_f, cycX_f]; simp; rfl
    · change cycXd a (bs (some (k * g, true))) = _
      rw [cycX_t, cycX_t, map_sub, Act.L_single, Act.L_single, mul_assoc]; rfl

section
variable (a : G) (ha : ¬ IsOfFinOrder a) (hgen : ∀ g : G, g ∈ Subgroup.zpowers a)

/-- The exponent of `g` as a power of `a`. -/
def expo (g : G) : ℤ := (Subgroup.mem_zpowers_iff.1 (hgen g)).choose

theorem zpow_expo (g : G) : a ^ expo a hgen g = g :=
  (Subgroup.mem_zpowers_iff.1 (hgen g)).choose_spec

include ha in
theorem expo_zpow (k : ℤ) : expo a hgen (a ^ k) = k :=
  injective_zpow_iff_not_isOfFinOrder.2 ha (zpow_expo a hgen _)

/-- The path from `0` to `k`. -/
def lpath (k : ℤ) : Ch (Option (G × Bool)) :=
  if 0 ≤ k then ∑ i ∈ Finset.range k.toNat, bs (some (a ^ (i : ℤ), true))
  else -∑ i ∈ Finset.range (-k).toNat, bs (some (a ^ (-(i : ℤ) - 1), true))

theorem lpath_nat (n : ℕ) : lpath a n = ∑ i ∈ Finset.range n, bs (some (a ^ (i : ℤ), true)) := by
  simp [lpath]
theorem lpath_neg (n : ℕ) : lpath a (-n) =
    -∑ i ∈ Finset.range n, bs (some (a ^ (-(i : ℤ) - 1), true)) := by
  rcases n with _ | n
  · simp [lpath]
  · rw [lpath, ite_eq_right (by omega)]; simp

theorem lpath_succ (k : ℤ) : lpath a (k + 1) = lpath a k + bs (some (a ^ k, true)) := by
  rcases le_or_gt 0 k with h | h
  · lift k to ℕ using h
    rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by simp, lpath_nat, lpath_nat, Finset.sum_range_succ]
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = -((n + 1 : ℕ) : ℤ) := ⟨(-k - 1).toNat, by omega⟩
    rw [show -((n + 1 : ℕ) : ℤ) + 1 = -n by simp, lpath_neg, lpath_neg, Finset.sum_range_succ,
      show -((n + 1 : ℕ) : ℤ) = -(n : ℤ) - 1 by push_cast; ring]
    abel

def lH : Mp (Option (G × Bool)) (Option (G × Bool)) :=
  lin fun o => o.elim 0 fun x => if x.2 then 0 else lpath a (expo a hgen x.1)

include ha in
theorem lH_f (k : ℤ) : lH a hgen (bs (some (a ^ k, false))) = lpath a k := by
  simp [lH, expo_zpow a ha hgen]

include hgen in
theorem d_lpath (k : ℤ) : cycXd a (lpath a k) = bs (some (a ^ k, false)) - bs (some (1, false)) := by
  have step : ∀ k : ℤ, cycXd a (lpath a (k + 1)) =
      cycXd a (lpath a k) + (bs (some (a ^ (k + 1), false)) - bs (some (a ^ k, false))) :=
    fun k => by rw [lpath_succ, map_add, cycX_t, zpow_add_one]
  induction k using Int.induction_on with
  | zero => simp [lpath]
  | succ n ih => rw [step, ih]; abel
  | pred n ih =>
    have := step (-n - 1)
    rw [sub_add_cancel, ih] at this
    rw [eq_sub_of_add_eq this.symm]; abel

theorem hm_lpath (k : ℤ) : (cycX a).Hm 2 (lpath a k) := by
  unfold lpath; split_ifs
  · exact Supp.sum _ _ fun _ _ => hm_bs (cycX a).deg (some (_, true))
  · exact Supp.neg (Supp.sum _ _ fun _ _ => hm_bs (cycX a).deg (some (_, true)))

include ha hgen in
theorem cycX_ex (r : ℕ) : (cycX a).ExAt r := fun z hz hd => by
  change Ch (Option (G × Bool)) at z
  change cycXd a z = 0 at hd
  rcases r with _ | _ | r
  · refine ⟨tot z • bs (some (1, false)), Supp.smul (hm_bs (cycX a).deg (some (1, false))) _, ?_⟩
    change cycXd a _ = z
    rw [map_smul, cycX_f]
    exact (AugAt.hm0 (X := cycX a) (b := none) ⟨rfl, fun o h => by
      rcases o with _ | ⟨g, _ | _⟩; rfl; all_goals exact absurd h (by simp [cycDeg])⟩ hz).symm
  · have key : cycXd a (lH a hgen z) =
        z - tot (cycXd a z) • bs (some ((1 : G), false)) :=
      hz.congr (cycXd a ∘ₗ lH a hgen) (LinearMap.id - LinearMap.toSpanSingleton ℤ _ (bs (some ((1 : G), false))) ∘ₗ tot ∘ₗ cycXd a) fun o ho => by
        rcases o with _ | ⟨g, _ | _⟩
        · exact absurd ho (by simp [cycDeg])
        · obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hgen g)
          simp [lH_f a ha hgen, d_lpath a hgen, cycX_f]
        · exact absurd ho (by simp [cycDeg])
    refine ⟨lH a hgen z, Supp.map (p := fun _ => True) (fun _ _ => trivial) _ fun o _ => ?_,
      by rw [key, hd]; simp⟩
    rcases o with _ | ⟨g, _ | _⟩
    · simpa [lH] using Supp.zero
    · simpa [lH] using hm_lpath a _
    · simpa [lH] using Supp.zero
  · have key : lH a hgen (cycXd a z) = z :=
      hz.congr (lH a hgen ∘ₗ cycXd a) LinearMap.id fun o ho => by
        rcases o with _ | ⟨g, _ | _⟩
        · exact absurd ho (by simp [cycDeg])
        · exact absurd ho (by simp [cycDeg])
        · obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hgen g)
          simp only [LinearMap.comp_apply, cycX_t, map_sub, ← zpow_add_one, lH_f a ha hgen, lpath_succ,
          add_sub_cancel_left, LinearMap.id_apply]
    exact ⟨0, Supp.zero, by rw [← key, hd]; simp⟩

include ha hgen in
theorem cycX_res : (cycX a).Res 2 where
  good := cycX_good a
  free o ho g e := by
    rcases o with _ | x
    · exact absurd rfl ho
    · exact free_isFree x g (Option.some.inj e)
  aug := ⟨none, rfl, fun o h => by rcases o with _ | ⟨g, _ | _⟩; rfl; all_goals exact absurd h (by simp [cycDeg])⟩
  fin := Act.finite_orb _ (J := Option Bool) (fun o => o.map fun b => (1, b)) fun o => by
    rcases o with _ | ⟨g, b⟩
    · exact ⟨none, 1, rfl⟩
    · exact ⟨some b, g, by change some (g * 1, b) = _; rw [mul_one]⟩
  top o := by rcases o with _ | ⟨g, _ | _⟩ <;> simp [cycDeg]
  ex := fun r _ => cycX_ex a ha hgen r

include ha hgen in
theorem cycX_res' {n : ℕ} (h : 2 ≤ n) : (cycX a).Res n :=
  { cycX_res a ha hgen with top := fun b => ((cycX_res a ha hgen).top b).trans h
                            ex := fun r _ => cycX_ex a ha hgen r }

include ha hgen in
theorem cycX_cheap (K : ℕ) : (cycX a).Cheap K := by
  have hR := cycX_res a ha hgen
  have hI : FC G Bool cycDeg (cycF a) := ⟨fext_eqv _ _, isCx_of (fun ⟨g, b⟩ => by
    rw [cycF_eq]
    cases b
    · rw [cycD_f]; exact ⟨fun e => absurd e (by simp [cycDeg]), fun _ _ => Supp.zero⟩
    · rw [cycD_t]; exact ⟨fun e => absurd e (by simp [cycDeg]), fun r e => Hm.cast (r := 1)
        ((hm_bs (dg cycDeg) (g * a, false)).sub (hm_bs (dg cycDeg) (g, false)))
        (Nat.succ.inj e)⟩) fun ⟨g, b⟩ => by rw [cycF_eq]; cases b <;> simp [cycD_t, cycD_f]⟩
  refine Cheap.of_pres hR.good hR.free hR.fin hI some (Option.some_injective _) (fun _ _ => rfl)
    (fun _ => rfl) (fun b => by cases b <;> simp [cycDeg]) (fun o ho => ?_) (fun ⟨g, b⟩ => ?_)
    (cheap_cyc a⁻¹ (by rwa [isOfFinOrder_inv_iff]) _ (evM_cycF a) K)
  · rcases o with _ | x
    · exact absurd rfl ho
    · exact ⟨x, rfl⟩
  · cases b
    · rw [cycF_eq, cycD_f, map_zero, map_zero]
      change _ = (cycX a).co (cycXd a (bs (some (g, false))))
      rw [cycX_f, co_zero hR.good (hm_bs (cycX a).deg none)]
    · congr 1; simp [cycXd]
end

end Cx

open Cx

theorem cyc_gen (a : G) (g : Subgroup.zpowers a) :
    g ∈ Subgroup.zpowers (⟨a, Subgroup.mem_zpowers a⟩ : Subgroup.zpowers a) := by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 g.2
  exact ⟨k, Subtype.ext (by simpa using hk)⟩

theorem cyc_inf {a : G} (ha : ¬ IsOfFinOrder a) :
    ¬ IsOfFinOrder (⟨a, Subgroup.mem_zpowers a⟩ : Subgroup.zpowers a) :=
  fun h => ha ((finOrd_map _ (Subgroup.zpowers a).subtype_injective).2 h)

theorem fp_zpowers (a : G) : FP (Subgroup.zpowers a) := by
  by_cases ha : IsOfFinOrder a
  · have : Finite (Subgroup.zpowers a) := Finite.of_equiv _ (finEquivZPowers ha)
    exact fp_finite
  · intro n
    obtain ⟨X, hX⟩ := (cycX_res' _ (cyc_inf ha) (cyc_gen a) (le_max_right n 2)).trunc (le_max_left n 2)
    exact ⟨X, hX⟩

theorem ch_cyclic (a : G) (w : ℕ) (hG : FP G) (ha : ¬ IsOfFinOrder a)
    (hN : (Subgroup.zpowers a).Normal) : ChG G w := by
  exact ch_normal _ hG (chG_of (fp_zpowers a) fun k hk _ =>
    ⟨_, k + 1, le_rfl, cycX_res' _ (cyc_inf ha) (cyc_gen a) (by omega),
      cycX_cheap _ (cyc_inf ha) (cyc_gen a) _⟩)

end
end CheapRebuilding
