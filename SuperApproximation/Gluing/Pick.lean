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

public import SuperApproximation.Local.Select
public import SuperApproximation.Gluing.Cover

/-!
# Selection from a heavy set
-/

@[expose] public section

set_option linter.all false

namespace StrongApprox.Gl

open Finset
open SuperApproximation (gen)
open Shared (PMat Model ball sqIn mul_mem_ball inv_mem_ball one_mem_ball mem_ball)
open Calculus (Dp LieLat sc lmul sc_nat Sys DvdPow)
open Calculus.LieLat (F_le F_trans F_symm F_of_sub sc_mem' lmul_congr lmul_sub)
open Calculus.Ad
open Calculus.Ad.Cfg
open Classical

noncomputable section

variable {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} {M : Model q₀ d Ω}
open Shared (gens wsum)
open Expansion (mfam)
open Real (exp log)

variable {X : Cfg M}

theorem card_I_le (X : Cfg M) : Fintype.card X.I ≤ r₀ M.𝔤 * #X.l.primeFactors := by
  rw [Fintype.card_sigma, mul_comm, ← smul_eq_mul, ← card_attach (s := X.l.primeFactors),
    ← univ_eq_attach]
  refine sum_le_card_nsmul _ _ _ fun s _ => ?_
  rw [← card_cls]; exact Fintype.card_le_of_injective _ cls_inj

/-- Selection from a set of mass at least `exp (-x)`. -/
theorem picks_of (Nc : NC M) {B : Set (gen Ω)} {k n : ℕ} {ϑ x : ℝ} (hk : 1 ≤ k)
    (hn : Nc.C * (1 + k * wt (univ : Finset X.I)) ≤ n)
    (hB : exp (-x) ≤ Expansion.pr (gens Ω) n (· ∈ B))
    (hx : Nc.C + Fintype.card X.I + x < Nc.s * (k * ϑ)) : Picks (X := X) B k ϑ := by
  refine Nc.picks hk hn (lt_of_le_of_lt (b := exp (Nc.C + (-Nc.s * (k * ϑ) + Fintype.card X.I)))
    ?_ ((Real.exp_lt_exp.2 (by linarith)).trans_le hB))
  rw [Real.exp_add Nc.C]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp Nc.C]) (Real.exp_pos _).le



/-- The mass of `A² ∩ ker (mod ζ)`. -/
theorem mass_sq {A : Finset (gen Ω)} (hA : ∀ a ∈ A, a⁻¹ ∈ A) {n ζ : ℕ} {x w : ℝ}
    (hm : exp (-x) ≤ Expansion.pr (gens Ω) n (· ∈ A)) (hw : log X.l ≤ X.T * w) :
    exp (-(x + x + (M.𝔤.D ^ 2 : ℕ) * ((ζ + 1) * w))) ≤
      Expansion.pr (gens Ω) (n + n) (· ∈ ball (A : Set (gen Ω)) 2 ∩ M.ker (X.mod ζ)) := by
  have := Expansion.mker_fin M (X.mod_mem ζ)
  have h1 := Shared.sq_walk_le (K := M.ker (X.mod ζ))
    (Expansion.inv_mem_gens M.valid.2.2) hA n
  rw [Expansion.walk_eq_pr, Expansion.walk_eq_pr] at h1
  have hT : (0 : ℝ) < X.T := Nat.cast_pos.2 X.hT
  have h2 : log (X.mod ζ) ≤ (ζ + 1) * w := by
    have := wsum_ex_le (X := X) (Z := ζ) subset_rfl
    rw [Cfg.mod, X.log_ppow]
    refine le_of_mul_le_mul_left (this.trans ?_) hT
    calc ((ζ : ℝ) + 1) * log X.l ≤ (ζ + 1) * (X.T * w) := by gcongr
      _ = _ := by ring
  have h3 : ((M.ker (X.mod ζ)).index : ℝ) ≤ exp ((M.𝔤.D ^ 2 : ℕ) * ((ζ + 1) * w)) := by
    refine ((mfam M).index_le (X.mod_mem ζ)).trans ?_
    rw [Real.exp_nat_mul]
    refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _
    rw [← Real.exp_log (Nat.cast_pos.2 (X.mod_mem ζ).1 : (0 : ℝ) < X.mod ζ)]
    exact Real.exp_le_exp.2 h2
  have h4 : exp (-x + -x) ≤ Expansion.pr (gens Ω) n (· ∈ A) ^ 2 := by
    rw [Real.exp_add, sq]; exact mul_self_le_mul_self (Real.exp_pos _).le hm
  have h5 := h4.trans (h1.trans (mul_le_mul_of_nonneg_right h3 (Expansion.pr_nonneg _)))
  refine le_trans ?_ (Expansion.pr_mono (P := (· ∈ sqIn A (M.ker (X.mod ζ)))) fun g _ hg =>
    ⟨Shared.sqIn_subset hg, Shared.sqIn_le hg⟩)
  refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) h5) (Real.exp_pos _)
  rw [← Real.exp_add]; congr 1; ring

end

end StrongApprox.Gl
