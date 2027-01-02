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

public import SuperApproximation.Calculus.Fill
public import SuperApproximation.Calculus.Window

/-!
# Deepening windows
-/

@[expose] public section

set_option linter.all false

namespace Calculus

open Finset Shared LieLat
open scoped commutatorElement

noncomputable section

namespace Sys
variable {G ι : Type*} [Group G] {S : Sys G ι} {C : Set ι} {Y : Set G}

/-- Choose witnesses on the components in `C`. -/
theorem choose_on {n : ℕ} {P : ∀ i, (Fin n → PMat (S.p i) S.d) → Prop}
    (h : ∀ i ∈ C, ∃ z, P i z) : ∃ z : Fin n → S.Vec, ∀ i ∈ C, P i fun j => z j i := by
  classical
  choose z hz using h
  exact ⟨fun j i => if hi : i ∈ C then z i hi j else 0, fun i hi => by simpa [hi] using hz i hi⟩

/-- One round of deepening: products of commutators of fixed elements `y j` with elements of
`Y` fill a deeper window. -/
theorem deepen_step {n : ℕ} {γ η χ E E' : ι → ℤ} {y : Fin n → G}
    (hY : S.Fills Y C γ E) (hyH : ∀ j, y j ∈ S.H)
    (hγ : ∀ i ∈ C, S.a i ≤ γ i) (hη : ∀ i ∈ C, γ i ≤ η i ∧ η i ≤ E i) (hχ : ∀ i ∈ C, 0 ≤ χ i)
    (hE : ∀ i ∈ C, E' i ≤ γ i + E i ∧ E' i ≤ γ i + γ i + η i - (S.lat i).ω)
    (hE3 : ∀ i ∈ C, η i + (γ i + χ i) ≤ E' i)
    (hy : ∀ i ∈ C, ∀ j, S.lg i (y j) ∈ (S.lat i).F (γ i))
    (hgen : ∀ i ∈ C, (S.lat i).GenMod (brSum fun j => S.lg i (y j)) (η i) (γ i + χ i) (E' i)) :
    S.Fills {z | ∃ w : Fin n → G, (∀ j, w j ∈ Y) ∧ z = (List.ofFn fun j => ⁅y j, w j⁆).prod}
      C (fun i => η i + (γ i + χ i)) E' := fun t ht => by
  obtain ⟨z, hz⟩ := choose_on (C := C)
    (P := fun i z => (S.lat i).Fam (η i) z ∧
      t i - brSum (fun j => S.lg i (y j)) z ∈ (S.lat i).F (E' i))
    fun i hi => hgen i hi (t i) (ht i hi)
  obtain ⟨w, hw, hwH, hw'⟩ := hY.choose z fun j i hi => F_le ((hz i hi).1 j) (hη i hi).1
  refine ⟨_, ⟨w, hw, rfl⟩, prod_mem_H fun j => comm_mem (hyH j) (hwH j), fun i hi => ?_⟩
  have hb := base_of_le (hγ i hi)
  have hω := (S.lat i).ω_ge
  have ha := hγ i hi
  obtain ⟨hη1, hη2⟩ := hη i hi
  obtain ⟨hE1, hE2⟩ := hE i hi
  have hχi := hχ i hi
  have hwi : ∀ j, S.lg i (w j) ∈ (S.lat i).F (η i) := fun j => by
    simpa using sub_mem ((hz i hi).1 j) (F_le (hw' j i hi).2 hη2)
  have hc : ∀ j, ⁅y j, w j⁆ ∈ S.H ∧ S.lg i ⁅y j, w j⁆ ∈ (S.lat i).F (γ i + η i) := fun j =>
    ⟨comm_mem (hyH j) (hwH j), by
      rw [lg_comm (hyH j) (hwH j)]; exact F_lcomm hb (by omega) (hy i hi j) (hwi j)⟩
  obtain ⟨-, hprod⟩ := lg_prod (by omega) _ hc
  have hdiff : t i - S.lg i (List.ofFn fun j => ⁅y j, w j⁆).prod ∈ (S.lat i).F (E' i) := by
    have h1 : ∑ j, S.lg i ⁅y j, w j⁆ - brSum (fun j => S.lg i (y j)) (fun j => z j i) ∈
        (S.lat i).F (E' i) := by
      rw [brSum, ← sum_sub_distrib]
      refine sum_mem fun j _ => ?_
      rw [lg_comm (hyH j) (hwH j)]
      have h2 := F_le (lcomm_sub hb (by omega) (hy i hi j) (hwi j)) (j := E' i) (by omega)
      have h3 := F_br' (hy i hi j) (hw' j i hi).2 hE1
      rw [br_sub_right] at h3
      exact F_trans h2 (F_symm h3)
    exact F_trans (F_trans (hz i hi).2 (F_symm h1)) (F_symm (F_le hprod (by omega)))
  exact ⟨by simpa using sub_mem (ht i hi) (F_le hdiff (hE3 i hi)), hdiff⟩

/-- **Deepening.** Suppose that at each `i ∈ C` the family `f i` in `L_i` satisfies
`∑ j, [f i j, L_i] ⊇ p^(χ i) L_i`, that `γ i ≥ a i` and `4 (χ i + ω) ≤ γ i`, and that
`m i ≤ 3 γ i + N (γ i / 4)`. If `Y` fills `[γ, 3γ)` on `C`, then products of at most
`(1 + 4n)^N` elements of `Y` fill `[γ, m)` on `C`. -/
theorem deepen {n : ℕ} {γ χ : ι → ℤ} (f : ∀ i, Fin n → PMat (S.p i) S.d) (N : ℕ)
    (hY : S.Fills Y C γ fun i => 3 * γ i) (hγ : ∀ i ∈ C, S.a i ≤ γ i)
    (hχ : ∀ i ∈ C, 0 ≤ χ i ∧ 4 * (χ i + (S.lat i).ω) ≤ γ i)
    (hN : ∀ i ∈ C, S.m i ≤ 3 * γ i + N * (γ i / 4))
    (hf : ∀ i ∈ C, (S.lat i).Fam 0 (f i))
    (hgen : ∀ i ∈ C, (S.lat i).Gen (brSum (f i)) 0 (χ i)) :
    S.Fills (ball Y ((1 + 4 * n) ^ N)) C γ S.m := by
  classical
  obtain ⟨y, hyY, hyH, hy⟩ := hY.choose (fun j i => sc (γ i) (f i j)) fun j i hi =>
    sc_mem' (hf i hi j) (by omega)
  have hgen' : ∀ i ∈ C, ∀ η E', (S.lat i).GenMod (brSum fun j => S.lg i (y j)) η (γ i + χ i) E' :=
    fun i hi η E' => by
      have := hχ i hi
      have := (S.lat i).ω_ge
      have h1 := ((hgen i hi).brSum_scale (γ i)).brSum_shift η
      rw [add_comm (χ i)] at h1
      exact h1.brSum_perturb (fun j => F_le (F_symm (hy j i hi).2) (by omega)) E'
  have key : ∀ l : ℕ, S.Fills (ball Y ((1 + 4 * n) ^ l)) C γ
      fun i => 3 * γ i + l * (γ i / 4) := by
    intro l
    induction l with
    | zero =>
      simpa using hY.subset fun g hg => ball_of_mem hg
    | succ l ih =>
      have hl : ∀ i ∈ C, 0 ≤ (l : ℤ) * (γ i / 4) ∧ 0 ≤ γ i / 4 ∧ 4 * (γ i / 4) ≤ γ i := by
        intro i hi
        have := hχ i hi
        have := (S.lat i).ω_ge
        exact ⟨mul_nonneg (by omega) (by omega), by omega, by omega⟩
      have hstep := deepen_step (η := fun i => 3 * γ i + l * (γ i / 4) - (γ i + χ i))
        (E' := fun i => 3 * γ i + (l + 1 : ℕ) * (γ i / 4)) ih hyH hγ
        (fun i hi => by
          have := hχ i hi; have := (S.lat i).ω_ge; have := hl i hi; omega)
        (fun i hi => (hχ i hi).1)
        (fun i hi => by
          have := hχ i hi; have := (S.lat i).ω_ge; have := hl i hi; push_cast; constructor <;>
            linarith)
        (fun i hi => by have := hl i hi; push_cast; linarith)
        (fun i hi j => (hy j i hi).1) (fun i hi => hgen' i hi _ _)
      refine (ih.mul hstep hγ (fun i hi => ?_) (fun i hi => by omega)).subset ?_
      · have := hχ i hi; have := (S.lat i).ω_ge; have := hl i hi; omega
      · rintro _ ⟨u, hu, _, ⟨w, hw, rfl⟩, rfl⟩
        have hpos : 1 ≤ (1 + 4 * n) ^ l := Nat.one_le_pow _ _ (by omega)
        have := ball_mul hu (ball_prod (fun j => ⁅y j, w j⁆) fun j =>
          ball_comm (ball_le (ball_of_mem (hyY j)) hpos) (hw j))
        refine ball_le this (le_of_eq ?_)
        ring
  exact (key N).weaken hN

end Sys

end

end Calculus
