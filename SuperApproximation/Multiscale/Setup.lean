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

public import SuperApproximation.Multiscale.Coset

/-!
# The setting of the multi-scale growth theorem

`lg G i` is the logarithm of the order of the `i`-th factor, `wt G I` its sum over `I`,
`bfin X C` the ball of radius `C` as a finite set, and `NoConc X ε δ` the non-concentration
hypothesis.
-/

@[expose] public section

set_option linter.all false

namespace Expansion

open Finset
open Real (exp log)
open Calculus (wordBall)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

section Ball
variable {P : Type} [Group P] [Fintype P] [DecidableEq P]

/-- The ball of radius `C` as a finite set. -/
def bfin (X : Finset P) (C : ℕ) : Finset P :=
  @filter _ (· ∈ wordBall (X : Set P) C) (fun _ => Classical.propDecidable _) univ

variable {X : Finset P} {C C' : ℕ} {g h : P}

theorem mem_bfin : g ∈ bfin X C ↔ g ∈ wordBall (X : Set P) C := by
  unfold bfin; simp only [mem_filter, mem_univ, true_and]

theorem one_mem_bfin : (1 : P) ∈ bfin X C := mem_bfin.2 Calculus.one_mem_wordBall

theorem bfin_nonempty : (bfin X C).Nonempty := ⟨1, one_mem_bfin⟩

theorem mem_bfin_of_mem (hg : g ∈ X) (hC : 1 ≤ C) : g ∈ bfin X C :=
  mem_bfin.2 (Calculus.mem_wordBall_of_mem hg hC)

theorem bfin_mono (hC : C ≤ C') : bfin X C ⊆ bfin X C' := fun _ hg =>
  mem_bfin.2 (Calculus.wordBall_mono subset_rfl hC (mem_bfin.1 hg))

theorem mul_mem_bfin (hg : g ∈ bfin X C) (hh : h ∈ bfin X C') : g * h ∈ bfin X (C + C') :=
  mem_bfin.2 (Calculus.mul_mem_wordBall (mem_bfin.1 hg) (mem_bfin.1 hh))

theorem inv_mem_bfin (hg : g ∈ bfin X C) : g⁻¹ ∈ bfin X C :=
  mem_bfin.2 (Calculus.inv_mem_wordBall (mem_bfin.1 hg))

theorem log_card_bfin_mono (hC : C ≤ C') : log #(bfin X C) ≤ log #(bfin X C') :=
  Real.log_le_log (Nat.cast_pos.2 bfin_nonempty.card_pos)
    (Nat.cast_le.2 (card_le_card (bfin_mono hC)))

/-! ### Non-concentration -/

/-- No coset of a proper subgroup carries much of `X`. -/
def NoConc (X : Finset P) (ε δ : ℝ) : Prop := ∀ g (H : Subgroup P), H ≠ ⊤ →
  cm (unif X) H g ≤ exp (-ε * log H.index + δ * log (Fintype.card P))

theorem card_elts (H : Subgroup P) : #(elts H) = Nat.card H := by
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ => mem_elts)

/-- A lower bound for the index from an upper bound for the order. -/
theorem le_log_index {H : Subgroup P} {w : ℝ}
    (h : #(elts H) * exp w ≤ Fintype.card P) : w ≤ log H.index := by
  have hc : (#(elts H) : ℝ) * H.index = Fintype.card P := by
    rw [card_elts, ← Nat.card_eq_fintype_card]; exact_mod_cast H.card_mul_index
  have h0 : (0 : ℝ) < #(elts H) := Nat.cast_pos.2 (elts_nonempty H).card_pos
  rw [← hc] at h
  have h' := le_of_mul_le_mul_left h h0
  exact (Real.le_log_iff_exp_le ((Real.exp_pos w).trans_le h')).2 h'

theorem ne_top_of_le_log_index {H : Subgroup P} {w : ℝ} (hw : 0 < w) (h : w ≤ log H.index) :
    H ≠ ⊤ := by
  rintro rfl; rw [Subgroup.index_top] at h; simp at h; linarith

/-- The form of non-concentration used below. -/
theorem NoConc.le {ε δ w : ℝ} (hX : NoConc X ε δ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hw : 0 ≤ w)
    {H : Subgroup P} (hH : #(elts H) * exp w ≤ Fintype.card P) (g : P) :
    cm (unif X) H g ≤ exp (-ε * w + δ * log (Fintype.card P)) := by
  have hi := le_log_index hH
  by_cases htop : H = ⊤
  · subst htop
    rw [Subgroup.index_top] at hi
    simp only [Nat.cast_one, Real.log_one] at hi
    obtain rfl : w = 0 := le_antisymm hi hw
    refine ((mass_le_sum (fun x => by unfold unif; split_ifs <;> positivity) _).trans ?_)
    have := sum_unif_mul X fun _ => (1 : ℝ)
    simp only [mul_one, sum_const, nsmul_eq_mul] at this
    rw [this, mul_zero, zero_add]
    exact div_self_le_one _ |>.trans (Real.one_le_exp (mul_nonneg hδ (Real.log_natCast_nonneg _)))
  · exact (hX g H htop).trans (Real.exp_le_exp.2 (by nlinarith))

/-- The mass of a subset of a coset. -/
theorem card_div_le_cm {B : Finset P} (hB : B ⊆ X) {H : Subgroup P} {g : P}
    (h : ∀ x ∈ B, g⁻¹ * x ∈ H) : (#B : ℝ) / #X ≤ cm (unif X) H g := by
  rw [cm, mass_unif]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  calc (#B : ℝ) = ∑ x ∈ B, bit (g⁻¹ * x ∈ H) := by
        rw [sum_congr rfl fun x hx => bit_pos (h x hx)]; simp
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hB fun _ _ _ => bit_nonneg _

end Ball

/-! ### Products -/

section Prod
variable {n : ℕ} (G : Fin n → Type) [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  [∀ i, DecidableEq (G i)]

/-- The logarithm of the order of the `i`-th factor. -/
def lg (i : Fin n) : ℝ := log (Fintype.card (G i))

/-- The logarithm of the order of the product over `I`. -/
def wt (I : Finset (Fin n)) : ℝ := ∑ i ∈ I, lg G i

theorem lg_nonneg (i : Fin n) : 0 ≤ lg G i := Real.log_natCast_nonneg _

theorem wt_nonneg (I : Finset (Fin n)) : 0 ≤ wt G I := sum_nonneg fun i _ => lg_nonneg G i

theorem wt_mono {I J : Finset (Fin n)} (h : I ⊆ J) : wt G I ≤ wt G J :=
  sum_le_sum_of_subset_of_nonneg h fun i _ _ => lg_nonneg G i

theorem wt_insert {I : Finset (Fin n)} {i : Fin n} (h : i ∉ I) :
    wt G (insert i I) = lg G i + wt G I := sum_insert h

theorem wt_add_compl (I : Finset (Fin n)) : wt G I + wt G Iᶜ = wt G univ :=
  sum_add_sum_compl I _

theorem exp_wt (I : Finset (Fin n)) : exp (wt G I) = ∏ i ∈ I, (Fintype.card (G i) : ℝ) := by
  rw [wt, Real.exp_sum]
  exact prod_congr rfl fun i _ => Real.exp_log (Nat.cast_pos.2 Fintype.card_pos)

theorem log_card_pi : log (Fintype.card (∀ i, G i)) = wt G univ := by
  rw [← Real.log_exp (wt G univ), exp_wt, Fintype.card_pi, Nat.cast_prod]

variable {G}

/-- Keep the coordinates in `I`. -/
def mask (I : Finset (Fin n)) : (∀ i, G i) →* (∀ i, G i) where
  toFun x i := if i ∈ I then x i else 1
  map_one' := by funext i; simp
  map_mul' x y := by funext i; by_cases h : i ∈ I <;> simp [h]

theorem mask_apply (I : Finset (Fin n)) (x : ∀ i, G i) (i : Fin n) :
    mask I x i = if i ∈ I then x i else 1 := rfl

theorem mask_of_mem {I : Finset (Fin n)} (x : ∀ i, G i) {i : Fin n} (h : i ∈ I) :
    mask I x i = x i := ite_eq_left h

theorem mask_of_notMem {I : Finset (Fin n)} (x : ∀ i, G i) {i : Fin n} (h : i ∉ I) :
    mask I x i = 1 := ite_eq_right h

/-- The elements supported on `I`. -/
def supp (I : Finset (Fin n)) : Finset (∀ i, G i) :=
  Fintype.piFinset fun i => if i ∈ I then univ else {1}

theorem mem_supp {I : Finset (Fin n)} {x : ∀ i, G i} : x ∈ supp I ↔ ∀ i, i ∉ I → x i = 1 := by
  rw [supp, Fintype.mem_piFinset]
  refine forall_congr' fun i => ?_
  by_cases h : i ∈ I <;> simp [h]

theorem mask_mem_supp (I : Finset (Fin n)) (x : ∀ i, G i) : mask I x ∈ supp I :=
  mem_supp.2 fun _ h => mask_of_notMem x h

theorem mask_of_mem_supp {I : Finset (Fin n)} {x : ∀ i, G i} (hx : x ∈ supp I) :
    mask I x = x := by
  funext i
  by_cases h : i ∈ I
  · exact mask_of_mem x h
  · rw [mask_of_notMem x h, mem_supp.1 hx i h]

theorem card_supp (I : Finset (Fin n)) : (#(supp (G := G) I) : ℝ) = exp (wt G I) := by
  rw [exp_wt, supp, Fintype.card_piFinset, Nat.cast_prod,
    ← prod_subset (subset_univ I) fun i _ hi => by simp [hi]]
  exact prod_congr rfl fun i hi => by simp [hi]

/-- A subgroup whose members are determined by their coordinates outside `I`. -/
theorem card_mul_exp_wt_le {I : Finset (Fin n)} {H : Subgroup (∀ i, G i)}
    (h : ∀ x ∈ H, (∀ i, i ∉ I → x i = 1) → x = 1) :
    #(elts H) * exp (wt G I) ≤ Fintype.card (∀ i, G i) := by
  have hc : #(elts H) ≤ #(supp (G := G) Iᶜ) := by
    refine card_le_card_of_injOn (mask Iᶜ) (fun x _ => mask_mem_supp _ x) fun x hx y hy hxy => ?_
    rw [mem_coe, mem_elts] at hx hy
    refine inv_mul_eq_one.1 (h _ (H.mul_mem (H.inv_mem hx) hy) fun i hi => ?_)
    have := congrFun hxy i
    rw [mask_of_mem _ (mem_compl.2 hi), mask_of_mem _ (mem_compl.2 hi)] at this
    simp [this]
  rw [← Real.exp_log (Nat.cast_pos.2 Fintype.card_pos), log_card_pi, ← wt_add_compl G I,
    add_comm, Real.exp_add, ← card_supp (G := G) Iᶜ]
  gcongr

end Prod

end

end Expansion
