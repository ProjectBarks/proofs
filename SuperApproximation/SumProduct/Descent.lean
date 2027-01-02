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

public import SuperApproximation.SumProduct.End

@[expose] public section

set_option linter.all false

namespace SumProduct

open Finset
set_option linter.style.openClassical false
open scoped Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section


open Real (exp log)
open VF (red rep)

/-! # Descent to a non-concentrated subset -/

section Gen
variable {ι Ω : Type} [Fintype ι] [Fintype Ω] (P : ι → Pl) (x : Ω → ∀ i, (P i).L)

/-- The points of `T` in the box of depth `a` around `b`. -/
def box (T : Finset Ω) (a : ι → ℕ) (b : ∀ i, (P i).L) : Finset Ω :=
  {ω ∈ T | ∀ i, (P i).V.D (a i) (x ω i - b i)}

theorem mem_box {T : Finset Ω} {a : ι → ℕ} {b : ∀ i, (P i).L} {ω : Ω} :
    ω ∈ box P x T a b ↔ ω ∈ T ∧ ∀ i, (P i).V.D (a i) (x ω i - b i) := mem_filter



/-- Logarithmic size. -/
def ln (a : ι → ℕ) : ℝ := ∑ i, a i * (P i).lp

/-- **Descent.** -/
theorem exists_desc (hint : ∀ ω i, (P i).V.D 0 (x ω i)) (β : ℝ) (K : ι → ℕ) (T : Finset Ω)
    (hT : T.Nonempty) :
    ∃ (a : ι → ℕ) (ω₀ : Ω), (∀ i, a i ≤ K i) ∧ ω₀ ∈ T ∧
      (#T : ℝ) ≤ exp (β * ln P a) * #(box P x T a (x ω₀)) ∧
      ∀ (n : ι → ℕ) (b : ∀ i, (P i).L), (∀ i, a i + n i ≤ K i) →
        (#(box P x (box P x T a (x ω₀)) (fun i => a i + n i) b) : ℝ) ≤
          exp (-β * ln P n) * #(box P x T a (x ω₀)) := by
  let I : Finset ((ι → ℕ) × Ω) := Fintype.piFinset (fun i => range (K i + 1)) ×ˢ T
  obtain ⟨ω₁, hω₁⟩ := hT
  have hI : ((0 : ι → ℕ), ω₁) ∈ I := mem_product.2 ⟨Fintype.mem_piFinset.2 fun i => by simp, hω₁⟩
  obtain ⟨⟨a, ω₀⟩, ha, hmax⟩ := exists_max_image I
    (fun t => exp (β * ln P t.1) * #(box P x T t.1 (x t.2))) ⟨_, hI⟩
  obtain ⟨haK, hω₀⟩ := mem_product.1 ha
  have haK' : ∀ i, a i ≤ K i := fun i => Nat.lt_succ_iff.1 (mem_range.1 (Fintype.mem_piFinset.1 haK i))
  refine ⟨a, ω₀, haK', hω₀, ?_, fun n b hn => ?_⟩
  · have := hmax _ hI
    have e : box P x T 0 (x ω₁) = T := filter_true_of_mem fun ω _ i =>
      (P i).V.sub (hint ω i) (hint ω₁ i)
    simpa [e, ln] using this
  set B := box P x (box P x T a (x ω₀)) (fun i => a i + n i) b
  rcases B.eq_empty_or_nonempty with hB | ⟨ω₂, hω₂⟩
  · rw [hB]; simp; positivity
  have hω₂T : ω₂ ∈ T := ((mem_box P x).1 ((mem_box P x).1 hω₂).1).1
  have hsub : B ⊆ box P x T (fun i => a i + n i) (x ω₂) := by
    intro ω hω
    rw [mem_box] at hω hω₂ ⊢
    exact ⟨((mem_box P x).1 hω.1).1, fun i => (P i).V.trans (hω.2 i) ((P i).V.symm (hω₂.2 i))⟩
  have := hmax ((fun i => a i + n i), ω₂) (mem_product.2 ⟨Fintype.mem_piFinset.2 fun i =>
    mem_range.2 (Nat.lt_succ_of_le (hn i)), hω₂T⟩)
  simp only at this
  have el : ln P (fun i => a i + n i) = ln P a + ln P n := by
    simp [ln, add_mul, sum_add_distrib]
  rw [el, mul_add, Real.exp_add] at this
  have h2 : exp (β * ln P n) * #B ≤ #(box P x T a (x ω₀)) := by
    refine le_of_mul_le_mul_left ?_ (Real.exp_pos (β * ln P a))
    refine le_trans ?_ this
    rw [mul_assoc]
    gcongr
  rw [neg_mul, Real.exp_neg, inv_mul_eq_div, le_div_iff₀' (Real.exp_pos _)]
  exact h2



end Gen


section Sys
variable {ι Ω : Type} [Fintype ι] [Fintype Ω] (P : ι → Pl) (u : ι → ℕ) (x : Ω → ∀ i, (P i).L)
  (a : ι → ℕ) (ω₀ : Ω) (T : Finset Ω) (I : Finset ι)

/-- The system on the places `I` and the points `T`, normalized around `x ω₀`. -/
abbrev mkSys (hT : ∀ ω ∈ T, ∀ i, (P i).V.D (a i) (x ω i - x ω₀ i)) :
    Sys I T (∀ i, (P i).L) where
  P i := P i
  u i := u i
  y ω i := (P i).V.π ^ (-(a i : ℤ)) * (x ω i - x ω₀ i)
  int ω i := VF.sh0 (hT ω ω.2 i)
  A := Set.range x
  ev i := Pi.evalRingHom (fun i => (P i).L) i
  c i := (P i).V.π ^ (a i : ℤ)
  atom ω := x ω
  atom_mem ω := ⟨ω, rfl⟩
  atom_ev ω ω' i := by
    rw [← mul_sub, ← mul_assoc, ← zpow_add₀ (P i).V.π_ne]
    simp

variable {P u x a ω₀ T I}

theorem card_sub (Q : Ω → Prop) [DecidablePred Q] :
    #{ω : T | Q ω} = #{ω ∈ T | Q ω} := by
  rw [← card_map (Function.Embedding.subtype _)]
  congr 1
  ext ω
  simp [and_comm]

/-- Extension by zero. -/
def ext0 (n : I → ℕ) (i : ι) : ℕ := if h : i ∈ I then n ⟨i, h⟩ else 0

theorem ext0_coe (n : I → ℕ) (i : I) : ext0 n i = n i := dite_eq_left i.2

theorem ext0_out (n : I → ℕ) {i : ι} (h : i ∉ I) : ext0 n i = 0 := dite_eq_right h

theorem _root_.SumProduct.VF.sh_sub {L : Type} [Field L] (V : VF L) (a : ℤ) (x y b : L) :
    V.π ^ (-a) * (x - (y + V.π ^ a * b)) = V.π ^ (-a) * (x - y) - b := by
  have : V.π ^ (-a) * V.π ^ a = 1 := by rw [← zpow_add₀ V.π_ne]; simp
  linear_combination (-b) * this

theorem nc_mkSys (hT : ∀ ω ∈ T, ∀ i, (P i).V.D (a i) (x ω i - x ω₀ i)) {β : ℝ} {N : ι → ℕ}
    (hnc : ∀ (n : ι → ℕ) (b : ∀ i, (P i).L), (∀ i, n i ≤ N i) →
      (#(box P x T (fun i => a i + n i) b) : ℝ) ≤ exp (-β * ln P n) * #T) :
    (mkSys P u x a ω₀ T I hT).NC β fun i => N i := by
  intro n b hn
  let b' : ∀ i, (P i).L := fun i =>
    if h : i ∈ I then x ω₀ i + (P i).V.π ^ (a i : ℤ) * b ⟨i, h⟩ else x ω₀ i
  have hn' : ∀ i, ext0 n i ≤ N i := fun i => by
    by_cases h : i ∈ I
    · rw [show ext0 n i = n ⟨i, h⟩ from dite_eq_left h]; exact hn _
    · rw [ext0_out n h]; exact Nat.zero_le _
  have el : ln P (ext0 n) = (mkSys P u x a ω₀ T I hT).len n := by
    rw [ln, Sys.len, ← sum_subset (subset_univ I) fun i _ hi => by simp [ext0_out n hi],
      ← sum_coe_sort I]
    exact sum_congr rfl fun i _ => by rw [ext0_coe]
  have := hnc (ext0 n) b' hn'
  rw [el] at this
  rw [Fintype.card_coe]
  refine le_trans (le_of_eq ?_) this
  have key : ∀ (ω : Ω) (i : I), (P i).V.D (n i) ((P i).V.π ^ (-(a i : ℤ)) * (x ω i - x ω₀ i) - b i) ↔
      (P i).V.D ((a i + ext0 n i : ℕ)) (x ω i - b' i) := fun ω i => by
    rw [ext0_coe, Nat.cast_add, ← VF.sh_iff (a i) (n i) (x := x ω i - b' i)]
    have eb : b' i = x ω₀ i + (P i).V.π ^ (a i : ℤ) * b i := dite_eq_left i.2
    rw [eb, VF.sh_sub]
  congr 1
  refine (card_sub (T := T) fun ω => ∀ i : I,
    (P i).V.D (n i) ((P i).V.π ^ (-(a i : ℤ)) * (x ω i - x ω₀ i) - b i)).trans ?_
  congr 1
  ext ω
  rw [mem_filter, mem_box]
  refine and_congr_right fun hω => ⟨fun h i => ?_, fun h i => (key ω i).2 (h i)⟩
  by_cases hi : i ∈ I
  · exact (key ω ⟨i, hi⟩).1 (h _)
  · have eb : b' i = x ω₀ i := dite_eq_right hi
    rw [eb, ext0_out n hi, add_zero]; exact hT ω hω i

end Sys

end

end SumProduct
