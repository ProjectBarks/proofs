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

public import SuperApproximation.Shared.Definitions

/-!
# Goursat's lemma over several primes

If any two kernels are independent and no proper subgroup containing their intersection maps onto both
quotients, the same holds for finitely many kernels.
-/

@[expose] public section

set_option linter.all false

namespace Expansion

open Finset SuperApproximation Shared

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

section
variable {Γ ι : Type*} [Group Γ] [DecidableEq ι] {K : ι → Subgroup Γ}

/-- No proper subgroup containing `K ⊓ K'` maps onto both quotients. -/
def NoDiag (K K' : Subgroup Γ) : Prop :=
  ∀ H : Subgroup Γ, K ⊓ K' ≤ H → H ⊔ K = ⊤ → H ⊔ K' = ⊤ → H = ⊤

theorem sup_sup_top {H K N : Subgroup Γ} (h : H ⊔ K = ⊤) : H ⊔ N ⊔ K = ⊤ := by
  rw [sup_right_comm, h, top_sup_eq]

theorem NoDiag.sup {K K' H : Subgroup Γ} (h : NoDiag K K') (h1 : H ⊔ K = ⊤) (h2 : H ⊔ K' = ⊤) :
    H ⊔ K ⊓ K' = ⊤ := h _ le_sup_right (sup_sup_top h1) (sup_sup_top h2)

theorem NoDiag.symm {K K' : Subgroup Γ} (h : NoDiag K K') : NoDiag K' K :=
  fun H h0 h1 h2 => h H (inf_comm K K' ▸ h0) h2 h1

/-- The intersection of the kernels indexed by `S`. -/
def meetK (K : ι → Subgroup Γ) (S : Finset ι) : Subgroup Γ := ⨅ i ∈ S, K i

theorem mem_meetK {S : Finset ι} {g : Γ} : g ∈ meetK K S ↔ ∀ i ∈ S, g ∈ K i := by
  simp [meetK, Subgroup.mem_iInf]

theorem meetK_insert (a : ι) (S : Finset ι) : meetK K (insert a S) = K a ⊓ meetK K S :=
  Finset.iInf_insert _ _ _

theorem meetK_empty : meetK K ∅ = ⊤ := by simp [meetK]

instance meetK_normal [∀ i, (K i).Normal] (S : Finset ι) : (meetK K S).Normal :=
  ⟨fun g hg x => mem_meetK.2 fun i hi => (inferInstance : (K i).Normal).conj_mem _ (mem_meetK.1 hg i hi) x⟩

theorem exists_of_sup_top {H N : Subgroup Γ} [N.Normal] (h : H ⊔ N = ⊤) (g : Γ) :
    ∃ x ∈ H, ∃ y ∈ N, x * y = g :=
  Subgroup.mem_sup_of_normal_right.1 (h ▸ Subgroup.mem_top g)

theorem inf_sup_top {H L A : Subgroup Γ} [A.Normal] [L.Normal] (h1 : H ⊔ A ⊓ L = ⊤)
    (hL : L ⊔ A = ⊤) : H ⊓ L ⊔ A = ⊤ := by
  rw [← top_le_iff, ← hL]
  refine sup_le (fun g hg => ?_) le_sup_right
  obtain ⟨x, hx, y, hy, rfl⟩ := exists_of_sup_top h1 g
  exact Subgroup.mul_mem_sup ⟨hx, (L.mul_mem_cancel_right hy.2).1 hg⟩ hy.1

/-- The inductive step of Goursat's lemma. -/
theorem goursat_step {A B L H : Subgroup Γ} [A.Normal] [B.Normal] [L.Normal]
    (hAB : NoDiag A B) (hLA : L ⊔ A = ⊤) (hLB : L ⊔ B = ⊤)
    (h1 : H ⊔ A ⊓ L = ⊤) (h2 : H ⊔ B ⊓ L = ⊤) : H ⊔ A ⊓ (B ⊓ L) = ⊤ := by
  have h3 := hAB.sup (H := H ⊓ L)
    (inf_sup_top h1 hLA) (inf_sup_top h2 hLB)
  rw [← top_le_iff, ← h1]
  refine sup_le le_sup_left fun g hg => ?_
  obtain ⟨x, hx, y, hy, rfl⟩ := exists_of_sup_top h3 g
  have hyL : y ∈ L := (L.mul_mem_cancel_left hx.2).1 hg.2
  exact Subgroup.mul_mem_sup hx.1 ⟨hy.1, hy.2, hyL⟩

/-- Goursat's lemma for finitely many kernels: a subgroup mapping onto each quotient maps
onto the joint quotient. -/
theorem goursat [∀ i, (K i).Normal] (U : Finset ι)
    (hU : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → NoDiag (K i) (K j) ∧ K i ⊔ K j = ⊤) {S : Finset ι} (hS : S ⊆ U)
    {H : Subgroup Γ} (hH : ∀ i ∈ S, H ⊔ K i = ⊤) : H ⊔ meetK K S = ⊤ := by
  have key : ∀ S ⊆ U, (∀ H : Subgroup Γ, (∀ i ∈ S, H ⊔ K i = ⊤) → H ⊔ meetK K S = ⊤) ∧
      ∀ a ∈ U, a ∉ S → ∀ H : Subgroup Γ, H ⊔ K a = ⊤ → (∀ i ∈ S, H ⊔ K i = ⊤) →
        H ⊔ K a ⊓ meetK K S = ⊤ := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨fun H _ => by rw [meetK_empty, sup_top_eq], fun a _ _ H h _ => by
        rwa [meetK_empty, inf_top_eq]⟩
    | insert b S hb ih =>
      intro hSU
      have hbU := hSU (mem_insert_self b S)
      have hSU' : S ⊆ U := (subset_insert _ _).trans hSU
      obtain ⟨ih1, ih2⟩ := ih hSU'
      rw [meetK_insert]
      refine ⟨fun H hH => ih2 b hbU hb H (hH b (mem_insert_self _ _))
        fun i hi => hH i (mem_insert_of_mem hi), fun a haU ha H hHa hH => ?_⟩
      rw [mem_insert, not_or] at ha
      have hHS : ∀ i ∈ S, H ⊔ K i = ⊤ := fun i hi => hH i (mem_insert_of_mem hi)
      have hind : ∀ c ∈ U, c ∉ S → meetK K S ⊔ K c = ⊤ := fun c hc hcS => by
        rw [sup_comm]
        exact ih1 _ fun i hi => (hU c hc i (hSU' hi) fun e => hcS (e ▸ hi)).2
      exact goursat_step (hU a haU b hbU ha.1).1 (hind a haU ha.2) (hind b hbU hb)
        (ih2 a haU ha.2 H hHa hHS) (ih2 b hbU hb H (hH b (mem_insert_self _ _)) hHS)
  exact (key S hS).1 H hH

end

/-- Distinct large primes share no nontrivial quotient: a subgroup mapping onto the
reductions modulo two of them maps onto the joint reduction. -/
def NoCommonC : Prop := ForModels fun {q₀ _ Ω} M => ∃ p₀ : ℕ, ∀ p p' : ℕ, p.Prime → p'.Prime →
  p ≠ p' → ¬ p ∣ q₀ → ¬ p' ∣ q₀ → p₀ < p → p₀ < p' → ∀ H : Subgroup (gen Ω),
    M.ker p ⊓ M.ker p' ≤ H → H ⊔ M.ker p = ⊤ → H ⊔ M.ker p' = ⊤ → H = ⊤

end

end Expansion
