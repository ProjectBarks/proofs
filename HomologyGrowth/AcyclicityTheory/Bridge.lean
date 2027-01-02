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

public import HomologyGrowth.AcyclicityTheory.SolomonTits
public import HomologyGrowth.Shared.Defs

@[expose] public section

/-!
# Comparison with the list chains of the shared interface, and the statement `SelC`
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.openClassical false

namespace AcyclicityTheory

noncomputable section
open Classical Finsupp

section
variable {α : Type} [PartialOrder α]

attribute [local instance] Orient.ofLT

theorem sgn_of_min {s : Finset α} {a : α} (h : ∀ b ∈ s, a < b) : sgn s a = 1 := by
  unfold sgn
  rw [Finset.filter_eq_empty_iff.2 fun y hy =>
    ((Orient.ofLT α).tri a y (h y hy).ne).1 (Orient.ofLT_lt (h y hy))]
  rfl

def toF : (List α →₀ ℤ) →ₗ[ℤ] Ch α := Finsupp.lmapDomain ℤ ℤ List.toFinset

theorem toF_single (l : List α) (a : ℤ) : toF (single l a) = single l.toFinset a := by
  simp [toF]

/-- The increasing enumeration of a finite chain. -/
def toL (s : Finset α) : List α :=
  if h : ∃ l : List α, l.Pairwise (· < ·) ∧ l.toFinset = s then h.choose else s.toList

theorem toL_spec {s : Finset α} (h : ∃ l : List α, l.Pairwise (· < ·) ∧ l.toFinset = s) :
    (toL s).Pairwise (· < ·) ∧ (toL s).toFinset = s := by
  unfold toL; rw [dite_eq_left h]; exact h.choose_spec

theorem nodup_of_sorted {l : List α} (h : l.Pairwise (· < ·)) : l.Nodup := h.imp fun h => h.ne

theorem toL_toFinset {l : List α} (h : l.Pairwise (· < ·)) : toL l.toFinset = l := by
  obtain ⟨h1, h2⟩ := toL_spec ⟨l, h, rfl⟩
  refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun a b _ _ h h' => absurd h' (lt_asymm h)) h1 h ?_
  exact (List.perm_ext_iff_of_nodup (nodup_of_sorted h1) (nodup_of_sorted h)).2 fun a => by
    rw [← List.mem_toFinset, h2, List.mem_toFinset]

theorem exists_sorted (s : Finset α) (hs : ∀ x ∈ s, ∀ y ∈ s, x ≤ y ∨ y ≤ x) :
    ∃ l : List α, l.Pairwise (· < ·) ∧ l.toFinset = s := by
  induction s using Finset.strongInduction with
  | H s ih =>
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact ⟨[], by simp, rfl⟩
  obtain ⟨a, ha⟩ := s.exists_minimal hne
  obtain ⟨l, hl, e⟩ := ih (s.erase a) (Finset.erase_ssubset ha.1) fun x hx y hy =>
    hs x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)
  refine ⟨a :: l, List.pairwise_cons.2 ⟨fun b hb => ?_, hl⟩, by rw [List.toFinset_cons, e, Finset.insert_erase ha.1]⟩
  rw [← List.mem_toFinset, e, Finset.mem_erase] at hb
  exact lt_of_le_of_ne ((hs a ha.1 b hb.2).resolve_right fun h => hb.1 (ha.eq_of_le hb.2 h)) (Ne.symm hb.1)

def ofF : Ch α →ₗ[ℤ] (List α →₀ ℤ) := Finsupp.lmapDomain ℤ ℤ toL

theorem ofF_single (s : Finset α) (a : ℤ) : ofF (single s a) = single (toL s) a := by
  simp [ofF]

/-- Induction over list chains with a given support. -/
theorem lind {P : List α → Prop} {motive : (List α →₀ ℤ) → Prop} {c : List α →₀ ℤ}
    (h : ∀ l ∈ c.support, P l) (h0 : motive 0) (hadd : ∀ c d, motive c → motive d → motive (c + d))
    (hs : ∀ l a, P l → motive (single l a)) : motive c := by
  rw [← Finsupp.sum_single c]
  exact Finset.sum_induction _ motive hadd h0 fun s hs' => hs s _ (h s hs')

theorem bdL_sublist (l : List α) : Shared.bdL l ∈ Finsupp.supported ℤ ℤ {t : List α | t.Sublist l} := by
  induction l with
  | nil => exact zero_mem _
  | cons a l ih =>
    rw [Shared.bdL]
    refine sub_mem (Finsupp.single_mem_supported _ _ (List.sublist_cons_self a l)) ?_
    refine lind (P := fun t => t.Sublist l) (motive := fun c => Finsupp.mapDomain (List.cons a) c ∈
      Finsupp.supported ℤ ℤ {t : List α | t.Sublist (a :: l)}) (fun t ht => ih ht) (by simp)
      (fun c d hc hd => by rw [Finsupp.mapDomain_add]; exact add_mem hc hd) ?_
    intro t b ht
    rw [Finsupp.mapDomain_single]
    exact Finsupp.single_mem_supported _ _ (ht.cons_cons a)

theorem toF_bdL (l : List α) (h : l.Pairwise (· < ·)) : toF (Shared.bdL l) = bd1 l.toFinset := by
  induction l with
  | nil => simp [Shared.bdL, bd1]
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.pairwise_cons.1 h
    have ha' : ∀ b ∈ l.toFinset, a < b := fun b hb => ha b (List.mem_toFinset.1 hb)
    have hna : a ∉ l.toFinset := fun h => lt_irrefl a (ha' a h)
    have e : toF (Finsupp.mapDomain (List.cons a) (Shared.bdL l)) = cone a (toF (Shared.bdL l)) := by
      refine lind (P := fun t => t.Sublist l)
        (motive := fun c => toF (Finsupp.mapDomain (List.cons a) c) = cone a (toF c))
        (fun t ht => bdL_sublist l ht) (by simp)
        (fun c d hc hd => by simp only [Finsupp.mapDomain_add, map_add, hc, hd]) ?_
      intro t b ht
      have ht' : ∀ c ∈ t.toFinset, a < c := fun c hc => ha c (ht.subset (List.mem_toFinset.1 hc))
      rw [Finsupp.mapDomain_single, toF_single, toF_single, cone_single,
        ite_eq_right fun h => lt_irrefl a (ht' a h), sgn_of_min ht', mul_one, List.toFinset_cons]
    rw [Shared.bdL, map_sub, e, ih hl, toF_single, List.toFinset_cons]
    have := bd_cone_one hna
    rw [cone_single, ite_eq_right hna, sgn_of_min ha', one_mul, bd_single, bd_single, one_smul,
      one_smul] at this
    exact (eq_sub_of_add_eq this).symm

theorem bd_list_single (l : List α) (a : ℤ) : Shared.bd α (single l a) = a • Shared.bdL l := by
  simp [Shared.bd]

theorem toF_bd {c : List α →₀ ℤ} (h : ∀ l ∈ c.support, l.Pairwise (· < ·)) :
    toF (Shared.bd α c) = bd (toF c) := by
  refine lind (P := fun l => l.Pairwise (· < ·)) (motive := fun c => toF (Shared.bd α c) = bd (toF c))
    h (by simp) (fun c d hc hd => by simp only [map_add, hc, hd]) ?_
  intro l a hl
  rw [bd_list_single, map_smul, toF_bdL l hl, toF_single, bd_single]

theorem ofF_toF {c : List α →₀ ℤ} (h : ∀ l ∈ c.support, l.Pairwise (· < ·)) : ofF (toF c) = c := by
  refine lind (P := fun l => l.Pairwise (· < ·)) (motive := fun c => ofF (toF c) = c)
    h (by simp) (fun c d hc hd => by simp only [map_add, hc, hd]) ?_
  intro l a hl
  rw [toF_single, ofF_single, toL_toFinset hl]

theorem sorted_ofF {S : α → Prop} {c : Ch α} (h : Supp (ordC S) c) :
    (∀ l ∈ (ofF c).support, l.Pairwise (· < ·)) ∧ toF (ofF c) = c := by
  refine ⟨fun l hl => ?_, ?_⟩
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hl)
    exact (toL_spec (exists_sorted s (h s hs).2)).1
  · refine h.ind (motive := fun c => toF (ofF c) = c) (by simp)
      (fun c d hc hd => by simp only [map_add, hc, hd]) ?_
    intro s a hs
    rw [ofF_single, toF_single, (toL_spec (exists_sorted s hs.2)).2]

theorem cmp_of_sorted {l : List α} (h : l.Pairwise (· < ·)) {x y : α} (hx : x ∈ l) (hy : y ∈ l) :
    x ≤ y ∨ y ≤ x := by
  induction h with
  | nil => simp at hx
  | cons ha _ ih =>
    rcases List.mem_cons.1 hx with rfl | hx' <;> rcases List.mem_cons.1 hy with rfl | hy'
    · exact Or.inl le_rfl
    · exact Or.inl (ha _ hy').le
    · exact Or.inr (ha _ hx').le
    · exact ih hx' hy'

/-- Acyclicity of order complexes transfers to the list chains of the shared interface. -/
theorem PAcyc.toShared {S : α → Prop} {k : ℕ} (h : PAcyc S k) : Shared.Acyc (Shared.ordC {x | S x}) k := by
  intro r hr z hz hzb
  have hz' : ∀ l ∈ z.support, l ∈ Shared.ordC {x | S x} ∧ l.length = r := fun l hl => hz hl
  have hzs : ∀ l ∈ z.support, l.Pairwise (· < ·) := fun l hl => (hz' l hl).1.1
  have hF : IsCh (ordC S) r (toF z) := by
    intro s hs
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hs)
    obtain ⟨⟨h1, h2⟩, h3⟩ := hz' l hl
    simp only [List.mem_toFinset, ordC]
    exact ⟨⟨h2, fun x hx y hy => cmp_of_sorted h1 hx hy⟩, by rw [List.toFinset_card_of_nodup (nodup_of_sorted h1), h3]⟩
  obtain ⟨e, he, hbe⟩ := h r hr (toF z) hF (by rw [← toF_bd hzs, hzb, map_zero])
  obtain ⟨hes, het⟩ := sorted_ofF (Supp.mono he fun s hs => hs.1)
  refine ⟨ofF e, fun l hl => ?_, ?_⟩
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hl)
    obtain ⟨h1, h2⟩ := toL_spec (exists_sorted s (he s hs).1.2)
    refine ⟨⟨h1, fun x hx => (he s hs).1.1 x (h2 ▸ List.mem_toFinset.2 hx)⟩, ?_⟩
    rw [← List.toFinset_card_of_nodup (nodup_of_sorted h1), h2, (he s hs).2]
  · have hb : ∀ l ∈ (Shared.bd α (ofF e)).support, l.Pairwise (· < ·) := by
      have : Shared.bd α (ofF e) ∈ Finsupp.supported ℤ ℤ {l : List α | l.Pairwise (· < ·)} := by
        refine lind (P := fun l => l.Pairwise (· < ·))
          (motive := fun c => Shared.bd α c ∈ Finsupp.supported ℤ ℤ {l : List α | l.Pairwise (· < ·)})
          hes (by simp) (fun c d hc hd => by rw [map_add]; exact add_mem hc hd) ?_
        intro l a hl
        rw [bd_list_single]
        exact Submodule.smul_mem _ a fun t ht => hl.sublist (bdL_sublist l ht)
      exact fun l hl => this hl
    rw [← ofF_toF hb, toF_bd hes, het, hbe, ofF_toF hzs]

end

/-- The statement `SelC`: Solomon–Tits and Lemma 4.3. -/
theorem selC : Shared.SelC := fun D V _ _ _ _ A B R hAB hR => (rank_selection hAB hR).toShared

end
end AcyclicityTheory
