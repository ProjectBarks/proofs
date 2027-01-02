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

public import HomologyGrowth.AcyclicityTheory.Chains

@[expose] public section

/-!
# Attaching and removing vertices; order complexes
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.openClassical false

namespace AcyclicityTheory

noncomputable section
open Classical

variable {α : Type*}

/-- The full subcomplex of `K` on the vertices satisfying `Y`. -/
def full (K : Finset α → Prop) (Y : α → Prop) (s : Finset α) : Prop := K s ∧ ∀ x ∈ s, Y x

/-- The link of a simplex. -/
def linkS (K : Finset α → Prop) (σ s : Finset α) : Prop := Disjoint σ s ∧ K (σ ∪ s)

theorem IsCplx.full {K : Finset α → Prop} (hK : IsCplx K) (Y : α → Prop) : IsCplx (full K Y) :=
  ⟨⟨hK.empty, by simp⟩, fun s t hs hts => ⟨hK.sub _ _ hs.1 hts, fun x hx => hs.2 x (hts hx)⟩⟩

theorem IsCplx.linkS {K : Finset α → Prop} (hK : IsCplx K) {σ : Finset α} (hσ : K σ) :
    IsCplx (linkS K σ) :=
  ⟨⟨by simp, by simpa using hσ⟩, fun s t hs hts =>
    ⟨Finset.disjoint_of_subset_right hts hs.1, hK.sub _ _ hs.2 (Finset.union_subset_union_right hts)⟩⟩

theorem cplx_ext {K L : Finset α → Prop} (h : ∀ s, K s ↔ L s) : K = L := funext fun s => propext (h s)

/-- Vertices occurring in a chain. -/
def verts (c : Ch α) : Finset α := c.support.biUnion id

theorem mem_verts {c : Ch α} {s : Finset α} (hs : s ∈ c.support) {x : α} (hx : x ∈ s) : x ∈ verts c :=
  Finset.mem_biUnion.2 ⟨s, hs, hx⟩

section
variable [Orient α]

theorem acyc_of_local {K : Finset α → Prop} {k : ℕ}
    (h : ∀ F : Finset α, ∃ L, (∀ s, L s → K s) ∧ (∀ s, K s → s ⊆ F → L s) ∧ Acyc L k) : Acyc K k := by
  intro n hn c hc hd
  obtain ⟨L, h1, h2, h3⟩ := h (verts c)
  obtain ⟨e, he, rfl⟩ := h3 n hn c (fun s hs => ⟨h2 s (hc s hs).1 fun x hx => mem_verts hs hx, (hc s hs).2⟩) hd
  exact ⟨e, Supp.mono he fun s hs => ⟨h1 s hs.1, hs.2⟩, rfl⟩

/-- Lemma 4.5: attaching the vertices outside `Y`. -/
theorem acyc_attach (k : ℕ) : ∀ {K : Finset α → Prop} (Y : α → Prop), IsCplx K → Acyc (full K Y) k →
    (∀ σ : Finset α, σ.Nonempty → K σ → (∀ x ∈ σ, ¬ Y x) → Acyc (full (linkS K σ) Y) (k - σ.card)) →
    Acyc K k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro K Y hK hY hL
  have key : ∀ F : Finset α, Acyc (full K fun x => Y x ∨ x ∈ F) k := by
    intro F
    induction F using Finset.induction_on with
    | empty => convert hY using 2; funext x; simp
    | insert v F hv ihF =>
      by_cases hvY : Y v
      · convert ihF using 2; funext x; apply propext; constructor
        · rintro (h | h)
          · exact Or.inl h
          · rcases Finset.mem_insert.1 h with rfl | h
            · exact Or.inl hvY
            · exact Or.inr h
        · exact Or.imp_right (Finset.mem_insert_of_mem)
      refine acyc_attach_one (hK.full _) v ?_ ?_
      · convert ihF using 1; apply cplx_ext; intro s
        simp only [without, full, Finset.mem_insert]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨h1, fun x hx => (h2 x hx).imp_right fun h => h.resolve_left (h3 x hx)⟩
        · rintro ⟨h1, h2⟩
          refine ⟨⟨h1, fun x hx => (h2 x hx).imp_right Or.inr⟩, ?_⟩
          rintro x hx rfl; exact (h2 x hx).elim hvY hv
      · by_cases hvK : K {v}
        swap
        · intro n _ c hc _
          refine ⟨0, Supp.zero, ?_⟩
          rw [map_zero]; symm; ext s
          by_contra hs
          exact hvK (hK.sub _ _ (hc s (Finsupp.mem_support_iff.2 hs)).1.2.1 (by simp))
        rcases k with _ | k
        · exact acyc_zero _
        rw [Nat.add_sub_cancel]
        have hKv : IsCplx (full (linkS K {v}) fun x => Y x ∨ x ∈ F) := (hK.linkS hvK).full _
        have := ih k (by omega) (K := full (linkS K {v}) fun x => Y x ∨ x ∈ F) Y hKv ?_ ?_
        · convert this using 1; apply cplx_ext; intro s
          simp only [link, full, linkS, Finset.mem_insert, Finset.singleton_union,
            Finset.disjoint_singleton_left]
          constructor
          · rintro ⟨h1, h2, h3⟩
            exact ⟨⟨h1, h2⟩, fun x hx => (h3 x (Or.inr hx)).imp_right fun h => h.resolve_left fun e => h1 (e ▸ hx)⟩
          · rintro ⟨⟨h1, h2⟩, h3⟩
            refine ⟨h1, h2, ?_⟩
            rintro x (rfl | hx)
            · exact Or.inr (Or.inl rfl)
            · exact (h3 x hx).imp_right Or.inr
        · have := hL {v} (by simp) hvK (by simpa using hvY)
          simp only [Finset.card_singleton, Nat.add_sub_cancel] at this
          convert this using 1; apply cplx_ext; intro s
          exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun x hx => Or.inl (h.2 x hx)⟩, h.2⟩⟩
        · intro σ hσ hσK hσY
          have hvσ : v ∉ σ := Finset.disjoint_singleton_left.1 hσK.1.1
          have := hL (insert v σ) (by simp) (by simpa using hσK.1.2) (by
            intro x hx; rcases Finset.mem_insert.1 hx with rfl | hx
            · exact hvY
            · exact hσY x hx)
          rw [Finset.card_insert_of_notMem hvσ, show k + 1 - (σ.card + 1) = k - σ.card by omega] at this
          convert this using 1; apply cplx_ext; intro s
          simp only [full, linkS, Finset.disjoint_singleton_left, Finset.disjoint_insert_left,
            Finset.singleton_union, Finset.insert_union, Finset.mem_union, not_or]
          constructor
          · rintro ⟨⟨h1, ⟨h2, h3⟩, _⟩, h4⟩; exact ⟨⟨⟨h2.2, h1⟩, h3⟩, h4⟩
          · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
            exact ⟨⟨h2, ⟨⟨hvσ, h1⟩, h3⟩, fun x hx => hx.elim (hσK.2 x) fun h => Or.inl (h4 x h)⟩, h4⟩
  refine acyc_of_local fun F => ⟨_, fun s hs => hs.1, fun s hs hsF => ⟨hs, fun x hx => Or.inr (hsF hx)⟩, key F⟩

/-- Attaching a set `X` of pairwise nonadjacent vertices. -/
theorem acyc_attach_anti {K : Finset α → Prop} (hK : IsCplx K) (X : α → Prop) {k : ℕ}
    (hX : ∀ s, K s → ∀ x ∈ s, ∀ y ∈ s, X x → X y → x = y)
    (h0 : Acyc (without K X) k) (hL : ∀ x, X x → K {x} → Acyc (link K x) (k - 1)) : Acyc K k := by
  refine acyc_attach k (fun x => ¬ X x) hK h0 fun σ hσ hσK hσX => ?_
  obtain ⟨v, hv⟩ := hσ
  have hXv : ∀ x ∈ σ, X x := fun x hx => not_not.1 (hσX x hx)
  obtain rfl : σ = {v} := Finset.eq_singleton_iff_unique_mem.2 ⟨hv, fun x hx => hX σ hσK x hx v hv (hXv x hx) (hXv v hv)⟩
  rw [Finset.card_singleton]
  convert hL v (hXv v hv) hσK using 1; apply cplx_ext; intro s
  simp only [full, linkS, link, Finset.disjoint_singleton_left, Finset.singleton_union]
  refine ⟨fun h => h.1, fun h => ⟨h, fun x hx hXx => h.1 ?_⟩⟩
  rwa [hX _ h.2 x (Finset.mem_insert_of_mem hx) v (Finset.mem_insert_self _ _) hXx (hXv v hv)] at hx

/-- Removing a set `X` of pairwise nonadjacent vertices. -/
theorem acyc_remove_anti {K : Finset α → Prop} (hK : IsCplx K) (X : α → Prop) {k : ℕ}
    (hX : ∀ s, K s → ∀ x ∈ s, ∀ y ∈ s, X x → X y → x = y)
    (h : Acyc K (k + 1)) (hL : ∀ x, X x → K {x} → Acyc (link K x) k) : Acyc (without K X) k := by
  intro n hn c hc hd
  obtain ⟨f, hf, hbf⟩ := h n (by omega) c (Supp.mono hc fun s hs => ⟨hs.1.1, hs.2⟩) hd
  have key : ∀ F : Finset α, ∃ g, IsCh K (n + 1) g ∧ bd g = c ∧
      Supp (fun s => ∀ x ∈ s, X x → x ∈ verts f ∧ x ∉ F) g := by
    intro F
    induction F using Finset.induction_on with
    | empty => exact ⟨f, hf, hbf, fun s hs x hx _ => ⟨mem_verts hs hx, by simp⟩⟩
    | insert v F hv ih =>
      obtain ⟨g, hg, hbg, hgF⟩ := ih
      by_cases hvX : X v ∧ K {v}
      · have h0 : del v (bd g) = 0 := by
          rw [hbg]; exact del_of_supp (Supp.mono hc fun s hs h => hs.1.2 v h hvX.1)
        obtain ⟨g', hg', hgF', hbg', -⟩ := clear_vertex hK v (hL v hvX.1 hvX.2) (by omega) hg hgF
          (fun s hs x hx hXx => absurd (hX _ hs.2 x (Finset.mem_insert_of_mem hx) v
            (Finset.mem_insert_self _ _) hXx hvX.1 ▸ hx) hs.1) h0
        refine ⟨g', Supp.mono hg' fun s hs => ⟨hs.1.1, hs.2⟩, hbg'.trans hbg, fun s hs x hx hXx => ?_⟩
        exact ⟨(hgF' s hs x hx hXx).1, fun h => (Finset.mem_insert.1 h).elim ((hg' s hs).1.2 x hx) (hgF' s hs x hx hXx).2⟩
      · refine ⟨g, hg, hbg, fun s hs x hx hXx => ⟨(hgF s hs x hx hXx).1, fun h => ?_⟩⟩
        rcases Finset.mem_insert.1 h with rfl | hxF
        · exact hvX ⟨hXx, hK.sub _ _ (hg s hs).1 (by simpa using hx)⟩
        · exact (hgF s hs x hx hXx).2 hxF
  obtain ⟨g, hg, hbg, hgF⟩ := key (verts f)
  exact ⟨g, fun s hs => ⟨⟨(hg s hs).1, fun x hx hXx => (hgF s hs x hx hXx).2 (hgF s hs x hx hXx).1⟩, (hg s hs).2⟩, hbg⟩

end

/-! ### Order complexes -/

section Poset
variable [PartialOrder α]

/-- The order complex of the subposet `S`. -/
def ordC (S : α → Prop) (s : Finset α) : Prop := (∀ x ∈ s, S x) ∧ ∀ x ∈ s, ∀ y ∈ s, x ≤ y ∨ y ≤ x

theorem isCplx_ordC (S : α → Prop) : IsCplx (ordC S) :=
  ⟨⟨by simp, by simp⟩, fun s t hs hts => ⟨fun x hx => hs.1 x (hts hx), fun x hx y hy => hs.2 x (hts hx) y (hts hy)⟩⟩

theorem ordC_single {S : α → Prop} {x : α} : ordC S {x} ↔ S x := by simp [ordC]

theorem link_ordC {S : α → Prop} {v : α} (hv : S v) :
    link (ordC S) v = ordC fun x => S x ∧ (x < v ∨ v < x) := by
  apply cplx_ext; intro s
  simp only [link, ordC, Finset.forall_mem_insert]
  constructor
  · rintro ⟨h1, ⟨_, h2⟩, h3, h4⟩
    refine ⟨fun x hx => ⟨h2 x hx, ?_⟩, fun x hx y hy => (h4 x hx).2 y hy⟩
    have hne : x ≠ v := fun e => h1 (e ▸ hx)
    exact ((h4 x hx).1).imp (fun h => lt_of_le_of_ne h hne) (fun h => lt_of_le_of_ne h hne.symm)
  · rintro ⟨h1, h2⟩
    have h3 : ∀ x ∈ s, x ≤ v ∨ v ≤ x := fun x hx => (h1 x hx).2.imp le_of_lt le_of_lt
    refine ⟨fun h => ?_, ⟨hv, fun x hx => (h1 x hx).1⟩, ⟨Or.inl le_rfl, fun x hx => (h3 x hx).symm⟩,
      fun x hx => ⟨h3 x hx, h2 x hx⟩⟩
    rcases (h1 v h).2 with h | h <;> exact lt_irrefl _ h

theorem without_ordC (S X : α → Prop) : without (ordC S) X = ordC fun x => S x ∧ ¬ X x := by
  apply cplx_ext; intro s; simp only [without, ordC]
  exact ⟨fun h => ⟨fun x hx => ⟨h.1.1 x hx, h.2 x hx⟩, h.1.2⟩,
    fun h => ⟨⟨fun x hx => (h.1 x hx).1, h.2⟩, fun x hx => (h.1 x hx).2⟩⟩

/-- Acyclicity of the order complex of `S`. -/
def PAcyc (S : α → Prop) (k : ℕ) : Prop := @Acyc α (Orient.ofLT α) (ordC S) k

theorem PAcyc.mono {S : α → Prop} {k l : ℕ} (h : PAcyc S k) (hl : l ≤ k) : PAcyc S l :=
  @Acyc.mono α (Orient.ofLT α) _ _ _ h hl

theorem pacyc_zero (S : α → Prop) : PAcyc S 0 := @acyc_zero α (Orient.ofLT α) _

theorem PAcyc.congr {S T : α → Prop} {k : ℕ} (h : PAcyc S k) (hST : ∀ x, S x ↔ T x) : PAcyc T k := by
  rwa [show T = S from funext fun x => propext (hST x).symm]

/-- A poset with an element comparable to all others is acyclic. -/
theorem pacyc_cone {S : α → Prop} {v : α} (hv : S v) (h : ∀ x, S x → x ≤ v ∨ v ≤ x) (k : ℕ) : PAcyc S k := by
  refine @acyc_cone α (Orient.ofLT α) _ v (fun s hs => ?_) k
  simp only [ordC, Finset.forall_mem_insert]
  exact ⟨⟨hv, hs.1⟩, ⟨Or.inl le_rfl, fun x hx => (h x (hs.1 x hx)).symm⟩,
    fun x hx => ⟨h x (hs.1 x hx), hs.2 x hx⟩⟩

theorem anti_ordC {S X : α → Prop} (hX : ∀ x y, S x → S y → X x → X y → x < y → False) :
    ∀ s, ordC S s → ∀ x ∈ s, ∀ y ∈ s, X x → X y → x = y := by
  intro s hs x hx y hy h1 h2
  by_contra hne
  rcases hs.2 x hx y hy with h | h
  · exact hX x y (hs.1 x hx) (hs.1 y hy) h1 h2 (lt_of_le_of_ne h hne)
  · exact hX y x (hs.1 y hy) (hs.1 x hx) h2 h1 (lt_of_le_of_ne h (Ne.symm hne))

/-- Attach an antichain `X` to `S`. -/
theorem pacyc_attach {S X : α → Prop} {k : ℕ} (hX : ∀ x y, X x → X y → x < y → False)
    (h0 : PAcyc S k) (hL : ∀ x, X x → PAcyc (fun y => S y ∧ (y < x ∨ x < y)) (k - 1))
    (hdis : ∀ x, X x → ¬ S x) : PAcyc (fun x => S x ∨ X x) k := by
  refine @acyc_attach_anti α (Orient.ofLT α) _ (isCplx_ordC _) X k
    (anti_ordC fun x y _ _ => hX x y) ?_ fun x hx _ => ?_
  · rw [without_ordC]
    exact h0.congr fun x => ⟨fun h => ⟨Or.inl h, fun h' => hdis x h' h⟩, fun h => h.1.resolve_right h.2⟩
  · rw [link_ordC (S := fun x => S x ∨ X x) (Or.inr hx)]
    refine (hL x hx).congr fun y => and_congr_left fun hy => ⟨Or.inl, fun h => h.resolve_right fun h' => ?_⟩
    exact hy.elim (hX y x h' hx) (hX x y hx h')

/-- Remove an antichain `X` from `S`. -/
theorem pacyc_remove {S X : α → Prop} {k : ℕ} (hX : ∀ x y, S x → S y → X x → X y → x < y → False)
    (h : PAcyc S (k + 1)) (hL : ∀ x, S x → X x → PAcyc (fun y => S y ∧ (y < x ∨ x < y)) k) :
    PAcyc (fun x => S x ∧ ¬ X x) k := by
  unfold PAcyc; rw [← without_ordC]
  refine @acyc_remove_anti α (Orient.ofLT α) _ (isCplx_ordC _) X k (anti_ordC hX) h fun x hx hS => ?_
  rw [ordC_single] at hS; rw [link_ordC hS]; exact hL x hS hx

end Poset
end
end AcyclicityTheory
