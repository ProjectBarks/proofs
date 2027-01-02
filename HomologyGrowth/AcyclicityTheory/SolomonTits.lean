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

public import HomologyGrowth.AcyclicityTheory.Attach

@[expose] public section

/-!
# The Solomon-Tits theorem and rank selection

For a finite-dimensional vector space over a division ring, the poset of subspaces strictly
between `A` and `B` whose dimension lies in a set `R` of `r` admissible dimensions is
`(r-2)`-acyclic (`pacyc_sel`). The proof avoids the Künneth formula by showing the stronger
statement that joining this poset to any `b`-acyclic context raises acyclicity by `r`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.openClassical false

namespace AcyclicityTheory

noncomputable section
open Classical

/-- A ranked modular lattice in which every strict inequality contains a cover. -/
structure Ranked (α : Type*) [Lattice α] where
  rk : α → ℕ
  lt_rk : ∀ {a b : α}, a < b → rk a < rk b
  mod : ∀ a b : α, rk (a ⊔ b) + rk (a ⊓ b) = rk a + rk b
  cover : ∀ {a b : α}, a < b → ∃ l, a < l ∧ l ≤ b ∧ rk l = rk a + 1

namespace Ranked
variable {α : Type*} [Lattice α] (G : Ranked α)

theorem le_rk {a b : α} (h : a ≤ b) : G.rk a ≤ G.rk b :=
  h.eq_or_lt.elim (fun e => e ▸ le_rfl) fun h => (G.lt_rk h).le

theorem eq_of_le {a b : α} (h : a ≤ b) (h' : G.rk b ≤ G.rk a) : a = b :=
  h.eq_or_lt.resolve_right fun h => absurd (G.lt_rk h) (not_lt.2 h')

theorem lt_of_le {a b : α} (h : a ≤ b) (h' : G.rk a < G.rk b) : a < b :=
  lt_of_le_of_ne h fun e => by rw [e] at h'; exact lt_irrefl _ h'

/-- A context for the interval `(A, B)`. -/
def Ctx (A B : α) (T : α → Prop) : Prop := ∀ t, T t → t ≤ A ∨ B ≤ t

/-- The rank-selected interval. -/
def Sel (A B : α) (R : Finset ℕ) (W : α) : Prop := A < W ∧ W < B ∧ G.rk W ∈ R

theorem Ctx.cmp {A B W t : α} {T : α → Prop} (hT : Ctx A B T) (hA : A ≤ W) (hB : W ≤ B) (ht : T t) :
    t ≤ W ∨ W ≤ t := (hT t ht).imp (fun h => h.trans hA) (fun h => hB.trans h)

theorem Ctx.cmp' {A B W t : α} {T : α → Prop} (hT : Ctx A B T) (hA : A < W) (hB : W < B) (ht : T t) :
    t < W ∨ W < t := (hT t ht).imp (fun h => lt_of_le_of_lt h hA) (fun h => lt_of_lt_of_le hB h)

theorem Ctx.not_mem {A B W : α} {T : α → Prop} (hT : Ctx A B T) (hA : A < W) (hB : W < B) : ¬ T W :=
  fun h => (hT W h).elim (not_le_of_gt hA) (not_le_of_gt hB)

theorem Ctx.mono {A B A' B' : α} {T : α → Prop} (hT : Ctx A B T) (hA : A ≤ A') (hB : B' ≤ B) :
    Ctx A' B' T := fun t ht => (hT t ht).imp (fun h => h.trans hA) (fun h => hB.trans h)

theorem sup_rk {A L W : α} (hAL : A < L) (hL : G.rk L = G.rk A + 1) (hW : A ≤ W) (hnL : ¬ L ≤ W) :
    G.rk (W ⊔ L) = G.rk W + 1 := by
  have e : W ⊓ L = A := (G.eq_of_le (le_inf hW hAL.le) (by
    by_contra h
    have : W ⊓ L = L := G.eq_of_le inf_le_right (by omega)
    exact hnL (inf_eq_right.1 this))).symm
  have := G.mod W L; rw [e] at this; omega

/-- The part of the interval consisting of elements whose join with `L` is proper. -/
def Near (A B L W : α) : Prop := A < W ∧ W ⊔ L < B

theorem near_stable (m : ℕ) : ∀ (A B L : α), G.rk B - G.rk A = m → A < L → L < B →
    G.rk L = G.rk A + 1 → ∀ (T : α → Prop), Ctx A B T → ∀ k, PAcyc (fun W => Near A B L W ∨ T W) k := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro A B L hm hAL hLB hL T hT k
  let Q : ℕ → α → Prop := fun j W => (Near A B L W ∧ (L ≤ W ∨ j < G.rk W)) ∨ T W
  have hQ : ∀ i, PAcyc (Q (G.rk B - i)) k := by
    intro i
    induction i with
    | zero =>
      refine pacyc_cone (k := k) (S := Q (G.rk B - 0)) (v := L) (Or.inl ⟨⟨hAL, by simpa using hLB⟩, Or.inl le_rfl⟩) fun W hW => ?_
      rcases hW with ⟨hW, h | h⟩ | hW
      · exact Or.inr h
      · have := G.lt_rk (lt_of_le_of_lt le_sup_left hW.2); omega
      · exact hT.cmp hAL.le hLB.le hW
    | succ i ih' =>
      set j := G.rk B - i with hj
      let X : α → Prop := fun W => Near A B L W ∧ ¬ L ≤ W ∧ G.rk W = j
      have := pacyc_attach (S := Q j) (X := X)
        (fun x y hx hy h => by have := G.lt_rk h; have := hx.2.2; have := hy.2.2; omega)
        ih' (fun W hW => ?_) (fun W hW h => ?_)
      · by_cases hi : G.rk B ≤ i
        · -- j = 0 and nothing has rank 0 strictly above A
          rw [show G.rk B - (i + 1) = j by omega]
          exact ih'
        refine this.congr fun W => ?_
        have hj' : G.rk B - (i + 1) + 1 = j := by omega
        constructor
        · rintro ((⟨h1, h2⟩ | h1) | h1)
          · exact Or.inl ⟨h1, h2.imp_right fun h => by omega⟩
          · exact Or.inr h1
          · exact Or.inl ⟨h1.1, Or.inr (by have := h1.2.2; omega)⟩
        · rintro (⟨h1, h2⟩ | h1)
          · by_cases h3 : L ≤ W
            · exact Or.inl (Or.inl ⟨h1, Or.inl h3⟩)
            have h4 := h2.resolve_left h3
            by_cases h5 : G.rk W = j
            · exact Or.inr ⟨h1, h3, h5⟩
            · exact Or.inl (Or.inl ⟨h1, Or.inr (by omega)⟩)
          · exact Or.inl (Or.inr h1)
      · have hs := G.sup_rk hAL hL hW.1.1.le hW.2.1
        have hWs : W < W ⊔ L := G.lt_of_le le_sup_left (by omega)
        have h1 := G.lt_rk hW.1.1
        have h2 := G.lt_rk hW.1.2
        refine (ih _ (by omega) W B (W ⊔ L) rfl hWs hW.1.2 hs T (hT.mono hW.1.1.le le_rfl) _).congr fun U => ?_
        have hWB : W < B := lt_of_le_of_lt le_sup_left hW.1.2
        constructor
        · rintro (⟨h3, h4⟩ | h3)
          · rw [← sup_assoc, sup_eq_left.2 h3.le] at h4
            exact ⟨Or.inl ⟨⟨hW.1.1.trans h3, h4⟩, Or.inr (hW.2.2 ▸ G.lt_rk h3)⟩, Or.inr h3⟩
          · exact ⟨Or.inr h3, hT.cmp' hW.1.1 hWB h3⟩
        · rintro ⟨(⟨h3, h4⟩ | h3), h5 | h5⟩
          · have := G.lt_rk h5; have := hW.2.2
            rcases h4 with h4 | h4
            · exact absurd (h4.trans h5.le) hW.2.1
            · omega
          · exact Or.inl ⟨h5, by rw [← sup_assoc, sup_eq_left.2 h5.le]; exact h3.2⟩
          · exact Or.inr h3
          · exact Or.inr h3
      · rcases h with ⟨_, h | h⟩ | h
        · exact hW.2.1 h
        · have := hW.2.2; omega
        · exact hT.not_mem hW.1.1 (lt_of_le_of_lt le_sup_left hW.1.2) h
  refine (hQ (G.rk B)).congr fun W => or_congr_left ⟨fun h => h.1, fun h => ⟨h, Or.inr ?_⟩⟩
  have := G.lt_rk h.1; omega

/-- Solomon-Tits in a context. -/
theorem full_stable (m : ℕ) : ∀ (A B : α), A ≤ B → G.rk B - G.rk A = m → ∀ (T : α → Prop) (b : ℕ),
    Ctx A B T → PAcyc T b → PAcyc (fun W => (A < W ∧ W < B) ∨ T W) (m - 1 + b) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro A B hAB hm T b hT hb
  by_cases hm1 : m ≤ 1
  · rw [show m - 1 + b = b by omega]
    refine hb.congr fun W => ⟨Or.inr, fun h => h.resolve_left fun h => ?_⟩
    have := G.lt_rk h.1; have := G.lt_rk h.2; omega
  obtain ⟨L, hAL, hLB, hL⟩ := G.cover (G.lt_of_le hAB (by omega))
  have hLB' : L < B := G.lt_of_le hLB (by omega)
  let X : α → Prop := fun W => (A < W ∧ W < B) ∧ W ⊔ L = B
  have hX : ∀ W, X W → G.rk W + 1 = G.rk B := by
    intro W hW
    have hnL : ¬ L ≤ W := fun h => hW.1.2.ne ((sup_eq_left.2 h).symm.trans hW.2)
    rw [← G.sup_rk hAL hL hW.1.1.le hnL, hW.2]
  refine (pacyc_attach (X := X) (fun x y hx hy h => by have := G.lt_rk h; have := hX x hx; have := hX y hy; omega)
    (G.near_stable m A B L hm hAL hLB' hL T hT _) (fun W hW => ?_) (fun W hW h => ?_)).congr fun W => ?_
  · have := hX W hW
    rw [show m - 1 + b - 1 = G.rk W - G.rk A - 1 + b by omega]
    refine (ih _ (by omega) A W hW.1.1.le rfl T b (hT.mono le_rfl hW.1.2.le) hb).congr fun U => ?_
    constructor
    · rintro (⟨h1, h2⟩ | h1)
      · exact ⟨Or.inl ⟨h1, G.lt_of_le (sup_le (h2.le.trans hW.1.2.le) hLB) (by
          have := G.lt_rk h2
          by_cases hLU : L ≤ U
          · rw [sup_eq_left.2 hLU]; omega
          · rw [G.sup_rk hAL hL h1.le hLU]; omega)⟩, Or.inl h2⟩
      · exact ⟨Or.inr h1, hT.cmp' hW.1.1 hW.1.2 h1⟩
    · rintro ⟨(h1 | h1), h2 | h2⟩
      · exact Or.inl ⟨h1.1, h2⟩
      · exact absurd (hW.2 ▸ sup_le_sup_right h2.le L) (not_le_of_gt h1.2)
      · exact Or.inr h1
      · exact Or.inr h1
  · rcases h with h | h
    · exact h.2.ne hW.2
    · exact hT.not_mem hW.1.1 hW.1.2 h
  · constructor
    · rintro ((h | h) | h)
      · exact Or.inl ⟨h.1, lt_of_le_of_lt le_sup_left h.2⟩
      · exact Or.inr h
      · exact Or.inl h.1
    · rintro (h | h)
      · rcases (sup_le h.2.le hLB).eq_or_lt with e | e
        · exact Or.inr ⟨h, e⟩
        · exact Or.inl (Or.inl ⟨h.1, e⟩)
      · exact Or.inl (Or.inr h)

/-- Rank selection in a context. -/
theorem sel_stable (m : ℕ) : ∀ (A B : α), A ≤ B → G.rk B - G.rk A = m → ∀ (o : ℕ) (R : Finset ℕ),
    R ⊆ Finset.Ioo (G.rk A) (G.rk B) → (Finset.Ioo (G.rk A) (G.rk B) \ R).card = o →
    ∀ (T : α → Prop) (b : ℕ), Ctx A B T → PAcyc T b →
    PAcyc (fun W => G.Sel A B R W ∨ T W) (R.card + b) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro A B hAB hm o
  induction o with
  | zero =>
    intro R hR ho T b hT hb
    have e : R = Finset.Ioo (G.rk A) (G.rk B) :=
      Finset.Subset.antisymm hR (Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 ho))
    rw [e, Nat.card_Ioo, show G.rk B - G.rk A - 1 = m - 1 by omega]
    exact (G.full_stable m A B hAB hm T b hT hb).congr fun W => or_congr_left
      ⟨fun h => ⟨h.1, h.2, Finset.mem_Ioo.2 ⟨G.lt_rk h.1, G.lt_rk h.2⟩⟩, fun h => ⟨h.1, h.2.1⟩⟩
  | succ o iho =>
    intro R hR ho T b hT hb
    obtain ⟨d, hd⟩ := Finset.card_pos.1 (show 0 < (Finset.Ioo (G.rk A) (G.rk B) \ R).card by omega)
    rw [Finset.mem_sdiff] at hd
    have hd' := Finset.mem_Ioo.1 hd.1
    have hQ := iho (insert d R) (Finset.insert_subset hd.1 hR)
      (by rw [Finset.sdiff_insert, Finset.card_erase_of_mem (Finset.mem_sdiff.2 hd), ho]; rfl) T b hT hb
    rw [Finset.card_insert_of_notMem hd.2, add_right_comm] at hQ
    refine (pacyc_remove (X := fun W => G.rk W = d ∧ A < W ∧ W < B)
      (fun x y _ _ hx hy h => by have := G.lt_rk h; have := hx.1; have := hy.1; omega) hQ ?_).congr fun W => ?_
    · rintro W - ⟨rfl, hAW, hWB⟩
      have h1 := G.lt_rk hAW; have h2 := G.lt_rk hWB
      let R1 := R.filter (· < G.rk W)
      let R2 := R.filter (G.rk W < ·)
      have c1 : R1.card + R2.card = R.card := by
        rw [← Finset.card_filter_add_card_filter_not (s := R) (· < G.rk W)]
        congr 2; apply Finset.filter_congr; intro x hx
        have : x ≠ G.rk W := fun e => hd.2 (e ▸ hx); omega
      have s1 : R1 ⊆ Finset.Ioo (G.rk A) (G.rk W) := fun x hx => by
        rw [Finset.mem_filter] at hx; exact Finset.mem_Ioo.2 ⟨(Finset.mem_Ioo.1 (hR hx.1)).1, hx.2⟩
      have s2 : R2 ⊆ Finset.Ioo (G.rk W) (G.rk B) := fun x hx => by
        rw [Finset.mem_filter] at hx; exact Finset.mem_Ioo.2 ⟨hx.2, (Finset.mem_Ioo.1 (hR hx.1)).2⟩
      have up := ih _ (by omega) W B hWB.le rfl _ R2 s2 rfl T b (hT.mono hAW.le le_rfl) hb
      have lo := ih _ (by omega) A W hAW.le rfl _ R1 s1 rfl _ _
        (fun t ht => ht.elim (fun h => Or.inr h.1.le) (hT.mono le_rfl hWB.le t)) up
      rw [← add_assoc, c1] at lo
      refine lo.congr fun U => ?_
      simp only [Sel, R1, R2, Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro (⟨h3, h4, h5, -⟩ | ⟨h3, h4, h5, -⟩ | h3)
        · exact ⟨Or.inl ⟨h3, h4.trans hWB, Or.inr h5⟩, Or.inl h4⟩
        · exact ⟨Or.inl ⟨hAW.trans h3, h4, Or.inr h5⟩, Or.inr h3⟩
        · exact ⟨Or.inr h3, hT.cmp' hAW hWB h3⟩
      · rintro ⟨⟨h3, h4, h5⟩ | h3, h6 | h6⟩
        · have := G.lt_rk h6; exact Or.inl ⟨h3, h6, h5.resolve_left (by omega), this⟩
        · have := G.lt_rk h6; exact Or.inr (Or.inl ⟨h6, h4, h5.resolve_left (by omega), this⟩)
        · exact Or.inr (Or.inr h3)
        · exact Or.inr (Or.inr h3)
    · simp only [Sel, Finset.mem_insert]
      constructor
      · rintro ⟨⟨h1, h2, h3⟩ | h1, h4⟩
        · exact Or.inl ⟨h1, h2, h3.resolve_left fun e => h4 ⟨e, h1, h2⟩⟩
        · exact Or.inr h1
      · rintro (⟨h1, h2, h3⟩ | h1)
        · exact ⟨Or.inl ⟨h1, h2, Or.inr h3⟩, fun e => hd.2 (e.1 ▸ h3)⟩
        · exact ⟨Or.inr h1, fun e => hT.not_mem e.2.1 e.2.2 h1⟩

/-- Lemma 4.3: the rank-selected interval is `(R.card - 2)`-acyclic. -/
theorem pacyc_sel {A B : α} (hAB : A ≤ B) {R : Finset ℕ} (hR : R ⊆ Finset.Ioo (G.rk A) (G.rk B)) :
    PAcyc (G.Sel A B R) R.card :=
  (G.sel_stable _ A B hAB rfl _ R hR rfl (fun _ => False) 0 (fun _ h => h.elim) (pacyc_zero _)).congr
    fun W => by simp

/-- Solomon-Tits: the open interval `(A, B)` is `(rk B - rk A - 3)`-acyclic. -/
theorem pacyc_Ioo {A B : α} (hAB : A ≤ B) : PAcyc (fun W => A < W ∧ W < B) (G.rk B - G.rk A - 1) :=
  (G.full_stable _ A B hAB rfl (fun _ => False) 0 (fun _ h => h.elim) (pacyc_zero _)).congr
    fun W => by simp

end Ranked

section Subspaces
variable (D V : Type*) [DivisionRing D] [AddCommGroup V] [Module D V] [Module.Finite D V]

/-- The ranked lattice of subspaces of a finite-dimensional vector space. -/
def subspaces : Ranked (Submodule D V) where
  rk W := Module.finrank D W
  lt_rk h := Submodule.finrank_lt_finrank_of_lt h
  mod a b := Submodule.finrank_sup_add_finrank_inf_eq a b
  cover {a b} h := by
    obtain ⟨x, hxb, hxa⟩ := IsConcreteLE.exists_of_lt h
    have hx : x ≠ 0 := fun e => hxa (e ▸ a.zero_mem)
    refine ⟨a ⊔ Submodule.span D {x}, ?_, sup_le h.le ((Submodule.span_singleton_le_iff_mem _ _).2 hxb), ?_⟩
    · exact lt_of_le_of_ne le_sup_left fun e => hxa (e ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self x))
    · have h1 := Submodule.finrank_sup_add_finrank_inf_eq a (Submodule.span D {x})
      have h2 : a ⊓ Submodule.span D {x} = ⊥ := by
        rw [eq_bot_iff]; intro y hy
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy.2
        by_cases hc : c = 0
        · simp [hc]
        · exact absurd ((a.smul_mem_iff hc).1 hy.1) hxa
      rw [h2, finrank_bot, finrank_span_singleton hx] at h1; simpa using h1

variable {D V}

/-- **Solomon-Tits.** The poset of proper nonzero subspaces of an `m`-dimensional space is
`(m-3)`-acyclic. -/
theorem solomon_tits : PAcyc (fun W : Submodule D V => ⊥ < W ∧ W < ⊤) (Module.finrank D V - 1) := by
  simpa [subspaces] using (subspaces D V).pacyc_Ioo (bot_le : (⊥ : Submodule D V) ≤ ⊤)

/-- **Lemma 4.3.** -/
theorem rank_selection {A B : Submodule D V} (hAB : A ≤ B) {R : Finset ℕ}
    (hR : R ⊆ Finset.Ioo (Module.finrank D A) (Module.finrank D B)) :
    PAcyc (fun W : Submodule D V => A < W ∧ W < B ∧ Module.finrank D W ∈ R) R.card :=
  (subspaces D V).pacyc_sel hAB hR

end Subspaces
end
end AcyclicityTheory
