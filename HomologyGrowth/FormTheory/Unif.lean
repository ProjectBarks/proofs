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

public import HomologyGrowth.FormTheory.Recur

@[expose] public section

/-!
# The uniform case (Proposition 4.4)
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.openClassical false

namespace FormTheory

open Module Submodule HomologyGrowth Shared

noncomputable section

/-- `d ≡ 0` or `d ≡ -1` modulo `s + 1`. -/
def Good (s d : ℕ) : Prop := d % (s + 1) = 0 ∨ d % (s + 1) = s

instance (s d : ℕ) : Decidable (Good s d) := by unfold Good; infer_instance

theorem wUnif_le_add {s a b : ℕ} (hs : 1 ≤ s) (ha : Good s a) (hab : a ≤ b) :
    wUnif s b ≤ wUnif s a + wUnif s (b - a) := by
  unfold wUnif
  have hc : 0 < s + 1 := Nat.succ_pos s
  have hdm := Nat.div_add_mod a (s + 1)
  have hlt := Nat.mod_lt a hc
  obtain ⟨i, hi, hle⟩ : ∃ i, (a + 1) / (s + 1) = i ∧ a ≤ (s + 1) * i := by
    rcases ha with h | h
    · refine ⟨a / (s + 1), ?_, by omega⟩
      apply Nat.div_eq_of_lt_le
      · rw [mul_comm]; omega
      · rw [add_mul, mul_comm, one_mul]
        omega
    · refine ⟨a / (s + 1) + 1, ?_, by rw [mul_add]; omega⟩
      rw [show a + 1 = (s + 1) * (a / (s + 1) + 1) by rw [mul_add]; omega,
        Nat.mul_div_cancel_left _ hc]
  rw [hi]
  have : (b + 1) / (s + 1) ≤ (b - a + 1 + (s + 1) * i) / (s + 1) := Nat.div_le_div_right (by omega)
  rw [Nat.add_mul_div_left _ _ hc] at this
  omega

/-- The selected ranks. -/
def ranks (s N : ℕ) : Finset ℕ := (Finset.Ioo 0 N).filter (Good s)

theorem card_ranks {s N : ℕ} (hs : 1 ≤ s) (hw : 2 ≤ wUnif s N) :
    wUnif s N ≤ (ranks s N).card := by
  have hc : 0 < s + 1 := Nat.succ_pos s
  have hN : wUnif s N * (s + 1) ≤ N + 1 := Nat.div_mul_le_self _ _
  generalize wUnif s N = w at *
  have hN2 : 2 * (s + 1) ≤ N + 1 := (Nat.mul_le_mul_right _ hw).trans hN
  let f : ℕ → ℕ := fun i ↦ if i + 1 = w then s + 1 else s + (s + 1) * i
  have hmod : ∀ i, (s + (s + 1) * i) % (s + 1) = s := fun i ↦ by
    rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt (Nat.lt_succ_self s)
  have hne : ∀ i, s + (s + 1) * i ≠ s + 1 := fun i e ↦ by
    have := hmod i; rw [e] at this; simp at this; omega
  have := Finset.card_le_card_of_injOn (s := Finset.range w) (t := ranks s N) f ?_ ?_
  · simpa using this
  · intro i hi
    rw [Finset.coe_range, Set.mem_Iio] at hi
    rw [Finset.mem_coe, ranks, Finset.mem_filter, Finset.mem_Ioo]
    by_cases h : i + 1 = w
    · simp only [f, h, ite_true]
      exact ⟨⟨by omega, by omega⟩, Or.inl (Nat.mod_self _)⟩
    · simp only [f, h, ite_false]
      have h2 : (s + 1) * (i + 2) ≤ (s + 1) * w := Nat.mul_le_mul_left _ (by omega)
      rw [mul_add, mul_comm (s + 1) w] at h2
      exact ⟨⟨by omega, by omega⟩, Or.inr (hmod i)⟩
  · intro i _ j _ hij
    simp only [f] at hij
    split_ifs at hij
    · omega
    · exact absurd hij.symm (hne j)
    · exact absurd hij (hne i)
    · exact Nat.eq_of_mul_eq_mul_left hc (Nat.add_left_cancel hij)

attribute [local instance] subAct

open Classical

variable {X : Sp} [Eps X]

theorem fam_of_list {L : List X.Sub} (h : L.Pairwise fun b c ↦ c ≤ (fm X).perp b) :
    Fam L.toFinset := by
  intro b hb c hc hne
  rw [List.mem_toFinset] at hb hc
  induction h with
  | nil => simp at hb
  | @cons a L ha _ ih =>
    rcases List.mem_cons.mp hb with h1 | h1 <;> rcases List.mem_cons.mp hc with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · rw [h1]; exact ha c h2
    · rw [h2]; exact (fm X).le_perp_comm.mp (ha b h1)
    · exact ih h1 h2

theorem sup_spanF_flag {A U : X.Sub} {l : List X.Sub} (h : Flag A U l) :
    A ⊔ spanF (flagBlocks U A l).toFinset = U := by
  induction l generalizing A with
  | nil =>
    simp only [flagBlocks, List.toFinset_cons, List.toFinset_nil, spanF_insert, spanF_empty,
      sup_bot_eq]
    exact sup_block h.1 h.2.2.1
  | cons W l ih =>
    rw [flagBlocks, List.toFinset_cons, spanF_insert, ← sup_assoc,
      sup_block h.1 (h.2.2.2.2 W (by simp)).1.le, ih h.tail]

theorem flagBlocks_ne_bot {A U : X.Sub} {l : List X.Sub} (h : Flag A U l) (hlt : A < U) :
    ∀ b ∈ flagBlocks U A l, b ≠ ⊥ := by
  induction l generalizing A with
  | nil =>
    intro b hb
    simp only [flagBlocks, List.mem_singleton] at hb
    subst hb; exact Form.block_ne_bot h.1 hlt
  | cons W l ih =>
    intro b hb
    obtain ⟨h1, h2, -⟩ := h.2.2.2.2 W (by simp)
    rcases List.mem_cons.mp hb with rfl | hb
    · exact Form.block_ne_bot h.1 h1
    · exact ih h.tail h2 b hb

theorem nodup_flag (ha : (fm X).Aniso) {A U : X.Sub} {l : List X.Sub} (h : Flag A U l)
    (hlt : A < U) : (flagBlocks U A l).Nodup := by
  refine (flagBlocks_pairwise h).imp_of_mem fun {b c} hb _ hbc e ↦ ?_
  subst e
  exact flagBlocks_ne_bot h hlt b hb (eq_bot_iff.mpr ((le_inf le_rfl hbc).trans
    (Disjoint.le_bot (nd ha b))))

theorem wUnif_flag {s : ℕ} (hs : 1 ≤ s) {A U : X.Sub} {l : List X.Sub} (h : Flag A U l)
    (hA : Good s (X.dim A)) (hl : ∀ W ∈ l, Good s (X.dim W)) :
    wUnif s (X.dim U) ≤ wUnif s (X.dim A) +
      ((flagBlocks U A l).map fun b ↦ wUnif s (X.dim b)).sum := by
  induction l generalizing A with
  | nil =>
    simp only [flagBlocks, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have : X.dim ((fm X).block A U) = X.dim U - X.dim A := Form.finrank_block h.1 h.2.2.1
    rw [this]; exact wUnif_le_add hs hA (dim_mono X h.2.2.1)
  | cons W l ih =>
    simp only [flagBlocks, List.map_cons, List.sum_cons]
    have hAW := (h.2.2.2.2 W (by simp)).1.le
    have : X.dim ((fm X).block A W) = X.dim W - X.dim A := Form.finrank_block h.1 hAW
    rw [this]
    have h1 := wUnif_le_add hs hA (dim_mono X hAW)
    have h2 := ih h.tail (hl W (by simp)) fun V hV ↦ hl V (by simp [hV])
    omega

/-- The rank-selected poset of subspaces of `U`. -/
def selP (s : ℕ) (U : X.Sub) : Set X.Sub :=
  {W | ⊥ < W ∧ W < U ∧ finrank X.Dᵐᵒᵖ W ∈ ranks s (X.dim U)}

theorem flag_sel (ha : (fm X).Aniso) {s : ℕ} {U : X.Sub} {l : List X.Sub}
    (hl : l ∈ ordC (selP s U)) : Flag ⊥ U l :=
  ⟨nd ha _, nd ha _, bot_le, hl.1, fun W hW ↦ ⟨(hl.2 W hW).1, (hl.2 W hW).2.1, nd ha _⟩⟩

/-- Proposition 4.4. -/
def recUnif (hsel : SelC) (ha : (fm X).Aniso) {s : ℕ} (hs : 1 ≤ s) (Γ : Subgroup X.Grp)
    (hinf : ∀ U, 1 ≤ wUnif s (X.dim U) → ∃ g, X.InU Γ U g ∧ ¬ IsOfFinOrder g) :
    Rec Γ (fun U ↦ wUnif s (X.dim U)) X.Sub where
  pos U h e := by
    subst e
    rw [dim_bot, wUnif, Nat.div_eq_of_lt (by omega)] at h
    exact lt_irrefl _ h
  inf := hinf
  mono g _ _ := smul_mono X g
  P := selP s
  acyc U hw := acyc_mono (hsel X.Dᵐᵒᵖ X.V ⊥ U (ranks s (X.dim U)) bot_le (by
    rw [finrank_bot]; exact Finset.filter_subset _ _)) (card_ranks hs hw)
  inv U _ g hg W hW := by
    obtain ⟨h0, h1, h2⟩ := hW
    have hlt : ∀ {A B : X.Sub}, A < B → g • A < g • B := fun {A B} h ↦
      lt_of_le_of_ne (smul_mono X g h.le) fun e ↦ h.ne (smul_left_cancel g e)
    refine ⟨smul_bot X g ▸ hlt h0, hg ▸ hlt h1, ?_⟩
    change X.dim (g • W) ∈ _
    rwa [dim_smul]
  triv U _ g hg W hW := smul_of_fix fun y hy ↦ hg y (hW.2.1.le hy)
  dec U _ l hl h1 _ := by
    obtain ⟨W, l, rfl⟩ : ∃ W l', l = W :: l' := by
      cases l with
      | nil => simp at h1
      | cons W l => exact ⟨W, l, rfl⟩
    have hfl := flag_sel ha hl
    have hbot : (fm X).block ⊥ U = U := by simp [Form.block]
    have hlt : (⊥ : X.Sub) < U := (hl.2 W (by simp)).1.trans (hl.2 W (by simp)).2.1
    refine ⟨(flagBlocks U ⊥ (W :: l)).toFinset, fam_of_list (flagBlocks_pairwise hfl),
      by simpa using sup_spanF_flag hfl, fun c hc ↦ ?_, ?_, fun g hg hgs c hc ↦ ?_,
      fun g hg ↦ mem_stabL.mpr (smul_of_flagBlocks hfl (smul_bot X g) fun b hb ↦
        hg b (List.mem_toFinset.mpr hb))⟩
    · rw [List.mem_toFinset] at hc
      have hle := (flagBlocks_spec hfl c hc).1
      have hd := flagBlocks_lt hfl c hc
      rw [hbot] at hle hd
      exact ⟨lt_of_le_of_ne hle fun e ↦ by rw [e] at hd; exact lt_irrefl _ hd,
        flagBlocks_ne_bot hfl hlt c hc⟩
    · rw [List.sum_toFinset _ (nodup_flag ha hfl hlt)]
      have := wUnif_flag hs hfl (Or.inl (by rw [dim_bot, Nat.zero_mod])) fun V hV ↦
        (Finset.mem_filter.mp (hl.2 V hV).2.2).2
      rwa [dim_bot, show wUnif s 0 = 0 from Nat.div_eq_of_lt (by omega), zero_add] at this
    · rw [List.mem_toFinset] at hc ⊢
      rwa [smul_flagBlocks (smul_bot X g) hg (mem_stabL.mp hgs) c hc]

end

end FormTheory
