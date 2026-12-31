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

public import Mathlib

/-! Abstract systems of nested walls. A configuration chooses a side of every wall. Moving from a
base configuration to another one accumulates the product of the jumps of the walls crossed, and
this product changes by one jump whenever one side is flipped. -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.style.openClassical false

namespace Fried.NormalForm

noncomputable section
open Classical

/-- Walls `ι` with jumps in `Γ`; `n i j` is the side of wall `i` containing wall `j`. -/
structure WallSys (ι Γ : Type) [Group Γ] where
  g : ι → Γ
  n : ι → ι → Bool
  /-- If `k` separates `i` from `j`, then `j` and `k` lie on the same side of `i`. -/
  sep : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → n k i ≠ n k j → n i j = n i k

namespace WallSys
variable {ι Γ : Type} [Group Γ] (W : WallSys ι Γ)

/-- The jump when crossing wall `i` into side `b`. -/
def jmp (i : ι) (b : Bool) : Γ := if b then W.g i else (W.g i)⁻¹

lemma jmp_not (i : ι) (b : Bool) : W.jmp i (!b) = (W.jmp i b)⁻¹ := by cases b <;> simp [jmp]

/-- No point lies beyond `i` as seen from `j` and beyond `j` as seen from `i`. -/
def Ok (σ : ι → Bool) : Prop := ∀ i j, i ≠ j → σ i ≠ W.n i j → σ j = W.n j i

/-- The walls on which two configurations differ. -/
def dif (σ τ : ι → Bool) : Set ι := {i | σ i ≠ τ i}

/-- `τ` with side `i` flipped. -/
def flip (τ : ι → Bool) (i : ι) : ι → Bool := Function.update τ i (!τ i)

@[simp] lemma flip_self (τ : ι → Bool) (i : ι) : flip τ i i = !τ i := by simp [flip]
lemma flip_ne (τ : ι → Bool) {i j : ι} (h : j ≠ i) : flip τ i j = τ j := by simp [flip, h]
@[simp] lemma flip_flip (τ : ι → Bool) (i : ι) : flip (flip τ i) i = τ := by
  funext j; by_cases h : j = i
  · subst h; simp
  · simp [flip_ne _ h]

lemma eq_flip {τ τ' : ι → Bool} {i : ι} (h : τ' i = !τ i) (h' : ∀ j, j ≠ i → τ' j = τ j) :
    τ' = flip τ i := by
  funext j; by_cases hj : j = i
  · subst hj; simp [h]
  · rw [flip_ne _ hj, h' j hj]

lemma finite_dif_flip {o τ : ι → Bool} (h : (dif o τ).Finite) (i : ι) :
    (dif o (flip τ i)).Finite := by
  refine (h.insert i).subset fun j hj => ?_
  by_cases hji : j = i
  · exact .inl hji
  · exact .inr (by simpa [dif, flip_ne _ hji] using hj)

lemma dif_trans {σ τ ρ : ι → Bool} (h : (dif σ τ).Finite) (h' : (dif τ ρ).Finite) :
    (dif σ ρ).Finite :=
  (h.union h').subset fun i hi => by
    by_contra hc
    simp only [Set.mem_union, dif, Set.mem_ofPred_eq, not_or, not_not] at hc
    exact hi (hc.1.trans hc.2)

lemma dif_symm {σ τ : ι → Bool} (h : (dif σ τ).Finite) : (dif τ σ).Finite :=
  h.subset fun _ hi e => hi e.symm

variable (o : ι → Bool)

/-- `i` is the wall of `dif o τ` farthest from `o`. -/
def Last (τ : ι → Bool) (i : ι) : Prop :=
  o i ≠ τ i ∧ ∀ j, j ≠ i → o j ≠ τ j → o j ≠ W.n j i

/-- A configuration reachable from `o`. -/
def Reach (τ : ι → Bool) : Prop := W.Ok τ ∧ (dif o τ).Finite

variable {W o}

lemma bool_aux {a b c : Bool} (h : a ≠ b) (h' : a ≠ c) : b = c := by
  cases a <;> cases b <;> cases c <;> simp_all

lemma bool_aux' {a b c : Bool} (h : a ≠ b) (h' : a = c) : b ≠ c := by
  subst h'; exact fun e => h e.symm

lemma before_or (ho : W.Ok o) {τ : ι → Bool} (hτ : W.Ok τ) {i j : ι} (hij : i ≠ j)
    (hi : o i ≠ τ i) (hj : o j ≠ τ j) : (o i ≠ W.n i j ∧ o j = W.n j i) ∨
      (o j ≠ W.n j i ∧ o i = W.n i j) := by
  by_cases h1 : o i = W.n i j
  · refine .inr ⟨fun h2 => ?_, h1⟩
    exact bool_aux' hj h2 (hτ i j hij (bool_aux' hi h1))
  · exact .inl ⟨h1, ho i j hij h1⟩

lemma Last.unique (ho : W.Ok o) {τ : ι → Bool} (hτ : W.Ok τ) {i j : ι} (hi : W.Last o τ i)
    (hj : W.Last o τ j) : i = j := by
  by_contra h
  rcases before_or ho hτ h hi.1 hj.1 with h' | h'
  · exact hi.2 j (Ne.symm h) hj.1 h'.2
  · exact hj.2 i h hi.1 h'.2

lemma exists_last (ho : W.Ok o) {τ : ι → Bool} (hτ : W.Reach o τ)
    (hne : (dif o τ).Nonempty) : ∃ i, W.Last o τ i := by
  let bef (i : ι) : Set ι := {j ∈ dif o τ | j ≠ i ∧ o j ≠ W.n j i}
  have hfin : ∀ i, (bef i).Finite := fun i => hτ.2.subset fun j hj => hj.1
  obtain ⟨i, hi, hmax⟩ := Set.exists_max_image (dif o τ) (fun i => (bef i).ncard) hτ.2 hne
  refine ⟨i, hi, fun j hji hj hc => ?_⟩
  have hoi : o i ≠ W.n i j := by
    rcases before_or ho hτ.1 (Ne.symm hji) hi hj with h | h
    · exact h.1
    · exact absurd hc h.1
  have hsub : bef i ⊂ bef j := by
    refine ⟨fun k hk => ?_, fun h => (h ⟨hi, Ne.symm hji, hoi⟩).2.1 rfl⟩
    obtain ⟨hk1, hki, hk2⟩ := hk
    have hkj : k ≠ j := by rintro rfl; exact hk2 hc
    have h1 : o i = W.n i k := ho k i hki hk2
    have h2 : W.n k j = W.n k i := W.sep k j i hkj hki hji (fun e => hoi (h1.trans e))
    exact ⟨hk1, hkj, h2 ▸ hk2⟩
  exact absurd (hmax j hj) (not_le.2 (Set.ncard_lt_ncard hsub (hfin j)))

lemma not_eq_of_ne {a b : Bool} (h : a ≠ b) : (!b) = a := by cases a <;> cases b <;> simp_all

lemma ne_not (a : Bool) : a ≠ !a := by simp

/-- Flipping back a last wall keeps the configuration reachable. -/
lemma Last.reach (ho : W.Ok o) {τ : ι → Bool} (hτ : W.Reach o τ) {i : ι} (hi : W.Last o τ i) :
    W.Reach o (flip τ i) := by
  have hoi : flip τ i i = o i := by rw [flip_self]; exact not_eq_of_ne hi.1
  refine ⟨fun a b hab h => ?_, finite_dif_flip hτ.2 i⟩
  by_cases ha : a = i
  · subst ha; rw [hoi] at h; rw [flip_ne _ (Ne.symm hab)]
    have h1 := ho a b hab h
    by_cases hb : o b = τ b
    · rwa [← hb]
    · exact absurd h1 (hi.2 b (Ne.symm hab) hb)
  · rw [flip_ne _ ha] at h
    by_cases hb : b = i
    · subst hb; rw [hoi]
      by_cases hc : o a = τ a
      · exact ho a b hab (hc ▸ h)
      · exact ho a b hab (hi.2 a ha hc)
    · rw [flip_ne _ hb]; exact hτ.1 a b hab h

lemma last_flip {τ : ι → Bool} (hτ : W.Ok τ) {i : ι} (h' : W.Ok (flip τ i)) (hi : o i = τ i) :
    W.Last o (flip τ i) i := by
  refine ⟨by rw [flip_self, hi]; exact ne_not _, fun j hji hj hc => ?_⟩
  rw [flip_ne _ hji] at hj
  have h1 : τ j ≠ W.n j i := bool_aux' hj hc
  have h2 : τ i = W.n i j := hτ j i hji h1
  have h3 : flip τ i i ≠ W.n i j := by rw [flip_self, ← h2]; exact (ne_not _).symm
  exact h1 (by simpa [flip_ne _ hji] using h' i j (Ne.symm hji) h3)

lemma ncard_flip_lt {τ : ι → Bool} (hf : (dif o τ).Finite) {i : ι} (hi : o i ≠ τ i) :
    (dif o (flip τ i)).ncard < (dif o τ).ncard := by
  refine Set.ncard_lt_ncard ⟨fun j hj => ?_, fun h => ?_⟩ hf
  · by_cases hji : j = i
    · subst hji; exact absurd (by rw [flip_self, not_eq_of_ne hi]) hj
    · simpa [dif, flip_ne _ hji] using hj
  · exact h hi (by rw [flip_self, not_eq_of_ne hi])

variable (W o)

/-- Accumulated jump from `o`, by recursion on the number of differing walls. -/
def accN : ℕ → (ι → Bool) → Γ
  | 0, _ => 1
  | m + 1, τ => if h : ∃ i, W.Last o τ i then accN m (flip τ h.choose) * W.jmp h.choose (τ h.choose)
    else 1

/-- The accumulated jump from `o` to `τ`. -/
def acc (τ : ι → Bool) : Γ := W.accN o (dif o τ).ncard τ

lemma accN_eq {m m' : ℕ} {τ : ι → Bool} (h : (dif o τ).ncard ≤ m) (h' : (dif o τ).ncard ≤ m')
    (hf : (dif o τ).Finite) : W.accN o m τ = W.accN o m' τ := by
  induction m generalizing m' τ with
  | zero =>
    cases m' with
    | zero => rfl
    | succ m' =>
      rw [accN, accN, dite_eq_right]
      rintro ⟨i, hi⟩
      have : (dif o τ).ncard = 0 := Nat.le_zero.1 h
      rw [Set.ncard_eq_zero hf] at this
      exact (this ▸ (hi.1 : i ∈ dif o τ) : i ∈ (∅ : Set ι))
  | succ m ih =>
    by_cases hl : ∃ i, W.Last o τ i
    · have hlt := ncard_flip_lt hf hl.choose_spec.1
      cases m' with
      | zero => omega
      | succ m' =>
        rw [accN, accN, dite_eq_left hl, dite_eq_left hl,
          ih (Nat.lt_succ_iff.1 (hlt.trans_le h)) (Nat.lt_succ_iff.1 (hlt.trans_le h'))
            (finite_dif_flip hf _)]
    · cases m' with
      | zero => rw [accN, accN, dite_eq_right hl]
      | succ m' => rw [accN, accN, dite_eq_right hl, dite_eq_right hl]

variable {W o}

lemma acc_last (ho : W.Ok o) {τ : ι → Bool} (hτ : W.Reach o τ) {i : ι} (hi : W.Last o τ i) :
    W.acc o τ = W.acc o (flip τ i) * W.jmp i (τ i) := by
  have hlt := ncard_flip_lt hτ.2 hi.1
  obtain ⟨m, hm⟩ : ∃ m, (dif o τ).ncard = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
  have hl : ∃ i, W.Last o τ i := ⟨i, hi⟩
  have e := Last.unique ho hτ.1 hl.choose_spec hi
  rw [acc, hm, accN, dite_eq_left hl, e, acc]
  rw [accN_eq W o (m' := (dif o (flip τ i)).ncard) (by omega) le_rfl (finite_dif_flip hτ.2 i)]

/-- **Flipping one side** multiplies the accumulated jump by the jump of that wall. -/
lemma acc_flip (ho : W.Ok o) {τ : ι → Bool} {i : ι} (hτ : W.Reach o τ)
    (h' : W.Reach o (flip τ i)) : W.acc o (flip τ i) = W.acc o τ * W.jmp i (!τ i) := by
  by_cases hi : o i = τ i
  · rw [acc_last ho h' (last_flip hτ.1 h'.1 hi), flip_flip, flip_self]
  · have hl := last_flip (o := o) h'.1 (i := i) (by rw [flip_flip]; exact hτ.1)
      (by rw [flip_self, not_eq_of_ne hi])
    rw [flip_flip] at hl
    rw [acc_last ho hτ hl, jmp_not, mul_inv_cancel_right]

/-- The jump product from `σ` to `τ`. -/
def phi (W : WallSys ι Γ) (o σ τ : ι → Bool) : Γ := (W.acc o σ)⁻¹ * W.acc o τ

lemma phi_self (σ : ι → Bool) : W.phi o σ σ = 1 := inv_mul_cancel _

lemma phi_flip_left (ho : W.Ok o) {σ τ : ι → Bool} {i : ι} (hσ : W.Reach o σ)
    (h' : W.Reach o (flip σ i)) : W.phi o (flip σ i) τ = (W.jmp i (!σ i))⁻¹ * W.phi o σ τ := by
  rw [phi, phi, acc_flip ho hσ h', mul_inv_rev, mul_assoc]

lemma phi_flip_right (ho : W.Ok o) {σ τ : ι → Bool} {i : ι} (hτ : W.Reach o τ)
    (h' : W.Reach o (flip τ i)) : W.phi o σ (flip τ i) = W.phi o σ τ * W.jmp i (!τ i) := by
  rw [phi, phi, acc_flip ho hτ h', mul_assoc]

end WallSys
end
end Fried.NormalForm
