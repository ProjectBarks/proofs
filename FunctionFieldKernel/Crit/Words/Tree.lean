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

public import FunctionFieldKernel.Crit.Words.Word

/-!
# Polynomial word length in groups between `Φ^J` and `Aut(Φ)^J`

This is the first half of Lemma 25. We work in the ambient group `J → MulAut Φ`. The group
`H` enters only through its generating set `S`, whose generated subgroup contains every
tuple of inner automorphisms. The isolation of one factor by commutators in a balanced tree
goes back to Babai and Seress (1992) and Dona (2022).
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace Crit.Words

open MulAut

section Simple

variable {Φ : Type*} [Group Φ] [IsSimpleGroup Φ]

/-- In a nonabelian simple group the center is trivial. -/
theorem eq_one_of_commute (hΦ : ∃ a b : Φ, a * b ≠ b * a) {z : Φ}
    (hz : ∀ x : Φ, x * z = z * x) : z = 1 := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center Φ) with h | h
  · have : z ∈ Subgroup.center Φ := Subgroup.mem_center_iff.2 hz
    rwa [h, Subgroup.mem_bot] at this
  · obtain ⟨a, b, hab⟩ := hΦ
    have : b ∈ Subgroup.center Φ := h ▸ Subgroup.mem_top b
    exact absurd (Subgroup.mem_center_iff.1 this a) hab

theorem conj_injective (hΦ : ∃ a b : Φ, a * b ≠ b * a) :
    Function.Injective (conj : Φ →* MulAut Φ) := by
  rw [injective_iff_map_eq_one]
  intro z hz
  refine eq_one_of_commute hΦ fun x => ?_
  have : z * x * z⁻¹ = x := by rw [← conj_apply, hz]; rfl
  rw [mul_inv_eq_iff_eq_mul] at this
  exact this.symm

theorem conj_ne_one (hΦ : ∃ a b : Φ, a * b ≠ b * a) {a : Φ} (ha : a ≠ 1) : conj a ≠ 1 :=
  fun h => ha (conj_injective hΦ (h.trans (map_one _).symm))

/-- The conjugates of a nontrivial element. -/
def conjugates (a : Φ) : Set Φ := {x | ∃ c : Φ, c * a * c⁻¹ = x}

theorem closure_conjugates {a : Φ} (ha : a ≠ 1) : Subgroup.closure (conjugates a) = ⊤ := by
  have : (Subgroup.closure (conjugates a)).Normal := by
    refine ⟨fun x hx g => ?_⟩
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨c, rfl⟩ := hx
      exact Subgroup.subset_closure ⟨g * c, by group⟩
    | one => simp
    | mul x y _ _ hx hy =>
      have := mul_mem hx hy
      convert this using 1; group
    | inv x _ hx =>
      have := inv_mem hx
      convert this using 1; group
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.closure (conjugates a)) with h | h
  · have : a ∈ Subgroup.closure (conjugates a) := Subgroup.subset_closure ⟨1, by simp⟩
    rw [h, Subgroup.mem_bot] at this
    exact absurd this ha
  · exact h

/-- Some conjugate of `b ≠ 1` does not commute with `a ≠ 1`. -/
theorem exists_conj_not_commute (hΦ : ∃ a b : Φ, a * b ≠ b * a) {a b : Φ} (ha : a ≠ 1)
    (hb : b ≠ 1) : ∃ c : Φ, a * (c * b * c⁻¹) ≠ (c * b * c⁻¹) * a := by
  by_contra hcon
  push Not at hcon
  refine ha (eq_one_of_commute hΦ fun x => ?_)
  have hx : x ∈ Subgroup.closure (conjugates b) := by rw [closure_conjugates hb]; trivial
  have hle : Subgroup.closure (conjugates b) ≤ Subgroup.centralizer {a} := by
    rw [Subgroup.closure_le]
    rintro _ ⟨c, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
    rintro _ rfl
    exact hcon c
  exact (Subgroup.mem_centralizer_iff.1 (hle hx) a rfl).symm

end Simple

/-- The commutator `a b a⁻¹ b⁻¹`. -/
def comm {G : Type*} [Group G] (a b : G) : G := a * b * a⁻¹ * b⁻¹

theorem comm_ne_one {G : Type*} [Group G] {a b : G} (h : a * b ≠ b * a) : comm a b ≠ 1 := by
  intro h'
  apply h
  unfold comm at h'
  rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h'
  exact h'

theorem Within.comm {G : Type*} [Group G] {S : Set G} {n m : ℕ} {a b : G}
    (ha : Within S n a) (hb : Within S m b) : Within S (2 * n + 2 * m) (comm a b) :=
  (((ha.mul hb).mul ha.inv).mul hb.inv).mono (by omega)

theorem Within.conj {G : Type*} [Group G] {S : Set G} {n m : ℕ} {a u : G}
    (hu : Within S m u) (ha : Within S n a) : Within S (n + 2 * m) (u * a * u⁻¹) :=
  ((hu.mul ha).mul hu.inv).mono (by omega)

variable {Φ : Type*} [Group Φ] {J : Type*}

/-- The embedding of `Φ^J` into `Aut(Φ)^J` by inner automorphisms. -/
def inner : (J → Φ) →* (J → MulAut Φ) where
  toFun b i := conj (b i)
  map_one' := by funext i; simp
  map_mul' a b := by funext i; simp

@[simp] theorem inner_apply (b : J → Φ) (i : J) : inner b i = conj (b i) := rfl

/-- The constant `M₁ = |Aut Φ|²`. -/
noncomputable def pairBound (Φ : Type*) [Group Φ] : ℕ := Nat.card (MulAut Φ) ^ 2

/-- Length bound for a word isolating one factor against at most `2^d` others. -/
def treeBound (M : ℕ) : ℕ → ℕ
  | 0 => M
  | d + 1 => 4 * treeBound M d + 4 * M

theorem treeBound_add_le (M d : ℕ) : treeBound M d + 2 * M ≤ 3 * M * 4 ^ d := by
  induction d with
  | zero => simp [treeBound]; omega
  | succ d ih =>
    simp only [treeBound, pow_succ]
    have : 3 * M * (4 ^ d * 4) = 4 * (3 * M * 4 ^ d) := by ring
    omega

variable [Finite Φ]

theorem exists_lift₂ {S : Set (J → MulAut Φ)} (hS : ∀ b : J → Φ, inner b ∈ Subgroup.closure S)
    (i j : J) (b : J → Φ) :
    ∃ w, Within S (pairBound Φ) w ∧ w i = conj (b i) ∧ w j = conj (b j) := by
  let f : (J → MulAut Φ) →* MulAut Φ × MulAut Φ :=
    (Pi.evalMonoidHom (fun _ => MulAut Φ) i).prod (Pi.evalMonoidHom (fun _ => MulAut Φ) j)
  have : Finite (MulAut Φ) := MulEquiv.finite_left
  obtain ⟨w, hw, he⟩ := exists_within_map f (hS b)
  rw [Nat.card_prod, ← sq] at hw
  exact ⟨w, hw, congrArg Prod.fst he, congrArg Prod.snd he⟩

theorem exists_lift₁ {S : Set (J → MulAut Φ)} (hS : ∀ b : J → Φ, inner b ∈ Subgroup.closure S)
    (i : J) (c : Φ) : ∃ w, Within S (pairBound Φ) w ∧ w i = conj c := by
  obtain ⟨w, hw, h, -⟩ := exists_lift₂ hS i i (fun _ => c)
  exact ⟨w, hw, h⟩

variable [IsSimpleGroup Φ]

/-- The balanced commutator tree: a short word that is nontrivial and inner at `i` and
trivial on a set `T` of at most `2^d` other coordinates. -/
theorem exists_tree_word (hΦ : ∃ a b : Φ, a * b ≠ b * a) {S : Set (J → MulAut Φ)}
    (hS : ∀ b : J → Φ, inner b ∈ Subgroup.closure S) (i : J) (d : ℕ) (T : Finset J)
    (hi : i ∉ T) (hT : T.card ≤ 2 ^ d) :
    ∃ w, Within S (treeBound (pairBound Φ) d) w ∧ (∃ a : Φ, a ≠ 1 ∧ w i = conj a) ∧
      ∀ j ∈ T, w j = 1 := by
  classical
  induction d generalizing T with
  | zero =>
    obtain ⟨a, ha⟩ := exists_ne (1 : Φ)
    rcases T.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
    · obtain ⟨w, hw, h⟩ := exists_lift₁ hS i a
      exact ⟨w, hw, ⟨a, ha, h⟩, by simp⟩
    · obtain ⟨w, hw, h1, h2⟩ := exists_lift₂ hS i j (Pi.mulSingle i a)
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      refine ⟨w, hw, ⟨a, ha, by simpa using h1⟩, fun k hk => ?_⟩
      rw [Finset.card_le_one.1 hT k hk j hj, h2]
      simp [hji]
  | succ d ih =>
    obtain ⟨T₁, hT₁, hc₁⟩ := Finset.exists_subset_card_eq (Nat.div_le_self T.card 2)
    have hc₂ : (T \ T₁).card ≤ 2 ^ d := by
      rw [Finset.card_sdiff_of_subset hT₁, hc₁]
      rw [pow_succ] at hT; omega
    obtain ⟨w₁, hw₁, ⟨a, ha, h₁⟩, hT₁'⟩ := ih T₁ (fun h => hi (hT₁ h))
      (by rw [hc₁]; rw [pow_succ] at hT; omega)
    obtain ⟨w₂, hw₂, ⟨b, hb, h₂⟩, hT₂'⟩ := ih (T \ T₁)
      (fun h => hi (Finset.mem_sdiff.1 h).1) hc₂
    obtain ⟨c, hc⟩ := exists_conj_not_commute hΦ ha hb
    obtain ⟨u, hu, hui⟩ := exists_lift₁ hS i c
    refine ⟨comm w₁ (u * w₂ * u⁻¹), (hw₁.comm (hu.conj hw₂)).mono ?_,
      ⟨comm a (c * b * c⁻¹), comm_ne_one hc, ?_⟩, fun j hj => ?_⟩
    · simp only [treeBound]; omega
    · simp [comm, h₁, h₂, hui]
    · by_cases hj₁ : j ∈ T₁
      · simp [comm, hT₁' j hj₁]
      · simp [comm, hT₂' j (Finset.mem_sdiff.2 ⟨hj, hj₁⟩)]

theorem exists_depth (n : ℕ) : ∃ d, n ≤ 2 ^ d ∧ 4 ^ d ≤ (2 * (n + 1)) ^ 2 := by
  refine ⟨Nat.log 2 (n + 1) + 1, ?_, ?_⟩
  · have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (n + 1)
    simp only [Nat.succ_eq_add_one] at this
    omega
  · have h2 : 2 ^ (Nat.log 2 (n + 1) + 1) ≤ 2 * (n + 1) := by
      have := Nat.pow_log_le_self 2 (x := n + 1) (by omega)
      rw [pow_succ]; omega
    calc 4 ^ (Nat.log 2 (n + 1) + 1) = (2 ^ (Nat.log 2 (n + 1) + 1)) ^ 2 := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
      _ ≤ (2 * (n + 1)) ^ 2 := Nat.pow_le_pow_left h2 _

/-- A word supported at `i`, with a nontrivial inner coordinate there. -/
theorem exists_isolated [Fintype J] [DecidableEq J] (hΦ : ∃ a b : Φ, a * b ≠ b * a)
    {S : Set (J → MulAut Φ)} (hS : ∀ b : J → Φ, inner b ∈ Subgroup.closure S) (i : J) :
    ∃ a : Φ, a ≠ 1 ∧ Within S (3 * pairBound Φ * (2 * Fintype.card J) ^ 2)
      (inner (Pi.mulSingle i a)) := by
  have hcard : (Finset.univ.erase i).card + 1 = Fintype.card J := by
    rw [Finset.card_erase_add_one (Finset.mem_univ i), Finset.card_univ]
  obtain ⟨d, hd, hd4⟩ := exists_depth (Finset.univ.erase i).card
  rw [hcard] at hd4
  obtain ⟨w, hw, ⟨a, ha, hwi⟩, hwT⟩ := exists_tree_word hΦ hS i d _ (Finset.notMem_erase i _) hd
  refine ⟨a, ha, ?_⟩
  have : inner (Pi.mulSingle i a) = w := by
    funext j
    by_cases hj : j = i
    · subst hj; simp [hwi]
    · rw [hwT j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)]; simp [hj]
  rw [this]
  refine hw.mono (le_trans ?_ (Nat.mul_le_mul_left _ hd4))
  have := treeBound_add_le (pairBound Φ) d
  omega

omit [IsSimpleGroup Φ] in
/-- Every conjugate of an isolated element, and products of them, are short. -/
theorem within_of_conjugates [DecidableEq J] {S : Set (J → MulAut Φ)}
    (hS : ∀ b : J → Φ, inner b ∈ Subgroup.closure S) {i : J} {a x : Φ} {L k : ℕ}
    (hw : Within S L (inner (Pi.mulSingle i a))) (hx : WordLen (conjugates a) k x) :
    Within S (k * (L + 2 * pairBound Φ)) (inner (Pi.mulSingle i x)) := by
  have key : ∀ y ∈ conjugates a,
      Within S (L + 2 * pairBound Φ) (inner (Pi.mulSingle i y)) := by
    rintro _ ⟨c, rfl⟩
    obtain ⟨u, hu, hui⟩ := exists_lift₁ hS i c
    convert hu.conj hw using 1
    funext j
    by_cases hj : j = i
    · subst hj; simp [hui]
    · simp [hj]
  induction hx with
  | one => simpa using (Within.one : Within S 0 1)
  | @step k x y _ hy ih =>
    rw [Pi.mulSingle_mul, map_mul, Nat.succ_mul]
    refine ih.mul ?_
    rcases hy with hy | hy
    · exact key y hy
    · simpa [Pi.mulSingle_inv] using (key _ hy).inv

/-- The explicit constant factor in the cubic word-length bound. -/
noncomputable def cubicConst (Φ : Type*) [Group Φ] : ℕ := 5 * Nat.card Φ * pairBound Φ

/-- Explicit form of the first half of Lemma 25: every tuple of inner automorphisms is a word
of length at most `5 |Φ| |Aut Φ|² (2|J|)³`. -/
theorem within_inner [Fintype J] (hΦ : ∃ a b : Φ, a * b ≠ b * a) {S : Set (J → MulAut Φ)}
    (hS : ∀ b : J → Φ, inner b ∈ Subgroup.closure S) (b : J → Φ) :
    Within S (cubicConst Φ * (2 * Fintype.card J) ^ 3) (inner b) := by
  classical
  set N := 2 * Fintype.card J with hN
  set L := 3 * pairBound Φ * N ^ 2 with hL
  set K := Nat.card Φ * (L + 2 * pairBound Φ) with hK
  have single : ∀ (i : J) (x : Φ), Within S K (inner (Pi.mulSingle i x)) := by
    intro i x
    obtain ⟨a, ha, hw⟩ := exists_isolated hΦ hS i
    have hx : x ∈ Subgroup.closure (conjugates a) := by rw [closure_conjugates ha]; trivial
    obtain ⟨y, ⟨k, hk, hy⟩, rfl⟩ := exists_within_map (MonoidHom.id Φ) hx
    exact (within_of_conjugates hS hw hy).mono (Nat.mul_le_mul_right _ hk)
  have many : ∀ T : Finset J, Within S (T.card * K) (inner fun j => if j ∈ T then b j else 1) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have : (fun j : J => if j ∈ (∅ : Finset J) then b j else 1) = 1 := by funext j; simp
      rw [this, map_one]; exact Within.one
    | insert i T hi ih =>
      have : (fun j : J => if j ∈ insert i T then b j else 1) =
          Pi.mulSingle i (b i) * fun j => if j ∈ T then b j else 1 := by
        funext j
        by_cases hj : j = i
        · subst hj; simp [hi]
        · simp [hj]
      rw [this, map_mul, Finset.card_insert_of_notMem hi, Nat.succ_mul, add_comm]
      exact (single i (b i)).mul ih
  have := many Finset.univ
  simp only [Finset.mem_univ, ite_true, Finset.card_univ] at this
  refine this.mono ?_
  rcases Nat.eq_zero_or_pos (Fintype.card J) with h0 | h0
  · simp [h0]
  have hN1 : 1 ≤ N ^ 2 := Nat.one_le_pow _ _ (by omega)
  calc Fintype.card J * K ≤ N * (Nat.card Φ * (3 * pairBound Φ * N ^ 2 +
        2 * pairBound Φ * N ^ 2)) := by
        refine Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (Nat.add_le_add_left ?_ _))
        exact Nat.le_mul_of_pos_right _ hN1
    _ = cubicConst Φ * N ^ 3 := by unfold cubicConst; ring

/-- An explicit exponent `C₁₁` for Lemma 25. -/
noncomputable def exponent (Φ : Type*) [Group Φ] : ℕ := cubicConst Φ + 3

theorem cubic_le_pow (Φ : Type*) [Group Φ] {n : ℕ} (hn : 2 ≤ n) :
    cubicConst Φ * n ^ 3 ≤ n ^ exponent Φ := by
  unfold exponent
  rw [pow_add]
  refine Nat.mul_le_mul_right _ ?_
  exact (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hn _)

/-- First half of Lemma 25 in the ambient group `Aut(Φ)^J`. -/
theorem within_inner_pow [Fintype J] [Nonempty J] (hΦ : ∃ a b : Φ, a * b ≠ b * a)
    {S : Set (J → MulAut Φ)} (hS : ∀ b : J → Φ, inner b ∈ Subgroup.closure S) (b : J → Φ) :
    Within S ((2 * Fintype.card J) ^ exponent Φ) (inner b) :=
  (within_inner hΦ hS b).mono (cubic_le_pow Φ (by have := Fintype.card_pos (α := J); omega))

/-- First half of Lemma 25 inside a subgroup `H` of `Aut(Φ)^J` containing `Φ^J`. -/
theorem within_subgroup [Fintype J] [Nonempty J] (hΦ : ∃ a b : Φ, a * b ≠ b * a)
    (H : Subgroup (J → MulAut Φ)) (hH : ∀ b : J → Φ, inner b ∈ H) {S : Set H}
    (hS : Subgroup.closure S = ⊤) (b : J → Φ) :
    Within S ((2 * Fintype.card J) ^ exponent Φ) (⟨inner b, hH b⟩ : H) := by
  have hS' : ∀ b : J → Φ, inner b ∈ Subgroup.closure (H.subtype '' S) := by
    intro b
    rw [← MonoidHom.map_closure, hS]
    exact ⟨⟨inner b, hH b⟩, trivial, rfl⟩
  obtain ⟨g, hg, he⟩ := (within_inner_pow hΦ hS' b).of_map H.subtype
  rwa [show g = ⟨inner b, hH b⟩ from Subtype.ext he] at hg

end Crit.Words
