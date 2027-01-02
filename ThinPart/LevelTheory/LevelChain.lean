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

public import ThinPart.LevelTheory.Graded

@[expose] public section

set_option linter.all false

/-!
# Sequential decomposition of fixed cosets

`FixB W H S a` says that `S` fixes at most `exp a` cosets of `H` in `W`. For a family of
normal subgroups `K i` and a subgroup `H` containing their intersection, bounds
`cost i + θ log [W : H']` on the pieces between consecutive intersections add up to
`∑ cost i + θ log [G : H]`.
-/

set_option autoImplicit false

namespace LevelTheory

open Finset Real

noncomputable section

variable {G : Type*} [Group G] {W H S N : Subgroup G} {a b : ℝ}

/-- At most `exp a` cosets of `H` in `W` are fixed by `S`. -/
def FixB (W H S : Subgroup G) (a : ℝ) : Prop :=
  ∀ A : Finset G, Sep (fixSet W H S) H A → (A.card : ℝ) ≤ exp a

theorem FixB.mono (h : FixB W H S a) (hab : a ≤ b) : FixB W H S b := fun A hA =>
  (h A hA).trans (exp_le_exp.2 hab)

theorem CntLe.fixB {n : ℕ} (h : CntLe (fixSet W H S) H n) (hn : (n : ℝ) ≤ exp a) :
    FixB W H S a := fun A hA => (Nat.cast_le.2 (h A hA)).trans hn

theorem FixB.cntLe (h : FixB W H S a) : CntLe (fixSet W H S) H ⌊exp a⌋₊ := fun A hA =>
  Nat.le_floor (h A hA)

theorem fixB_zero (h : W ≤ H) : FixB W H S 0 :=
  (cntLe_one (X := fixSet W H S) fun _ hx _ hy => mul_mem (inv_mem (h hx.1)) (h hy.1)).fixB (by simp)

/-- The trivial bound. -/
theorem fixB_log (h : H.relIndex W ≠ 0) : FixB W H S (log (H.relIndex W)) :=
  (cntLe_fixSet h).fixB (exp_log (Nat.cast_pos.2 (Nat.pos_of_ne_zero h))).ge

theorem log_relIndex_nonneg (H W : Subgroup G) : 0 ≤ log (H.relIndex W) :=
  log_natCast_nonneg _

theorem fixSet_inf (W H S : Subgroup G) (hS : Stable S W) :
    fixSet W (H ⊓ W) S = fixSet W H S := by
  ext x
  refine ⟨fun hx => fixSet_mono le_rfl inf_le_left le_rfl hx, fun hx => ⟨hx.1, fun s hs =>
    ⟨hx.2 s hs, ?_⟩⟩⟩
  simpa [dsp, mul_assoc] using mul_mem (inv_mem hx.1) (hS s hs x hx.1)

theorem FixB.of_inf (hS : Stable S W) (h : FixB W (H ⊓ W) S a) : FixB W H S a := fun A hA => by
  unfold FixB at h; rw [fixSet_inf W H S hS] at h
  exact h A ⟨hA.1, fun x hx y hy e => hA.2 x hx y hy e.1⟩

theorem FixB.to_inf (hS : Stable S W) (h : FixB W H S a) : FixB W (H ⊓ W) S a := fun A hA => by
  unfold FixB at h; rw [fixSet_inf W H S hS] at hA
  exact h A ⟨hA.1, fun x hx y hy e => hA.2 x hx y hy
    ⟨e, W.mul_mem (W.inv_mem (hA.1 x hx).1) (hA.1 y hy).1⟩⟩

theorem FixB.congr (h : FixB W H S a) {H' : Subgroup G} (hS : Stable S W)
    (e : H ⊓ W = H' ⊓ W) : FixB W H' S a :=
  FixB.of_inf hS (e ▸ h.to_inf hS)

theorem Stable.inf {H' : Subgroup G} (h : Stable S H) (h' : Stable S H') : Stable S (H ⊓ H') :=
  fun s hs x hx => ⟨h s hs x hx.1, h' s hs x hx.2⟩

theorem Stable.sup {H' : Subgroup G} (h : Stable S H) (h' : Stable S H') : Stable S (H ⊔ H') := by
  intro s hs x hx
  have : H ⊔ H' ≤ conjS s⁻¹ (H ⊔ H') := sup_le
    (fun y hy => by simpa using Subgroup.mem_sup_left (h s hs y hy))
    (fun y hy => by simpa using Subgroup.mem_sup_right (h' s hs y hy))
  simpa using this hx

theorem stable_of_normal (S N : Subgroup G) [N.Normal] : Stable S N := fun s _ x hx =>
  (inferInstance : N.Normal).conj_mem x hx s

theorem le_conjS (h : Stable W N) (hNH : N ≤ H) {x : G} (hx : x ∈ W) : N ≤ conjS x H :=
  conjS_eq h hx ▸ Subgroup.comap_mono hNH

/-- Decomposition with real bounds. -/
theorem FixB.mul (hS : Stable S H) (hN : N ≤ W) (hW : Stable W N) (hH : H ≤ W)
    (h1 : FixB W (N ⊔ H) S a) (h2 : ∀ x ∈ fixSet W H S, FixB N (conjS x H) S b) :
    FixB W H S (a + b) := by
  refine (cntLe_fixSet_mul hS hN hW hH h1.cntLe fun x hx => (h2 x hx).cntLe).fixB ?_
  rw [exp_add, Nat.cast_mul]
  exact mul_le_mul (Nat.floor_le (exp_pos _).le) (Nat.floor_le (exp_pos _).le)
    (Nat.cast_nonneg _) (exp_pos _).le

/-- `[N H : H] = [N : H]`. -/
theorem relIndex_sup_of_stable (h : Stable H N) : H.relIndex (N ⊔ H) = H.relIndex N := by
  let f : N ⧸ H.subgroupOf N → (N ⊔ H : Subgroup G) ⧸ H.subgroupOf (N ⊔ H) :=
    Quotient.map' (fun x : N => (⟨x, Subgroup.mem_sup_left x.2⟩ : (N ⊔ H : Subgroup G)))
      fun x y e => (QuotientGroup.leftRel_apply (s := H.subgroupOf (N ⊔ H))).2
        ((QuotientGroup.leftRel_apply (s := H.subgroupOf N)).1 e : (x : G)⁻¹ * y ∈ H)
  refine (Nat.card_congr (Equiv.ofBijective f ⟨fun q q' => ?_, fun q => ?_⟩)).symm
  · induction q using QuotientGroup.induction_on with | H x => ?_
    induction q' using QuotientGroup.induction_on with | H y => ?_
    intro e
    have e' : (x : G)⁻¹ * y ∈ H := (QuotientGroup.eq (s := H.subgroupOf (N ⊔ H))).1 e
    exact QuotientGroup.eq.2 e'
  · induction q using QuotientGroup.induction_on with | H g => ?_
    obtain ⟨z, hz, k, hk, e⟩ := mem_sup_of_stable h g.2
    refine ⟨((⟨z, hz⟩ : N) : N ⧸ H.subgroupOf N), QuotientGroup.eq.2 ?_⟩
    change z⁻¹ * (g : G) ∈ H
    rwa [e, inv_mul_cancel_left]

/-- `[W : H] = [N : H] [W : N H]`. -/
theorem relIndex_split (hN : N ≤ W) (hW : Stable W N) (hH : H ≤ W) :
    H.relIndex N * (N ⊔ H).relIndex W = H.relIndex W := by
  rw [← relIndex_sup_of_stable fun s hs => hW s (hH hs)]
  exact Subgroup.relIndex_mul_relIndex _ _ _ le_sup_right (sup_le hN hH)

theorem log_split {i j : ℕ} (h : i * j ≠ 0) (θ : ℝ) :
    θ * log (i * j : ℕ) = θ * log i + θ * log j := by
  rw [Nat.cast_mul, log_mul (by exact_mod_cast left_ne_zero_of_mul h)
    (by exact_mod_cast right_ne_zero_of_mul h), mul_add]

theorem relIndex_inf_of_le (hN : N ≤ W) : (H ⊓ W).relIndex N = H.relIndex N := by
  rw [← Subgroup.inf_relIndex_right, inf_assoc, inf_eq_right.2 hN, Subgroup.inf_relIndex_right]

/-- One step of the decomposition, for an arbitrary `H`. -/
theorem FixB.split {θ : ℝ} (hS : Stable S H) (hSW : Stable S W) (hN : N ≤ W) (hW : Stable W N)
    (hSN : Stable S N) (h0 : H.relIndex W ≠ 0)
    (h1 : FixB W (N ⊔ H ⊓ W) S (a + θ * log ((N ⊔ H ⊓ W).relIndex W)))
    (h2 : ∀ x ∈ fixSet W H S, FixB N (conjS x H) S (b + θ * log (H.relIndex N))) :
    FixB W H S (a + b + θ * log (H.relIndex W)) := by
  refine FixB.of_inf hSW ?_
  have e := relIndex_split hN hW (inf_le_right : H ⊓ W ≤ W)
  rw [Subgroup.inf_relIndex_right, relIndex_inf_of_le hN] at e
  rw [← e] at h0 ⊢
  refine (FixB.mul (b := b + θ * log (H.relIndex N)) (hS.inf hSW) hN hW inf_le_right h1
    fun x hx => ?_).mono
    (le_of_eq (by rw [log_split h0]; ring))
  rw [fixSet_inf W H S hSW] at hx
  rw [conjS_inf, conjS_eq (stable_of_le le_rfl) hx.1]
  exact (h2 x hx).congr hSN (by rw [inf_assoc, inf_eq_right.2 hN])

/-! ### Chains -/

variable {κ : Type*} (K : κ → Subgroup G)

/-- The intersection of the `K i` for `i ∈ l`. -/
def meet (l : List κ) : Subgroup G := l.foldr (fun i M => K i ⊓ M) ⊤

@[simp] theorem meet_nil : meet K [] = ⊤ := rfl
@[simp] theorem meet_cons (i : κ) (l : List κ) : meet K (i :: l) = K i ⊓ meet K l := rfl

variable {K}

theorem mem_meet {l : List κ} {x : G} : x ∈ meet K l ↔ ∀ i ∈ l, x ∈ K i := by
  induction l with
  | nil => simp
  | cons i l ih => simp [ih]

theorem meet_append (l l' : List κ) : meet K (l ++ l') = meet K l ⊓ meet K l' := by
  ext x; simp [mem_meet, or_imp, forall_and]

theorem stable_meet [∀ i, (K i).Normal] (S : Subgroup G) (l : List κ) : Stable S (meet K l) :=
  fun s hs x hx => mem_meet.2 fun i hi => stable_of_normal S (K i) s hs x (mem_meet.1 hx i hi)

theorem relIndex_meet_ne_zero (hK : ∀ i, (K i).index ≠ 0) (l : List κ) (W : Subgroup G) :
    (meet K l).relIndex W ≠ 0 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    exact Subgroup.relIndex_inf_ne_zero (relIndex_ne_zero_of_le (C := ⊤) (by simpa using hK i)
      le_top) ih

variable (K) in
/-- The indices of the pieces of the chain. -/
def chainIdx (H : Subgroup G) : List κ → List κ → List (κ × ℕ)
  | _, [] => []
  | l', i :: l => (i, H.relIndex (meet K l') / H.relIndex (K i ⊓ meet K l')) ::
      chainIdx H (i :: l') l

theorem map_fst_chainIdx (l : List κ) : ∀ l', (chainIdx K H l' l).map Prod.fst = l := by
  induction l with
  | nil => simp [chainIdx]
  | cons i l ih => intro l'; simp [chainIdx, ih]

theorem prod_chainIdx [∀ i, (K i).Normal] (l : List κ) : ∀ l', H.relIndex (meet K l') ≠ 0 →
    meet K l' ⊓ meet K l ≤ H →
    ((chainIdx K H l' l).map Prod.snd).prod = H.relIndex (meet K l') := by
  induction l with
  | nil =>
    intro l' _ hH
    rw [meet_nil, inf_top_eq] at hH
    simp [chainIdx, Subgroup.relIndex_eq_one.2 hH]
  | cons i l ih =>
    intro l' h0 hH
    have hN : K i ⊓ meet K l' ≤ meet K l' := inf_le_right
    have e := relIndex_split hN (stable_meet _ (i :: l'))
      (inf_le_right : H ⊓ meet K l' ≤ meet K l')
    rw [Subgroup.inf_relIndex_right, relIndex_inf_of_le hN] at e
    have h1 := relIndex_ne_zero_of_le h0 hN
    have := ih (i :: l') h1 fun y hy => hH ⟨hy.1.2, hy.1.1, hy.2⟩
    rw [meet_cons] at this
    simp only [chainIdx, List.map_cons, List.prod_cons, this, ← e,
      Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero h1), mul_comm]

/-- **Sequential decomposition with costs depending on the indices of the pieces.** -/
theorem fixB_chainIdx [∀ i, (K i).Normal] (hK : ∀ i, (K i).index ≠ 0) (cost : κ → ℕ → ℝ)
    (θ : ℝ) (l : List κ) (hl : l.Nodup) (hloc : ∀ i ∈ l, ∀ l' : List κ, i ∉ l' →
      ∀ H : Subgroup G, Stable S H → meet K l' ⊓ K i ≤ H → H ≤ meet K l' →
      FixB (meet K l') H S (cost i (H.relIndex (meet K l')) +
        θ * log (H.relIndex (meet K l')))) :
    ∀ (l' : List κ), (∀ i ∈ l, i ∉ l') → ∀ H : Subgroup G, Stable S H →
      meet K l' ⊓ meet K l ≤ H →
      FixB (meet K l') H S (((chainIdx K H l' l).map fun p => cost p.1 p.2).sum +
        θ * log (H.relIndex (meet K l'))) := by
  induction l with
  | nil =>
    intro l' _ H _ hH
    rw [meet_nil, inf_top_eq] at hH
    simpa [chainIdx, Subgroup.relIndex_eq_one.2 hH] using fixB_zero hH
  | cons i l ih =>
    intro l' hl' H hS hH
    obtain ⟨hil, hl⟩ := List.nodup_cons.1 hl
    have hN : K i ⊓ meet K l' ≤ meet K l' := inf_le_right
    have hW : Stable (meet K l') (K i ⊓ meet K l') := stable_meet _ (i :: l')
    have h0 : H.relIndex (meet K l') ≠ 0 := fun h => Subgroup.relIndex_inf_ne_zero
      (relIndex_meet_ne_zero hK l' _) (relIndex_meet_ne_zero hK _ _)
      (Subgroup.relIndex_eq_zero_of_le_left hH h)
    have e := relIndex_split hN hW (inf_le_right : H ⊓ meet K l' ≤ meet K l')
    rw [Subgroup.inf_relIndex_right, relIndex_inf_of_le hN] at e
    simp only [chainIdx, List.map_cons, List.sum_cons]
    rw [← e, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (relIndex_ne_zero_of_le h0 hN)), e]
    refine FixB.split hS (stable_meet S l') hN hW (stable_meet S (i :: l')) h0
      (hloc i List.mem_cons_self l' (hl' i List.mem_cons_self) _
        ((stable_meet S (i :: l')).sup (hS.inf (stable_meet S l')))
        (le_sup_of_le_left (inf_comm _ _).le) (sup_le hN inf_le_right)) fun x hx => ?_
    have := ih hl (fun j hj => hloc j (List.mem_cons_of_mem _ hj)) (i :: l') ?_
      (conjS x H) (stable_conjS hS hx) ?_
    · have e : ∀ l'', (conjS x H).relIndex (meet K l'') = H.relIndex (meet K l'') := fun l'' => by
        rw [← relIndex_conjS x H, conjS_eq (stable_meet ⊤ l'') (Subgroup.mem_top x)]
      have e' : ∀ l l', chainIdx K (conjS x H) l' l = chainIdx K H l' l := fun l => by
        induction l with
        | nil => simp [chainIdx]
        | cons j l ih => intro l'; simp only [chainIdx, ih, ← meet_cons, e]
      rwa [e', e] at this
    · intro j hj hm
      rcases List.mem_cons.1 hm with rfl | hm
      · exact hil hj
      · exact hl' j (List.mem_cons_of_mem _ hj) hm
    · exact le_trans (fun y (hy : y ∈ meet K (i :: l') ⊓ meet K l) =>
        (⟨hy.1.2, hy.1.1, hy.2⟩ : y ∈ meet K l' ⊓ meet K (i :: l))) (le_conjS ((stable_meet _ l').inf
        (stable_meet _ (i :: l))) hH hx.1)

end

end LevelTheory
