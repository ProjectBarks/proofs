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

public import HomologyGrowth.FormTheory.Nrd
public import HomologyGrowth.Shared.Defs

@[expose] public section

/-!
# The bundled spaces `Sp`

Translation between the predicates of `Shared.Sp` and the abstract forms, the action on
subspaces, and transport lemmas for the cheap rebuilding theory.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option linter.unusedSectionVars false

namespace FormTheory

open Module Submodule HomologyGrowth Shared

noncomputable section

/-! ### Transport lemmas -/

section Transport

variable (T : Theory) {Γ : Type} [Group Γ]

theorem mem_stabL {α : Type} [MulAction Γ α] {l : List α} {g : Γ} :
    g ∈ stabL Γ l ↔ ∀ a ∈ l, g • a = a := by
  simp [stabL, Subgroup.mem_iInf]

theorem acyc_mono {α : Type} {C : Set (List α)} {k k' : ℕ} (h : Acyc C k) (hk : k' ≤ k) :
    Acyc C k' := fun r hr ↦ h r (lt_of_lt_of_le hr hk)

theorem acyc_one {α : Type} {C : Set (List α)} {a : α} (ha : [a] ∈ C) : Acyc C 1 := by
  intro r hr z hz _
  obtain rfl : r = 0 := by omega
  refine ⟨Finsupp.single [a] (z []), ?_, ?_⟩
  · exact Finsupp.single_mem_supported ℤ _ ⟨ha, rfl⟩
  · have hz' : z = Finsupp.single [] (z []) := by
      ext l
      cases l with
      | nil => simp
      | cons b l =>
        rw [Finsupp.single_apply, ite_eq_right (by simp)]
        by_contra hne
        have := (Finsupp.mem_supported ℤ z).mp hz (Finsupp.mem_support_iff.mpr hne)
        simp at this
    rw [hz']
    simp [bd, bdL]

/-- The isomorphism between a subgroup of a subgroup and its image. -/
def subIso {H K : Subgroup Γ} (h : H ≤ K) : H.subgroupOf K ≃* H :=
  Subgroup.subgroupOfEquivOfLe h

theorem fp_sub' {H K : Subgroup Γ} (h : H ≤ K) (hH : T.FP H) : T.FP (H.subgroupOf K) :=
  T.fp_iso _ _ (subIso h).symm hH

theorem ch_sub' {H K : Subgroup Γ} (h : H ≤ K) {w : ℕ} (hH : T.Ch H w) :
    T.Ch (H.subgroupOf K) w := T.ch_iso _ _ w (subIso h).symm hH

theorem normal_sub {H K : Subgroup Γ}
    (h : ∀ k ∈ K, ∀ g ∈ H, k * g * k⁻¹ ∈ H) : (H.subgroupOf K).Normal :=
  ⟨fun g hg k ↦ h k k.2 g hg⟩

/-- Cheapness passes from a subgroup `H ≤ K` normalized by `K` to `K`. -/
theorem ch_of_normal {H K : Subgroup Γ} (hle : H ≤ K)
    (hn : ∀ k ∈ K, ∀ g ∈ H, k * g * k⁻¹ ∈ H) {w : ℕ} (hK : T.FP K) (hH : T.Ch H w) :
    T.Ch K w :=
  have := normal_sub hn
  T.ch_normal K (H.subgroupOf K) w hK (ch_sub' T hle hH)

theorem not_finOrder_coe {K : Subgroup Γ} {g : K} (h : ¬ IsOfFinOrder (g : Γ)) :
    ¬ IsOfFinOrder g := fun hf ↦ h (K.subtype.isOfFinOrder hf)

/-- A group of type `FP_∞` with a central element of infinite order is cheap in all degrees. -/
theorem ch_of_central {K : Subgroup Γ} {g : Γ} (hg : g ∈ K) (hinf : ¬ IsOfFinOrder g)
    (hc : ∀ k ∈ K, k * g = g * k) (hK : T.FP K) (w : ℕ) : T.Ch K w := by
  refine T.ch_cyclic K ⟨g, hg⟩ w hK (not_finOrder_coe hinf) ⟨?_⟩
  rintro _ ⟨n, rfl⟩ k
  have : Commute k ⟨g, hg⟩ := Subtype.ext (hc k k.2)
  refine ⟨n, ?_⟩
  change (⟨g, hg⟩ : K) ^ n = k * (⟨g, hg⟩ : K) ^ n * k⁻¹
  rw [(this.zpow_right n).eq, mul_inv_cancel_right]

/-- `comb` for a subgroup `K` of `Γ` acting through `Γ`, with stabilizers and the normal
subgroup given as subgroups of `Γ`. -/
theorem comb' {α : Type} [PartialOrder α] [MulAction Γ α] (K N : Subgroup Γ) (P : Set α)
    (a w : ℕ) (hK : T.FP K) (hmono : ∀ (g : Γ) (x y : α), x ≤ y → g • x ≤ g • y)
    (hinv : ∀ g ∈ K, ∀ x ∈ P, g • x ∈ P) (ha : 1 ≤ a) (haw : a ≤ w) (hacyc : Acyc (ordC P) a)
    (hle : N ≤ K) (hn : ∀ k ∈ K, ∀ g ∈ N, k * g * k⁻¹ ∈ N)
    (htriv : ∀ g ∈ N, ∀ x ∈ P, g • x = x)
    (hstab : ∀ l ∈ ordC P, 1 ≤ l.length → l.length ≤ a →
      T.Ch ↥(K ⊓ stabL Γ l) (w + 1 - l.length))
    (hN : T.Ch N (w - a)) : T.Ch K w := by
  have := normal_sub hn
  refine T.comb K α P (N.subgroupOf K) a w hK ⟨fun g ↦ hmono g, fun g ↦ hinv g g.2⟩ ha haw
    hacyc (fun g hg ↦ htriv g hg) (fun l hl h1 h2 ↦ ?_) (ch_sub' T hle hN)
  refine T.ch_iso _ _ _ ?_ (hstab l hl h1 h2)
  exact
    { toFun := fun g ↦ ⟨⟨g.1, g.2.1⟩, mem_stabL.mpr (mem_stabL (Γ := Γ).mp g.2.2)⟩
      invFun := fun g ↦ ⟨g.1.1, g.1.2, mem_stabL.mpr (mem_stabL (Γ := K).mp g.2)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }

end Transport

/-! ### Spaces -/

variable (X : Sp)

theorem eps_cases (hX : X.IsA ∨ X.IsB) : X.ε = 1 ∨ X.ε = -1 := by
  rcases hX with h | ⟨h | h | h | h, -⟩
  · exact Or.inl h.2.2.2.2.1
  · exact Or.inl h.2.2.2
  · exact Or.inl h.2.2.2.2
  · exact Or.inl h.2
  · exact Or.inr h.2

theorem splitC : SplitC := by
  intro X hX
  rcases hX with ⟨-, hd, hD, -⟩ | ⟨⟨-, hd, hD, -⟩ | ⟨-, hd, hD, -⟩ | ⟨⟨-, hd, hD, -⟩, -⟩ |
    ⟨⟨-, hd, hD, -⟩, -⟩, -⟩
  · exact nonempty_splitting hd hD
  · exact nonempty_splitting (by omega) (by rw [hd, hD]; rfl)
  · exact nonempty_splitting (by omega) (by rw [hd, hD]; rfl)
  · exact nonempty_splitting (by omega) (by rw [hd, hD]; rfl)
  · exact nonempty_splitting (by omega) (by rw [hd, hD]; rfl)

theorem dim_top : X.dim ⊤ = X.m := by
  unfold Sp.dim; rw [finrank_top, finrank_vec]

theorem dim_bot : X.dim ⊥ = 0 := finrank_bot _ _

theorem dim_lt {A B : X.Sub} (h : A < B) : X.dim A < X.dim B := finrank_lt_finrank_of_lt h

theorem dim_mono {A B : X.Sub} (h : A ≤ B) : X.dim A ≤ X.dim B := finrank_mono h

theorem eq_of_le_of_dim_le {A B : X.Sub} (h : A ≤ B) (hd : X.dim B ≤ X.dim A) : A = B :=
  eq_of_le_of_finrank_le h hd

theorem dim_pos {A : X.Sub} (h : A ≠ ⊥) : 0 < X.dim A := by
  have := dim_lt X (bot_lt_iff_ne_bot.mpr h); rwa [dim_bot] at this

/-- The automorphism attached to an element of `G(F)`. -/
abbrev au (g : X.Grp) : AutV X.D X.m := toAut (g : GL (Fin X.m) X.D)

theorem au_apply (g : X.Grp) (x : X.V) : au X g x = X.mv g x := rfl

theorem grp_ext {g k : X.Grp} (h : ∀ x, X.mv g x = X.mv k x) : g = k :=
  Subtype.ext (toAut_injective (LinearEquiv.ext h))

theorem mv_inv_mv (g : X.Grp) (x : X.V) : X.mv g⁻¹ (X.mv g x) = x := by
  rw [← Sp.mv_mul, inv_mul_cancel, Sp.mv_one]

theorem mv_mv_inv (g : X.Grp) (x : X.V) : X.mv g (X.mv g⁻¹ x) = x := by
  rw [← Sp.mv_mul, mul_inv_cancel, Sp.mv_one]

theorem h_mv (g : X.Grp) (x y : X.V) : X.h.h (X.mv g x) (X.mv g y) = X.h.h x y :=
  G_le_isom X.h g.2 x y

/-- The action of `G(F)` on subspaces. -/
abbrev subAct : MulAction X.Grp X.Sub where
  smul g W := Form.act (au X g) W
  one_smul W := by
    change Form.act (toAut 1) W = W
    rw [map_one, Form.act_one]
  mul_smul g k W := by
    change Form.act (toAut ((g : GL (Fin X.m) X.D) * (k : GL (Fin X.m) X.D))) W = Form.act (au X g) (Form.act (au X k) W)
    rw [map_mul, Form.act_mul]

attribute [local instance] subAct

theorem smul_def (g : X.Grp) (W : X.Sub) : g • W = Form.act (au X g) W := rfl

theorem mem_smul {g : X.Grp} {W : X.Sub} {x : X.V} : X.mv g x ∈ g • W ↔ x ∈ W :=
  Form.mem_act (g := au X g)

theorem smul_mono (g : X.Grp) {A B : X.Sub} (h : A ≤ B) : g • A ≤ g • B := map_mono h

theorem smul_eq_iff {g : X.Grp} {W : X.Sub} : g • W = W ↔ ∀ x, X.mv g x ∈ W ↔ x ∈ W := by
  constructor
  · intro h x; conv_lhs => rw [← h]
    exact mem_smul X
  · intro h; exact Form.act_eq_iff.mpr fun x hx ↦ (h x).mpr hx

theorem dim_smul (g : X.Grp) (W : X.Sub) : X.dim (g • W) = X.dim W :=
  (au X g).finrank_map_eq W

theorem smul_bot (g : X.Grp) : g • (⊥ : X.Sub) = ⊥ := Submodule.map_bot _

theorem smul_top (g : X.Grp) : g • (⊤ : X.Sub) = ⊤ := by
  rw [smul_def, Form.act, Submodule.map_top]; exact LinearEquiv.range _

theorem smul_sup (g : X.Grp) (A B : X.Sub) : g • (A ⊔ B) = g • A ⊔ g • B := Submodule.map_sup _ _ _

theorem smul_inf (g : X.Grp) (A B : X.Sub) : g • (A ⊓ B) = g • A ⊓ g • B := Form.act_inf _ _ _

theorem mem_bgrp {Γ : Subgroup X.Grp} {B : Set X.Sub} {Z : X.Sub} {g : X.Grp} :
    g ∈ X.bgrp Γ B Z ↔ g ∈ Γ ∧ (∀ W ∈ B, g • W = W) ∧ ∀ x ∈ Z, X.mv g x = x := by
  simp only [smul_eq_iff]; rfl

theorem bgrp_empty (Γ : Subgroup X.Grp) : X.bgrp Γ ∅ ⊥ = Γ := by
  ext g
  rw [mem_bgrp]
  simp [Sp.mv]

theorem bgrp_le (Γ : Subgroup X.Grp) (B : Set X.Sub) (Z : X.Sub) : X.bgrp Γ B Z ≤ Γ :=
  fun _ hg ↦ hg.1

/-- `X.ε = ±1`. -/
class Eps (X : Sp) : Prop where
  cases : X.ε = 1 ∨ X.ε = -1

variable [Eps X]

/-- The abstract form of `X`. -/
abbrev fm : FormTheory.Form X.Dᵐᵒᵖ X.V := toForm X.h Eps.cases

variable {X}

theorem au_mem (g : X.Grp) : au X g ∈ (fm X).isom := actG_mem X.h Eps.cases g

theorem mem_perp_iff {W : X.Sub} {x : X.V} : x ∈ (fm X).perp W ↔ X.Perp W x :=
  ⟨fun h y hy ↦ MulOpposite.op_injective ((fm X).comm_zero.mp (h y hy)),
   fun h y hy ↦ (fm X).comm_zero.mp (congrArg MulOpposite.op (h y hy))⟩

theorem orth_iff {A B : X.Sub} : X.Orth A B ↔ A ≤ (fm X).perp B :=
  ⟨fun h _ hx ↦ (mem_perp_iff).mpr (h _ hx), fun h _ hx ↦ (mem_perp_iff).mp (h hx)⟩

theorem nd_iff {W : X.Sub} : X.ND W ↔ (fm X).Nondeg W := by
  rw [Form.nondeg_iff]
  exact ⟨fun h x hx hp ↦ h x hx ((mem_perp_iff).mp hp),
    fun h x hx hp ↦ h x hx ((mem_perp_iff).mpr hp)⟩

theorem perp_smul (g : X.Grp) (W : X.Sub) : (fm X).perp (g • W) = g • (fm X).perp W :=
  Form.perp_act (au_mem g) W

theorem nd_smul (g : X.Grp) {W : X.Sub} (h : X.ND W) : X.ND (g • W) :=
  (nd_iff).mpr (((nd_iff).mp h).act (au_mem g))

theorem smul_perp {g : X.Grp} {W : X.Sub} (h : g • W = W) :
    g • (fm X).perp W = (fm X).perp W := by rw [← perp_smul, h]

theorem smul_block {g : X.Grp} {A B : X.Sub} (hA : g • A = A) (hB : g • B = B) :
    g • (fm X).block A B = (fm X).block A B := Form.act_block (au_mem g) hA hB

theorem sup_block {A B : X.Sub} (hA : (fm X).Nondeg A) (h : A ≤ B) :
    A ⊔ (fm X).block A B = B := hA.sup_inf_perp h

theorem dim_block {A B : X.Sub} (hA : (fm X).Nondeg A) (h : A ≤ B) :
    X.dim A + X.dim ((fm X).block A B) = X.dim B := hA.finrank_add h

/-- The blocks of the flag `A < l₀ < … < U`. -/
def flagBlocks (U : X.Sub) : X.Sub → List X.Sub → List X.Sub
  | A, [] => [(fm X).block A U]
  | A, W :: l => (fm X).block A W :: flagBlocks U W l

/-- The hypotheses on a flag between `A` and `U`. -/
def Flag (A U : X.Sub) (l : List X.Sub) : Prop :=
  (fm X).Nondeg A ∧ (fm X).Nondeg U ∧ A ≤ U ∧ l.Pairwise (· < ·) ∧
    ∀ W ∈ l, A < W ∧ W < U ∧ (fm X).Nondeg W


theorem Flag.tail {A U W : X.Sub} {l : List X.Sub} (h : Flag A U (W :: l)) :
    Flag W U l := by
  obtain ⟨-, hU, -, hp, hl⟩ := h
  obtain ⟨hAW, hWU, hW⟩ := hl W (by simp)
  rw [List.pairwise_cons] at hp
  exact ⟨hW, hU, hWU.le, hp.2, fun V hV ↦ ⟨hp.1 V hV, (hl V (by simp [hV])).2⟩⟩

theorem flagBlocks_spec {A U : X.Sub} {l : List X.Sub} (h : Flag A U l) :
    ∀ b ∈ flagBlocks U A l, b ≤ (fm X).block A U ∧ (fm X).Nondeg b := by
  induction l generalizing A with
  | nil =>
    intro b hb
    simp only [flagBlocks, List.mem_singleton] at hb
    subst hb
    exact ⟨le_rfl, h.1.inf_perp h.2.1 h.2.2.1⟩
  | cons W l ih =>
    intro b hb
    obtain ⟨hAW, hWU, hW⟩ := h.2.2.2.2 W (by simp)
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨inf_le_inf_right _ hWU.le, h.1.inf_perp hW hAW.le⟩
    · obtain ⟨h1, h2⟩ := ih h.tail b hb
      exact ⟨h1.trans (inf_le_inf_left _ ((fm X).perp_anti hAW.le)), h2⟩

theorem flagBlocks_pairwise {A U : X.Sub} {l : List X.Sub} (h : Flag A U l) :
    (flagBlocks U A l).Pairwise fun b c ↦ c ≤ (fm X).perp b := by
  induction l generalizing A with
  | nil => simp [flagBlocks]
  | cons W l ih =>
    refine List.pairwise_cons.mpr ⟨fun c hc ↦ ?_, ih h.tail⟩
    exact (flagBlocks_spec h.tail c hc).1.trans (Form.block_le_perp le_rfl)

theorem flagBlocks_lt {A U W : X.Sub} {l : List X.Sub} (h : Flag A U (W :: l)) :
    ∀ b ∈ flagBlocks U A (W :: l), X.dim b < X.dim ((fm X).block A U) := by
  obtain ⟨hAW, hWU, hW⟩ := h.2.2.2.2 W (by simp)
  have h1 := dim_block h.1 h.2.2.1
  have h2 := dim_block h.1 hAW.le
  have h3 := dim_block hW hWU.le
  have h4 := dim_lt X hAW
  have h5 := dim_lt X hWU
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · omega
  · have := dim_mono X (flagBlocks_spec h.tail b hb).1
    omega

theorem smul_flagBlocks {A U : X.Sub} {l : List X.Sub} {g : X.Grp} (hA : g • A = A)
    (hU : g • U = U) (hl : ∀ W ∈ l, g • W = W) :
    ∀ b ∈ flagBlocks U A l, g • b = b := by
  induction l generalizing A with
  | nil =>
    intro b hb
    simp only [flagBlocks, List.mem_singleton] at hb
    subst hb; exact smul_block hA hU
  | cons W l ih =>
    intro b hb
    have hW := hl W (by simp)
    rcases List.mem_cons.mp hb with rfl | hb
    · exact smul_block hA hW
    · exact ih hW (fun V hV ↦ hl V (by simp [hV])) b hb

theorem smul_of_flagBlocks {A U : X.Sub} {l : List X.Sub} (h : Flag A U l) {g : X.Grp}
    (hA : g • A = A) (hb : ∀ b ∈ flagBlocks U A l, g • b = b) : ∀ W ∈ l, g • W = W := by
  induction l generalizing A with
  | nil => simp
  | cons W l ih =>
    have hW : g • W = W := by
      rw [← sup_block h.1 (h.2.2.2.2 W (by simp)).1.le, smul_sup, hA,
        hb _ (List.mem_cons_self)]
    intro V hV
    rcases List.mem_cons.mp hV with rfl | hV
    · exact hW
    · exact ih h.tail hW (fun b hb' ↦ hb b (List.mem_cons_of_mem _ hb')) V hV

end

end FormTheory
