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

public import HomologyGrowth.FormTheory.Space

@[expose] public section

/-!
# Recursion over orthogonal decompositions (Proposition 4.2)
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace FormTheory

open Module Submodule HomologyGrowth Shared

noncomputable section

/-! ### The case of weight one -/

section Cyclic

variable {Γ : Type} [Group Γ]

/-- The product `⟨a⟩ N` when `a` commutes with `N`. -/
def cycExt (N : Subgroup Γ) (a : Γ) (hc : ∀ n ∈ N, Commute a n) : Subgroup Γ where
  carrier := {g | ∃ (k : ℤ) (n : Γ), n ∈ N ∧ a ^ k * n = g}
  one_mem' := ⟨0, 1, N.one_mem, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨k, n, hn, rfl⟩ ⟨l, m, hm, rfl⟩
    refine ⟨k + l, n * m, N.mul_mem hn hm, ?_⟩
    rw [zpow_add, mul_assoc, ← mul_assoc (a ^ l), ((hc n hn).zpow_left l).eq]
    simp only [mul_assoc]
  inv_mem' := by
    rintro _ ⟨k, n, hn, rfl⟩
    exact ⟨-k, n⁻¹, N.inv_mem hn, by rw [mul_inv_rev, zpow_neg, ((hc _ (N.inv_mem hn)).zpow_left k).inv_left.eq]⟩

variable {N : Subgroup Γ} {a : Γ} (hc : ∀ n ∈ N, Commute a n)

theorem le_cycExt : N ≤ cycExt N a hc := fun n hn ↦ ⟨0, n, hn, by simp⟩

theorem mem_cycExt : a ∈ cycExt N a hc := ⟨1, 1, N.one_mem, by simp⟩

theorem cycExt_le {K : Subgroup Γ} (hN : N ≤ K) (ha : a ∈ K) : cycExt N a hc ≤ K := by
  rintro _ ⟨k, n, hn, rfl⟩
  exact K.mul_mem (K.zpow_mem ha k) (hN hn)

theorem commute_cycExt {g : Γ} (hg : g ∈ cycExt N a hc) : Commute a g := by
  obtain ⟨k, n, hn, rfl⟩ := hg
  exact ((Commute.refl a).zpow_right k).mul_right (hc n hn)

variable (T : Theory)

theorem fp_cycExt (hN : T.FP N) : T.FP (cycExt N a hc) := by
  have : (N.subgroupOf (cycExt N a hc)).Normal := by
    refine normal_sub ?_
    rintro _ ⟨k, m, hm, rfl⟩ n hn
    have h1 : a ^ k * m * n * (a ^ k * m)⁻¹ = m * n * m⁻¹ := by
      have h2 := ((hc _ (N.mul_mem (N.mul_mem hm hn) (N.inv_mem hm))).zpow_left k).eq
      calc a ^ k * m * n * (a ^ k * m)⁻¹ = a ^ k * (m * n * m⁻¹) * (a ^ k)⁻¹ := by group
        _ = m * n * m⁻¹ := by rw [h2, mul_inv_cancel_right]
    rw [h1]; exact N.mul_mem (N.mul_mem hm hn) (N.inv_mem hm)
  refine T.fp_ext _ (N.subgroupOf (cycExt N a hc)) (fp_sub' T (le_cycExt hc) hN) ?_
  let b : cycExt N a hc ⧸ N.subgroupOf (cycExt N a hc) := (⟨a, mem_cycExt hc⟩ : cycExt N a hc)
  have hb : Subgroup.zpowers b = ⊤ := by
    rw [eq_top_iff]
    intro q _
    induction q using QuotientGroup.induction_on with
    | H g =>
      obtain ⟨_, k, n, hn, rfl⟩ := g
      refine ⟨k, ?_⟩
      have : (⟨a ^ k * n, ⟨k, n, hn, rfl⟩⟩ : cycExt N a hc) =
          (⟨a, mem_cycExt hc⟩ : cycExt N a hc) ^ k * ⟨n, le_cycExt hc hn⟩ := by
        ext; simp
      change b ^ k = _
      rw [this, QuotientGroup.mk_mul, QuotientGroup.mk_zpow,
        (QuotientGroup.eq_one_iff (N := N.subgroupOf (cycExt N a hc)) ⟨n, le_cycExt hc hn⟩).mpr hn,
        mul_one]
  have := T.fp_zpowers _ b
  exact T.fp_iso _ _ ((MulEquiv.subgroupCongr hb).trans Subgroup.topEquiv) this

/-- A type with the discrete order. -/
structure Disc (α : Type) where
  val : α

instance (α : Type) : PartialOrder (Disc α) where
  le x y := x = y
  lt _ _ := False
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans
  lt_iff_le_not_ge _ _ := ⟨False.elim, fun h ↦ h.2 h.1.symm⟩
  le_antisymm _ _ h _ := h

instance (α : Type) [MulAction Γ α] : MulAction Γ (Disc α) where
  smul g x := ⟨g • x.val⟩
  one_smul x := congrArg Disc.mk (one_smul Γ x.val)
  mul_smul g k x := congrArg Disc.mk (mul_smul g k x.val)

include hc in
/-- If `N` is normal in `K` and `a ∈ K` has infinite order and commutes with `N`, then
`K` is one degree cheaper than `N`. -/
theorem ch_succ_of_commute {K : Subgroup Γ} (hK : T.FP K) (hNK : N ≤ K)
    (hn : ∀ k ∈ K, ∀ g ∈ N, k * g * k⁻¹ ∈ N) (hN : T.FP N) (ha : a ∈ K)
    (hinf : ¬ IsOfFinOrder a) {w : ℕ} (hw : T.Ch N w) : T.Ch K (w + 1) := by
  let H := cycExt N a hc
  let o : Disc (Γ ⧸ H) := ⟨((1 : Γ) : Γ ⧸ H)⟩
  have hHK : H ≤ K := cycExt_le hc hNK ha
  have hfix : ∀ g : Γ, g • o = o ↔ g ∈ H := fun g ↦ by
    have : g ∈ MulAction.stabilizer Γ ((1 : Γ) : Γ ⧸ H) ↔ g ∈ H := by
      rw [MulAction.stabilizer_quotient]
    exact Iff.trans ⟨fun h ↦ congrArg Disc.val h, fun h ↦ congrArg Disc.mk h⟩ this
  refine comb' T K N {x | ∃ k ∈ K, k • o = x} 1 (w + 1) hK ?_ ?_ le_rfl (by omega)
    (acyc_one (a := o) ⟨List.pairwise_singleton _ _, by simpa using ⟨1, K.one_mem, one_smul _ _⟩⟩)
    hNK hn ?_ ?_ (by simpa using hw)
  · rintro g x y (rfl : x = y); rfl
  · rintro g hg _ ⟨k, hk, rfl⟩
    exact ⟨g * k, K.mul_mem hg hk, mul_smul _ _ _⟩
  · rintro n hnN _ ⟨k, hk, rfl⟩
    have : k⁻¹ * n * k ∈ H := le_cycExt hc (by simpa using hn k⁻¹ (K.inv_mem hk) n hnN)
    rw [← hfix] at this
    calc n • k • o = k • (k⁻¹ * n * k) • o := by simp [mul_smul]
      _ = k • o := by rw [this]
  · intro l hl h1 h2
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp (le_antisymm h2 h1)
    obtain ⟨k, hk, rfl⟩ := hl.2 x (by simp)
    have hst : ∀ g, g ∈ K ⊓ stabL Γ [k • o] ↔ k⁻¹ * g * k ∈ H := by
      intro g
      rw [Subgroup.mem_inf, mem_stabL, ← hfix]
      simp only [List.mem_singleton, forall_eq, mul_smul, inv_smul_eq_iff]
      refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
      have := K.mul_mem (K.mul_mem hk (hHK ((hfix (k⁻¹ * g * k)).mp
        (by simpa [mul_smul, inv_smul_eq_iff])))) (K.inv_mem hk)
      simpa [mul_assoc] using this
    have hH : T.Ch H (w + 1 + 1 - [k • o].length) :=
      ch_of_central T (mem_cycExt hc) hinf (fun g hg ↦ (commute_cycExt hc hg).eq.symm)
        (fp_cycExt hc T hN) _
    refine T.ch_iso _ _ _ ?_ hH
    exact
      { toFun := fun g ↦ ⟨k * g * k⁻¹, (hst _).mpr (by simp [mul_assoc])⟩
        invFun := fun g ↦ ⟨k⁻¹ * g * k, (hst _).mp g.2⟩
        left_inv := fun g ↦ by ext; simp [mul_assoc]
        right_inv := fun g ↦ by ext; simp [mul_assoc]
        map_mul' := fun g g' ↦ by ext; simp [mul_assoc] }

end Cyclic

/-! ### Families of blocks -/

attribute [local instance] subAct

open Classical

variable {X : Sp} [Eps X]

/-- A finite family of pairwise orthogonal subspaces. -/
def Fam (B : Finset X.Sub) : Prop := ∀ b ∈ B, ∀ c ∈ B, b ≠ c → c ≤ (fm X).perp b

/-- The span of a family. -/
def spanF (B : Finset X.Sub) : X.Sub := B.sup id

theorem le_spanF {B : Finset X.Sub} {b : X.Sub} (hb : b ∈ B) : b ≤ spanF B :=
  Finset.le_sup (f := id) hb

theorem spanF_le {B : Finset X.Sub} {U : X.Sub} (h : ∀ b ∈ B, b ≤ U) : spanF B ≤ U :=
  Finset.sup_le h

theorem spanF_insert (b : X.Sub) (B : Finset X.Sub) : spanF (insert b B) = b ⊔ spanF B :=
  Finset.sup_insert

theorem spanF_union (B C : Finset X.Sub) : spanF (B ∪ C) = spanF B ⊔ spanF C :=
  Finset.sup_union

theorem spanF_empty : spanF (∅ : Finset X.Sub) = ⊥ := rfl

theorem spanF_le_perp {B : Finset X.Sub} {U : X.Sub} (h : ∀ b ∈ B, b ≤ (fm X).perp U) :
    spanF B ≤ (fm X).perp U := spanF_le h

theorem Fam.mono {B C : Finset X.Sub} (h : Fam B) (hle : C ⊆ B) : Fam C :=
  fun b hb c hc ↦ h b (hle hb) c (hle hc)

theorem Fam.erase_le {B : Finset X.Sub} (h : Fam B) {U : X.Sub} (hU : U ∈ B) :
    spanF (B.erase U) ≤ (fm X).perp U :=
  spanF_le fun b hb ↦ h U hU b (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb).symm

theorem Fam.insert {B : Finset X.Sub} {U : X.Sub} (h : Fam B) (hU : spanF B ≤ (fm X).perp U) :
    Fam (insert U B) := by
  intro b hb c hc hne
  rcases Finset.mem_insert.mp hb with rfl | hb' <;> rcases Finset.mem_insert.mp hc with rfl | hc'
  · exact absurd rfl hne
  · exact (le_spanF hc').trans hU
  · exact (fm X).le_perp_comm.mp ((le_spanF hb').trans hU)
  · exact h b hb' c hc' hne

theorem Fam.union {B C : Finset X.Sub} (hB : Fam B) (hC : Fam C)
    (h : spanF C ≤ (fm X).perp (spanF B)) : Fam (B ∪ C) := by
  intro b hb c hc hne
  rcases Finset.mem_union.mp hb with hb' | hb' <;> rcases Finset.mem_union.mp hc with hc' | hc'
  · exact hB b hb' c hc' hne
  · exact (le_spanF hc').trans (h.trans ((fm X).perp_anti (le_spanF hb')))
  · exact (fm X).le_perp_comm.mp ((le_spanF hb').trans (h.trans ((fm X).perp_anti (le_spanF hc'))))
  · exact hC b hb' c hc' hne

variable (ha : (fm X).Aniso)
include ha

theorem nd (W : X.Sub) : (fm X).Nondeg W := ha.nondeg W

theorem dim_sup {A B : X.Sub} (h : B ≤ (fm X).perp A) : X.dim (A ⊔ B) = X.dim A + X.dim B := by
  have hd : Disjoint A B := Disjoint.mono_right h (nd ha A)
  have := finrank_sup_add_finrank_inf_eq A B
  rwa [hd.eq_bot, finrank_bot, add_zero] at this

theorem dim_spanF {B : Finset X.Sub} (h : Fam B) : X.dim (spanF B) = ∑ b ∈ B, X.dim b := by
  induction B using Finset.induction_on with
  | empty => exact dim_bot X
  | insert b B hb ih =>
    rw [spanF_insert, Finset.sum_insert hb, ← ih (h.mono (Finset.subset_insert _ _)),
      dim_sup ha (spanF_le fun c hc ↦ h b (Finset.mem_insert_self _ _) c
        (Finset.mem_insert_of_mem hc) (fun e ↦ hb (e ▸ hc)))]

theorem disjoint_fam {B C : Finset X.Sub} (h : spanF C ≤ (fm X).perp (spanF B))
    (hC : ∀ c ∈ C, c ≠ ⊥) : Disjoint B C := by
  rw [Finset.disjoint_left]
  intro c hb hc
  exact hC c hc (eq_bot_iff.mpr ((le_inf (le_spanF hb) ((le_spanF hc).trans h)).trans
    (Disjoint.le_bot (nd ha _))))

/-- The group of elements of `Γ` preserving each block of `B` and fixing the complement. -/
def grp (Γ : Subgroup X.Grp) (B : Finset X.Sub) : Subgroup X.Grp :=
  X.bgrp Γ (B : Set X.Sub) ((fm X).perp (spanF B))

theorem blocks_fam (B : Finset X.Sub) (h : Fam B) :
    X.Blocks (B : Set X.Sub) ((fm X).perp (spanF B)) :=
  ⟨nd_iff.mpr (nd ha _), fun _ hb ↦ ⟨nd_iff.mpr (nd ha _),
    orth_iff.mpr ((le_spanF hb).trans ((fm X).le_perp_perp _))⟩,
    fun b hb c hc hne ↦ orth_iff.mpr (h c hc b hb hne.symm)⟩

omit ha in
theorem mem_grp {Γ : Subgroup X.Grp} {B : Finset X.Sub} {g : X.Grp} :
    g ∈ grp Γ B ↔ g ∈ Γ ∧ (∀ W ∈ B, g • W = W) ∧ ∀ x ∈ (fm X).perp (spanF B), X.mv g x = x :=
  mem_bgrp X

omit ha in
theorem smul_of_fix {g : X.Grp} {W : X.Sub} (h : ∀ x ∈ W, X.mv g x = x) : g • W = W :=
  Form.act_eq_iff.mpr fun x hx ↦ by change X.mv g x ∈ W; rwa [h x hx]

theorem smul_of_fix_perp {g : X.Grp} {W : X.Sub} (h : ∀ x ∈ (fm X).perp W, X.mv g x = x) :
    g • W = W := by
  have := smul_perp (smul_of_fix h)
  rwa [(nd ha W).perp_perp (nd ha ⊤)] at this

theorem commute_of_orth {A B : X.Sub} (hAB : B ≤ (fm X).perp A) {g k : X.Grp}
    (hg : ∀ x ∈ (fm X).perp A, X.mv g x = x) (hk : ∀ x ∈ (fm X).perp B, X.mv k x = x) :
    Commute g k := by
  refine grp_ext X fun x ↦ ?_
  rw [Sp.mv_mul, Sp.mv_mul]
  obtain ⟨u, hu, v, hv, rfl⟩ := Form.exists_split (nd ha A).isCompl x
  have e : ∀ (c : X.Grp) u v, X.mv c (u + v) = X.mv c u + X.mv c v :=
    fun c u v ↦ map_add (au X c) u v
  have hA : A ≤ (fm X).perp B := (fm X).le_perp_comm.mp hAB
  have h1 : X.mv g u ∈ A := ((smul_eq_iff X).mp (smul_of_fix_perp ha hg) u).mpr hu
  have h2 : X.mv k v ∈ (fm X).perp A :=
    ((smul_eq_iff X).mp (smul_perp (smul_of_fix (g := k) fun x hx ↦ hk x (hA hx))) v).mpr hv
  rw [e, e, e, e, hk u (hA hu), hk _ (hA h1), hg v hv, hg _ h2]

omit ha in
theorem conj_mem_grp {Γ : Subgroup X.Grp} {B : Finset X.Sub} {g k : X.Grp} (hk : k ∈ Γ)
    (hB : ∀ b ∈ B, k⁻¹ • b ∈ B) (hZ : k • spanF B = spanF B) (hg : g ∈ grp Γ B) :
    k * g * k⁻¹ ∈ grp Γ B := by
  obtain ⟨hg1, hg2, hg3⟩ := mem_grp.mp hg
  refine mem_grp.mpr ⟨Γ.mul_mem (Γ.mul_mem hk hg1) (Γ.inv_mem hk), fun b hb ↦ ?_, fun x hx ↦ ?_⟩
  · rw [mul_smul, mul_smul, hg2 _ (hB b hb), smul_inv_smul]
  · have hkZ : k⁻¹ • (fm X).perp (spanF B) = (fm X).perp (spanF B) := by
      rw [inv_smul_eq_iff, smul_perp hZ]
    rw [Sp.mv_mul, Sp.mv_mul, hg3 _ (((smul_eq_iff X).mp hkZ x).mpr hx), mv_mv_inv]

/-- The data needed for the recursion of Proposition 4.2. -/
structure Rec (Γ : Subgroup X.Grp) (w : X.Sub → ℕ) (α : Type) [PartialOrder α]
    [MulAction X.Grp α] where
  pos : ∀ U, 0 < w U → U ≠ ⊥
  inf : ∀ U, 1 ≤ w U → ∃ g, X.InU Γ U g ∧ ¬ IsOfFinOrder g
  mono : ∀ (g : X.Grp) (x y : α), x ≤ y → g • x ≤ g • y
  P : X.Sub → Set α
  acyc : ∀ U, 2 ≤ w U → Acyc (ordC (P U)) (w U)
  inv : ∀ U, 2 ≤ w U → ∀ g : X.Grp, g • U = U → ∀ x ∈ P U, g • x ∈ P U
  triv : ∀ U, 2 ≤ w U → ∀ g : X.Grp, (∀ y ∈ U, X.mv g y = y) → ∀ x ∈ P U, g • x = x
  dec : ∀ U, 2 ≤ w U → ∀ l ∈ ordC (P U), 1 ≤ l.length → l.length ≤ w U →
    ∃ C : Finset X.Sub, Fam C ∧ spanF C = U ∧ (∀ c ∈ C, c < U ∧ c ≠ ⊥) ∧
      w U ≤ ∑ c ∈ C, w c ∧
      (∀ g : X.Grp, g • U = U → g ∈ stabL X.Grp l → ∀ c ∈ C, g • c ∈ C) ∧
      ∀ g : X.Grp, (∀ c ∈ C, g • c = c) → g ∈ stabL X.Grp l

omit ha in
theorem finiteIndex_stab {S M : Subgroup X.Grp} (C : Finset X.Sub)
    (hC : ∀ g ∈ S, ∀ c ∈ C, g • c ∈ C)
    (hM : ∀ g ∈ S, (∀ c ∈ C, g • c = c) → g ∈ M) : (M.subgroupOf S).FiniteIndex := by
  have : (⨅ c ∈ C, MulAction.stabilizer S c).FiniteIndex := by
    refine Subgroup.finiteIndex_iInf' _ fun c hc ↦ ⟨?_⟩
    rw [MulAction.index_stabilizer]
    have hsub : MulAction.orbit S c ⊆ C := by
      rintro _ ⟨g, rfl⟩; exact hC g g.2 c hc
    exact ((Set.ncard_pos (C.finite_toSet.subset hsub)).mpr ⟨c, MulAction.mem_orbit_self c⟩).ne'
  refine Subgroup.finiteIndex_of_le (H := ⨅ c ∈ C, MulAction.stabilizer S c) fun g hg ↦ ?_
  simp only [Subgroup.mem_iInf] at hg
  exact hM g g.2 fun c hc ↦ hg c hc

omit ha in
theorem smul_spanF {g : X.Grp} {B : Finset X.Sub} (h : ∀ b ∈ B, g • b = b) :
    g • spanF B = spanF B := by
  have : g • spanF B ≤ spanF B := by
    rw [smul_def, Form.act, map_le_iff_le_comap]
    refine spanF_le fun b hb ↦ ?_
    rw [← map_le_iff_le_comap]
    exact (h b hb).le.trans (le_spanF hb)
  exact eq_of_le_of_dim_le X this (dim_smul X g _).ge

theorem sum_sq_lt {C : Finset X.Sub} {U : X.Sub} (hC : Fam C) (hU : spanF C = U) (h0 : U ≠ ⊥)
    (hlt : ∀ c ∈ C, c < U) : ∑ c ∈ C, X.dim c ^ 2 < X.dim U ^ 2 := by
  have hs : ∑ c ∈ C, X.dim c = X.dim U := by rw [← dim_spanF ha hC, hU]
  have hpos := dim_pos X h0
  calc ∑ c ∈ C, X.dim c ^ 2 ≤ ∑ c ∈ C, (X.dim U - 1) * X.dim c :=
        Finset.sum_le_sum fun c hc ↦ by
          rw [sq]; exact Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt (dim_lt X (hlt c hc)))
    _ = (X.dim U - 1) * X.dim U := by rw [← Finset.mul_sum, hs]
    _ < X.dim U ^ 2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_right (by omega) hpos

variable (T : Theory) {Γ : Subgroup X.Grp} {w : X.Sub → ℕ} {α : Type} [PartialOrder α]
  [MulAction X.Grp α]

/-- Proposition 4.2. -/
theorem Rec.ch (R : Rec Γ w α) (hfp : ∀ B : Finset X.Sub, Fam B → T.FP (grp Γ B))
    (B : Finset X.Sub) (hB : Fam B) : T.Ch (grp Γ B) (∑ b ∈ B, w b) := by
  induction hn : ∑ b ∈ B, X.dim b ^ 2 using Nat.strong_induction_on generalizing B with
  | _ n ih =>
  subst hn
  by_cases h0 : ∑ b ∈ B, w b = 0
  · rw [h0]; exact T.ch_zero _
  obtain ⟨U, hU, hwU⟩ : ∃ U ∈ B, 0 < w U := by
    by_contra hcon
    push Not at hcon
    exact h0 (Finset.sum_eq_zero fun b hb ↦ Nat.le_zero.mp (hcon b hb))
  have hU0 := R.pos U hwU
  set B' := B.erase U with hB'
  have hB'F : Fam B' := hB.mono (Finset.erase_subset _ _)
  have horth : spanF B' ≤ (fm X).perp U := hB.erase_le hU
  have hspan : spanF B = U ⊔ spanF B' := by
    rw [hB', ← spanF_insert, Finset.insert_erase hU]
  have hperp : (fm X).perp (spanF B) = (fm X).perp U ⊓ (fm X).perp (spanF B') := by
    rw [hspan, Form.perp_sup]
  have hsumw : ∑ b ∈ B, w b = w U + ∑ b ∈ B', w b := (Finset.add_sum_erase B w hU).symm
  have hsumd : ∑ b ∈ B, X.dim b ^ 2 = X.dim U ^ 2 + ∑ b ∈ B', X.dim b ^ 2 :=
    (Finset.add_sum_erase B (fun b ↦ X.dim b ^ 2) hU).symm
  have hUperp : U ≤ (fm X).perp (spanF B') := (fm X).le_perp_comm.mp horth
  have hNK : grp Γ B' ≤ grp Γ B := by
    intro g hg
    obtain ⟨h1, h2, h3⟩ := mem_grp.mp hg
    refine mem_grp.mpr ⟨h1, fun b hb ↦ ?_, fun x hx ↦ h3 x (hperp ▸ hx).2⟩
    by_cases e : b = U
    · subst e; exact smul_of_fix fun x hx ↦ h3 x (hUperp hx)
    · exact h2 b (Finset.mem_erase.mpr ⟨e, hb⟩)
  have hnorm : ∀ k ∈ grp Γ B, ∀ g ∈ grp Γ B', k * g * k⁻¹ ∈ grp Γ B' := by
    intro k hk g hg
    obtain ⟨h1, h2, -⟩ := mem_grp.mp hk
    exact conj_mem_grp h1 (fun b hb ↦ by
      rwa [inv_smul_eq_iff.mpr (h2 b (Finset.mem_of_mem_erase hb)).symm])
      (smul_spanF fun b hb ↦ h2 b (Finset.mem_of_mem_erase hb)) hg
  have hNch : T.Ch (grp Γ B') (∑ b ∈ B', w b) :=
    ih _ (by rw [hsumd]; have := dim_pos X hU0; have : 0 < X.dim U ^ 2 := by positivity
             omega) B' hB'F rfl
  have hKU : ∀ k ∈ grp Γ B, k • U = U := fun k hk ↦ (mem_grp.mp hk).2.1 U hU
  rw [hsumw]
  by_cases h1 : w U = 1
  · obtain ⟨a, ⟨haΓ, hafix⟩, hinf⟩ := R.inf U h1.ge
    have hafix' : ∀ x ∈ (fm X).perp U, X.mv a x = x := fun x hx ↦ hafix x (mem_perp_iff.mp hx)
    have haK : a ∈ grp Γ B := by
      refine mem_grp.mpr ⟨haΓ, fun b hb ↦ ?_, fun x hx ↦ hafix' x (hperp ▸ hx).1⟩
      by_cases e : b = U
      · subst e; exact smul_of_fix_perp ha hafix'
      · exact smul_of_fix fun x hx ↦ hafix' x (hB U hU b hb (Ne.symm e) hx)
    rw [h1, add_comm]
    exact ch_succ_of_commute (fun n hn ↦ commute_of_orth ha horth hafix' (mem_grp.mp hn).2.2) T
      (hfp B hB) hNK hnorm (hfp B' hB'F) haK hinf hNch
  have h2 : 2 ≤ w U := by omega
  refine comb' T (grp Γ B) (grp Γ B') (R.P U) (w U) _ (hfp B hB) R.mono
    (fun g hg ↦ R.inv U h2 g (hKU g hg)) (by omega) (by omega) (R.acyc U h2) hNK hnorm
    (fun g hg ↦ R.triv U h2 g fun y hy ↦ (mem_grp.mp hg).2.2 y (hUperp hy)) ?_
    (by rwa [Nat.add_sub_cancel_left])
  intro l hl hl1 hl2
  obtain ⟨C, hC, hCU, hlt, hwC, hperm, hstab⟩ := R.dec U h2 l hl hl1 hl2
  have horth' : spanF C ≤ (fm X).perp (spanF B') := hCU ▸ hUperp
  have hdisj : Disjoint B' C := disjoint_fam ha horth' fun c hc ↦ (hlt c hc).2
  have hM : Fam (B' ∪ C) := hB'F.union hC horth'
  have hMspan : spanF (B' ∪ C) = spanF B := by rw [spanF_union, hCU, hspan, sup_comm]
  have hMch : T.Ch (grp Γ (B' ∪ C)) (∑ b ∈ B' ∪ C, w b) := by
    refine ih _ ?_ _ hM rfl
    rw [Finset.sum_union hdisj, hsumd]
    have := sum_sq_lt ha hC hCU hU0 fun c hc ↦ (hlt c hc).1
    omega
  rw [Finset.sum_union hdisj] at hMch
  have hMK : grp Γ (B' ∪ C) ≤ grp Γ B ⊓ stabL X.Grp l := by
    intro g hg
    obtain ⟨g1, g2, g3⟩ := mem_grp.mp hg
    have gC : ∀ c ∈ C, g • c = c := fun c hc ↦ g2 c (Finset.mem_union_right _ hc)
    refine Subgroup.mem_inf.mpr ⟨mem_grp.mpr ⟨g1, fun b hb ↦ ?_, hMspan ▸ g3⟩, hstab g gC⟩
    by_cases e : b = U
    · rw [e, ← hCU]; exact smul_spanF gC
    · exact g2 b (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨e, hb⟩))
  have hperm' : ∀ g ∈ grp Γ B ⊓ stabL X.Grp l, ∀ c ∈ C, g • c ∈ C := fun g hg ↦
    hperm g (hKU g (Subgroup.mem_inf.mp hg).1) (Subgroup.mem_inf.mp hg).2
  have hfi := finiteIndex_stab (M := grp Γ (B' ∪ C)) C hperm' fun g hg gC ↦ by
    obtain ⟨g1, g2, g3⟩ := mem_grp.mp (Subgroup.mem_inf.mp hg).1
    refine mem_grp.mpr ⟨g1, fun b hb ↦ ?_, hMspan ▸ g3⟩
    rcases Finset.mem_union.mp hb with hb | hb
    · exact g2 b (Finset.mem_of_mem_erase hb)
    · exact gC b hb
  refine T.ch_mono _ (∑ b ∈ B', w b + ∑ c ∈ C, w c) _ (by omega) ?_
  refine ch_of_normal T hMK (fun k hk g hg ↦ ?_)
    (T.fp_over _ _ hfi (fp_sub' T hMK (hfp _ hM))) hMch
  have hk' := (Subgroup.mem_inf.mp hk).1
  obtain ⟨k1, k2, -⟩ := mem_grp.mp hk'
  refine conj_mem_grp k1 (fun b hb ↦ ?_) (by rw [hMspan]; exact smul_spanF k2) hg
  rcases Finset.mem_union.mp hb with hb | hb
  · rw [inv_smul_eq_iff.mpr (k2 b (Finset.mem_of_mem_erase hb)).symm]
    exact Finset.mem_union_left _ hb
  · exact Finset.mem_union_right _ (hperm' _ (inv_mem hk) b hb)

theorem Rec.ch_top (R : Rec Γ w α) (hfp : ∀ B : Finset X.Sub, Fam B → T.FP (grp Γ B)) :
    T.Ch Γ (w ⊤) := by
  have := R.ch ha T hfp {⊤} (fun b hb c hc hne ↦ by
    rw [Finset.mem_singleton] at hb hc; exact absurd (hb.trans hc.symm) hne)
  have e : grp Γ {⊤} = Γ := by
    ext g
    rw [mem_grp]
    have : spanF ({⊤} : Finset X.Sub) = ⊤ := Finset.sup_singleton
    rw [this]
    refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun W hW ↦ ?_, fun x hx ↦ ?_⟩⟩
    · rw [Finset.mem_singleton.mp hW, smul_top]
    · have : x ∈ (⊥ : X.Sub) := (Disjoint.le_bot (nd ha ⊤)) ⟨mem_top, hx⟩
      rw [(mem_bot _).mp this]; exact map_zero (au X g)
  rwa [e, Finset.sum_singleton] at this

end

end FormTheory
