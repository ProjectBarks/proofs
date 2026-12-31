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

public import Fried.NormalForm.Fam
public import Fried.NormalForm.Orbit
public import Fried.NormalForm.Homotopy

/-! Two twists in annuli whose lifted strips advance by the same deck transformation and cut the
universal cover in the same way far from the strips are homotopic. -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.style.openClassical false

namespace Fried.NormalForm

open Set Filter Topology
open Fried.Growth (exists_int_add)
open Fried.Invariance (Cov Deck pr pr_smul exists_smul smul_inj above pr_above lift_unique
  Lifts exists_lifts push push_spec push_eq LoopLift)

noncomputable section
open Classical

variable {S : Surface}

/-! ### Agreement of nestings -/

/-- `γ` has infinite order and `⟨γ⟩` contains every root of its elements that commensurates it. -/
structure DeckGood (γ : Deck S) : Prop where
  inf : ∀ n : ℕ, 0 < n → γ ^ n ≠ 1
  root : ∀ δ : Deck S, (∃ p q : ℤ, p ≠ 0 ∧ δ * γ ^ p * δ⁻¹ = γ ^ q) →
    ∀ m : ℕ, 0 < m → δ ^ m ∈ Subgroup.zpowers γ → δ ∈ Subgroup.zpowers γ

lemma DeckGood.zpow_ne {γ : Deck S} (hγ : DeckGood γ) {n : ℤ} (hn : n ≠ 0) : γ ^ n ≠ 1 := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast]; exact hγ.inf m (by omega)
  · rw [zpow_neg, zpow_natCast, inv_ne_one]; exact hγ.inf m (by omega)

/-- `u` lies in the zone of wall `i`. -/
def InZ (γ : Deck S) (C : Set (Cov S)) (i : Wl γ) (u : Cov S) : Prop :=
  ∃ δ : Deck S, (δ : Wl γ) = i ∧ δ⁻¹ • u ∈ zone γ C

lemma inZ_mk {γ : Deck S} {C : Set (Cov S)} (δ : Deck S) (u : Cov S) :
    InZ γ C δ u ↔ δ⁻¹ • u ∈ zone γ C := by
  refine ⟨?_, fun h => ⟨δ, rfl, h⟩⟩
  rintro ⟨a, ha, h⟩
  obtain ⟨n, rfl⟩ := wl_eq.1 ha
  rwa [mul_inv_rev, mul_smul, ← zpow_neg, smul_mem_zone]

/-- The base wall. -/
abbrev w0 (γ : Deck S) : Wl γ := ((1 : Deck S) : Wl γ)

lemma pow_fix {γ ε : Deck S} {i : Wl γ} (h : ∀ m : ℕ, 0 < m → ε ^ m • i ≠ i) {a b : ℕ}
    (e : ε ^ a • i = ε ^ b • i) : a = b := by
  have key : ∀ a d : ℕ, ε ^ (a + d) • i = ε ^ a • i → d = 0 := fun a d e => by
    by_contra hd
    rw [pow_add, mul_smul] at e
    exact h d (Nat.pos_of_ne_zero hd) (smul_left_cancel _ e)
  rcases le_total a b with hab | hab
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; rw [key a d e.symm, add_zero]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; rw [key b d e, add_zero]

/-- Moving a compact set along an infinite orbit of walls eventually leaves the zone. -/
lemma escape {γ ε : Deck S} {C K : Set (Cov S)} (hC : IsCompact C) (hK : IsCompact K) {i : Wl γ}
    (h : ∀ m : ℕ, 0 < m → ε ^ m • i ≠ i) :
    ∀ᶠ m : ℕ in atTop, ∀ w ∈ K, ¬ InZ γ C i (ε ^ m • w) := by
  have hfin := finite_zone_inter γ hC hK
  have hinj : Function.Injective fun m : ℕ => (ε ^ m)⁻¹ • i := fun a b e => by
    apply pow_fix h
    have := congrArg (fun j => (ε ^ a * ε ^ b) • j) e
    simp only [smul_smul, mul_inv_cancel_right] at this
    rw [(Commute.pow_pow_self ε a b).eq, mul_inv_cancel_right] at this
    exact this.symm
  obtain ⟨M, hM⟩ := (hfin.preimage hinj.injOn).bddAbove
  filter_upwards [eventually_gt_atTop M] with m hm w hw ⟨δ, hδ, hz⟩
  refine absurd (hM (a := m) ⟨(ε ^ m)⁻¹ * δ, by rw [← hδ]; rfl, _, hz, ?_⟩) (not_le.2 hm)
  rwa [mul_smul, smul_inv_smul, inv_smul_smul]

namespace Fam
variable {γ : Deck S} (A B : Fam γ)

lemma H0 (u : Cov S) : A.H (w0 γ) u = A.h u := by rw [H_mk]; simp

lemma n_smul (δ : Deck S) {i j : Wl γ} (hij : i ≠ j) : A.n (δ • i) (δ • j) = A.n i j := by
  rw [← A.σ_line (u := δ • A.pt j) (fun e => hij (smul_left_cancel δ e))
    (by rw [H_smul, pt_mem]), σ_smul]; rfl

/-- The two cuts agree off the zone of `C`. -/
def Agree (C : Set (Cov S)) : Prop := ∀ u, u ∉ zone γ C → sd (A.h u) = sd (B.h u)

variable {A B} {C : Set (Cov S)}

lemma Agree.σ_eq (hA : A.Agree B C) {i : Wl γ} {u : Cov S} (hu : ¬ InZ γ C i u) :
    A.σ u i = B.σ u i := by
  induction i using wl_ind with | _ a => ?_
  rw [inZ_mk] at hu
  rw [σ, σ, H_mk, H_mk]; exact hA _ hu

/-- Along an infinite orbit, the side of `i` of the translated point of wall `j` agrees. -/
lemma Agree.far (hA : A.Agree B C) (hC : IsCompact C) (hB : ∀ u, B.h u = 1 / 2 → u ∈ zone γ C)
    {i : Wl γ} (j : Wl γ) {ε : Deck S} (hε : ∀ m : ℕ, 0 < m → ε ^ m • i ≠ i) :
    ∀ᶠ m : ℕ in atTop, A.σ (ε ^ m • A.pt j) i = B.σ (ε ^ m • B.pt j) i := by
  let q := pth' (A.pt j) (B.pt j)
  have hq : Continuous q := continuous_pth' _ _
  filter_upwards [escape hC (isCompact_Icc.image hq (s := Icc (0 : ℝ) 1)) hε] with m hm
  have h0 : q 0 ∈ q '' Icc 0 1 := ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩
  have h1 : q 1 ∈ q '' Icc 0 1 := ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩
  have e0 : q 0 = A.pt j := pth'_zero _ _
  have e1 : q 1 = B.pt j := pth'_one _ _
  rw [← e0, ← e1, hA.σ_eq (hm _ h0)]
  refine sd_const (B.cont_H i) ((isPreconnected_Icc.image q hq.continuousOn).image (ε ^ m • ·)
    (continuous_const_smul _).continuousOn) ?_ ⟨_, h0, rfl⟩ ⟨_, h1, rfl⟩
  rintro _ ⟨w, hw, rfl⟩ e
  exact hm w hw ⟨Quotient.out i, QuotientGroup.out_eq' i, hB _ e⟩

lemma zpow_fix {δ : Deck S} (h : ∀ m : ℕ, 0 < m → δ ^ m ∉ Subgroup.zpowers γ) (a b : ℤ) :
    ((δ ^ a : Deck S) : Wl γ) = (δ ^ b : Deck S) ↔ a = b := by
  refine ⟨fun e => ?_, fun e => by rw [e]⟩
  rw [QuotientGroup.eq, ← zpow_neg, ← zpow_add] at e
  obtain ⟨m, hm | hm⟩ := (-a + b).eq_nat_or_neg
  · rw [hm, zpow_natCast] at e
    by_contra hc; exact h m (by omega) e
  · rw [hm, zpow_neg, zpow_natCast, inv_mem_iff] at e
    by_contra hc; exact h m (by omega) e

lemma znest (A : Fam γ) {δ : Deck S} (h : ∀ m : ℕ, 0 < m → δ ^ m ∉ Subgroup.zpowers γ) :
    ZNest fun k => A.n (w0 γ) (δ ^ k : Deck S) := by
  have e : ∀ a b : ℤ, a ≠ b → A.n (δ ^ a : Deck S) (δ ^ b : Deck S) =
      A.n (w0 γ) (δ ^ (b - a) : Deck S) := fun a b hab => by
    have hne : w0 γ ≠ ((δ ^ (b - a) : Deck S) : Wl γ) := by
      rw [w0, ← zpow_zero δ]; exact (zpow_fix h _ _).not.2 (by omega)
    rw [← A.n_smul (δ ^ a) hne, w0, wl_smul, wl_smul, mul_one, ← zpow_add, add_sub_cancel]
  have ne : ∀ a b : ℤ, a ≠ b → ((δ ^ a : Deck S) : Wl γ) ≠ (δ ^ b : Deck S) :=
    fun a b hab => (zpow_fix h a b).not.2 hab
  refine ⟨fun a b c h1 h2 h3 hs => ?_, ?_⟩
  · rw [← e a b h1, ← e a c h2]
    rw [← e c a h2.symm, ← e c b h3.symm] at hs
    exact (A.sys 0).sep _ _ _ (ne _ _ h1) (ne _ _ h2) (ne _ _ h3) hs
  · refine ((A.finite_dif (A.pt (δ ^ (0 : ℤ) : Deck S)) (A.pt (δ ^ (1 : ℤ) : Deck S))).preimage
      (f := fun c : ℤ => ((δ ^ c : Deck S) : Wl γ))
      fun a _ b _ e => (zpow_fix h a b).1 e).subset ?_
    rintro c ⟨h0, h1, hs⟩
    change A.n _ _ ≠ A.n _ _
    rwa [e c 0 h0, e c 1 h1]

lemma fix_w0 {δ : Deck S} (h : ∀ m : ℕ, 0 < m → δ ^ m ∉ Subgroup.zpowers γ) :
    ∀ m : ℕ, 0 < m → δ ^ m • w0 γ ≠ w0 γ := fun m hm e => h m hm (by
  rw [w0, wl_smul, mul_one] at e; simpa using QuotientGroup.eq.1 e.symm)

lemma n_pow (A : Fam γ) {δ : Deck S} {m : ℕ} (hne : δ ^ m • w0 γ ≠ w0 γ) :
    A.n (w0 γ) (δ ^ (m : ℤ) : Deck S) = A.σ (δ ^ m • A.pt (w0 γ)) (w0 γ) := by
  have e : δ ^ m • w0 γ = ((δ ^ (m : ℤ) : Deck S) : Wl γ) := by rw [w0, wl_smul, mul_one, zpow_natCast]
  rw [e] at hne
  exact (A.σ_line hne.symm (by rw [← e, H_smul, pt_mem])).symm

lemma Agree.n_pow_eq (hA : A.Agree B C) (hC : IsCompact C)
    (hB : ∀ u, B.h u = 1 / 2 → u ∈ zone γ C) {δ : Deck S}
    (h : ∀ m : ℕ, 0 < m → δ ^ m ∉ Subgroup.zpowers γ) :
    A.n (w0 γ) (δ : Wl γ) = B.n (w0 γ) (δ : Wl γ) := by
  obtain ⟨m, hm⟩ := ((tendsto_add_atTop_nat 1).eventually (hA.far hC hB (w0 γ) (fix_w0 h))).exists
  have hne := fix_w0 h (m + 1) m.succ_pos
  have e1 := (A.znest h).fwd m
  have e2 := (B.znest h).fwd m
  simp only [zpow_one] at e1 e2
  rw [← e1, ← e2, show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by simp, A.n_pow hne, B.n_pow hne, hm]

lemma Agree.n0_eq (hA : A.Agree B C) (hC : IsCompact C) (hγ : DeckGood γ)
    (hB : ∀ u, B.h u = 1 / 2 → u ∈ zone γ C) {δ : Deck S} (hδ : δ ∉ Subgroup.zpowers γ) :
    A.n (w0 γ) (δ : Wl γ) = B.n (w0 γ) (δ : Wl γ) := by
  by_cases hc : ∃ p q : ℤ, p ≠ 0 ∧ δ * γ ^ p * δ⁻¹ = γ ^ q
  · exact hA.n_pow_eq hC hB fun m hm h => hδ (hγ.root δ hc m hm h)
  · let ε := δ * γ * δ⁻¹
    have hε : ∀ m : ℕ, 0 < m → ε ^ m • w0 γ ≠ w0 γ := fun m hm e => by
      rw [w0, wl_smul, mul_one] at e
      obtain ⟨q, hq⟩ := Subgroup.mem_zpowers_iff.1 (show ε ^ m ∈ Subgroup.zpowers γ by
        simpa using QuotientGroup.eq.1 e.symm)
      exact hc ⟨m, q, by omega, by rw [hq, zpow_natCast, ← conj_pow]⟩
    have hj : ∀ m : ℕ, ε ^ m • (δ : Wl γ) = δ := fun m => by
      rw [wl_smul, conj_pow, inv_mul_cancel_right]
      exact (wl_eq.2 ⟨m, by rw [zpow_natCast]⟩).symm
    have hij : w0 γ ≠ (δ : Wl γ) := fun e => hδ (by simpa using QuotientGroup.eq.1 e)
    obtain ⟨m, hm⟩ := (hA.far hC hB (δ : Wl γ) hε).exists
    rw [← A.σ_line hij (u := ε ^ m • A.pt δ) (by have := A.H_smul (ε ^ m) δ (A.pt δ); rw [hj] at this; rw [this, pt_mem]),
      ← B.σ_line hij (u := ε ^ m • B.pt δ) (by have := B.H_smul (ε ^ m) δ (B.pt δ); rw [hj] at this; rw [this, pt_mem]), hm]

lemma Agree.n_eq (hA : A.Agree B C) (hC : IsCompact C) (hγ : DeckGood γ)
    (hB : ∀ u, B.h u = 1 / 2 → u ∈ zone γ C) {i j : Wl γ} (hij : i ≠ j) : A.n i j = B.n i j := by
  induction i using wl_ind with | _ a => ?_
  induction j using wl_ind with | _ b => ?_
  have e1 : a • w0 γ = (a : Wl γ) := by rw [w0, wl_smul, mul_one]
  have e2 : a • ((a⁻¹ * b : Deck S) : Wl γ) = b := by rw [wl_smul, mul_inv_cancel_left]
  rw [← e1, ← e2] at hij ⊢
  have hne : w0 γ ≠ ((a⁻¹ * b : Deck S) : Wl γ) := fun e => hij (by rw [e])
  rw [A.n_smul a hne, B.n_smul a hne]
  exact hA.n0_eq hC hγ hB fun h => hne (by rw [w0, QuotientGroup.eq]; simpa using h)

lemma acc_congr {ι Γ : Type} [Group Γ] {W W' : WallSys ι Γ} (hg : W.g = W'.g)
    (hn : ∀ i j, i ≠ j → W.n i j = W'.n i j) (o τ : ι → Bool) : W.acc o τ = W'.acc o τ := by
  have hl : ∀ τ, W.Last o τ = W'.Last o τ := fun τ => funext fun i => propext
    ⟨fun h => ⟨h.1, fun j hj hd => hn j i hj ▸ h.2 j hj hd⟩,
      fun h => ⟨h.1, fun j hj hd => (hn j i hj).symm ▸ h.2 j hj hd⟩⟩
  have key : ∀ m τ, W.accN o m τ = W'.accN o m τ := fun m => by
    induction m with
    | zero => intro; rfl
    | succ m ih => intro τ; simp only [WallSys.accN, hl, ih, WallSys.jmp, hg]
  exact key _ _

end Fam

/-! ### Equivariance -/

namespace Fam
variable {γ : Deck S} (A : Fam γ)

lemma gj_smul (k : ℤ) (δ : Deck S) (i : Wl γ) : gj k (δ • i) = δ * gj k i * δ⁻¹ := by
  induction i using wl_ind with | _ a => ?_
  rw [wl_smul, gj_mk, gj_mk]; group

lemma near_off {u : Cov S} (hu : ∀ i, A.H i u ≠ 1 / 2) : ∀ᶠ v in 𝓝 u, ∀ i, A.H i v ≠ 1 / 2 := by
  obtain ⟨K, hK, hKn⟩ := exists_compact_mem_nhds u
  have hcl : IsClosed (⋃ i ∈ {i | ∃ w ∈ K, A.H i w = 1 / 2}, {w | A.H i w = 1 / 2}) :=
    (A.finite_meet hK).isClosed_biUnion fun i _ => isClosed_eq (A.cont_H i) continuous_const
  have hn : u ∉ ⋃ i ∈ {i | ∃ w ∈ K, A.H i w = 1 / 2}, {w | A.H i w = 1 / 2} := fun h => by
    obtain ⟨i, -, e⟩ := mem_iUnion₂.1 h; exact hu i e
  filter_upwards [hKn, hcl.isOpen_compl.mem_nhds hn] with v hv hv' i e
  exact hv' (mem_iUnion₂.2 ⟨i, ⟨v, hv, e⟩, e⟩)

/-- The action of the deck group on configurations. -/
def act (δ : Deck S) (τ : Wl γ → Bool) : Wl γ → Bool := fun i => τ (δ⁻¹ • i)

lemma act_σ (δ : Deck S) (u : Cov S) : act δ (A.σ u) = A.σ (δ • u) := funext fun i => by
  rw [act, ← A.σ_smul δ, smul_inv_smul]

lemma act_flip (δ : Deck S) (τ : Wl γ → Bool) (i : Wl γ) :
    act δ (WallSys.flip τ i) = WallSys.flip (act δ τ) (δ • i) :=
  WallSys.eq_flip (by simp [act]) fun j hj =>
    WallSys.flip_ne _ fun e => hj (by rw [← e, smul_inv_smul])

open WallSys (dif flip Reach acc Last)

variable {A} {k : ℤ} {o : Wl γ → Bool}

/-- A base configuration: reachable from every point, with all translates reachable. -/
structure Base (A : Fam γ) (k : ℤ) (o : Wl γ → Bool) : Prop where
  ok : (A.sys k).Ok o
  fin : ∀ u, (dif o (A.σ u)).Finite
  tr : ∀ δ : Deck S, (dif o (act δ o)).Finite

lemma base_σ (k : ℤ) (u : Cov S) : A.Base k (A.σ u) :=
  ⟨(A.reach k u u).1, A.finite_dif u, fun δ => by rw [act_σ]; exact A.finite_dif _ _⟩

lemma Base.reach (hb : A.Base k o) (u : Cov S) : (A.sys k).Reach o (A.σ u) :=
  ⟨(A.reach k u u).1, hb.fin u⟩

lemma Base.reach_act (hb : A.Base k o) (δ : Deck S) {τ : Wl γ → Bool}
    (hτ : (A.sys k).Reach o τ) : (A.sys k).Reach o (act δ τ) := by
  refine ⟨fun i j hij h => ?_, WallSys.dif_trans (hb.tr δ) ?_⟩
  · have hij' : δ⁻¹ • i ≠ δ⁻¹ • j := fun e => hij (smul_left_cancel _ e)
    change τ (δ⁻¹ • i) ≠ A.n i j at h
    change τ (δ⁻¹ • j) = A.n j i
    rw [← A.n_smul δ⁻¹ hij] at h; rw [← A.n_smul δ⁻¹ hij.symm]
    exact hτ.1 _ _ hij' h
  · exact (hτ.2.image (δ • ·)).subset fun i hi => ⟨_, hi, smul_inv_smul _ _⟩

lemma acc_self : (A.sys k).acc o o = 1 := by simp [WallSys.acc, WallSys.dif, WallSys.accN]

lemma Base.acc_act (hb : A.Base k o) (δ : Deck S) (m : ℕ) {τ : Wl γ → Bool}
    (hm : (dif o τ).ncard = m) (hτ : (A.sys k).Reach o τ) :
    (A.sys k).acc o (act δ τ) =
      (A.sys k).acc o (act δ o) * (δ * (A.sys k).acc o τ * δ⁻¹) := by
  induction m generalizing τ with
  | zero =>
    have : τ = o := funext fun i => by
      by_contra hc
      have : i ∈ dif o τ := Ne.symm hc
      rw [(Set.ncard_eq_zero hτ.2).1 hm] at this; exact this
    subst this
    simp [acc_self]
  | succ m ih =>
    have hne : (dif o τ).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨i, hi⟩ := WallSys.exists_last hb.ok hτ hne
    have hr := hi.reach hb.ok hτ
    have hm' : (dif o (flip τ i)).ncard = m := by
      have : dif o (flip τ i) = dif o τ \ {i} := by
        ext j
        by_cases hj : j = i
        · subst hj; simp [WallSys.dif, WallSys.not_eq_of_ne hi.1]
        · simp [WallSys.dif, hj, WallSys.flip_ne _ hj]
      rw [this, Set.ncard_sdiff_singleton_of_mem hi.1, hm]; rfl
    have h1 := ih hm' hr
    have h2 := hb.reach_act δ hr
    rw [act_flip] at h1 h2
    have h3 := WallSys.acc_flip hb.ok h2 (by rw [WallSys.flip_flip]; exact hb.reach_act δ hτ)
    rw [WallSys.flip_flip] at h3
    rw [h3, h1, WallSys.acc_last hb.ok hτ hi]
    simp only [act, WallSys.flip_self, inv_smul_smul, Bool.not_not]
    cases τ i <;> simp [WallSys.jmp, sys, gj_smul] <;> group

lemma Base.eq_acc (hb : A.Base k o) {D : Cov S → Deck S} (hD : A.Jumps k D) (u v : Cov S) :
    D v * ((A.sys k).acc o (A.σ v))⁻¹ = D u * ((A.sys k).acc o (A.σ u))⁻¹ := by
  let E := fun v => D v * ((A.sys k).acc o (A.σ v))⁻¹
  have hE : IsLocallyConstant E := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro v
    by_cases hv : ∃ i, A.H i v = 1 / 2
    · obtain ⟨i, hi⟩ := hv
      filter_upwards [A.near v, hD.on i v hi] with w hw hw'
      have hvi : A.σ v i = false := by rw [σ, hi, sd_half]
      have hoth : ∀ j, j ≠ i → A.σ w j = A.σ v j := fun j hj => hw j (A.ne_of hj.symm hi)
      cases hb' : A.σ w i
      · have : A.σ w = A.σ v := funext fun j => by
          by_cases hj : j = i
          · rw [hj, hb', hvi]
          · exact hoth j hj
        simp only [E, hw', this, hb']; simp
      · have e : A.σ w = flip (A.σ v) i := WallSys.eq_flip (by rw [hb', hvi]; rfl) hoth
        have := WallSys.acc_flip hb.ok (hb.reach v) (e ▸ hb.reach w)
        simp only [E, hw', hb', ite_true]
        rw [e, this, hvi]
        simp [WallSys.jmp, sys, mul_assoc]
    · push Not at hv
      filter_upwards [A.near v, hD.near v hv] with w hw hw'
      simp only [E, hw', funext fun i => hw i (hv i)]
  exact hE.apply_eq_of_preconnectedSpace v u

/-- The action on the deck group, computed from any base. -/
lemma Base.push (hb : A.Base k o) {D : Cov S → Deck S} (hD : A.Jumps k D) (u : Cov S)
    (δ : Deck S) : D (δ • u) * δ * (D u)⁻¹ = (D u * ((A.sys k).acc o (A.σ u))⁻¹) *
      ((A.sys k).acc o (act δ o) * δ) * (D u * ((A.sys k).acc o (A.σ u))⁻¹)⁻¹ := by
  have := hb.eq_acc hD u (δ • u)
  rw [mul_inv_eq_iff_eq_mul] at this
  rw [this, ← act_σ, hb.acc_act δ _ rfl (hb.reach u)]; group

end Fam

/-! ### Families of lifted strips -/

/-- Reverse the cut when `r`. -/
def nrm (r : Bool) (x : ℝ) : ℝ := if r then 1 - x else x

lemma nrm_half (r : Bool) (x : ℝ) : nrm r x = 1 / 2 ↔ x = 1 / 2 := by
  cases r
  · rfl
  · simp only [nrm, ite_true]; constructor <;> intro h <;> linarith

lemma continuous_nrm (r : Bool) : Continuous (nrm r) := by
  unfold nrm; cases r <;> simp <;> fun_prop

/-- The generator, reversed when `r`. -/
def gen (r : Bool) (γ : Deck S) : Deck S := if r then γ⁻¹ else γ

lemma zpowers_gen (r : Bool) (γ : Deck S) : Subgroup.zpowers (gen r γ) = Subgroup.zpowers γ := by
  cases r <;> simp [gen]

lemma zone_gen (r : Bool) (γ : Deck S) (C : Set (Cov S)) : zone (gen r γ) C = zone γ C := by
  cases r
  · rfl
  · ext u; simp only [zone, gen, ite_true, mem_ofPred_eq, inv_zpow']
    exact ⟨fun ⟨n, h⟩ => ⟨-n, h⟩, fun ⟨n, h⟩ => ⟨-n, by rwa [neg_neg]⟩⟩

lemma LStrip.half_mem_zone {N : Annulus S} (L : LStrip N) (θ : ℝ) :
    L.f θ (1 / 2) ∈ zone L.γ L.cell := by
  obtain ⟨n, a, ha, rfl⟩ := exists_int_add θ
  exact ⟨n, _, ⟨(a, 1 / 2), ⟨ha, by norm_num⟩, rfl⟩, by simp only; rw [← L.add_int, add_comm]⟩

/-- The family of translates of a lifted strip. -/
def LStrip.fam {N : Annulus S} (L : LStrip N) {η : Cov S → ℝ} (hη : L.IsEta η) (r : Bool) :
    Fam (gen r L.γ) where
  h u := nrm r (η u)
  cont := (continuous_nrm r).comp hη.cont
  inv u := by
    cases r
    · simp [gen, hη.smul_eq]
    · have := hη.smul_eq (L.γ⁻¹ • u); rw [smul_inv_smul] at this; simp [gen, this]
  C := L.cell
  cpt := L.isCompact_cell
  sub u hu := by
    obtain ⟨θ, rfl⟩ := hη.half_iff.1 ((nrm_half r _).1 hu)
    rw [zone_gen]; exact L.half_mem_zone θ
  conn := by
    have : {u | nrm r (η u) = 1 / 2} = range fun θ => L.f θ (1 / 2) := by
      ext u; simp only [mem_ofPred_eq, nrm_half, hη.half_iff, mem_range]
    rw [this]; exact isConnected_range (by fun_prop)
  disj δ hδ u hu hu' := by
    rw [zpowers_gen] at hδ
    obtain ⟨θ, rfl⟩ := hη.half_iff.1 ((nrm_half r _).1 hu)
    obtain ⟨θ', e⟩ := hη.half_iff.1 ((nrm_half r _).1 hu')
    obtain ⟨n, rfl⟩ := L.mem_zpowers half_Ioo half_Ioo e.symm
    exact hδ (Subgroup.zpow_mem_zpowers _ _)

section
variable {N : Annulus S} {L : LStrip N} {η : Cov S → ℝ} (hη : L.IsEta η) (r : Bool)

lemma fam_H (δ : Deck S) (u : Cov S) :
    (L.fam hη r).H (δ : Wl _) u = nrm r (η (δ⁻¹ • u)) := Fam.H_mk _ _ _

lemma fam_on {δ : Deck S} {u : Cov S} :
    (L.fam hη r).H (δ : Wl _) u = 1 / 2 ↔ ∃ θ, (L.smul δ).f θ (1 / 2) = u := by
  rw [fam_H, nrm_half, hη.half_iff]
  simp only [LStrip.smul_f, eq_inv_smul_iff]

/-- The displacement, normalized so that points on a wall count as lying below it. -/
def ndisp (k : ℤ) (F : C(Cov S, Cov S)) (u : Cov S) : Deck S :=
  if h : r = true ∧ ∃ i, (L.fam hη r).H i u = 1 / 2 then disp N k F u * (Fam.gj k h.2.choose)⁻¹
  else disp N k F u

lemma ndisp_off (k : ℤ) (F : C(Cov S, Cov S)) {u : Cov S}
    (hu : ∀ i, (L.fam hη r).H i u ≠ 1 / 2) : ndisp hη r k F u = disp N k F u :=
  dite_eq_right fun h => hu _ h.2.choose_spec

lemma ndisp_on (k : ℤ) (F : C(Cov S, Cov S)) {i : Wl (gen r L.γ)} {u : Cov S}
    (hu : (L.fam hη r).H i u = 1 / 2) :
    ndisp hη r k F u = disp N k F u * (if r then (Fam.gj k i)⁻¹ else 1) := by
  unfold ndisp
  cases r
  · rw [dite_eq_right (by simp)]; simp
  · have h : true = true ∧ ∃ i, (L.fam hη true).H i u = 1 / 2 := ⟨rfl, i, hu⟩
    rw [dite_eq_left h]
    have : h.2.choose = i := by
      by_contra hne; exact (L.fam hη true).ne_of hne h.2.choose_spec hu
    rw [this]; simp

lemma disp_gj (k : ℤ) (δ : Deck S) :
    Fam.gj k (δ : Wl (gen r L.γ)) = (L.smul δ).γ ^ (if r then -k else k) := by
  rw [Fam.gj_mk, LStrip.smul_γ, conj_zpow]
  cases r <;> simp [gen]

lemma jumps {k : ℤ} {F : C(Cov S, Cov S)} (hF : Lifts F (rtwist N k)) :
    (L.fam hη r).Jumps k (ndisp hη r k F) where
  near u hu := by
    have := disp_near hF (u := u) fun L' θ e => by
      obtain ⟨δ, rfl⟩ := L.exists_smul_eq L'
      exact hu δ ((fam_on hη r).2 ⟨θ, e⟩)
    filter_upwards [this, (L.fam hη r).near_off hu] with v hv hv'
    rw [ndisp_off hη r k F hv', ndisp_off hη r k F hu, hv]
  on i u hu := by
    induction i using wl_ind with | _ δ => ?_
    obtain ⟨θ, rfl⟩ := (fam_on hη r).1 hu
    let M := L.smul δ
    have ho := M.isOpen_image (U := {z | z.2 ∈ Ioo (0 : ℝ) 1}) (isOpen_Ioo.preimage continuous_snd)
      fun z hz => hz
    filter_upwards [ho.mem_nhds ⟨(θ, 1 / 2), half_Ioo, rfl⟩] with v hv
    obtain ⟨⟨a, t⟩, ht, rfl⟩ := hv
    dsimp only at ht ⊢
    have hH : (L.fam hη r).H δ (M.f a t) = nrm r (ramp t) := by
      rw [fam_H, LStrip.smul_f, inv_smul_smul, hη.on]
    have d0 : disp N k F ((L.smul δ).f θ (1 / 2)) = M.base' F := by
      rw [disp_f hF, ramp_half]; simp [up1, M]
    rw [ndisp_on hη r k F hu, d0]
    by_cases ht2 : t = 1 / 2
    · subst ht2
      rw [ndisp_on hη r k F ((fam_on hη r).2 ⟨a, rfl⟩), disp_f hF, Fam.σ, hH, ramp_half,
        (nrm_half r _).2 rfl, sd_half]
      simp [up1, M]
    · have hoff : ∀ j, (L.fam hη r).H j (M.f a t) ≠ 1 / 2 := fun j hj => by
        induction j using wl_ind with | _ ε => ?_
        obtain ⟨b, hb⟩ := (fam_on hη r).1 hj
        exact ht2 (M.eq_shift ht half_Ioo hb.symm).1
      rw [ndisp_off hη r k F hoff, disp_f hF, Fam.σ, hH, disp_gj]
      rcases lt_or_gt_of_ne ht2 with hlt | hgt
      · have h1 : up1 (ramp t) = 0 := ite_eq_right fun h => (ramp_gt.1 h).not_gt hlt
        have h2 : ramp t < 1 / 2 := lt_of_le_of_ne (not_lt.1 fun h => (ramp_gt.1 h).not_gt hlt)
          fun h => ht2 (half_eq_ramp h)
        rw [h1]
        cases r
        · rw [show sd (nrm false (ramp t)) = false from decide_eq_false h2.not_gt]; simp
        · rw [show sd (nrm true (ramp t)) = true from decide_eq_true (show 1 / 2 < 1 - ramp t by
            linarith)]
          simp [M, mul_assoc]
      · have h1 : up1 (ramp t) = 1 := ite_eq_left (ramp_gt.2 hgt)
        have h2 := ramp_gt.2 hgt
        rw [h1]
        cases r
        · rw [show sd (nrm false (ramp t)) = true from decide_eq_true h2]; simp [M]
        · rw [show sd (nrm true (ramp t)) = false from decide_eq_false (show ¬ 1 / 2 < 1 - ramp t by
            linarith)]
          simp [M]

lemma push_disp' {k : ℤ} {F : C(Cov S, Cov S)} (hF : Lifts F (rtwist N k)) (u : Cov S)
    (δ : Deck S) : push F δ = disp N k F (δ • u) * δ * (disp N k F u)⁻¹ := by
  by_cases hm : u ∈ Mid N
  · obtain ⟨M, θ, t, -, rfl⟩ := hm
    have := push_disp hF (M.not_mid (θ := 0) (t := 0) (by norm_num)) δ
    rw [← LStrip.smul_f, disp_f hF, disp_f hF, ramp_lo (by norm_num)] at this
    simp only [show up1 0 = 0 by norm_num [up1], mul_zero, zpow_zero, mul_one] at this
    rw [← LStrip.smul_f, disp_f hF, disp_f hF, this, LStrip.smul_γ, conj_zpow]; group
  · exact push_disp hF hm δ

lemma push_ndisp {k : ℤ} {F : C(Cov S, Cov S)} (hF : Lifts F (rtwist N k)) (u : Cov S)
    (δ : Deck S) : push F δ = ndisp hη r k F (δ • u) * δ * (ndisp hη r k F u)⁻¹ := by
  rw [push_disp' hF u δ]
  by_cases h : ∃ i, (L.fam hη r).H i u = 1 / 2
  · obtain ⟨i, hi⟩ := h
    rw [ndisp_on hη r k F hi, ndisp_on hη r k F (i := δ • i) (by rwa [Fam.H_smul])]
    split_ifs
    · rw [Fam.gj_smul]; group
    · simp
  · push Not at h
    rw [ndisp_off hη r k F h, ndisp_off hη r k F (u := δ • u) fun i e =>
      h (δ⁻¹ • i) (by rwa [← (L.fam hη r).H_smul δ, smul_inv_smul])]

end

/-! ### Comparison -/

/-- `L` advances like `M`, backwards when `r`. -/
def Aligned {N N' : Annulus S} (M : LStrip N) (L : LStrip N') (r : Bool) : Prop :=
  gen r L.γ = M.γ

lemma homotopic_of_fam {γ : Deck S} (hγ : DeckGood γ) {A B : Fam γ} {C : Set (Cov S)}
    (hC : IsCompact C) (hB : ∀ u, B.h u = 1 / 2 → u ∈ zone γ C) (hA : A.Agree B C) {k : ℤ}
    {D E : Cov S → Deck S} (hD : A.Jumps k D) (hE : B.Jumps k E) (u : Cov S) :
    ∃ c : Deck S, ∀ δ, D (δ • u) * δ * (D u)⁻¹ = c * (E (δ • u) * δ * (E u)⁻¹) * c⁻¹ := by
  have hn : ∀ i j, i ≠ j → A.n i j = B.n i j := fun i j h => hA.n_eq hC hγ hB h
  have hfin : (WallSys.dif (A.σ u) (B.σ u)).Finite :=
    (finite_zone_inter γ hC (isCompact_singleton (x := u))).subset fun i hi => by
      by_contra hc
      exact hi (hA.σ_eq fun ⟨δ, hδ, hz⟩ => hc ⟨δ, hδ, _, hz, by simp⟩)
  have bA := A.base_σ k u
  have bB : B.Base k (A.σ u) := ⟨fun i j hij h => by
      change _ ≠ B.n i j at h; change _ = B.n j i
      rw [← hn i j hij] at h; rw [← hn j i hij.symm]; exact bA.ok i j hij h,
    fun v => WallSys.dif_trans hfin (B.finite_dif u v), bA.tr⟩
  refine ⟨D u * ((A.sys k).acc (A.σ u) (A.σ u))⁻¹ * (E u * ((B.sys k).acc (A.σ u) (B.σ u))⁻¹)⁻¹,
    fun δ => ?_⟩
  rw [bA.push hD u δ, bB.push hE u δ, funext (Fam.acc_congr (W := A.sys k) (W' := B.sys k) rfl hn (A.σ u))]
  group

/-- A lift translated on the left. -/
def lmul (c : Deck S) (F : C(Cov S, Cov S)) : C(Cov S, Cov S) := ⟨fun u => c • F u, by fun_prop⟩

lemma lifts_lmul {F : C(Cov S, Cov S)} {f : S → S} (hF : Lifts F f) (c : Deck S) :
    Lifts (lmul c F) f := fun u => hF u

lemma push_lmul {F : C(Cov S, Cov S)} {f : S → S} (hF : Lifts F f) (c δ : Deck S) :
    push (lmul c F) δ = c * push F δ * c⁻¹ := by
  apply push_eq (lifts_lmul hF c) (u := above (Invariance.base S))
  change c • F (δ • _) = _ • c • F _
  rw [push_spec hF, ← mul_smul, ← mul_smul, inv_mul_cancel_right]

/-- **Comparison of twists.** -/
theorem homotopic_rtwist {N N' : Annulus S} (M : LStrip N) (L : LStrip N') {r : Bool}
    (hr : Aligned M L r) {η η' : Cov S → ℝ} (hη : M.IsEta η) (hη' : L.IsEta η') (hγ : DeckGood M.γ)
    {C : Set (Cov S)} (hC : IsCompact C) (hsub : ∀ u, η' u = 1 / 2 → u ∈ zone M.γ C)
    (hag : ∀ u, u ∉ zone M.γ C → sd (η u) = sd (nrm r (η' u))) (k : ℤ)
    (hX : ∀ {f g : C(S, S)} {F F' : C(Cov S, Cov S)}, Lifts F f → Lifts F' g →
      (∀ γ, push F γ = push F' γ) → f.Homotopic g) :
    (rtwist N k).Homotopic (rtwist N' k) := by
  obtain ⟨F, hF⟩ := exists_lifts (rtwist N k)
  obtain ⟨F', hF'⟩ := exists_lifts (rtwist N' k)
  have main : ∀ {γ : Deck S} (e : gen r L.γ = γ), γ = M.γ →
      ∃ c : Deck S, ∀ δ, push F δ = c * push F' δ * c⁻¹ := by
    intro γ e e'
    subst e
    have key : ∀ {γ' : Deck S} (A : Fam γ') (D : Cov S → Deck S), A.Jumps k D →
        (∀ u δ, push F δ = D (δ • u) * δ * (D u)⁻¹) → (h : γ' = gen r L.γ) →
        (∀ u, A.h u = η u) → ∃ c : Deck S, ∀ δ, push F δ = c * push F' δ * c⁻¹ := by
      intro γ' A D hD hp h hA
      subst h
      obtain ⟨c, hc⟩ := homotopic_of_fam (e' ▸ hγ) hC (B := L.fam hη' r) (A := A)
        (fun u hu => e' ▸ hsub u ((nrm_half r _).1 hu))
        (fun u hu => by rw [hA]; exact hag u (e' ▸ hu)) hD (jumps hη' r hF') (M.f 0 0)
      exact ⟨c, fun δ => by rw [hp (M.f 0 0), push_ndisp hη' r hF' (M.f 0 0)]; exact hc δ⟩
    exact key (M.fam hη false) _ (jumps hη false hF) (push_ndisp hη false hF) e'.symm (fun _ => rfl)
  obtain ⟨c, hc⟩ := main hr rfl
  exact hX hF (lifts_lmul hF' c) fun δ => by rw [push_lmul hF', hc]

end
end Fried.NormalForm
