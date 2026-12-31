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

public import Fried.NormalForm.Axis

/-! Sampling cuts on the tiles of the cover: two cuts invariant along an axis that change by the same amount along the transverse line agree off a periodic neighborhood. -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.openClassical false

namespace Fried.NormalForm

open Set Filter Topology
open Fried.Growth Fried.Growth.Tile
open Fried.Invariance (Cov Deck pr pr_smul exists_smul above pr_above smul_inj lift_unique
  finite_smul_inter)

noncomputable section
open Classical

variable {A B Q : Type} {G : HalfGluing A B Q} {S : Surface} {R : HalfRealization G S}

/-! ### Tiles near a zone -/

lemma tsq_meet {γ : Deck S} {C : Set (Cov S)} (hC : IsCompact C) {T : Tile R} {u : Cov S}
    (hu : u ∈ tsq T) (hz : u ∈ zone γ C) : ∃ U ∈ tilesIn R hC, ∃ n : ℤ, U.smul (γ ^ n) = T := by
  obtain ⟨n, w, hw, rfl⟩ := hz
  refine ⟨T.smul (γ ^ (-n)), (mem_tilesIn hC).2 ⟨w, ?_, hw⟩, n, ?_⟩
  · rw [tsq_smul]; exact ⟨_, hu, by simp only; rw [← mul_smul, ← zpow_add]; simp⟩
  · rw [smul_smul', ← zpow_add]; simp [smul_one']

/-- The union of the squares of `F`. -/
def tsqs (F : Finset (Tile R)) : Set (Cov S) := ⋃ T ∈ F, tsq T

lemma isCompact_tsqs (F : Finset (Tile R)) : IsCompact (tsqs F) :=
  F.isCompact_biUnion fun T _ => isCompact_tsq T

lemma Same.tsq_eq {T U : Tile R} (h : Same T U) : tsq T = tsq U := by
  rcases h with rfl | rfl; exacts [rfl, tsq_turn _]

lemma meet_zone_tsqs {γ : Deck S} {F : Finset (Tile R)} {U T : Tile R} {n : ℤ} (hU : U ∈ F)
    (h : Same (U.smul (γ ^ n)) T) {u : Cov S} (hu : u ∈ tsq T) : u ∈ zone γ (tsqs F) := by
  have : u ∈ tsq (U.smul (γ ^ n)) := h.tsq_eq ▸ hu
  rw [tsq_smul] at this
  obtain ⟨w, hw, e⟩ := this
  exact ⟨n, w, mem_biUnion hU hw, e⟩

/-! ### The change along the transverse line -/

variable {d : Bool} {T₀ : Tile R}

/-- `g` changes by `k` from far behind to far ahead along the transverse line. -/
def Chg (d : Bool) (T₀ : Tile R) (g : Tile R → ℤ) (k : ℤ) : Prop :=
  ∀ᶠ M : ℕ in atTop, g (go (!d) M T₀) - g (go (!d) (-M) T₀) = k

lemma Chg.unique {g : Tile R → ℤ} {k l : ℤ} (h : Chg d T₀ g k) (h' : Chg d T₀ g l) : k = l :=
  let ⟨_, a, b⟩ := (h.and h').exists; a.symm.trans b

lemma Chg.sub {g g' : Tile R → ℤ} {k l : ℤ} (h : Chg d T₀ g k) (h' : Chg d T₀ g' l) :
    Chg d T₀ (fun T => g T - g' T) (k - l) :=
  (h.and h').mono fun M ⟨a, b⟩ => by simp only; omega

/-- A function on `ℤ` that is eventually constant in both directions. -/
lemma eventually_const_int (f : ℤ → ℤ) (M : ℕ) (h : ∀ k : ℤ, (M ≤ k ∨ k < -M) → f k = f (k - 1)) :
    (∀ k : ℤ, M - 1 ≤ k → f k = f (M - 1)) ∧ ∀ k : ℤ, k ≤ -M - 1 → f k = f (-M - 1) := by
  constructor
  · intro k hk
    induction k, hk using Int.leInduction with
    | base => rfl
    | succ k hk ih => rw [h _ (.inl (by omega)), add_sub_cancel_right, ih]
  · intro k hk
    induction k, hk using Int.leInductionDown with
    | base => rfl
    | pred k hk ih => rw [← ih, h k (.inr (by omega))]

/-- A periodic 2-chain whose boundary meets finitely many orbits. -/
structure PCh (γ : Deck S) (g : Tile R → ℤ) : Prop where
  turn : ∀ T, g T.turn = g T
  inv : ∀ (n : ℤ) T, g (T.smul (γ ^ n)) = g T
  fin : ∃ F : Finset (Tile R), ∀ d T, dual g d T ≠ 0 → ∃ U ∈ F, ∃ n : ℤ, U.smul (γ ^ n) = T

lemma PCh.sub {γ : Deck S} {g g' : Tile R → ℤ} (h : PCh γ g) (h' : PCh γ g') :
    PCh γ fun T => g T - g' T := by
  refine ⟨fun T => by rw [h.turn, h'.turn], fun n T => by rw [h.inv, h'.inv], ?_⟩
  obtain ⟨F, hF⟩ := h.fin; obtain ⟨F', hF'⟩ := h'.fin
  refine ⟨F ∪ F', fun d T hne => ?_⟩
  by_cases h0 : dual g d T = 0
  · obtain ⟨U, hU, n⟩ := hF' d T fun h1 => hne (by rw [dual_sub, h0, h1, sub_self])
    exact ⟨U, Finset.mem_union_right _ hU, n⟩
  · obtain ⟨U, hU, n⟩ := hF d T h0
    exact ⟨U, Finset.mem_union_left _ hU, n⟩

/-- Only finitely many tiles of the transverse line meet the orbits of a finite set. -/
lemma finite_go_orb (F : Finset (Tile R)) :
    ∃ M : ℕ, ∀ k : ℤ, (M ≤ k ∨ k < -M) → ∀ U ∈ F, ∀ n : ℤ,
      ¬ Same (U.smul (adv d T₀ ^ n)) (go (!d) k T₀) := by
  have hfin : ∀ U : Tile R, {k : ℤ | ∃ n : ℤ, Same (U.smul (adv d T₀ ^ n)) (go (!d) k T₀)}.Finite :=
    fun U => ((finite_onV (d := d) (T₀ := T₀) U).biUnion fun n _ =>
      (finite_go (!d) T₀ (F := {U.smul (adv d T₀ ^ n), (U.smul (adv d T₀ ^ n)).turn})
        (toFinite _))).subset fun k ⟨n, h⟩ => mem_biUnion (onV_iff.2 ⟨k, h⟩) (by
          rcases h with h | h
          · exact .inl h.symm
          · exact .inr (by rw [h, turn_turn]; rfl))
  have hall := F.finite_toSet.biUnion fun U _ => hfin U
  obtain ⟨M, hM⟩ := (hall.image Int.natAbs).bddAbove
  exact ⟨M + 1, fun k hk U hU n h => by
    have := hM ⟨k, mem_biUnion hU ⟨n, h⟩, rfl⟩
    omega⟩

lemma PCh.lim {g : Tile R → ℤ} (h : PCh (adv d T₀) g) :
    ∃ M : ℕ, (∀ k : ℤ, (M ≤ k ∨ k < -M) → dual g d (go (!d) k T₀) = 0) ∧
      Chg d T₀ g (g (go (!d) (M - 1) T₀) - g (go (!d) (-M - 1) T₀)) := by
  obtain ⟨F, hF⟩ := h.fin
  obtain ⟨M, hM⟩ := finite_go_orb (d := d) (T₀ := T₀) F
  have h0 : ∀ k : ℤ, (M ≤ k ∨ k < -M) → dual g d (go (!d) k T₀) = 0 := fun k hk =>
    by_contra fun hne => let ⟨U, hU, n, e⟩ := hF _ _ hne; hM k hk U hU n (.inl e)
  refine ⟨M, h0, ?_⟩
  obtain ⟨a, b⟩ := eventually_const_int (fun k => g (go (!d) k T₀)) M fun k hk => by
    have := h0 k hk
    rw [dual_go h.turn] at this
    have := (mul_eq_zero.1 this).resolve_left (by cases d <;> simp [eps])
    omega
  filter_upwards [eventually_ge_atTop (M + 1)] with N hN
  rw [a N (by omega), b (-N) (by omega)]

lemma PCh.exists_chg {g : Tile R → ℤ} (h : PCh (adv d T₀) g) : ∃ k, Chg d T₀ g k :=
  let ⟨_, _, h⟩ := h.lim; ⟨_, h⟩

/-- A periodic 2-chain that does not change along the transverse line is constant off
finitely many orbits. -/
theorem PCh.const {g : Tile R → ℤ} (h : PCh (adv d T₀) g) (h0 : Chg d T₀ g 0) :
    ∃ (F : Finset (Tile R)) (m : ℤ), ∀ T,
      (∀ U ∈ F, ∀ n : ℤ, ¬ Same (U.smul (adv d T₀ ^ n)) T) → g T = m := by
  obtain ⟨F, hF⟩ := h.fin
  obtain ⟨M, hM, hc⟩ := h.lim
  obtain ⟨F', m, hm⟩ := const_of_flux (adv_inf d T₀) h.turn h.inv F hF xside_lim
    (fun E hE hkE => by
      rw [flux_eq h.turn M hM E hE hkE, hc.unique h0, mul_zero]) T₀
  exact ⟨F', m, fun T hT => hm T fun U hU =>
    ⟨fun ⟨n, e⟩ => hT U hU n (.inl e), fun ⟨n, e⟩ => hT U hU n (.inr e)⟩⟩

/-! ### Cuts sampled on tiles -/

/-- The center of a tile. -/
def ctr (T : Tile R) : Cov S := T.f (1 / 2, 1 / 2)

lemma ctr_mem (T : Tile R) : ctr T ∈ tsq T := mem_tsq T _

lemma ctr_turn (T : Tile R) : ctr T.turn = ctr T := by
  rw [ctr, ctr, turn_f]; congr 1; norm_num [turnPt]

/-- A cut of the cover, invariant under `γ`, with its middle in a zone. -/
structure Cut (γ : Deck S) (h : Cov S → ℝ) : Prop where
  cont : Continuous h
  inv : ∀ u, h (γ • u) = h u
  zone' : ∃ C, IsCompact C ∧ ∀ u, h u = 1 / 2 → u ∈ zone γ C

lemma cut_of {N : Annulus S} {L : LStrip N} {η : Cov S → ℝ} (hη : L.IsEta η) (r : Bool) :
    Cut (gen r L.γ) fun u => nrm r (η u) :=
  ⟨(L.fam hη r).cont, (L.fam hη r).inv, _, (L.fam hη r).cpt, (L.fam hη r).sub⟩

/-- The side of the center of `T`. -/
def smp (h : Cov S → ℝ) (T : Tile R) : ℤ := up1 (h (ctr T))

lemma up1_eq_iff {a b : ℝ} : up1 a = up1 b ↔ sd a = sd b := by
  unfold up1 sd; by_cases ha : 1 / 2 < a <;> by_cases hb : 1 / 2 < b <;> simp only [ha, hb] <;> simp

lemma up1_cases (a : ℝ) : up1 a = 0 ∨ up1 a = 1 := by unfold up1; split_ifs <;> simp

lemma up1_const {h : Cov S → ℝ} (hc : Continuous h) {U : Set (Cov S)} (hU : IsPreconnected U)
    (hne : ∀ u ∈ U, h u ≠ 1 / 2) {u v : Cov S} (hu : u ∈ U) (hv : v ∈ U) :
    up1 (h u) = up1 (h v) := up1_eq_iff.2 (sd_const hc hU hne hu hv)

lemma up1_tsq {h : Cov S → ℝ} (hc : Continuous h) {T : Tile R} (hne : ∀ u ∈ tsq T, h u ≠ 1 / 2)
    {u v : Cov S} (hu : u ∈ tsq T) (hv : v ∈ tsq T) : up1 (h u) = up1 (h v) :=
  up1_const hc (isPreconnected_tsq T) hne hu hv

lemma Cut.pch {γ : Deck S} {h : Cov S → ℝ} (H : Cut γ h) : PCh γ (smp (R := R) h) := by
  obtain ⟨C, hC, hz⟩ := H.zone'
  refine ⟨fun T => by rw [smp, smp, ctr_turn], fun n T => inv_zpow (h := fun u => up1 (h u))
    (fun u => by simp only [H.inv]) n _,
    tilesIn R hC ∪ (tilesIn R hC).image (rv false) ∪ (tilesIn R hC).image (rv true),
    fun d T hne => ?_⟩
  have key : ∀ (T : Tile R) v, v ∈ tsq T → up1 (h (ctr T)) ≠ up1 (h v) →
      ∃ U ∈ tilesIn R hC, ∃ n : ℤ, U.smul (γ ^ n) = T := fun T v hv hne => by
    by_contra hn
    exact hne (up1_tsq H.cont (fun u hu e => hn (tsq_meet hC hu (hz u e))) (ctr_mem T) hv)
  by_cases h1 : up1 (h (ctr T)) = up1 (h (c00 T))
  · have h2 : up1 (h (ctr (T.rv d))) ≠ up1 (h (c00 T)) := fun h2 => hne (by
      unfold dual smp; rw [h1, h2]; ring)
    obtain ⟨U, hU, n, e⟩ := key (T.rv d) _ (c10_rv d T ▸ c10_mem d _) h2
    refine ⟨U.rv d, ?_, n, by rw [← rv_smul, e, rv_rv]⟩
    cases d
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hU))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hU)
  · obtain ⟨U, hU, n⟩ := key T _ (c00_mem T) h1
    exact ⟨U, Finset.mem_union_left _ (Finset.mem_union_left _ hU), n⟩

lemma zone_union {γ : Deck S} {C C' : Set (Cov S)} {u : Cov S} :
    u ∈ zone γ (C ∪ C') ↔ u ∈ zone γ C ∨ u ∈ zone γ C' := by
  constructor
  · rintro ⟨n, w, hw | hw, e⟩
    exacts [.inl ⟨n, w, hw, e⟩, .inr ⟨n, w, hw, e⟩]
  · rintro (h | h)
    exacts [zone_mono subset_union_left h, zone_mono subset_union_right h]

/-- Off a zone, the side is constant on tiles. -/
lemma Cut.far {γ : Deck S} {h : Cov S → ℝ} (H : Cut γ h) :
    ∃ C, IsCompact C ∧ ∀ T : Tile R, (∃ u ∈ tsq T, u ∉ zone γ C) → ∀ u ∈ tsq T, h u ≠ 1 / 2 := by
  obtain ⟨C, hC, hz⟩ := H.zone'
  refine ⟨tsqs (tilesIn R hC), isCompact_tsqs _, ?_⟩
  rintro T ⟨v, hv, hn⟩ u hu e
  obtain ⟨U, hU, n, rfl⟩ := tsq_meet hC hu (hz u e)
  rw [tsq_smul] at hv
  obtain ⟨w, hw, rfl⟩ := hv
  exact hn ⟨n, w, mem_biUnion hU hw, rfl⟩

/-- **Two cuts changing by the same nonzero amount along the transverse line agree far out.** -/
theorem agree_of_chg {h h' : Cov S → ℝ} (H : Cut (adv d T₀) h) (H' : Cut (adv d T₀) h') {k : ℤ}
    (hk0 : k ≠ 0) (hk : Chg d T₀ (smp h) k) (hk' : Chg d T₀ (smp h') k) :
    ∃ C : Set (Cov S), IsCompact C ∧ ∀ u, u ∉ zone (adv d T₀) C → sd (h u) = sd (h' u) := by
  have h0 := hk.sub hk'
  rw [sub_self] at h0
  obtain ⟨F, m, hm⟩ := (H.pch.sub H'.pch).const h0
  obtain ⟨C, hC, f1⟩ := H.far (R := R)
  obtain ⟨C', hC', f2⟩ := H'.far (R := R)
  obtain ⟨M, hM⟩ := finite_go_orb (d := d) (T₀ := T₀) F
  obtain ⟨N, hN, e1, e2⟩ := ((eventually_ge_atTop (M + 1)).and (hk.and hk')).exists
  have a1 : smp h (go (!d) N T₀) - smp h' (go (!d) N T₀) = m := hm _ (hM _ (.inl (by omega)))
  have a2 : smp h (go (!d) (-N) T₀) - smp h' (go (!d) (-N) T₀) = m := hm _ (hM _ (.inr (by omega)))
  have hm0 : m = 0 := by
    unfold smp at a1 a2 e1 e2
    rcases up1_cases (h (ctr (go (!d) N T₀))) with b1 | b1 <;>
    rcases up1_cases (h (ctr (go (!d) (-N) T₀))) with b2 | b2 <;>
    rcases up1_cases (h' (ctr (go (!d) N T₀))) with b3 | b3 <;>
    rcases up1_cases (h' (ctr (go (!d) (-N) T₀))) with b4 | b4 <;> omega
  refine ⟨C ∪ C' ∪ tsqs F, (hC.union hC').union (isCompact_tsqs F), fun u hu => ?_⟩
  simp only [zone_union, not_or] at hu
  obtain ⟨T, p, hp, rfl⟩ := Tile.exists_mem (R := R) u
  have hu' : T.f p ∈ tsq T := ⟨p, hp, rfl⟩
  have := hm T fun U hU n hs => hu.2 (meet_zone_tsqs hU hs hu')
  simp only [smp] at this
  rw [up1_tsq H.cont (f1 T ⟨_, hu', hu.1.1⟩) (ctr_mem T) hu',
    up1_tsq H'.cont (f2 T ⟨_, hu', hu.1.2⟩) (ctr_mem T) hu'] at this
  exact up1_eq_iff.1 (by omega)


lemma adv_smul (d : Bool) (δ : Deck S) (T : Tile R) : adv d (T.smul δ) = δ * adv d T * δ⁻¹ := by
  apply smul_inj' (T := T.smul δ)
  have := go_per d (T.smul δ)
  rw [← this, smul_x, go_smul, go_per, smul_smul', smul_smul', inv_mul_cancel_right]

lemma exists_adv_eq {v : A ⊕ B} (M : LStrip (annulus R v)) :
    ∃ T₀ : Tile R, adv (ax v) T₀ = M.γ := by
  obtain ⟨δ, rfl⟩ := (lcyl R v).exists_smul_eq M
  exact ⟨(tl R (base G v)).smul δ, adv_smul _ _ _⟩

/-- Every lifted strip advancing along a line of tiles changes from right to left along the
transverse line. -/
def ChgOne : Prop :=
  ∀ (a b : ℕ) (Q : Type) (G : HalfGluing (Fin a) (Fin b) Q) (S : Surface)
    (R : HalfRealization G S) (d : Bool) (T₀ : Tile R) (N : Annulus S) (L : LStrip N) (r : Bool)
    (η : Cov S → ℝ), gen r L.γ = adv d T₀ → L.IsEta η →
    Chg d T₀ (smp fun u => nrm r (η u)) (eps d)

/-- **Reduction of `SidesAgree`** to the change of one cut along the transverse line. -/
theorem sidesAgree_of (H : ChgOne) : SidesAgree := by
  intro a b Q G S R v M N L r η η' hr hη hη'
  obtain ⟨T₀, e⟩ := exists_adv_eq M
  have e' : gen r L.γ = adv (ax v) T₀ := hr.trans e.symm
  have c1 : Cut (adv (ax v) T₀) η := e ▸ cut_of hη false
  have c2 : Cut (adv (ax v) T₀) fun u => nrm r (η' u) := e' ▸ cut_of hη' r
  rw [← e]
  exact agree_of_chg c1 c2 (by cases ax v <;> simp [eps]) (H a b Q G S R _ T₀ _ M false η e.symm hη)
    (H a b Q G S R _ T₀ N L r η' e' hη')

end
end Fried.NormalForm
