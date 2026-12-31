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

public import Fried.NormalForm.Grid

/-! Straight lines of tiles on the universal cover are infinite and separate the cover. -/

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

/-! ### Lines are infinite -/

lemma lw_go (d : Bool) (T : Tile R) (n : ℕ) :
    LW R (c00 T) ((List.range n).map fun i => (d, (fwd G d)^[i] T.x)) (c00 (go d n T)) := by
  induction n with
  | zero => simpa using LW.nil (R := R) (c00 T)
  | succ n ih =>
    rw [List.range_succ, List.map_append, Nat.cast_succ, go_succ]
    refine ih.append (LW.single ?_)
    have := (go d n T).lstep d
    rwa [go_x, zpow_nat_apply] at this

lemma run_sl (x : Fr Q) (u : Fib G) (n : ℕ) :
    (tree G).run ((List.range n).map fun i => (false, (fwd G false)^[i] x)) u =
      (u.1, ((sl G)^[n] (u.2, x)).1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, Sys.run_append, ih, Function.iterate_succ_apply']
    have : ((sl G)^[n] (u.2, x)).2 = (fwd G false)^[n] x := by
      rw [← zpow_nat_apply, ← zpow_nat_apply, zpow_sl_snd]; rfl
    change ((u.1, step G _ _) : Fib G) = (u.1, step G _ _)
    rw [← this]

lemma go_ne (d : Bool) (T : Tile R) {n : ℕ} (hn : 0 < n) : c00 (go d n T) ≠ c00 T := by
  obtain ⟨Λ, hΛ, h0⟩ := exists_labels (tree G) T (root G)
  have h := hΛ.run (lw_go d T n)
  change Λ _ = (tree G).run _ (Λ (T.f (0, 0))) at h
  rw [h0] at h
  intro e
  rw [e, show Λ (c00 T) = root G from h0] at h
  cases d
  · rw [run_sl] at h
    exact iterate_sl_ne hn (wd0 G, T.x) (congrArg Prod.snd h).symm
  · have := dep_pos (fun _ => 1) (pos_range (G := G) true T.x n)
    rw [← h] at this
    have hw : ww G (fun _ => 1) ((List.range n).map fun i => (true, (fwd G true)^[i] T.x)) = n := by
      simp [ww, ew, Function.comp_def]
    rw [hw] at this
    change 0 = n at this; omega

lemma go_inj {d : Bool} {T : Tile R} {k l : ℤ} (h : go d k T = go d l T) : k = l := by
  have key : ∀ {k l : ℤ}, k < l → go d k T = go d l T → False := fun {k l} hlt h => by
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hlt.le)
    refine go_ne d (go d k T) (n := n) (by omega) ?_
    rw [← go_add, ← hn, sub_add_cancel, h]
  rcases lt_trichotomy k l with hlt | rfl | hlt
  exacts [(key hlt h).elim, rfl, (key hlt h.symm).elim]

lemma go_ne_turn (d : Bool) (k : ℤ) (T : Tile R) : go d k T ≠ T.turn := fun h =>
  not_sameCycle_turn (G := G) d T.x ⟨k, by rw [← go_x, h]; rfl⟩

/-- `T'` lies on the line through `T` along `d`, in the same direction. -/
def OnL (d : Bool) (T T' : Tile R) : Prop := ∃ k, go d k T = T'

lemma onL_self (d : Bool) (T : Tile R) : OnL d T T := ⟨0, go_zero d T⟩

lemma OnL.nx {d : Bool} {T T' : Tile R} : OnL d T (T'.nx d) ↔ OnL d T T' := by
  constructor
  · rintro ⟨k, h⟩
    exact ⟨k - 1, (stp d).injective (by rw [stp_apply, stp_apply, ← go_succ, sub_add_cancel, h])⟩
  · rintro ⟨k, rfl⟩; exact ⟨k + 1, go_succ d k T⟩

lemma OnL.not_turn {d : Bool} {T T' : Tile R} (h : OnL d T T') : ¬ OnL d T T'.turn := by
  rintro ⟨l, hl⟩
  obtain ⟨k, rfl⟩ := h
  exact go_ne_turn d (l - k) (go d k T) (by rw [← go_add, sub_add_cancel, hl])

lemma OnL.smul {d : Bool} {T T' : Tile R} (γ : Deck S) : OnL d (T.smul γ) (T'.smul γ) ↔ OnL d T T' := by
  refine exists_congr fun k => ?_
  rw [go_smul]
  exact ⟨fun h => by simpa [smul_smul', smul_one'] using congrArg (Tile.smul γ⁻¹) h, fun h => h ▸ rfl⟩

lemma OnL.eq {d : Bool} {T T' : Tile R} (h : OnL d T T') (U : Tile R) : OnL d T' U ↔ OnL d T U := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨fun ⟨l, e⟩ => ⟨l + k, by rw [go_add, e]⟩, fun ⟨l, e⟩ => ⟨l - k, by rw [← go_add, sub_add_cancel, e]⟩⟩

/-! ### The cut across a line -/

/-- The cochain counting crossings, along `d`, of the line through `T₀` transverse to `d`. -/
def xcut (d : Bool) (T₀ : Tile R) : Coch R := fun e T =>
  if e = d then (if OnL (!d) T₀ T then 1 else if OnL (!d) T₀ T.turn then -1 else 0) else 0

lemma xcut_self {d : Bool} {T₀ T : Tile R} (h : OnL (!d) T₀ T) : xcut d T₀ d T = 1 := by
  simp [xcut, h]
lemma xcut_turn {d : Bool} {T₀ T : Tile R} (h : OnL (!d) T₀ T.turn) : xcut d T₀ d T = -1 := by
  have : ¬ OnL (!d) T₀ T := fun h' => h'.not_turn h
  simp [xcut, h, this]
lemma xcut_zero {d : Bool} {T₀ T : Tile R} (h : ¬ OnL (!d) T₀ T) (h' : ¬ OnL (!d) T₀ T.turn) :
    xcut d T₀ d T = 0 := by simp [xcut, h, h']
@[simp] lemma xcut_not (d : Bool) (T₀ T : Tile R) : xcut d T₀ (!d) T = 0 := by simp [xcut]

lemma xcut_nx (d : Bool) (T₀ T : Tile R) : xcut d T₀ d (T.nx (!d)) = xcut d T₀ d T := by
  have h2 : OnL (!d) T₀ (T.nx (!d)).turn ↔ OnL (!d) T₀ T.turn := by
    rw [← OnL.nx (T' := (T.nx (!d)).turn), nx_turn, nx_pv]
  simp only [xcut, OnL.nx, h2]

lemma anti_xcut (d : Bool) (T₀ : Tile R) : Anti (xcut d T₀) := by
  intro e T
  by_cases he : e = d
  · subst he
    rw [rv, ← nx_turn, xcut_nx]
    by_cases h : OnL (!e) T₀ T
    · rw [xcut_self h, xcut_turn (by rwa [turn_turn])]
    by_cases h' : OnL (!e) T₀ T.turn
    · rw [xcut_self h', xcut_turn h']; rfl
    rw [xcut_zero h h', xcut_zero h' (by rwa [turn_turn])]; rfl
  · simp [xcut, he]

lemma bd_frame {c : Coch R} (hc : Anti c) (d : Bool) (T : Tile R) :
    bd c T = (if d then -1 else 1) * (c d T + c (!d) (T.nx d) - c d (T.nx (!d)) - c (!d) T) := by
  rw [bd_eq hc]; cases d <;> simp [nx]
  ring

lemma bd_xcut (d : Bool) (T₀ T : Tile R) : bd (xcut d T₀) T = 0 := by
  rw [bd_frame (anti_xcut d T₀) d, xcut_nx]; simp

/-- The side of the line through `T₀` transverse to `d`. -/
def xside (d : Bool) (T₀ : Tile R) : Cov S → ℤ := fun u =>
  (exists_prim (anti_xcut d T₀) (bd_xcut d T₀) T₀).choose u -
    (exists_prim (anti_xcut d T₀) (bd_xcut d T₀) T₀).choose (c00 T₀)

lemma cob_xside (d : Bool) (T₀ : Tile R) (e : Bool) (T : Tile R) :
    cob (xside d T₀) e T = xcut d T₀ e T := by
  rw [← (exists_prim (anti_xcut d T₀) (bd_xcut d T₀) T₀).choose_spec e T]
  simp only [cob, xside]; ring

lemma xside_zero (d : Bool) (T₀ : Tile R) : xside d T₀ (c00 T₀) = 0 := sub_self _

lemma xside_one (d : Bool) (T₀ : Tile R) : xside d T₀ (c10 d T₀) = 1 := by
  have := cob_xside d T₀ d T₀
  rwa [xcut_self (onL_self _ _), cob, xside_zero, sub_zero] at this

/-! ### Constancy along walks -/

lemma const_of_cob {f : Cov S → ℤ} (h : ∀ d (T : Tile R), cob f d T = 0) (T T' : Tile R) :
    f (c00 T) = f (c00 T') := by
  obtain ⟨l, hl⟩ := reach_all T T'
  change f (T.f (0, 0)) = f (T'.f (0, 0))
  generalize T.f (0, 0) = a at hl ⊢
  generalize T'.f (0, 0) = b at hl ⊢
  induction hl with
  | nil => rfl
  | cons s _ ih =>
    obtain ⟨U, -, rfl, rfl⟩ := s
    rw [← ih, eq_comm, ← sub_eq_zero, ← sw_end]
    exact h _ U

/-! ### Finiteness -/

/-- The closed square of a tile. -/
def tsq (T : Tile R) : Set (Cov S) := T.f '' unitSq

lemma isCompact_tsq (T : Tile R) : IsCompact (tsq T) := isCompact_sq.image T.cont

lemma mem_tsq (T : Tile R) (p : Plane) : T.f p ∈ tsq T := ⟨clp p, clp_mem p, T.f_clp p⟩

lemma tsq_turn (T : Tile R) : tsq T.turn = tsq T := by
  ext u
  exact ⟨fun ⟨p, hp, e⟩ => ⟨_, turnPt_mem hp, e⟩, fun ⟨p, hp, e⟩ => ⟨_, turnPt_mem hp, by simpa using e⟩⟩

lemma tsq_smul (γ : Deck S) (T : Tile R) : tsq (T.smul γ) = (γ • ·) '' tsq T := by
  rw [tsq, tsq, image_image]; rfl

lemma isPreconnected_tsq (T : Tile R) : IsPreconnected (tsq T) :=
  (isPreconnected_Icc.prod isPreconnected_Icc).image _ T.cont.continuousOn

variable (R) in
lemma finite_meet_tiles {K : Set (Cov S)} (hK : IsCompact K) :
    {T : Tile R | ∃ u ∈ tsq T, u ∈ K}.Finite := by
  have := G.finite
  refine (finite_iUnion fun x : Fr Q => (finite_smul_inter (isCompact_tsq (tl R x)) hK).image
    (Tile.smul · (tl R x))).subset ?_
  rintro T ⟨u, hu, hK⟩
  refine mem_iUnion.2 ⟨T.x, trt T, ?_, trt_smul T⟩
  rw [← trt_smul T, tsq_smul] at hu
  obtain ⟨w, hw, rfl⟩ := hu
  exact ⟨w, hw, hK⟩

variable (R) in
/-- The tiles meeting `K`. -/
def tilesIn {K : Set (Cov S)} (hK : IsCompact K) : Finset (Tile R) := (finite_meet_tiles R hK).toFinset

lemma mem_tilesIn {K : Set (Cov S)} (hK : IsCompact K) {T : Tile R} :
    T ∈ tilesIn R hK ↔ ∃ u ∈ tsq T, u ∈ K := Set.Finite.mem_toFinset _

lemma sq_tilesIn {K : Set (Cov S)} (hK : IsCompact K) : Sq (tilesIn R hK) := fun T h => by
  rwa [mem_tilesIn, tsq_turn, ← mem_tilesIn hK]

/-- Only finitely many tiles of a line lie in a finite set. -/
lemma finite_go (d : Bool) (T : Tile R) {F : Set (Tile R)} (hF : F.Finite) :
    {k : ℤ | go d k T ∈ F}.Finite := hF.preimage fun _ _ _ _ h => go_inj h

/-! ### Translation along a line -/

/-- The deck transformation advancing one period along the line through `T`. -/
def adv (d : Bool) (T : Tile R) : Deck S := trt (go d (per' G d T.x) T) * (trt T)⁻¹

lemma go_per (d : Bool) (T : Tile R) : go d (per' G d T.x) T = T.smul (adv d T) := by
  have hx : (go d (per' G d T.x) T).x = T.x := by rw [go_x, zpow_nat_apply, iterate_per']
  have h := trt_smul (go d (per' G d T.x) T)
  rw [hx] at h
  rw [← h, adv]
  generalize trt (go d (per' G d T.x) T) = a
  have h2 : T.smul (a * (trt T)⁻¹) = (tl R T.x).smul a := by
    have := smul_smul' (a * (trt T)⁻¹) (trt T) (tl R T.x)
    rwa [trt_smul, inv_mul_cancel_right] at this
  exact h2.symm

lemma go_per_mul (d : Bool) (T : Tile R) (n k : ℤ) :
    go d (k + per' G d T.x * n) T = (go d k T).smul (adv d T ^ n) := by
  have key : ∀ n : ℤ, go d (per' G d T.x * n) T = T.smul (adv d T ^ n) := by
    intro n
    induction n using Int.induction_on with
    | zero => simp [smul_one']
    | succ n ih =>
      rw [mul_add, mul_one, add_comm, go_add, ih, go_smul, go_per, smul_smul', ← zpow_add_one]
    | pred n ih =>
      have : go d (per' G d T.x) (go d (per' G d T.x * (-(n : ℤ) - 1)) T) =
          go d (per' G d T.x) (T.smul (adv d T ^ (-(n : ℤ) - 1))) := by
        rw [← go_add, go_smul, go_per, smul_smul', ← zpow_add_one,
          show (per' G d T.x : ℤ) + per' G d T.x * (-(n : ℤ) - 1) = per' G d T.x * -(n : ℤ) by ring,
          show -(n : ℤ) - 1 + 1 = -n by ring, ih]
      simpa [← go_add] using congrArg (go d (-(per' G d T.x : ℤ))) this
  rw [go_add, key, go_smul]

lemma adv_inf (d : Bool) (T : Tile R) (n : ℕ) (hn : 0 < n) : adv d T ^ n ≠ 1 := by
  intro h
  have := go_per_mul d T n 0
  rw [zpow_natCast, h, smul_one', zero_add] at this
  have := go_inj (this.trans (go_zero d T).symm)
  have := per'_pos (G := G) d T.x
  have : (0 : ℤ) < per' G d T.x * n := by positivity
  omega

end
end Fried.NormalForm
