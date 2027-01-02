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

public import ThinPart.WeightModel.Rep
public import ThinPart.LieArith.CvBase

@[expose] public section

set_option linter.all false

set_option autoImplicit false
set_option linter.all false

namespace WeightModel.HW

open Module Finset Matrix ThinPart LieArith
open Shared.Tor (cst ev_cst pr)
open LieArith.Cv (fw ac hgt hgt_eq hgt_s hgt_neg)

noncomputable section

/-! # Combinatorics of the canonical model

Finiteness of root systems of bounded size, the combinatorial data of the sum of fundamental
modules, and canonical chains of brackets reaching every root. -/

/-! ### Finiteness -/

/-- All pairings are bounded by four. -/
def Sm (S : RSys) : Prop := ∀ i l, |pr S i l| ≤ 4

section Of
variable {ι K M N : Type} [Fintype ι] [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] {P : RootPairing ι K M N} [P.IsRootSystem]
  [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

theorem pr_rsysOf (i l : Fin (rsysOf b).m) :
    pr (rsysOf b) i l = P.pairingIn ℤ ((rIx b).symm i) ((rIx b).symm l) := by
  apply Int.cast_injective (α := K)
  have h1 : ((P.pairingIn ℤ ((rIx b).symm i) ((rIx b).symm l) : ℤ) : K) = _ :=
    P.algebraMap_pairingIn ℤ _ _
  rw [h1, pairing_rco b]
  simp only [pairing_cco b _ ((rIx b).symm l)]
  change (((∑ j, (rsysOf b).A i j * (rsysOf b).cor l j : ℤ)) : K) = _
  rw [Int.cast_sum, ← Equiv.sum_comp (sIx b).symm]
  refine sum_congr rfl fun j _ => ?_
  rw [Int.cast_mul, rsysOf_cor, Int.cast_sum, rsysOf_A]
  congr 1
  refine sum_congr rfl fun t _ => ?_
  rw [Int.cast_mul, mul_comm]
  congr 1
  exact b.algebraMap_cartanMatrixIn_apply ℤ _ _

theorem sm_rsysOf : Sm (rsysOf b) := fun i l => by
  rw [pr_rsysOf]
  have := P.pairingIn_pairingIn_mem_set_of_isCrystallographic ((rIx b).symm i) ((rIx b).symm l)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at this
  rw [abs_le]; omega

end Of

/-- The code of a root system: its pairings with the simple roots and coroots. -/
abbrev Code := Σ r m : ℕ, (Fin r → Fin m) × (Fin m → Fin r → ℤ) × (Fin m → Fin r → ℤ)

def code (S : RSys) : Code := ⟨S.r, S.m, S.s, fun i => S.A i ᵥ* S.C, fun i => S.C *ᵥ S.co i⟩

theorem code_inj : Function.Injective code := by
  rintro ⟨r, m, s, A, C, neg, co, A_s, co_s, A_neg, inj, ne, two, det, ind⟩
    ⟨r', m', s', A', C', neg', co', A_s', co_s', A_neg', inj', ne', two', det', ind'⟩ h
  simp only [code, Sigma.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  simp only [heq_eq_eq, Sigma.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  simp only [heq_eq_eq, Prod.mk.injEq] at h
  obtain ⟨rfl, h1, h2⟩ := h
  obtain rfl : C = C' := Matrix.ext fun i j => by
    have := congrFun (congrFun h2 (s j)) i
    simpa [co_s, co_s'] using this
  obtain rfl : A = A' := funext fun i => Cv.fw_inj ⟨r, m, s, A, C, neg, co, A_s, co_s, A_neg,
    inj, ne, two, det, ind⟩ (congrFun h1 i)
  obtain rfl : co = co' := funext fun i => RSys.C_inj ⟨r, m, s, A, C, neg, co, A_s, co_s, A_neg,
    inj, ne, two, det, ind⟩ (congrFun h2 i)
  obtain rfl : neg = neg' := funext fun i => inj ((A_neg i).trans (A_neg' i).symm)
  rfl

theorem fw_A (S : RSys) (i : Fin S.m) (j : Fin S.r) : fw S (S.A i) j = pr S i (S.s j) := by
  have := Cv.fw_co S (S.A i) (S.s j); rwa [S.co_s, dotProduct_single, mul_one] at this

/-- Any function of root systems of bounded size is bounded. -/
theorem exists_boundS (D : ℕ) (f : RSys → ℕ) : ∃ N, ∀ S : RSys, S.r + S.m ≤ D → Sm S → f S ≤ N := by
  have hfin : ∀ r m : ℕ, {x : Fin m → Fin r → ℤ | ∀ i j, x i j ∈ Set.Icc (-4 : ℤ) 4}.Finite :=
    fun r m => Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.finite_Icc _ _
  let T : Set Code := ⋃ r ∈ Set.Iic D, ⋃ m ∈ Set.Iic D, (fun p => (⟨r, m, p⟩ : Code)) ''
    (Set.univ ×ˢ ({x | ∀ i j, x i j ∈ Set.Icc (-4 : ℤ) 4} ×ˢ
      {x | ∀ i j, x i j ∈ Set.Icc (-4 : ℤ) 4}))
  have hT : T.Finite := (Set.finite_Iic D).biUnion fun r _ => (Set.finite_Iic D).biUnion
    fun m _ => (Set.finite_univ.prod ((hfin r m).prod (hfin r m))).image _
  obtain ⟨N, hN⟩ := ((hT.preimage code_inj.injOn).image f).bddAbove
  refine ⟨N, fun S hS hsm => hN ⟨S, ?_, rfl⟩⟩
  simp only [Set.mem_preimage, T, Set.mem_iUnion, Set.mem_Iic]
  have h1 : ∀ i j, fw S (S.A i) j ∈ Set.Icc (-4 : ℤ) 4 := fun i j => by
    rw [fw_A]; exact abs_le.1 (hsm _ _)
  have h2 : ∀ i j, S.cor i j ∈ Set.Icc (-4 : ℤ) 4 := fun i j => by
    rw [← Cv.pr_s]; exact abs_le.1 (hsm _ _)
  exact ⟨S.r, by omega, S.m, by omega, _, ⟨trivial, h1, h2⟩, rfl⟩

/-! ### The combinatorial data -/

section Data
variable (S : RSys)

/-- The `i`-th fundamental weight. -/
abbrev om (i : Fin S.r) : Fin S.r → ℤ := Pi.single i 1

/-- The sizes of the blocks. -/
abbrev sz (i : Fin S.r) : ℕ := rk S.C (om S i)

/-- The word of a coordinate. -/
abbrev wd (i : Fin S.r) (a : Fin (sz S i)) : Wd S.r := (sel S.C (om S i)).2 a

/-- The weight of a coordinate. -/
abbrev bw (i : Fin S.r) (a : Fin (sz S i)) : Fin S.r → ℤ := wwt S.C (om S i) (wd S i a)

/-- The total dimension. -/
abbrev nn : ℕ := ∑ i, sz S i

/-- The block of a coordinate. -/
def bk (a : Fin (nn S)) : Fin S.r := ((bix (sz S)).symm a).1

/-- The weights. -/
def wt (a : Fin (nn S)) : Fin S.r → ℤ := bw S ((bix (sz S)).symm a).1 ((bix (sz S)).symm a).2

/-- The numbering of the frame. -/
def ixOf {D : ℕ} (h : S.r + S.m = D) : S.Ix ≃ Fin D := finSumFinEquiv.trans (finCongr h)

/-- The combinatorial data of the sum of fundamental modules. -/
abbrev dat {D : ℕ} (h : S.r + S.m = D) : Cv.Dat := ⟨S, D, ixOf S h, nn S, wt S⟩

/-- The top coordinate of a block. -/
def tp (i : Fin S.r) (h : 0 < sz S i) : Fin (sz S i) :=
  open Classical in if h' : ∃ a, wd S i a = [] then h'.choose else ⟨0, h⟩

theorem bk_bix (i : Fin S.r) (a : Fin (sz S i)) : bk S (bix (sz S) ⟨i, a⟩) = i := by
  simp [bk]

theorem wt_bix (i : Fin S.r) (a : Fin (sz S i)) : wt S (bix (sz S) ⟨i, a⟩) = bw S i a :=
  congrArg (fun p : Σ i, Fin (sz S i) => bw S p.1 p.2) ((bix (sz S)).symm_apply_apply _)

theorem tp_spec {i : Fin S.r} (h : 0 < sz S i) (h' : ∃ a, wd S i a = []) : wd S i (tp S i h) = [] := by
  rw [tp, dif_pos h']; exact h'.choose_spec

/-- The root coordinates of a word. -/
def cnt {r : ℕ} : Wd r → Fin r → ℤ
  | [] => 0
  | j :: w => Pi.single j 1 + cnt w

theorem cnt_nonneg {r : ℕ} (w : Wd r) (j : Fin r) : 0 ≤ cnt w j := by
  induction w with
  | nil => exact le_rfl
  | cons i w ih => exact add_nonneg (by simp [Pi.single_apply]; split_ifs <;> simp) ih

theorem sum_cnt {r : ℕ} (w : Wd r) : ∑ j, cnt w j = w.length := by
  induction w with
  | nil => simp [cnt]
  | cons i w ih => simp [cnt, sum_add_distrib, ih, add_comm]

theorem wwt_fw (lam : Fin S.r → ℤ) (w : Wd S.r) : wwt S.C lam w = lam - fw S (cnt w) := by
  induction w with
  | nil => simp [wwt, cnt]
  | cons i w ih =>
    rw [wwt, ih, cnt, Cv.fw_add, show fw S (Pi.single i 1) = S.C i by simp [fw]; rfl]; abel

/-- The height of a fundamental weight. -/
def ht (i : Fin S.r) : ℤ := om S i ⬝ᵥ gμ S.C

theorem ht_lt {i l : Fin S.r} {a : Fin (sz S l)} (h : bw S l a = om S i) (hne : l ≠ i) :
    ht S i < ht S l := by
  have h1 := congrArg (· ⬝ᵥ gμ S.C) h
  simp only [bw, wwt_gμ] at h1
  have h0 : wd S l a ≠ [] := fun e => hne (by
    rw [bw, e] at h
    by_contra hne
    have := congrFun h l
    simp [wwt, om, hne] at this)
  have : 0 < gst S.C * ((wd S l a).length : ℤ) :=
    mul_pos (gst_pos S) (by exact_mod_cast List.length_pos_iff.2 h0)
  rw [ht, ht]; omega

theorem wt_ne_add_in {i : Fin S.r} (a : Fin (sz S i)) (j : Fin S.r) :
    bw S i a ≠ om S i + S.C j := fun h => by
  have h1 := congrArg (· ⬝ᵥ gμ S.C) h
  simp only [bw, wwt_gμ, add_dotProduct, row_gμ] at h1
  have : 0 ≤ gst S.C * ((wd S i a).length : ℤ) := mul_nonneg (gst_pos S).le (by positivity)
  have := gst_pos S
  omega

theorem fw_s (j : Fin S.r) : fw S (S.A (S.s j)) = S.C j := by simp [fw, S.A_s]; rfl

/-- Every weight off the top lies strictly below the top of its block. -/
theorem wt_below {i : Fin S.r} {a : Fin (sz S i)} (h : wd S i a ≠ []) :
    ∃ c : Fin S.r → ℤ, (∀ j, 0 ≤ c j) ∧ c ≠ 0 ∧ bw S i a = om S i - fw S c :=
  ⟨cnt (wd S i a), cnt_nonneg _, fun e => h (by
    have := sum_cnt (wd S i a); rw [e] at this; simpa using this.symm), wwt_fw S _ _⟩

end Data

/-! ### Chains -/

/-- A signed simple generator. -/
abbrev Gn (r : ℕ) := Fin r × Bool

/-- A chain of brackets. -/
abbrev Ch (r : ℕ) := Gn r × List (Gn r)

/-- The value of a chain. -/
def chv {r : ℕ} {V : Type*} (f : Gn r → V) (b : V → V → V) (g : Gn r) : List (Gn r) → V
  | [] => f g
  | g' :: l => b (f g') (chv f b g l)

theorem chv_map {r : ℕ} {V W : Type*} (φ : V → W) {f : Gn r → V} {b : V → V → V}
    {f' : Gn r → W} {b' : W → W → W} (hf : ∀ g, φ (f g) = f' g)
    (hb : ∀ x y, φ (b x y) = b' (φ x) (φ y)) (g : Gn r) (l : List (Gn r)) :
    φ (chv f b g l) = chv f' b' g l := by
  induction l with
  | nil => exact hf g
  | cons g' l ih => rw [chv, chv, hb, hf, ih]

theorem chv_ind {r : ℕ} {V : Type*} {f : Gn r → V} {b : V → V → V} {p : V → Prop}
    (hf : ∀ g, p (f g)) (hb : ∀ x y, p x → p y → p (b x y)) (g : Gn r) (l : List (Gn r)) :
    p (chv f b g l) := by
  induction l with
  | nil => exact hf g
  | cons g' l ih => exact hb _ _ (hf g') ih

/-- The opposite chain. -/
def flp {r : ℕ} (ch : Ch r) : Ch r := ((ch.1.1, !ch.1.2), ch.2.map fun g => (g.1, !g.2))

section Chain
variable (S : RSys)

/-- The root of a generator. -/
def gr (g : Gn S.r) : Fin S.m := if g.2 then S.s g.1 else S.neg (S.s g.1)

theorem gr_flp (g : Gn S.r) : gr S (g.1, !g.2) = S.neg (gr S g) := by
  obtain ⟨j, _ | _⟩ := g <;> simp [gr, S.neg_neg]

/-- The chain reaches the root `i`. -/
def Rch (g : Gn S.r) : List (Gn S.r) → Fin S.m → Prop
  | [], i => i = gr S g
  | g' :: l, i => ∃ i', Rch g l i' ∧ S.A i = S.A (gr S g') + S.A i'

theorem Rch.flp {g : Gn S.r} {l : List (Gn S.r)} {i : Fin S.m} (h : Rch S g l i) :
    Rch S (g.1, !g.2) (l.map fun g => (g.1, !g.2)) (S.neg i) := by
  induction l generalizing i with
  | nil => rw [show i = gr S g from h]; exact (gr_flp S g).symm
  | cons g' l ih =>
    obtain ⟨i', h1, h2⟩ := h
    exact ⟨_, ih h1, by rw [gr_flp, S.A_neg, S.A_neg, S.A_neg, h2, neg_add]⟩

theorem exists_rch (i : Fin S.m) : ∃ ch : Ch S.r, Rch S ch.1 ch.2 i := by
  have key : ∀ i, (∃ ch : Ch S.r, Rch S ch.1 ch.2 i) ∧ ∃ ch : Ch S.r, Rch S ch.1 ch.2 (S.neg i) :=
    S.ind _ (fun j => ⟨⟨((j, true), []), rfl⟩, ⟨((j, false), []), rfl⟩⟩)
      (fun i hi => ⟨hi.2, by rw [S.neg_neg]; exact hi.1⟩) fun i j l e hi => by
        obtain ⟨⟨ch, h⟩, ⟨ch', h'⟩⟩ := hi
        exact ⟨⟨(ch.1, (j, true) :: ch.2), i, h, by rw [e, add_comm]; rfl⟩,
          ⟨(ch'.1, (j, false) :: ch'.2), _, h', by
            rw [S.A_neg, S.A_neg, e, neg_add, add_comm]; simp [gr, S.A_neg]⟩⟩
  exact (key i).1

/-- The canonical chain of a root. -/
def ch0 (i : Fin S.m) : Ch S.r :=
  open Classical in if h : ∃ j, S.s j = i then ((h.choose, true), []) else (exists_rch S i).choose

theorem rch_ch0 (i : Fin S.m) : Rch S (ch0 S i).1 (ch0 S i).2 i := by
  unfold ch0
  split_ifs with h
  · exact h.choose_spec.symm
  · exact (exists_rch S i).choose_spec

theorem ch0_s (j : Fin S.r) : ch0 S (S.s j) = ((j, true), []) := by
  have h : ∃ j', S.s j' = S.s j := ⟨j, rfl⟩
  rw [ch0, dif_pos h, S.s_inj h.choose_spec]

/-- The positive representative. -/
def ps (i : Fin S.m) : Fin S.m := if 0 < hgt S i then i else S.neg i

theorem ps_pos (hs : Sgn S) (i : Fin S.m) : 0 < hgt S (ps S i) := by
  have := Cv.Sgn.ne hs i
  unfold ps; split_ifs <;> simp <;> omega

theorem ps_neg (hs : Sgn S) (i : Fin S.m) : ps S (S.neg i) = ps S i := by
  have := Cv.Sgn.ne hs i
  unfold ps; simp only [hgt_neg, S.neg_neg]
  split_ifs <;> first | rfl | omega

/-- The chain used for a root. -/
def ch (i : Fin S.m) : Ch S.r := if 0 < hgt S i then ch0 S i else flp (ch0 S (S.neg i))

theorem rch_ch (i : Fin S.m) : Rch S (ch S i).1 (ch S i).2 i := by
  unfold ch; split_ifs
  · exact rch_ch0 S i
  · have := Rch.flp S (rch_ch0 S (S.neg i))
    rwa [S.neg_neg] at this

theorem ch_gr (g : Gn S.r) : ch S (gr S g) = (g, []) := by
  obtain ⟨j, _ | _⟩ := g <;> simp [gr, ch, ch0_s, flp, S.neg_neg]

theorem ch_neg {i : Fin S.m} (h : 0 < hgt S i) : ch S (S.neg i) = flp (ch0 S i) := by
  simp [ch, h.not_gt, S.neg_neg]

end Chain

end

end WeightModel.HW
