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

public import OddDegreeKernel.Cusp.Int

/-! The counting induction in the cusp, in the skeleton form. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace CountPart.Cusp

open Finset Matrix

/-! ### Counting images by layers -/

section layers
variable {α β γ : Type} [DecidableEq β] [DecidableEq γ]

lemma img_le_of_det (S : Finset α) (g : α → β) (h : α → γ)
    (H : ∀ a ∈ S, ∀ a' ∈ S, g a = g a' → h a = h a') : (S.image h).card ≤ (S.image g).card := by
  have e : (S.image fun a => (g a, h a)).card ≤ (S.image g).card := by
    refine card_le_card_of_injOn Prod.fst ?_ ?_
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := mem_image.1 (mem_coe.1 hx)
      exact mem_image_of_mem g ha
    · intro x hx y hy hxy
      obtain ⟨a, ha, rfl⟩ := mem_image.1 (mem_coe.1 hx)
      obtain ⟨a', ha', rfl⟩ := mem_image.1 (mem_coe.1 hy)
      exact Prod.ext hxy (H a ha a' ha' hxy)
  have e2 : S.image h = (S.image fun a => (g a, h a)).image Prod.snd := by rw [image_image]; rfl
  rw [e2]; exact card_image_le.trans e

lemma img_layer (S : Finset α) (g : α → β) (h : α → γ) (w : β → ℝ)
    (H : ∀ a ∈ S, (((S.filter fun a' => g a' = g a).image h).card : ℝ) ≤ w (g a)) :
    ((S.image h).card : ℝ) ≤ ∑ b ∈ S.image g, w b := by
  have e : S.image h = (S.image g).biUnion fun b => (S.filter fun a => g a = b).image h := by
    ext x; simp only [mem_image, mem_biUnion, mem_filter]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ⟨g a, ⟨a, ha, rfl⟩, a, ⟨ha, rfl⟩, rfl⟩
    · rintro ⟨_, _, a, ⟨ha, _⟩, rfl⟩; exact ⟨a, ha, rfl⟩
  rw [e]
  refine (Nat.cast_le.2 card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  refine sum_le_sum fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := mem_image.1 hb
  exact H a ha

lemma img_layer' (S : Finset α) (g : α → β) (h : α → γ) (w : ℝ)
    (H : ∀ a ∈ S, (((S.filter fun a' => g a' = g a).image h).card : ℝ) ≤ w) :
    ((S.image h).card : ℝ) ≤ (S.image g).card * w :=
  (img_layer S g h (fun _ => w) H).trans_eq (by simp)

end layers

lemma sum_signed_le (D : Finset ℤ) (w : ℕ → ℝ) (hw : ∀ e, 0 ≤ w e) :
    ∑ d ∈ D, w d.natAbs ≤ 2 * ∑ e ∈ D.image Int.natAbs, w e := by
  rw [← sum_fiberwise_of_maps_to (fun d hd => mem_image_of_mem Int.natAbs hd), mul_sum]
  refine sum_le_sum fun e _ => ?_
  rw [sum_congr rfl fun d hd => by rw [(mem_filter.1 hd).2], sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hw e)
  have : (D.filter fun d => d.natAbs = e).card ≤ ({(e : ℤ), -(e : ℤ)} : Finset ℤ).card :=
    card_le_card fun d hd => by
      have := (mem_filter.1 hd).2
      simp only [mem_insert, mem_singleton]; omega
  exact_mod_cast this.trans card_le_two

/-! ### The setting -/

variable {n : ℕ}

/-- The Gram matrix of stage `k`. -/
abbrev Gk (p : ℕ → ℕ) (k : ℕ) (M : Mx n ℤ) : Mx n ℤ := msk (Ix n p k) M

noncomputable section

/-- The factor charged for one entry. -/
def fac (n : ℕ) (C : ℝ) (R : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ := (2 * n + 4) * (C * R i j)

/-- The factor charged for step `k`. -/
def stepf (n : ℕ) (p : ℕ → ℕ) (f : ℕ → ℕ → ℝ) (k : ℕ) : ℝ :=
  if p k ≤ k then
    (∏ i ∈ Ix n p k, f i k) * (if p k < k then f k k * ∏ i ∈ free n p k (p k), f i (p k) else 1)
  else 1

/-- The setting of the count for a fixed pattern. -/
structure Ctx (n : ℕ) (p : ℕ → ℕ) (C : ℝ) (R : ℕ → ℕ → ℝ) (Y L : ℝ) (S0 : Finset (Mx n ℤ)) :
    Prop where
  invol : Invol n p
  hC : 1 ≤ C
  pos : ∀ i < n, ∀ j < n, 0 < R i j
  symm : ∀ i j, R i j = R j i
  mono : ∀ i i' j, i ≤ i' → i' < n → j < n → R i j ≤ R i' j
  piv : ∀ i < n, 1 ≤ C * R i (p i)
  symmM : ∀ M ∈ S0, M.IsSymm
  pat : ∀ M ∈ S0, Pat (cq M) p
  bound : ∀ M ∈ S0, ∀ i j : Fin n, |(M i j : ℝ)| ≤ C * R i j
  detle : ∀ M ∈ S0, ∀ k ≤ n, (dd (Gk p k M) : ℝ) ≤ Y
  hL : 1 ≤ L
  hwt : ∀ D : Finset ℕ, (∀ d ∈ D, d ≠ 0 ∧ (d : ℝ) ≤ Y) → ∑ d ∈ D, wt d ≤ L
  hinv : ∀ D : Finset ℕ, (∀ d ∈ D, d ≠ 0 ∧ (d : ℝ) ≤ Y) → ∑ d ∈ D, (1 : ℝ) / d ≤ L
  hdiv : ∀ m : ℕ, (m : ℝ) ≤ Y ^ 3 → (m.divisors.card : ℝ) ≤ L

variable {p : ℕ → ℕ} {C : ℝ} {R : ℕ → ℕ → ℝ} {Y L : ℝ} {S0 : Finset (Mx n ℤ)}

lemma Ctx.one_le (c : Ctx n p C R Y L S0) {i i' j' : ℕ} (hi : i < n) (h1 : i ≤ i')
    (h2 : p i ≤ j') (h3 : i' < n) (h4 : j' < n) : 1 ≤ C * R i' j' := by
  refine (c.piv i hi).trans (mul_le_mul_of_nonneg_left ?_ (by linarith [c.hC]))
  refine (c.mono i i' (p i) h1 h3 (by omega)).trans ?_
  rw [c.symm i', c.symm i']; exact c.mono _ _ _ h2 h4 h3

lemma Ctx.one_le_Ix (c : Ctx n p C R Y L S0) {k j : ℕ} {i : Fin n} (hi : i ∈ Ix n p k)
    (hkj : k ≤ j) (hj : j < n) : 1 ≤ C * R i j := by
  obtain ⟨h1, h2⟩ := mem_Ix.1 hi
  rcases le_total (p i) i with h | h
  · rw [c.symm]
    exact c.one_le (i := p i) (by omega) (by omega) (by rw [c.invol.inv i i.2]) hj i.2
  · exact c.one_le i.2 le_rfl (by omega) i.2 hj

lemma Ctx.fac_ge (c : Ctx n p C R Y L S0) {i j : ℕ} (h : 1 ≤ C * R i j) :
    2 * (C * R i j) + 1 ≤ fac n C R i j ∧ (2 * n + 3) * (C * R i j) ≤ fac n C R i j := by
  unfold fac
  have : (0 : ℝ) ≤ n := by positivity
  constructor <;> nlinarith

lemma Ctx.fac_nonneg (c : Ctx n p C R Y L S0) {i j : ℕ} (hi : i < n) (hj : j < n) :
    0 ≤ fac n C R i j := by
  have := c.pos i hi j hj; have := c.hC; unfold fac; positivity

lemma Ctx.stepf_nonneg (c : Ctx n p C R Y L S0) {k : ℕ} (hk : k < n) :
    0 ≤ stepf n p (fac n C R) k := by
  unfold stepf
  have hpk := c.invol.lt k hk
  split_ifs
  · exact mul_nonneg (prod_nonneg fun i _ => c.fac_nonneg i.2 hk)
      (mul_nonneg (c.fac_nonneg hk hk) (prod_nonneg fun i _ => c.fac_nonneg i.2 hpk))
  · exact mul_nonneg (prod_nonneg fun i _ => c.fac_nonneg i.2 hk) zero_le_one
  · exact zero_le_one

/-- The box for column `k` on `I`. -/
def bx (C : ℝ) (R : ℕ → ℕ → ℝ) (I : Finset (Fin n)) (k : ℕ) (i : Fin n) : ℝ :=
  if i ∈ I then C * R i k else 0

lemma Ctx.bx_nonneg (c : Ctx n p C R Y L S0) (I : Finset (Fin n)) (k : Fin n) (i : Fin n) :
    0 ≤ bx C R I k i := by
  have := c.pos i i.2 k k.2; have := c.hC; unfold bx; split_ifs <;> positivity

lemma Ctx.col_le (c : Ctx n p C R Y L S0) {M : Mx n ℤ} (hM : M ∈ S0) (I : Finset (Fin n))
    (k i : Fin n) : |((col I M k i : ℤ) : ℝ)| ≤ bx C R I k i := by
  unfold bx col; split_ifs
  · exact c.bound M hM i k
  · simp

lemma prod_mem (I : Finset (Fin n)) (f : Fin n → ℝ) :
    ∏ i, (if i ∈ I then f i else 1) = ∏ i ∈ I, f i := by
  rw [prod_ite_mem, univ_inter]

lemma Ctx.boxSize_le (c : Ctx n p C R Y L S0) {M : Mx n ℤ} (hM : M ∈ S0) (k : Fin n) :
    boxSize (Gk p k M) (bx C R (Ix n p k) k) ≤ ∏ i ∈ Ix n p k, fac n C R i k := by
  rw [← prod_mem]
  have hG := (c.pat M hM).det_ne k.2.le
  refine prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_
  · have := c.bx_nonneg (Ix n p k) k i; have := rad_nonneg hG i; positivity
  split_ifs with hi
  · have h1 := c.one_le_Ix hi le_rfl k.2
    have hrad : (rad (Gk p k M) i : ℝ) ≤ n * (C * R i k) := by
      have : ((∑ j, |Gk p k M i j| : ℤ) : ℝ) ≤ ∑ _j : Fin n, C * R i k := by
        push_cast
        refine sum_le_sum fun j _ => ?_
        by_cases hj : j ∈ Ix n p k
        · rw [Gk, msk_in _ _ hi hj]
          refine (c.bound M hM i j).trans (mul_le_mul_of_nonneg_left ?_ (by linarith [c.hC]))
          rw [c.symm i, c.symm i]; exact c.mono _ _ _ (mem_Ix.1 hj).1.le k.2 i.2
        · rw [Gk, msk_out _ _ fun h => hj h.2, ite_eq_right (show i ≠ j by rintro rfl; exact hj hi)]
          simp; linarith
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      unfold rad; push_cast at this ⊢; linarith
    rw [bx, ite_eq_left hi]
    refine le_trans ?_ (c.fac_ge h1).2
    nlinarith
  · have : rad (Gk p k M) i = 0 := by
      unfold rad
      rw [sum_eq_single i]
      · simp [Gk, msk, hi]
      · intro j _ hj; simp [Gk, msk, hi, Ne.symm hj]
      · simp
    simp [bx, hi, this]

/-! ### The steps -/

lemma Gk_succ_eq {M M' : Mx n ℤ} (hs : M.IsSymm) (hs' : M'.IsSymm) {I J : Finset (Fin n)}
    (hI : msk I M = msk I M') (hJ : ∀ i ∈ J, ∀ j ∈ I ∪ J, M i j = M' i j) :
    msk (I ∪ J) M = msk (I ∪ J) M' := by
  refine msk_congr fun i hi j hj => ?_
  rcases mem_union.1 hi with hi | hi
  · rcases mem_union.1 hj with hj' | hj'
    · exact eq_of_msk_eq hI hi hj'
    · rw [hs.apply j i, hs'.apply j i]; exact hJ j hj' i (mem_union_left _ hi)
  · exact hJ i hi j hj

lemma eq_of_col_eq {I : Finset (Fin n)} {M M' : Mx n ℤ} {k i : Fin n}
    (h : col I M k = col I M' k) (hi : i ∈ I) : M i k = M' i k := by
  rw [← col_in M k hi, h, col_in M' k hi]

/-- The inductive hypothesis at stage `k`. -/
def IH (p : ℕ → ℕ) (S0 : Finset (Mx n ℤ)) (k : ℕ) (Bd : ℝ) : Prop :=
  ∀ S ⊆ S0, ∀ d : ℤ, (∀ M ∈ S, (Gk p k M).det = d) → ((S.image (Gk p k)).card : ℝ) ≤ Bd

lemma step_single (c : Ctx n p C R Y L S0) {k : Fin n} (hk : p k = k) {Bd : ℝ} (hBd : 0 ≤ Bd)
    (ih : IH p S0 k Bd) : IH p S0 (k + 1) (Bd * (4 * L ^ 2 * stepf n p (fac n C R) k)) := by
  intro S hS d' hd'
  set I := Ix n p k
  set F := ∏ i ∈ I, fac n C R i k
  have hF : 0 ≤ F := prod_nonneg fun i _ => c.fac_nonneg i.2 k.2
  have hst : stepf n p (fac n C R) k = F := by simp [stepf, hk, F, I]
  rw [hst]
  have h1 := img_layer S (fun M => (Gk p k M).det) (Gk p (k + 1))
    (fun d => Bd * (wt d.natAbs * F)) fun M0 hM0 => ?_
  · refine (h1.trans (sum_signed_le _ (fun e => Bd * (wt e * F)) fun e => by
      have := wt_nonneg e; positivity)).trans ?_
    have h2 := c.hwt ((S.image fun M => (Gk p k M).det).image Int.natAbs) fun e he => by
      obtain ⟨d, hd, rfl⟩ := mem_image.1 he
      obtain ⟨M, hM, rfl⟩ := mem_image.1 hd
      exact ⟨(dd_pos ((c.pat M (hS hM)).det_ne k.2.le)).ne', c.detle M (hS hM) k k.2.le⟩
    have h3 : ∑ e ∈ (S.image fun M => (Gk p k M).det).image Int.natAbs, Bd * (wt e * F) =
        Bd * F * ∑ e ∈ (S.image fun M => (Gk p k M).det).image Int.natAbs, wt e := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    rw [h3]
    have hL := c.hL
    have hBF : 0 ≤ Bd * F := by positivity
    calc 2 * (Bd * F * _) ≤ 2 * (Bd * F * L) := by gcongr
      _ ≤ 2 * (Bd * F * (2 * L ^ 2)) := by gcongr; nlinarith
      _ = Bd * (4 * L ^ 2 * F) := by ring
  set d := (Gk p k M0).det
  set S1 := S.filter fun M => (Gk p k M).det = d
  have hS1 : ∀ M ∈ S1, M ∈ S ∧ (Gk p k M).det = d := fun M hM => mem_filter.1 hM
  have hw : 0 ≤ wt d.natAbs * F := mul_nonneg (wt_nonneg _) hF
  refine (img_layer' S1 (Gk p k) _ (wt d.natAbs * F) fun M1 hM1 => ?_).trans
    (mul_le_mul_of_nonneg_right (ih S1 (fun M hM => hS (hS1 M hM).1) d fun M hM => (hS1 M hM).2) hw)
  obtain ⟨hM1S, hM1d⟩ := hS1 M1 hM1
  have hG := (c.pat M1 (hS hM1S)).det_ne k.2.le
  set S2 := S1.filter fun M => Gk p k M = Gk p k M1
  have hid : ∀ M ∈ S2, d.sign * d' = dd (Gk p k M1) * M k k -
      qf (Gk p k M1) (col I M k) (col I M k) := by
    intro M hM
    obtain ⟨hM, e⟩ := mem_filter.1 hM
    obtain ⟨hMS, hMd⟩ := hS1 M hM
    have := single_id (c.symmM M (hS hMS)) (c.pat M (hS hMS)) hk
    change (Gk p k M).det.sign * (Gk p (k + 1) M).det = _ at this
    rwa [hMd, hd' M hMS, show msk (Ix n p k) M = Gk p k M1 from e] at this
  refine le_trans (Nat.cast_le.2 (img_le_of_det S2 (fun M => col I M k) _ fun M hM M' hM' e => ?_)) ?_
  · rw [Gk, Gk, Ix_succ_single c.invol hk]
    have e' : M k k = M' k k := by
      have a1 := hid M hM; have a2 := hid M' hM'
      rw [e] at a1
      have hD : (dd (Gk p k M1) : ℤ) ≠ 0 := by exact_mod_cast (dd_pos hG).ne'
      exact mul_left_cancel₀ hD (by linarith)
    refine Gk_succ_eq (c.symmM M (hS (hS1 M (mem_filter.1 hM).1).1))
      (c.symmM M' (hS (hS1 M' (mem_filter.1 hM').1).1))
      ((mem_filter.1 hM).2.trans (mem_filter.1 hM').2.symm) fun i hi j hj => ?_
    rw [mem_singleton.1 hi]
    rcases mem_union.1 hj with hj | hj
    · rw [(c.symmM M (hS (hS1 M (mem_filter.1 hM).1).1)).apply j k,
        (c.symmM M' (hS (hS1 M' (mem_filter.1 hM').1).1)).apply j k]
      exact eq_of_col_eq e hj
    · rw [mem_singleton.1 hj]; exact e'
  · have := card_quad_le hG (msk_symm (c.symmM M1 (hS hM1S)) I) (-(d.sign * d')) _
      (c.bx_nonneg I k) (S2.image fun M => col I M k) fun x hx => by
        obtain ⟨M, hM, rfl⟩ := mem_image.1 hx
        exact ⟨⟨M k k, by rw [hid M hM]; ring⟩,
          c.col_le (hS (hS1 M (mem_filter.1 hM).1).1) I k⟩
    rw [show dd (Gk p k M1) = d.natAbs by rw [dd, hM1d]] at this
    exact this.trans (mul_le_mul_of_nonneg_left (c.boxSize_le (hS hM1S) k) (wt_nonneg _))

/-- The free entries at a closing step: the free part of column `mu` and `M k k`. -/
def fz (p : ℕ → ℕ) (k mu : Fin n) (M : Mx n ℤ) (i : Fin n) : ℤ :=
  if i = k then M k k else col (free n p k mu) M mu i

def fb (p : ℕ → ℕ) (C : ℝ) (R : ℕ → ℕ → ℝ) (k mu : Fin n) (i : Fin n) : ℝ :=
  if i = k then C * R k k else bx C R (free n p k mu) mu i

lemma Ctx.one_le_free (c : Ctx n p C R Y L S0) {k mu i : Fin n} (hi : i ∈ free n p k mu) :
    1 ≤ C * R i mu := by
  obtain ⟨h1, h2⟩ := mem_filter.1 hi
  exact c.one_le (c.invol.lt i i.2) (j' := i) h2.le (by rw [c.invol.inv i i.2]) mu.2 i.2
    |> fun h => by rwa [c.symm]

lemma close_inner (c : Ctx n p C R Y L S0) {k mu : Fin n} (hk : p k = mu) (hlt : mu < k)
    {S : Finset (Mx n ℤ)} (hS : S ⊆ S0) {M1 : Mx n ℤ} (hM1 : M1 ∈ S0) {q : ℕ} {b : ℤ}
    (hq : 0 < q)
    (H : ∀ M ∈ S, Gk p k M = Gk p k M1 ∧ ord p k mu M = q ∧ beta p k mu M = b) :
    ((S.image (Gk p (k + 1))).card : ℝ) ≤ stepf n p (fac n C R) k / q := by
  set I := Ix n p k
  set G := Gk p k M1
  have hG : G.det ≠ 0 := (c.pat M1 hM1).det_ne k.2.le
  have hlt' : mu.1 < k.1 := hlt
  have hpm : p mu = k := by rw [← hk, c.invol.inv k k.2]
  have hkk : 1 ≤ C * R k k := c.one_le mu.2 hlt'.le hpm.le k.2 k.2
  have hkf : k ∉ free n p k mu := fun h => not_mem_Ix_self k (mem_filter.1 h).1
  set F := ∏ i ∈ I, fac n C R i k
  set F2 := fac n C R k k * ∏ i ∈ free n p k mu, fac n C R i mu
  have hF : 0 ≤ F := prod_nonneg fun i _ => c.fac_nonneg i.2 k.2
  have hst : stepf n p (fac n C R) k = F * F2 := by
    simp [stepf, hk, hlt', hlt'.le, F, F2, I]
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  -- the number of choices of the free entries
  have hfb : ∀ i, 0 ≤ fb p C R k mu i := fun i => by
    unfold fb; split_ifs
    · linarith
    · exact c.bx_nonneg _ _ i
  have hcount : ((S.image (fz p k mu)).card : ℝ) ≤ F2 := by
    refine (card_box_le _ hfb _ fun x hx i => ?_).trans ?_
    · obtain ⟨M, hM, rfl⟩ := mem_image.1 hx
      unfold fz fb; split_ifs
      · exact c.bound M (hS hM) k k
      · exact c.col_le (hS hM) _ mu i
    · have e : F2 = ∏ i : Fin n, (if i = k then fac n C R k k else
          if i ∈ free n p k mu then fac n C R i mu else 1) := by
        have : ∀ i : Fin n, (if i = k then fac n C R k k else
            if i ∈ free n p k mu then fac n C R i mu else 1) =
            (if i = k then fac n C R k k else 1) *
              (if i ∈ free n p k mu then fac n C R i mu else 1) := fun i => by
          by_cases h : i = k
          · subst h; simp [hkf]
          · simp [h]
        rw [prod_congr rfl fun i _ => this i, prod_mul_distrib, prod_mem]; simp [F2]
      rw [e]
      refine prod_le_prod₀ (fun i _ => by have := hfb i; positivity) fun i _ => ?_
      unfold fb bx
      by_cases h1 : i = k
      · simp only [h1, ite_true]; exact (c.fac_ge hkk).1
      · simp only [h1, ite_false]
        split_ifs with h2
        · exact (c.fac_ge (c.one_le_free h2)).1
        · simp
  rw [hst, show F * F2 / q = F2 * (F / q) by ring]
  refine (img_layer' S (fz p k mu) _ (F / q) fun M2 hM2 => ?_).trans
    (mul_le_mul_of_nonneg_right hcount (by positivity))
  set S2 := S.filter fun M => fz p k mu M = fz p k mu M2
  have hS2 : ∀ M ∈ S2, M ∈ S ∧ fz p k mu M = fz p k mu M2 := fun M hM => mem_filter.1 hM
  have hkk2 : ∀ M ∈ S2, M k k = M2 k k := fun M hM => by
    simpa [fz] using congrFun (hS2 M hM).2 k
  have hx : ∀ M ∈ S2, col I M mu = col I M2 mu := by
    intro M hM
    obtain ⟨hMS, e⟩ := hS2 M hM
    have hs := c.symmM M (hS hMS); have hs2 := c.symmM M2 (hS hM2)
    have hGe : Gk p k M = Gk p k M2 := (H M hMS).1.trans (H M2 hM2).1.symm
    refine col_congr fun i hi => Int.cast_injective (α := ℚ) ?_
    refine col_determined (cq_symm hs) (cq_symm hs2) (c.pat M (hS hMS)) (c.pat M2 (hS hM2)) hk hlt
      (fun i hi j hj => by rw [cq_apply, cq_apply, eq_of_msk_eq hGe hi hj]) (fun i hi => ?_) i hi
    have hik : i ≠ k := fun e => hkf (e ▸ hi)
    have := congrFun e i
    simp only [fz, hik, ite_false] at this
    rwa [col_in _ _ hi, col_in _ _ hi, ← Int.cast_inj (α := ℚ)] at this
  have hord : ∀ M ∈ S, den G (col I M mu) = q := fun M hM => by
    rw [← (H M hM).1]; exact (H M hM).2.1
  have hbeta : ∀ M ∈ S, (q : ℤ) * M mu k - num G (col I M mu) ⬝ᵥ col I M k = b := fun M hM => by
    rw [← (H M hM).2.2, ← hord M hM, ← (H M hM).1]; rfl
  refine le_trans (Nat.cast_le.2 (img_le_of_det S2 (fun M => col I M k) _ fun M hM M' hM' e => ?_)) ?_
  · have hMS := (hS2 M hM).1; have hMS' := (hS2 M' hM').1
    have hs := c.symmM M (hS hMS); have hs' := c.symmM M' (hS hMS')
    have ex : col I M mu = col I M' mu := (hx M hM).trans (hx M' hM').symm
    have ekk : M k k = M' k k := (hkk2 M hM).trans (hkk2 M' hM').symm
    have emk : M mu k = M' mu k := by
      have a1 := hbeta M hMS; have a2 := hbeta M' hMS'
      rw [ex, e] at a1
      exact mul_left_cancel₀ (show (q : ℤ) ≠ 0 by omega) (by linarith)
    have emm : M mu mu = M' mu mu := by
      have ho := op_of_close c.invol hk hlt
      have hGe : Gk p k M = Gk p k M' := (H M hMS).1.trans (H M' hMS').1.symm
      have ex' : ∀ i ∈ I, cq M i mu = cq M' i mu := fun i hi => by
        rw [cq_apply, cq_apply, eq_of_col_eq ex hi]
      refine Int.cast_injective (α := ℚ) (eq_of_res (cq_symm hs) (cq_symm hs')
        ((c.pat M (hS hMS)).stage.det k k.2.le)
        (fun i hi j hj => by rw [cq_apply, cq_apply, eq_of_msk_eq hGe hi hj]) ex' ex'
        ((c.pat M (hS hMS)).stage.rad k k.2.le mu mu ho hlt)
        ((c.pat M' (hS hMS')).stage.rad k k.2.le mu mu ho hlt))
    rw [Gk, Gk, Ix_succ_close c.invol hk hlt]
    refine Gk_succ_eq hs hs' ((H M hMS).1.trans (H M' hMS').1.symm) fun i hi j hj => ?_
    simp only [mem_insert, mem_singleton, mem_union] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with hj | rfl | rfl
    · rw [hs.apply j, hs'.apply j]; exact eq_of_col_eq ex hj
    · exact emm
    · exact emk
    · rw [hs.apply j, hs'.apply j]; exact eq_of_col_eq e hj
    · rw [hs.apply, hs'.apply]; exact emk
    · exact ekk
  · have hlin := card_lin_le hG (msk_symm (c.symmM M1 hM1) I) (col I M2 mu) (-b) _
      (c.bx_nonneg I k) (S2.image fun M => col I M k) fun y hy => by
        obtain ⟨M, hM, rfl⟩ := mem_image.1 hy
        have hMS := (hS2 M hM).1
        refine ⟨⟨M mu k, ?_⟩, c.col_le (hS hMS) I k⟩
        rw [hord M2 hM2, ← hx M hM, ← hbeta M hMS]; ring
    rw [hord M2 hM2] at hlin
    rw [le_div_iff₀ hq']
    exact hlin.trans (c.boxSize_le hM1 k)

lemma step_close (c : Ctx n p C R Y L S0) {k mu : Fin n} (hk : p k = mu) (hlt : mu < k) {Bd : ℝ}
    (hBd : 0 ≤ Bd) (ih : IH p S0 k Bd) :
    IH p S0 (k + 1) (Bd * (4 * L ^ 2 * stepf n p (fac n C R) k)) := by
  intro S hS d' hd'
  set F := stepf n p (fac n C R) k
  have hF : 0 ≤ F := c.stepf_nonneg k.2
  have hL := c.hL
  have hq : ∀ M ∈ S, 0 < ord p k mu M ∧ (ord p k mu M : ℝ) ≤ Y := fun M hM =>
    ⟨den_pos ((c.pat M (hS hM)).det_ne k.2.le) _,
      le_trans (Nat.cast_le.2 (den_le _ _)) (c.detle M (hS hM) k k.2.le)⟩
  have hid : ∀ M ∈ S, d' * (ord p k mu M : ℤ) ^ 2 = -((Gk p k M).det * beta p k mu M ^ 2) :=
    fun M hM => hd' M hM ▸ close_id (c.symmM M (hS hM)) (c.pat M (hS hM)) hk hlt
  have hd'Y : ∀ M ∈ S, d' ≠ 0 ∧ (d'.natAbs : ℝ) ≤ Y := fun M hM => by
    rw [← hd' M hM]
    exact ⟨(c.pat M (hS hM)).det_ne k.2, c.detle M (hS hM) _ k.2⟩
  have h1 := img_layer S (ord p k mu) (Gk p (k + 1)) (fun q => 2 * L * Bd * F * (1 / q))
    fun M0 hM0 => ?_
  · refine h1.trans ?_
    rw [← mul_sum]
    have h2 := c.hinv (S.image (ord p k mu)) fun q hq' => by
      obtain ⟨M, hM, rfl⟩ := mem_image.1 hq'
      exact ⟨(hq M hM).1.ne', (hq M hM).2⟩
    calc 2 * L * Bd * F * _ ≤ 2 * L * Bd * F * L := by gcongr
      _ ≤ 4 * L * Bd * F * L := by gcongr; norm_num
      _ = _ := by ring
  obtain ⟨hq0, hqY⟩ := hq M0 hM0
  generalize ord p k mu M0 = q at hq0 hqY ⊢
  obtain ⟨hd0, hdY⟩ := hd'Y M0 hM0
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq0
  set S1 := S.filter fun M => ord p k mu M = q
  have hS1 : ∀ M ∈ S1, M ∈ S ∧ ord p k mu M = q := fun M hM => mem_filter.1 hM
  have hid1 : ∀ M ∈ S1, d' * (q : ℤ) ^ 2 = -((Gk p k M).det * beta p k mu M ^ 2) :=
    fun M hM => (hS1 M hM).2 ▸ hid M (hS1 M hM).1
  have hb0 : ∀ M ∈ S1, beta p k mu M ≠ 0 := fun M hM hb => by
    have := hid1 M hM
    rw [hb] at this
    simp [hd0, hq0.ne'] at this
  obtain ⟨m, hm⟩ : ∃ m, m = d'.natAbs * q ^ 2 := ⟨_, rfl⟩
  have hm0 : m ≠ 0 := by simp [hm, hd0, hq0.ne']
  have hmY : (m : ℝ) ≤ Y ^ 3 := by
    have hY0 : 0 ≤ Y := hq'.le.trans hqY
    rw [hm]; push_cast
    calc (d'.natAbs : ℝ) * (q : ℝ) ^ 2 ≤ Y * Y ^ 2 := by gcongr
      _ = Y ^ 3 := by ring
  have hnb : ((S1.image (beta p k mu)).card : ℝ) ≤ 2 * L := by
    have := sum_signed_le (S1.image (beta p k mu)) (fun _ => 1) fun _ => zero_le_one
    simp only [sum_const, nsmul_eq_mul, mul_one] at this
    refine this.trans (mul_le_mul_of_nonneg_left (le_trans (Nat.cast_le.2 (card_le_card ?_))
      (c.hdiv m hmY)) (by norm_num))
    intro e he
    obtain ⟨b, hb, rfl⟩ := mem_image.1 he
    obtain ⟨M, hM, rfl⟩ := mem_image.1 hb
    refine Nat.mem_divisors.2 ⟨?_, hm0⟩
    have : ((m : ℕ) : ℤ) = |d' * (q : ℤ) ^ 2| := by simp [hm, abs_mul]
    rw [← Int.natCast_dvd_natCast, this, dvd_abs, hid1 M hM, dvd_neg, Int.natCast_natAbs, abs_dvd]
    exact (dvd_pow_self _ two_ne_zero).mul_left _
  rw [show 2 * L * Bd * F * (1 / q) = 2 * L * (Bd * (F / q)) by ring]
  refine (img_layer' S1 (beta p k mu) _ (Bd * (F / q)) fun M1 hM1 => ?_).trans
    (mul_le_mul_of_nonneg_right hnb (by positivity))
  set b := beta p k mu M1
  set S2 := S1.filter fun M => beta p k mu M = b
  have hS2 : ∀ M ∈ S2, M ∈ S1 ∧ beta p k mu M = b := fun M hM => mem_filter.1 hM
  have hS2' : S2 ⊆ S0 := fun M hM => hS (hS1 M (hS2 M hM).1).1
  have hcnt := ih S2 hS2' (Gk p k M1).det fun M hM => by
    have a1 := hid1 M (hS2 M hM).1; have a2 := hid1 M1 hM1
    rw [(hS2 M hM).2] at a1
    exact mul_right_cancel₀ (pow_ne_zero 2 (hb0 M1 hM1)) (neg_inj.1 (a1.symm.trans a2))
  refine (img_layer' S2 (Gk p k) _ (F / q) fun M2 hM2 => ?_).trans
    (mul_le_mul_of_nonneg_right hcnt (by positivity))
  refine close_inner c hk hlt (b := b) ((filter_subset _ _).trans hS2') (hS2' hM2) hq0
    fun M hM => ?_
  obtain ⟨hM, e⟩ := mem_filter.1 hM
  exact ⟨e, (hS1 M (hS2 M hM).1).2, (hS2 M hM).2⟩

/-- The counting induction. -/
theorem count_le (c : Ctx n p C R Y L S0) : ∀ k ≤ n,
    IH p S0 k (∏ j ∈ range k, 4 * L ^ 2 * stepf n p (fac n C R) j) := by
  intro k
  induction k with
  | zero =>
    intro _ S _ d _
    have : Ix n p 0 = ∅ := by ext i; simp [mem_Ix]
    rw [prod_range_zero, Nat.cast_le_one, card_le_one]
    intro x hx y hy
    obtain ⟨_, _, rfl⟩ := mem_image.1 hx
    obtain ⟨_, _, rfl⟩ := mem_image.1 hy
    simp [Gk, this, msk_empty]
  | succ k ih =>
    intro hk
    have ih := ih (by omega)
    have hBd : 0 ≤ ∏ j ∈ range k, 4 * L ^ 2 * stepf n p (fac n C R) j :=
      prod_nonneg fun j hj => mul_nonneg (by positivity)
        (c.stepf_nonneg (by have := mem_range.1 hj; omega))
    rw [prod_range_succ]
    let k' : Fin n := ⟨k, hk⟩
    have hpk := c.invol.lt k hk
    rcases lt_trichotomy (p k) k with h | h | h
    · exact step_close c (k := k') (mu := ⟨p k, hpk⟩) rfl h hBd ih
    · exact step_single c (k := k') h hBd ih
    · intro S hS d hd
      have e : Gk (n := n) p (k + 1) = Gk p k := by
        ext M : 1; rw [Gk, Gk, Ix_succ_open c.invol (k := k') h]
      rw [e] at hd ⊢
      refine (ih S hS d hd).trans (le_mul_of_one_le_right hBd ?_)
      rw [stepf, ite_eq_right (not_le.2 h)]
      nlinarith [c.hL]

end
end CountPart.Cusp
