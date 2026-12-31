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

public import Fried.NormalForm.Homotopy
public import Fried.Growth.Label

/-! The grid of tiles on the universal cover: straight lines of tiles, darts around tiles,
integration of closed cochains on lifted edges, and discrete Stokes' theorem. -/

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

/-! ### Moves -/

lemma nx_pv (d : Bool) (T : Tile R) : (T.nx d).pv d = T := by
  cases d
  · change T.right.turn.right.turn = T; rw [right_turn, turn_turn]
  · change T.up.turn.up.turn = T; rw [up_turn, turn_turn]

lemma nx_smul (d : Bool) (γ : Deck S) (T : Tile R) : (T.smul γ).nx d = (T.nx d).smul γ := by
  cases d; exacts [right_smul γ T, up_smul γ T]

lemma turn_smul (γ : Deck S) (T : Tile R) : (T.smul γ).turn = T.turn.smul γ := rfl

lemma pv_smul (d : Bool) (γ : Deck S) (T : Tile R) : (T.smul γ).pv d = (T.pv d).smul γ := by
  conv_lhs => rw [← pv_nx d T, ← nx_smul, nx_pv]

lemma smul_smul' (γ δ : Deck S) (T : Tile R) : (T.smul δ).smul γ = T.smul (γ * δ) :=
  Tile.ext' rfl (p := 0) (mul_smul γ δ _).symm

lemma smul_one' (T : Tile R) : T.smul 1 = T := Tile.ext' rfl (p := 0) (one_smul _ _)

lemma smul_inj' {γ δ : Deck S} {T : Tile R} (h : T.smul γ = T.smul δ) : γ = δ :=
  smul_inj (u := T.f 0) (congrArg (fun T : Tile R => T.f 0) h)

lemma turn_ne (T : Tile R) : T.turn ≠ T := fun h => halfTurn_ne T.x (congrArg Tile.x h)

/-- One step along `d`. -/
def stp (d : Bool) : Equiv.Perm (Tile R) := ⟨nx d, pv d, nx_pv d, pv_nx d⟩

@[simp] lemma stp_apply (d : Bool) (T : Tile R) : stp d T = T.nx d := rfl
@[simp] lemma stp_symm_apply (d : Bool) (T : Tile R) : (stp d).symm T = T.pv d := rfl

/-- `k` steps along `d`. -/
def go (d : Bool) (k : ℤ) (T : Tile R) : Tile R := (stp d ^ k) T

@[simp] lemma go_zero (d : Bool) (T : Tile R) : go d 0 T = T := by simp [go]
lemma go_add (d : Bool) (k l : ℤ) (T : Tile R) : go d (k + l) T = go d k (go d l T) := by
  rw [go, zpow_add_apply]; rfl
lemma go_succ (d : Bool) (k : ℤ) (T : Tile R) : go d (k + 1) T = (go d k T).nx d := by
  rw [go, zpow_succ_apply]; rfl
lemma go_one (d : Bool) (T : Tile R) : go d 1 T = T.nx d := by simp [go]
lemma go_nat (d : Bool) (n : ℕ) (T : Tile R) : go d n T = (nx d)^[n] T := by
  rw [go, zpow_nat_apply]; rfl

lemma go_x (d : Bool) (k : ℤ) (T : Tile R) : (go d k T).x = (fwd G d ^ k) T.x := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => rw [go_succ, zpow_succ_apply, nx_x, ih]
  | pred k ih =>
    rw [go, zpow_pred_apply, zpow_pred_apply, ← ih]
    apply (fwd G d).injective
    rw [Equiv.apply_symm_apply, ← nx_x]; simp [go]

lemma go_smul (d : Bool) (k : ℤ) (γ : Deck S) (T : Tile R) :
    go d k (T.smul γ) = (go d k T).smul γ := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => rw [go_succ, go_succ, ih, nx_smul]
  | pred k ih =>
    apply (stp d).injective
    rw [stp_apply, stp_apply, ← go_succ, sub_add_cancel, ih, nx_smul, ← go_succ, sub_add_cancel]

lemma nx_turn (d : Bool) (T : Tile R) : T.turn.nx d = (T.pv d).turn := by
  cases d <;> simp [nx, pv, left, down]

lemma go_turn (d : Bool) (k : ℤ) (T : Tile R) : go d k T.turn = (go d (-k) T).turn := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [go_succ, ih, nx_turn]
    congr 1
    apply (stp d).injective
    rw [stp_apply, stp_apply, pv_nx, ← go_succ]; congr 2; ring
  | pred k ih =>
    apply (stp d).injective
    rw [stp_apply, stp_apply, ← go_succ, sub_add_cancel, ih, nx_turn]
    congr 1
    rw [show -(-(k : ℤ) - 1) = -(k : ℤ) * -1 + 1 by ring, go_succ, nx_pv]; congr 2; ring

/-- Point of `T` in the frame of axis `d`. -/
def fp (d : Bool) (T : Tile R) (s y : ℝ) : Cov S := T.f (sw d (s, y))

@[fun_prop] lemma continuous_fp {X : Type} [TopologicalSpace X] (d : Bool) (T : Tile R)
    {s y : X → ℝ} (hs : Continuous s) (hy : Continuous y) : Continuous fun x => fp d T (s x) (y x) :=
  T.cont.comp ((continuous_sw d).comp (hs.prodMk hy))

@[simp] lemma fp_zero (d : Bool) (T : Tile R) : fp d T 0 0 = T.f (0, 0) := by cases d <;> rfl
lemma fp_not (d : Bool) (T : Tile R) (s y : ℝ) : fp (!d) T s y = fp d T y s := by cases d <;> rfl
lemma fp_turn (d : Bool) (T : Tile R) (s y : ℝ) : fp d T.turn s y = fp d T (1 - s) (1 - y) := by
  rw [fp, fp, turn_f, ← sw_turnPt]; rfl
@[simp] lemma fp_smul (d : Bool) (γ : Deck S) (T : Tile R) (s y : ℝ) :
    fp d (T.smul γ) s y = γ • fp d T s y := rfl

lemma fp_nx (d : Bool) (T : Tile R) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    fp d T 1 y = fp d (T.nx d) 0 y := by
  cases d; exacts [T.f_right hy, T.f_up hy]

lemma fp_up (d : Bool) (T : Tile R) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    fp d T s 1 = fp d (T.nx (!d)) s 0 := by
  rw [← fp_not d T 1 s, ← fp_not d _ 0 s, fp_nx _ _ hs]

lemma fp_cl (d : Bool) (T : Tile R) (s y : ℝ) : fp d T (cl s) (cl y) = fp d T s y := by
  rw [fp, fp, ← T.f_clp (sw d (s, y))]; cases d <;> rfl

lemma proj_fp (d : Bool) (T : Tile R) {s y : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    pr (fp d T s y) = P R d T.x (s, y) := T.proj' (sw_mem.2 ⟨hs, hy⟩)

/-! ### Corners -/

/-- The four corners of `T` in the frame of `d`. -/
def c00 (T : Tile R) : Cov S := T.f (0, 0)
def c10 (d : Bool) (T : Tile R) : Cov S := fp d T 1 0
def c01 (d : Bool) (T : Tile R) : Cov S := fp d T 0 1
def c11 (T : Tile R) : Cov S := T.f (1, 1)

lemma c10_eq (d : Bool) (T : Tile R) : c10 d T = c00 (T.nx d) := by rw [c10, fp_nx _ _ mem01, fp_zero]; rfl
lemma c01_eq (d : Bool) (T : Tile R) : c01 d T = c00 (T.nx (!d)) := by
  rw [c01, fp_up _ _ mem01, fp_zero]; rfl
lemma c10_not (d : Bool) (T : Tile R) : c10 (!d) T = c01 d T := fp_not _ _ _ _
lemma c01_not (d : Bool) (T : Tile R) : c01 (!d) T = c10 d T := fp_not _ _ _ _
lemma fp_11 (d : Bool) (T : Tile R) : fp d T 1 1 = c11 T := by cases d <;> rfl
lemma c11_eq (d : Bool) (T : Tile R) : c11 T = c01 d (T.nx d) := by rw [← fp_11 d, fp_nx _ _ mem11]; rfl
lemma c11_eq' (d : Bool) (T : Tile R) : c11 T = c10 d (T.nx (!d)) := by
  rw [← fp_11 d, fp_up _ _ mem11]; rfl
lemma c00_turn (T : Tile R) : c00 T.turn = c11 T := by simp [c00, c11, turnPt_00]
lemma c11_turn (T : Tile R) : c11 T.turn = c00 T := by simp [c00, c11, turnPt_11]
lemma c10_turn (d : Bool) (T : Tile R) : c10 d T.turn = c01 d T := by simp [c10, c01, fp_turn]
lemma c01_turn (d : Bool) (T : Tile R) : c01 d T.turn = c10 d T := by simp [c10, c01, fp_turn]

lemma c00_rv (d : Bool) (T : Tile R) : c00 (T.rv d) = c10 d T := by
  have := rv_f d T mem01; rw [sw_zero, sub_zero] at this; exact this
lemma c10_rv (d : Bool) (T : Tile R) : c10 d (T.rv d) = c00 T := by
  have := rv_f d T mem11; rw [sub_self, sw_zero] at this; exact this

lemma lstep_c (d : Bool) (T : Tile R) : LStep R (d, T.x) (c00 T) (c10 d T) := by
  rw [c10_eq]; exact T.lstep d

lemma c10_nx (d : Bool) (T : Tile R) : c10 (!d) (T.nx d) = c10 d (T.nx (!d)) := by
  rw [c10_not, ← c11_eq, c11_eq' d]

/-! ### Cochains and Stokes -/

/-- A cochain on darts; the dart `(d, T)` is the bottom edge of `T` in the frame of `d`. -/
abbrev Coch (R : HalfRealization G S) := Bool → Tile R → ℤ

/-- Antisymmetric cochains. -/
def Anti (c : Coch R) : Prop := ∀ d T, c d (T.rv d) = - c d T

/-- The coboundary of a function on vertices. -/
def cob (f : Cov S → ℤ) : Coch R := fun d T => f (c10 d T) - f (c00 T)

lemma anti_cob (f : Cov S → ℤ) : Anti (cob (R := R) f) := fun d T => by
  rw [cob, cob, c00_rv, c10_rv]; ring

/-- Counterclockwise boundary sum over the square of `T`. -/
def bd (c : Coch R) (T : Tile R) : ℤ := c false T - c true T + (c false T.turn - c true T.turn)

lemma bd_turn (c : Coch R) (T : Tile R) : bd c T.turn = bd c T := by
  rw [bd, bd, turn_turn]; ring

lemma bd_cob (f : Cov S → ℤ) (T : Tile R) : bd (cob f) T = 0 := by
  simp only [bd, cob, c00_turn, c10_turn]
  rw [show c01 true T = c10 false T from rfl, show c01 false T = c10 true T from rfl]; ring

lemma bd_add (c c' : Coch R) (T : Tile R) : bd (fun d T => c d T + c' d T) T = bd c T + bd c' T := by
  simp only [bd]; ring
lemma bd_sub (c c' : Coch R) (T : Tile R) : bd (fun d T => c d T - c' d T) T = bd c T - bd c' T := by
  simp only [bd]; ring
lemma bd_mul (k : ℤ) (c : Coch R) (T : Tile R) : bd (fun d T => k * c d T) T = k * bd c T := by
  simp only [bd]; ring

/-- A finite union of squares. -/
def Sq (K : Finset (Tile R)) : Prop := ∀ T ∈ K, T.turn ∈ K

/-- Sum over the squares of `K` (each counted twice). -/
lemma sum_half {K : Finset (Tile R)} (hK : Sq K) (g : Tile R → ℤ) :
    ∑ T ∈ K, (g T + g T.turn) = 2 * ∑ T ∈ K, g T := by
  rw [Finset.sum_add_distrib, two_mul]
  congr 1
  exact Finset.sum_nbij' turn turn hK hK (fun _ _ => turn_turn _) (fun _ _ => turn_turn _)
    fun _ _ => rfl

/-- **Discrete Stokes.** -/
lemma stokes {K : Finset (Tile R)} (hK : Sq K) {c : Coch R} (hc : Anti c)
    (hout : ∀ d, ∀ T ∈ K, T.rv d ∉ K → c d T = 0) : ∑ T ∈ K, bd c T = 0 := by
  have key : ∀ d, ∑ T ∈ K, c d T = 0 := fun d => by
    refine Finset.sum_involution (fun T _ => if T.rv d ∈ K then T.rv d else T) ?_ ?_ ?_ ?_
    · intro T hT; split_ifs with h
      · rw [hc]; ring
      · rw [hout d T hT h]; rfl
    · intro T hT hne; split_ifs with h
      · intro e; have := hc d T; rw [e] at this; omega
      · exact absurd (hout d T hT h) hne
    · intro T hT; split_ifs with h; exacts [h, hT]
    · intro T hT; split_ifs with h h'
      · exact rv_rv d T
      · rw [rv_rv] at h'; exact absurd hT h'
      · rfl
  unfold bd
  rw [sum_half hK fun T => c false T - c true T, Finset.sum_sub_distrib, key, key]; rfl

/-- `bd` of a cochain vanishing on the four sides. -/
lemma bd_zero {c : Coch R} {T : Tile R} (h : ∀ d, c d T = 0 ∧ c d T.turn = 0) : bd c T = 0 := by
  simp [bd, h]

/-! ### Integration of closed cochains -/

/-- The tile over `x` whose lower left corner is `δ • above (vert x)`. -/
def tAt (x : Fr Q) (δ : Deck S) : Tile R := (tl R x).smul (δ * (trn (c00 (tl R x)))⁻¹)

lemma pr_c00 (T : Tile R) : pr (c00 T) = vert R T.x := T.proj' mem00

@[simp] lemma tAt_x (x : Fr Q) (δ : Deck S) : (tAt (R := R) x δ).x = x := by simp [tAt]

lemma c00_tAt (x : Fr Q) (δ : Deck S) : c00 (tAt (R := R) x δ) = δ • above (vert R x) := by
  have h := trn_smul (c00 (tl R x))
  rw [pr_c00, tl_x] at h
  change (δ * _) • c00 (tl R x) = _
  rw [mul_smul]; congr 1; rw [inv_smul_eq_iff, h]

lemma tAt_eq {x : Fr Q} {δ : Deck S} {T : Tile R} (hx : T.x = x) (h : c00 T = δ • above (vert R x)) :
    tAt x δ = T := Tile.ext' ((tAt_x x δ).trans hx.symm) ((c00_tAt x δ).trans h.symm)

lemma tAt_trn (T : Tile R) : tAt T.x (trn (c00 T)) = T :=
  tAt_eq rfl (by rw [← pr_c00, trn_smul])

lemma trn_tAt (x : Fr Q) (δ : Deck S) : trn (c00 (tAt (R := R) x δ)) = δ :=
  smul_inj (u := above (vert R x)) (by
    have := trn_smul (c00 (tAt (R := R) x δ)); rw [pr_c00, tAt_x] at this
    exact this.trans (c00_tAt x δ))

lemma tAt_of {x : Fr Q} {T : Tile R} {u : Cov S} (hx : T.x = x) (h : c00 T = u) :
    tAt x (trn u) = T := by subst hx h; exact tAt_trn T

/-- The shift of the anchor along an edge. -/
def shf (R : HalfRealization G S) (d : Bool) (x : Fr Q) : Deck S := trn (c10 d (tAt (R := R) x 1))

lemma tAt_mul (x : Fr Q) (γ δ : Deck S) : tAt (R := R) x (γ * δ) = (tAt x δ).smul γ := by
  rw [tAt, tAt, smul_smul', mul_assoc]

lemma shf_eq (d : Bool) (x : Fr Q) (δ : Deck S) : δ * shf R d x = trn (c10 d (tAt (R := R) x δ)) := by
  have := tAt_mul (R := R) x δ 1
  rw [mul_one] at this
  rw [this, shf, ← trn_mul]; rfl

lemma tAt_nx (d : Bool) (x : Fr Q) (δ : Deck S) :
    tAt (R := R) (fwd G d x) (δ * shf R d x) = (tAt x δ).nx d := by
  rw [shf_eq]; exact tAt_of (by simp) (c10_eq _ _).symm

lemma tAt_rv (d : Bool) (x : Fr Q) (δ : Deck S) :
    tAt (R := R) (rev G (d, x)).2 (δ * shf R d x) = (tAt x δ).rv d := by
  rw [shf_eq]; exact tAt_of (by rw [rv_x, tAt_x]) (c00_rv _ _)

lemma shf_rev (d : Bool) (x : Fr Q) (δ : Deck S) : δ * shf R d x * shf R d (rev G (d, x)).2 = δ := by
  rw [shf_eq d (rev G (d, x)).2, tAt_rv, c10_rv, trn_tAt]

/-- One move of the integrating system. -/
def imv (c : Coch R) (e : Ed Q) (u : Deck S × ℤ) : Deck S × ℤ :=
  (u.1 * shf R e.1 e.2, u.2 + c e.1 (tAt e.2 u.1))

lemma imv_rev {c : Coch R} (hc : Anti c) (e : Ed Q) (u : Deck S × ℤ) : imv c (rev G e) (imv c e u) = u := by
  obtain ⟨d, x⟩ := e
  change (u.1 * shf R d x * shf R d (rev G (d, x)).2,
    u.2 + c d (tAt x u.1) + c d (tAt (rev G (d, x)).2 (u.1 * shf R d x))) = u
  rw [shf_rev, tAt_rv, hc, add_neg_cancel_right]

lemma bd_eq {c : Coch R} (hc : Anti c) (T : Tile R) :
    bd c T = c false T + c true T.right - c false T.up - c true T := by
  have h1 := hc false T.up; have h2 := hc true T.right
  rw [show T.up.rv false = T.turn from rv_nx false T] at h1
  rw [show T.right.rv true = T.turn from rv_nx true T] at h2
  rw [bd, h1, h2]; ring

/-- The system integrating a closed cochain. -/
def intSys (c : Coch R) (hc : Anti c) (hcl : ∀ T, bd c T = 0) : Sys G (Deck S × ℤ) where
  mv e := ⟨imv c e, imv c (rev G e), imv_rev hc e, fun u => by simpa using imv_rev hc (rev G e) u⟩
  mv_rev := imv_rev hc
  sq x u := by
    change imv c (true, fwd G false x) (imv c (false, x) u) =
      imv c (false, fwd G true x) (imv c (true, x) u)
    simp only [imv, tAt_nx]
    rw [shf_eq true, shf_eq false _ (_ * _), tAt_nx, tAt_nx, show c10 true (nx false (tAt x u.1)) = _ from c10_nx false _]
    have := hcl (tAt x u.1)
    rw [bd_eq hc] at this
    change (_, _ + c false (tAt x u.1) + c true (tAt x u.1).right) =
      (_, _ + c true (tAt x u.1) + c false (tAt x u.1).up)
    congr 1; linarith

/-- **Every closed cochain on the lifted grid has a primitive.** -/
theorem exists_prim {c : Coch R} (hc : Anti c) (hcl : ∀ T, bd c T = 0) (T₀ : Tile R) :
    ∃ f : Cov S → ℤ, ∀ d T, cob f d T = c d T := by
  obtain ⟨Λ, hΛ, h0⟩ := exists_labels (intSys c hc hcl) T₀ (trn (c00 T₀), 0)
  have key : ∀ T : Tile R, (Λ (c00 T)).1 = trn (c00 T) := by
    intro T
    obtain ⟨l, hl⟩ := reach_all T₀ T
    change (Λ (T.f (0, 0))).1 = trn (T.f (0, 0))
    have ind : ∀ {a b l}, LW R a l b → (Λ a).1 = trn a → (Λ b).1 = trn b := by
      intro a b l h
      induction h with
      | nil => exact id
      | @cons a b _ e l s _ ih =>
        intro ha
        apply ih
        rw [hΛ _ _ _ s]
        obtain ⟨T, hx, rfl, rfl⟩ := s
        obtain ⟨d, x⟩ := e
        simp only at hx; subst hx
        change (Λ (T.f (0, 0))).1 * shf R d T.x = _
        rw [ha, shf_eq, show tAt T.x (trn (T.f (0, 0))) = T from tAt_trn T, c10, fp, sw_end]
    exact ind hl (by rw [h0]; rfl)
  refine ⟨fun u => (Λ u).2, fun d T => ?_⟩
  have := hΛ _ _ _ (lstep_c d T)
  change Λ (c10 d T) = imv c (d, T.x) (Λ (c00 T)) at this
  rw [cob, this, imv, key, tAt_trn]; simp

end
end Fried.NormalForm
