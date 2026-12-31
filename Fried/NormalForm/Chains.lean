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

public import Fried.NormalForm.Lines

/-! Finite chains on the lifted grid: every finite cycle bounds a finite 2-chain, and every 0-chain of total weight zero bounds a 1-chain. -/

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

/-! ### Integration in an abelian group -/

section Int
variable {M : Type} [AddCommGroup M] (c : Bool → Tile R → M)

/-- One move of the integrating system. -/
def imv' (e : Ed Q) (u : Deck S × M) : Deck S × M :=
  (u.1 * shf R e.1 e.2, u.2 + c e.1 (tAt e.2 u.1))

variable {c}

lemma imv'_rev (hc : ∀ d T, c d (T.rv d) = - c d T) (e : Ed Q) (u : Deck S × M) :
    imv' c (rev G e) (imv' c e u) = u := by
  obtain ⟨d, x⟩ := e
  change (u.1 * shf R d x * shf R d (rev G (d, x)).2,
    u.2 + c d (tAt x u.1) + c d (tAt (rev G (d, x)).2 (u.1 * shf R d x))) = u
  rw [shf_rev, tAt_rv, hc, add_neg_cancel_right]

/-- Every closed cochain with values in an abelian group has a primitive. -/
theorem exists_prim' (hc : ∀ d T, c d (T.rv d) = - c d T)
    (hcl : ∀ T, c false T + c true T.right = c true T + c false T.up) (T₀ : Tile R) :
    ∃ f : Cov S → M, ∀ d T, f (c10 d T) - f (c00 T) = c d T := by
  let C : Sys G (Deck S × M) :=
    { mv := fun e => ⟨imv' c e, imv' c (rev G e), imv'_rev hc e,
        fun u => by simpa using imv'_rev hc (rev G e) u⟩
      mv_rev := imv'_rev hc
      sq := fun x u => by
        change imv' c (true, fwd G false x) (imv' c (false, x) u) =
          imv' c (false, fwd G true x) (imv' c (true, x) u)
        simp only [imv', tAt_nx]
        rw [shf_eq true, shf_eq false _ (_ * _), tAt_nx, tAt_nx,
          show c10 true (nx false (tAt x u.1)) = _ from c10_nx false _]
        change (_, _ + c false (tAt x u.1) + c true (tAt x u.1).right) =
          (_, _ + c true (tAt x u.1) + c false (tAt x u.1).up)
        rw [add_assoc, add_assoc, hcl]; rfl }
  obtain ⟨Λ, hΛ, h0⟩ := exists_labels C T₀ (trn (c00 T₀), 0)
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
  change Λ (c10 d T) = imv' c (d, T.x) (Λ (c00 T)) at this
  dsimp only
  rw [this, imv', key, tAt_trn]; simp

end Int

/-! ### Finite chains -/

/-- Finite integer chains on `X`. -/
abbrev Ch (X : Type) := X →₀ ℤ

/-- The chain consisting of one point. -/
def one {X : Type} (x : X) : Ch X := Finsupp.single x 1

section Lc
variable {X M N : Type} [AddCommGroup M] [AddCommGroup N]

/-- The additive extension of a map on generators. -/
def lc (f : X → M) : Ch X →+ M := Finsupp.liftAddHom fun x => zmultiplesHom M (f x)

@[simp] lemma lc_single (f : X → M) (x : X) (n : ℤ) : lc f (Finsupp.single x n) = n • f x :=
  Finsupp.liftAddHom_apply_single _ _ _

@[simp] lemma lc_one (f : X → M) (x : X) : lc f (one x) = f x := by simp [one]

lemma hom_ext {f g : Ch X →+ M} (h : ∀ x, f (one x) = g (one x)) (c : Ch X) : f c = g c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | single x n =>
    rw [show Finsupp.single x n = n • one x by simp [one], map_zsmul, map_zsmul, h]

lemma ch_ind {P : Ch X → Prop} (h0 : P 0) (h1 : ∀ x, P (one x)) (ha : ∀ a b, P a → P b → P (a + b))
    (hn : ∀ a, P a → P (-a)) (c : Ch X) : P c := by
  induction c using Finsupp.induction_linear with
  | zero => exact h0
  | add a b h h' => exact ha a b h h'
  | single x n =>
    rw [show Finsupp.single x n = n • one x by simp [one]]
    induction n using Int.induction_on with
    | zero => simpa using h0
    | succ n ih => rw [_root_.add_smul, one_smul]; exact ha _ _ ih (h1 x)
    | pred n ih => rw [sub_smul, one_smul, sub_eq_add_neg]; exact ha _ _ ih (hn _ (h1 x))

lemma lc_congr {f g : X → M} {c : Ch X} (h : ∀ x ∈ c.support, f x = g x) : lc f c = lc g c :=
  Finsupp.sum_congr fun x hx => by simp [h x hx]

lemma lc_lc (f : X → M) {Y : Type} (g : Y → Ch X) (c : Ch Y) :
    lc f (lc g c) = lc (fun y => lc f (g y)) c :=
  hom_ext (f := (lc f).comp (lc g)) (g := lc fun y => lc f (g y)) (fun _ => by simp) c

lemma lc_apply {Y : Type} (f : X → Y → M) (c : Ch X) (y : Y) :
    lc f c y = lc (fun x => f x y) c :=
  hom_ext (f := (Pi.evalAddMonoidHom (fun _ => M) y).comp (lc f)) (g := lc fun x => f x y)
    (fun _ => by simp) c

lemma lc_add (f g : X → M) (c : Ch X) : lc (fun x => f x + g x) c = lc f c + lc g c :=
  hom_ext (f := lc fun x => f x + g x) (g := lc f + lc g) (fun _ => by simp) c

lemma lc_sub (f g : X → M) (c : Ch X) : lc (fun x => f x - g x) c = lc f c - lc g c :=
  hom_ext (f := lc fun x => f x - g x) (g := lc f - lc g) (fun _ => by simp) c

lemma lc_mul (k : ℤ) (f : X → ℤ) (c : Ch X) : lc (fun x => k * f x) c = k * lc f c :=
  hom_ext (f := lc fun x => k * f x) (g := (AddMonoidHom.mulLeft k).comp (lc f))
    (fun _ => by simp) c

lemma lc_zero (c : Ch X) : lc (fun _ => (0 : M)) c = 0 :=
  hom_ext (f := lc fun _ => (0 : M)) (g := 0) (fun _ => by simp) c

lemma lc_eq_zero {f : X → M} {c : Ch X} (h : ∀ x ∈ c.support, f x = 0) : lc f c = 0 :=
  (lc_congr h).trans (lc_zero c)

lemma lc_const (m : M) (c : Ch X) : lc (fun _ => m) c = lc (fun _ => (1 : ℤ)) c • m :=
  hom_ext (f := lc fun _ => m) (g := (zmultiplesHom M m).comp (lc fun _ => (1 : ℤ)))
    (fun _ => by simp) c

lemma lc_ind (x : X) (c : Ch X) : lc (fun y => if y = x then (1 : ℤ) else 0) c = c x :=
  hom_ext (f := lc fun y => if y = x then (1 : ℤ) else 0) (g := Finsupp.applyAddHom x)
    (fun y => by by_cases h : y = x <;> simp [one, h, Finsupp.single_apply]) c

lemma mem_supp_lc {Y : Type} {g : X → Ch Y} {c : Ch X} {y : Y} (h : y ∈ (lc g c).support) :
    ∃ x ∈ c.support, y ∈ (g x).support := by
  by_contra hn
  push Not at hn
  apply Finsupp.mem_support_iff.1 h
  rw [← lc_ind, lc_lc]
  exact lc_eq_zero fun x hx => by rw [lc_ind]; exact Finsupp.notMem_support_iff.1 (hn x hx)

/-- The chain with coefficients `f` on `E`. -/
def mkc (E : Finset X) (f : X → ℤ) : Ch X := ∑ x ∈ E, f x • one x

lemma lc_mkc (g : X → M) (E : Finset X) (f : X → ℤ) : lc g (mkc E f) = ∑ x ∈ E, f x • g x := by
  simp [mkc]

lemma mem_supp_mkc {E : Finset X} {f : X → ℤ} {x : X} (h : x ∈ (mkc E f).support) :
    x ∈ E ∧ f x ≠ 0 := by
  have : mkc E f x = if x ∈ E then f x else 0 := by
    rw [← lc_ind, lc_mkc]; simp
  rw [Finsupp.mem_support_iff, this] at h
  split_ifs at h with hE
  exacts [⟨hE, h⟩, absurd rfl h]

end Lc

/-! ### Chains on the grid -/

/-- The sign of the dart `(d, T)` in the boundary of `T`. -/
def eps (d : Bool) : ℤ := if d then -1 else 1

/-- The boundary of a 2-chain. -/
def dual (g : Tile R → ℤ) : Coch R := fun d T => eps d * (g T - g (T.rv d))

lemma anti_dual (g : Tile R → ℤ) : Anti (dual g) := fun d T => by rw [dual, dual, rv_rv]; ring

lemma dual_add (g g' : Tile R → ℤ) (d : Bool) (T : Tile R) :
    dual (fun T => g T + g' T) d T = dual g d T + dual g' d T := by simp only [dual]; ring
lemma dual_sub (g g' : Tile R → ℤ) (d : Bool) (T : Tile R) :
    dual (fun T => g T - g' T) d T = dual g d T - dual g' d T := by simp only [dual]; ring
lemma dual_mul (k : ℤ) (g : Tile R → ℤ) (d : Bool) (T : Tile R) :
    dual (fun T => k * g T) d T = k * dual g d T := by simp only [dual]; ring

lemma eq_of_dual {g g' : Tile R → ℤ} (h : ∀ d T, dual g d T = dual g' d T) (d : Bool)
    (T : Tile R) : g T - g' T = g (T.rv d) - g' (T.rv d) := by
  have := h d T
  cases d <;> simp only [dual, eps] at this <;> simp at this <;> omega

lemma rv_nx' (d : Bool) (T : Tile R) : (T.nx d).rv (!d) = T.turn := by
  simpa using rv_nx (!d) T

lemma dual_nx (g : Tile R → ℤ) (d : Bool) (T : Tile R) (hg : ∀ T, g T.turn = g T) :
    dual g (!d) (T.nx d) = eps (!d) * (g (T.nx d) - g T) := by
  rw [dual, rv_nx', hg]

/-- 1-chains. -/
abbrev Ch1 (R : HalfRealization G S) := Ch (Bool × Tile R)

/-- The boundary of a 1-chain. -/
def bd1 : Ch1 R →+ Ch (Cov S) := lc fun e => one (c10 e.1 e.2) - one (c00 e.2)

/-- Pairing of a cochain with a 1-chain. -/
def pr1 {M : Type} [AddCommGroup M] (k : Bool → Tile R → M) : Ch1 R →+ M := lc fun e => k e.1 e.2

@[simp] lemma pr1_one {M : Type} [AddCommGroup M] (k : Bool → Tile R → M) (d : Bool) (T : Tile R) :
    pr1 k (one (d, T)) = k d T := lc_one _ _

lemma pr1_cob {M : Type} [AddCommGroup M] (f : Cov S → M) (c : Ch1 R) :
    pr1 (fun d T => f (c10 d T) - f (c00 T)) c = lc f (bd1 c) := by
  rw [bd1, lc_lc]; simp [pr1]

lemma pr1_cob' (f : Cov S → ℤ) (c : Ch1 R) : pr1 (cob f) c = lc f (bd1 c) := pr1_cob f c

lemma pr1_add (k k' : Coch R) (c : Ch1 R) : pr1 (fun d T => k d T + k' d T) c = pr1 k c + pr1 k' c :=
  lc_add _ _ c
lemma pr1_sub (k k' : Coch R) (c : Ch1 R) : pr1 (fun d T => k d T - k' d T) c = pr1 k c - pr1 k' c :=
  lc_sub _ _ c

/-- The coefficient of a 1-chain on a dart. -/
def co (c : Ch1 R) : Coch R := fun d T =>
  pr1 (fun e U => (if d = e ∧ T = U then 1 else 0) - (if d = e ∧ T.rv d = U then 1 else 0)) c

lemma anti_co (c : Ch1 R) : Anti (co c) := fun d T => by
  rw [co, co, ← neg_one_mul, pr1, pr1, ← lc_mul]
  congr 2; funext e; rw [rv_rv]; ring

lemma co_add (c c' : Ch1 R) (d : Bool) (T : Tile R) : co (c + c') d T = co c d T + co c' d T :=
  map_add _ _ _
lemma co_sub (c c' : Ch1 R) (d : Bool) (T : Tile R) : co (c - c') d T = co c d T - co c' d T :=
  map_sub _ _ _

/-- The boundary of a square. -/
def sq1 (T : Tile R) : Ch1 R :=
  one (false, T) - one (true, T) + (one (false, T.turn) - one (true, T.turn))

/-- The boundary of a 2-chain. -/
def bd2 : Ch (Tile R) →+ Ch1 R := lc sq1

lemma pr1_sq1 (k : Coch R) (T : Tile R) : pr1 k (sq1 T) = bd k T := by simp [sq1, bd]

lemma pr1_bd2 (k : Coch R) (g : Ch (Tile R)) : pr1 k (bd2 g) = lc (bd k) g := by
  rw [pr1, bd2, lc_lc]; congr 2; funext T; exact pr1_sq1 k T

/-- The symmetric 2-chain read off a chain of tiles. -/
def co2 (g : Ch (Tile R)) (T : Tile R) : ℤ := g T + g T.turn

lemma co2_turn (g : Ch (Tile R)) (T : Tile R) : co2 g T.turn = co2 g T := by
  rw [co2, co2, turn_turn, add_comm]

lemma co2_eq (g : Ch (Tile R)) (T : Tile R) :
    co2 g T = lc (fun U => (if T = U then (1 : ℤ) else 0) + if T = U.turn then 1 else 0) g := by
  rw [co2, ← lc_ind, ← lc_ind, lc_add]
  congr 1 <;> refine lc_congr fun U _ => ?_
  · simp [eq_comm]
  · have : U = T.turn ↔ T = U.turn := ⟨fun h => by rw [h, turn_turn], fun h => by rw [h, turn_turn]⟩
    simp [this]

lemma co_bd2 (g : Ch (Tile R)) (d : Bool) (T : Tile R) : co (bd2 g) d T = dual (co2 g) d T := by
  rw [co, pr1_bd2, dual, co2_eq, co2_eq, ← lc_sub, ← lc_mul]
  congr 2; funext U
  cases d <;> simp [bd, eps] <;> ring

lemma finite_co2 (g : Ch (Tile R)) : {T | co2 g T ≠ 0}.Finite := by
  refine (g.support.finite_toSet.union (g.support.finite_toSet.image turn)).subset fun T hT => ?_
  by_contra hn
  simp only [mem_union, Finset.mem_coe, Finsupp.mem_support_iff, not_or, not_not, mem_image,
    not_exists, not_and] at hn
  apply hT
  rw [co2, hn.1, show g T.turn = 0 from by_contra fun h => hn.2 _ h (turn_turn T), add_zero]

/-! ### Cycles bound -/

variable (R) in
/-- Boundaries, up to chains with zero coefficients. -/
def Bnd : AddSubgroup (Ch1 R) where
  carrier := {c | ∃ g : Ch (Tile R), ∀ d T, co c d T = dual (co2 g) d T}
  zero_mem' := ⟨0, fun d T => by simp [co, dual, co2]⟩
  add_mem' := by
    rintro a b ⟨g, hg⟩ ⟨g', hg'⟩
    exact ⟨g + g', fun d T => by
      rw [co_add, hg, hg', ← dual_add]; congr 1; funext U; simp [co2]; ring⟩
  neg_mem' := by
    rintro a ⟨g, hg⟩
    exact ⟨-g, fun d T => by
      rw [co, map_neg, ← co, hg, ← neg_one_mul, ← dual_mul]; congr 1; funext U; simp [co2]; ring⟩

/-- **Every finite cycle on the lifted grid bounds a finite 2-chain.** -/
theorem exists_fill {z : Ch1 R} (hz : bd1 z = 0) (T₀ : Tile R) :
    ∃ g : Ch (Tile R), ∀ d T, co z d T = dual (co2 g) d T := by
  let q := QuotientAddGroup.mk' (Bnd R)
  have hanti : ∀ d T, q (one (d, T.rv d)) = - q (one (d, T)) := fun d T => by
    rw [← add_eq_zero_iff_eq_neg, ← map_add]
    refine (QuotientAddGroup.eq_zero_iff _).2 ⟨0, fun e U => ?_⟩
    rw [co_add]
    simp only [co, pr1_one, dual, co2, Finsupp.coe_zero, Pi.zero_apply]
    by_cases h : e = d
    · subst h
      have h1 : U = T.rv e ↔ U.rv e = T := ⟨fun h => by rw [h, rv_rv], fun h => by rw [← h, rv_rv]⟩
      have h2 : U.rv e = T.rv e ↔ U = T := ⟨fun h => by rw [← rv_rv e T, ← h, rv_rv], fun h => h ▸ rfl⟩
      simp only [h1, h2]; ring
    · simp [h]
  have hcl : ∀ T : Tile R, q (one (false, T)) + q (one (true, T.right)) =
      q (one (true, T)) + q (one (false, T.up)) := fun T => by
    have : q (sq1 T) = 0 := (QuotientAddGroup.eq_zero_iff _).2
      ⟨one T, fun d U => by rw [← co_bd2, bd2, lc_one]⟩
    have h1 := hanti false T.up; have h2 := hanti true T.right
    rw [show T.up.rv false = T.turn from rv_nx false T] at h1
    rw [show T.right.rv true = T.turn from rv_nx true T] at h2
    simp only [sq1, map_add, map_sub, h1, h2] at this
    rw [← sub_eq_zero, ← this]; abel
  obtain ⟨f, hf⟩ := exists_prim' (c := fun d T => q (one (d, T))) hanti hcl T₀
  have h : q z = 0 := by
    rw [hom_ext (f := q) (g := pr1 fun d T => f (c10 d T) - f (c00 T)) (fun e => by rw [pr1, lc_one]; exact (hf _ _).symm),
      pr1_cob, hz, map_zero]
  exact (QuotientAddGroup.eq_zero_iff _).1 h

/-! ### 0-chains -/

/-- Total weight of a 0-chain. -/
def aug : Ch (Cov S) →+ ℤ := lc fun _ => 1

lemma aug_bd1 (c : Ch1 R) : aug (bd1 c) = 0 :=
  hom_ext (f := aug.comp bd1) (g := 0) (fun _ => by simp [aug, bd1]) c

lemma exists_path {a b : Cov S} {l : List (Ed Q)} (h : LW R a l b) :
    ∃ c : Ch1 R, bd1 c = one b - one a := by
  induction h with
  | nil => exact ⟨0, by simp⟩
  | @cons a b _ e l s _ ih =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨T, -, rfl, rfl⟩ := s
    refine ⟨one (e.1, T) + c, ?_⟩
    rw [map_add, hc, bd1, lc_one, c10, fp, sw_end, c00]; abel

/-- Vertices of the grid. -/
def IsV (R : HalfRealization G S) (v : Cov S) : Prop := ∃ T : Tile R, c00 T = v

lemma isV_bd1 {c : Ch1 R} {v : Cov S} (h : v ∈ (bd1 c).support) : IsV R v := by
  obtain ⟨e, -, he⟩ := mem_supp_lc h
  rw [Finsupp.mem_support_iff] at he
  by_cases h1 : c10 e.1 e.2 = v
  · exact ⟨_, (c10_eq _ _).symm.trans h1⟩
  by_cases h2 : c00 e.2 = v
  · exact ⟨_, h2⟩
  simp [one, h1, h2] at he

/-- **Every 0-chain of total weight zero on vertices bounds.** -/
theorem exists_fill0 (T₀ : Tile R) {w : Ch (Cov S)} (hw : ∀ v ∈ w.support, IsV R v)
    (h0 : aug w = 0) : ∃ c : Ch1 R, bd1 c = w := by
  let p : Cov S → Ch1 R := fun v =>
    Classical.epsilon fun c : Ch1 R => bd1 c = one v - one (c00 T₀)
  have hp : ∀ v ∈ w.support, bd1 (p v) = one v - one (c00 T₀) := fun v hv => by
    obtain ⟨T, rfl⟩ := hw v hv
    obtain ⟨l, hl⟩ := reach_all T₀ T
    exact Classical.epsilon_spec (p := fun c : Ch1 R => bd1 c = one (c00 T) - one (c00 T₀))
      (exists_path hl)
  refine ⟨lc p w, ?_⟩
  rw [show bd1 (lc p w) = lc (fun v => bd1 (p v)) w from lc_lc _ _ _, lc_congr hp, lc_sub,
    lc_const, ← aug, h0, zero_smul, sub_zero]
  exact hom_ext (f := lc one) (g := AddMonoidHom.id _) (fun _ => by simp) w

end
end Fried.NormalForm
