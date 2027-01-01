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

public import GapLabelling.Arith.DatComb

@[expose] public section

section
noncomputable section

namespace GapLabelling.Arith.Dat

open GapLabelling.Shared GapLabelling.Oper Function

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

/-! ### Layers -/

/-- Layer `0` is the global de Rham complex, layer `l+1` is level `l`. -/
abbrev Lay := Fin 4

def dom (L : Lay) (s : Fin 3) (i j : Fin 4) : Bool :=
  Fin.cases (s = 0) (fun l => act l s i j) L

def lnk (L : Lay) (s : Fin 3) (i j t : Fin 4) : Bool :=
  Fin.cases (s = 0) (fun l => adj l s i j t) L

@[simp] lemma dom_zero (s : Fin 3) (i j : Fin 4) : dom 0 s i j = decide (s = 0) := rfl
@[simp] lemma dom_succ (l s : Fin 3) (i j : Fin 4) : dom l.succ s i j = act l s i j := rfl
@[simp] lemma lnk_zero (s : Fin 3) (i j t : Fin 4) : lnk 0 s i j t = decide (s = 0) := rfl
@[simp] lemma lnk_succ (l s : Fin 3) (i j t : Fin 4) : lnk l.succ s i j t = adj l s i j t := rfl

/-- Families occurring in a slot of a layer. -/
def hasL (L : Lay) (s X : Fin 3) : Bool := Fin.cases false (fun l => has l s X) L

lemma dom_iff : ∀ (L : Lay) (s : Fin 3) (i j : Fin 4), dom L s i j = true ↔
    ((L = 0 ∨ L = 3) → s = 0) ∧ ∀ X, hasL L s X = true → act 0 X i j = true := by
  decide +kernel

lemma lnk_iff : ∀ (L : Lay) (s : Fin 3) (i j t : Fin 4), lnk L s i j t = true ↔
    dom L s i j = true ∧ ∀ X, hasL L s X = true → adj0 X i j t = true := by
  decide +kernel

lemma lnk_dom : ∀ (L : Lay) (s : Fin 3) (i j t : Fin 4), lnk L s i j t = true →
    dom L s i j = true ∧ dom L s (loc i j t).2.1.1 (loc i j t).2.1.2 = true := by
  decide +kernel

/-- `X` owns some corner of `(i, j)`. -/
def nzc (X : Fin 3) (i j : Fin 4) : Bool := (List.finRange 4).any fun a => ownerAt i j a = fam X

lemma nzc_act : ∀ (X : Fin 3) (i j : Fin 4), nzc X i j = true → act 0 X i j = true := by
  decide +kernel

lemma nz_nzc : ∀ (X : Fin 3) (i j t : Fin 4), nz X i j t = true → nzc X i j = true := by
  decide +kernel

lemma nz_loc (X : Fin 3) (i j t : Fin 4) :
    nz X (loc i j t).2.1.1 (loc i j t).2.1.2 (loc i j t).2.2 = nz X i j t := by
  simp only [nz, (own_loc i j t).1, (own_loc i j t).2]

/-! ### Tables of cellwise maps -/

/-- A cellwise map from layer `A` to layer `B`: entry `(s, r)` is `co s r` times the cutoff
`wt s r`, or times `1`. -/
structure Tab where
  A : Lay
  B : Lay
  co : Fin 3 → Fin 3 → ℤ
  wt : Fin 3 → Fin 3 → Option (Fin 3)

/-- The effective coefficient at `(i, j)`. -/
def Tab.k (T : Tab) (i j : Fin 4) (s r : Fin 3) : ℤ :=
  if dom T.B s i j && dom T.A r i j then T.co s r else 0

/-- Transpose. -/
def Tab.tp (T : Tab) : Tab := ⟨T.B, T.A, fun s r => T.co r s, fun s r => T.wt r s⟩

/-- Sign of pair `k` in the triple. -/
def sg : Fin 3 → ℤ := ![1, 1, -1]

/-- Incidence of family `X` in pair `k`. -/
def inc0 (k X : Fin 3) : ℤ := if X = pb k then 1 else if X = pa k then -1 else 0

/-- The upward maps. -/
def up : Fin 3 → Tab :=
  ![⟨0, 1, fun _ r => if r = 0 then 1 else 0, fun _ _ => none⟩,
    ⟨1, 2, inc0, fun _ _ => none⟩,
    ⟨2, 3, fun s k => if s = 0 then sg k else 0, fun _ _ => none⟩]

/-- The downward homotopies. -/
def dn : Fin 3 → Tab :=
  ![⟨1, 0, fun s _ => if s = 0 then 1 else 0, fun _ X => some X⟩,
    ⟨2, 1, fun X k => inc0 k X, fun X k => some (if X = pa k then pb k else pa k)⟩,
    ⟨3, 2, fun k r => if r = 0 then sg k else 0, fun k _ => some (po k)⟩]


/-- Coefficient of the cutoff `X` in the product of a downward and an upward table. -/
def cmpDU (T U : Tab) (i j : Fin 4) (s r X : Fin 3) : ℤ :=
  ((List.finRange 3).map fun m => if T.wt s m = some X then T.k i j s m * U.k i j m r else 0).sum

def cmpUD (U T : Tab) (i j : Fin 4) (s r X : Fin 3) : ℤ :=
  ((List.finRange 3).map fun m => if T.wt m r = some X then U.k i j s m * T.k i j m r else 0).sum

/-- The symbolic contraction identity on layer `n`. -/
def rowc (n : Lay) (i j : Fin 4) (s r X : Fin 3) : ℤ :=
  (if h : n.1 < 3 then cmpDU (dn ⟨n.1, h⟩) (up ⟨n.1, h⟩) i j s r X else 0) +
  (if h : 0 < n.1 then cmpUD (up ⟨n.1 - 1, by omega⟩) (dn ⟨n.1 - 1, by omega⟩) i j s r X else 0)

lemma rowc_eq : ∀ (n : Lay) (i j : Fin 4) (s r X : Fin 3), nzc X i j = true →
    rowc n i j s r X = if s = r ∧ dom n s i j = true then 1 else 0 := by
  decide +kernel

def cmpUU (T U : Tab) (i j : Fin 4) (s r : Fin 3) : ℤ :=
  ((List.finRange 3).map fun m => T.k i j s m * U.k i j m r).sum

lemma up_sq : ∀ (n : Fin 2) (i j : Fin 4) (s r : Fin 3),
    cmpUU (up n.succ) (up n.castSucc) i j s r = 0 := by
  decide +kernel


/-- Condition for one entry to preserve conformity. -/
def okUp (A B : Lay) (s r : Fin 3) (w : Option (Fin 3)) (i j t : Fin 4) : Bool :=
  match w with
  | none => !lnk B s i j t || lnk A r i j t
  | some X => !nz X i j t || !lnk B s i j t || lnk A r i j t

/-- Condition for one entry to preserve conformity with vanishing boundary. -/
def okDn (A B : Lay) (s r : Fin 3) (w : Option (Fin 3)) (i j t : Fin 4) : Bool :=
  match w with
  | none => !lnk A r i j t || lnk B s i j t
  | some X => !nz X i j t || lnk A r i j t == lnk B s i j t

def Tab.Ok (T : Tab) (P : Lay → Lay → Fin 3 → Fin 3 → Option (Fin 3) → Fin 4 → Fin 4 → Fin 4 → Bool) :
    Bool :=
  (List.finRange 4).all fun i => (List.finRange 4).all fun j => (List.finRange 3).all fun s =>
    (List.finRange 3).all fun r => T.co s r == 0 ||
      (List.finRange 4).all fun t => P T.A T.B s r (T.wt s r) i j t

lemma Tab.ok {T : Tab} {P} (h : T.Ok P = true) {s r : Fin 3} (hc : T.co s r ≠ 0) (i j t : Fin 4) :
    P T.A T.B s r (T.wt s r) i j t = true := by
  simp only [Tab.Ok, List.all_eq_true, List.mem_finRange, forall_const, Bool.or_eq_true,
    beq_iff_eq] at h
  exact (h i j s r).resolve_left hc t

lemma up_ok : ∀ n, (up n).Ok okUp = true := by decide +kernel
lemma dn_ok : ∀ n, (dn n).Ok okUp = true := by decide +kernel
lemma up_ok' : ∀ n, (up n).tp.Ok okDn = true := by decide +kernel
lemma dn_ok' : ∀ n, (dn n).tp.Ok okDn = true := by decide +kernel
lemma dn0_ok' : (dn 0).Ok okDn = true := by decide +kernel


lemma sum3 {α : Type*} [AddCommMonoid α] (f : Fin 3 → α) :
    ((List.finRange 3).map f).sum = ∑ m, f m := by
  simp [List.finRange_succ, Fin.sum_univ_three, add_assoc]

/-! ### Cutoffs -/

section Cut
variable (M : Sq)

/-- The cutoff of family `X` on `(i, j)`. -/
def cut (X : Fin 3) (i j : Fin 4) : FOp :=
  ∑ a, if ownerAt i j a = fam X then M.hat a else 0

/-- Its action on the trace on side `t`. -/
def tcut (X : Fin 3) (i j t : Fin 4) : FOp :=
  (if ownerAt i j (sideLo t) = fam X then M.tlo else 0) +
    (if ownerAt i j (sideHi t) = fam X then M.thi else 0)

lemma fam_ex : ∀ f : Fam3, ∃ X, fam X = f := by intro f; cases f <;> decide
lemma fam_inj : ∀ X Y, fam X = fam Y → X = Y := by decide

lemma sum_cut (hM : M.Valid) (i j : Fin 4) : ∑ X, cut M X i j = 1 := by
  unfold cut
  rw [Finset.sum_comm, ← hM.hat_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  obtain ⟨X, hX⟩ := fam_ex (ownerAt i j a)
  rw [Finset.sum_eq_single X (fun Y _ hY => if_neg fun e => hY (fam_inj _ _ (e.symm.trans hX.symm)))
    (by simp), if_pos hX.symm]

lemma cut_zero {X : Fin 3} {i j : Fin 4} (h : nzc X i j = false) : cut M X i j = 0 := by
  simp only [nzc, List.any_eq_false, List.mem_finRange, forall_const, decide_eq_true_eq] at h
  exact Finset.sum_eq_zero fun a _ => if_neg (h a)

lemma tcut_zero {X : Fin 3} {i j t : Fin 4} (h : nz X i j t = false) : tcut M X i j t = 0 := by
  simp only [nz, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
  simp [tcut, h.1, h.2]

lemma tcut_loc (X : Fin 3) (i j t : Fin 4) :
    tcut M X (loc i j t).2.1.1 (loc i j t).2.1.2 (loc i j t).2.2 = tcut M X i j t := by
  simp only [tcut, (own_loc i j t).1, (own_loc i j t).2]

lemma lo_ne_hi : ∀ t, sideLo t ≠ sideHi t := by decide

lemma tr_cut (hM : M.Valid) (X : Fin 3) (i j t : Fin 4) (f : Fib) :
    M.tr t (cut M X i j f) = tcut M X i j t (M.tr t f) := by
  have : ∀ a, M.tr t ((if ownerAt i j a = fam X then M.hat a else 0) f) =
      ((if a = sideLo t then (if ownerAt i j (sideLo t) = fam X then M.tlo else 0) else 0) +
      (if a = sideHi t then (if ownerAt i j (sideHi t) = fam X then M.thi else 0) else 0)) (M.tr t f) := by
    intro a
    by_cases h1 : a = sideLo t
    · subst h1
      by_cases h : ownerAt i j (sideLo t) = fam X <;> simp [h, lo_ne_hi t, hM.tr_lo]
    by_cases h2 : a = sideHi t
    · subst h2
      by_cases h : ownerAt i j (sideHi t) = fam X <;> simp [h, h1, hM.tr_hi]
    by_cases h : ownerAt i j a = fam X <;> simp [h, h1, h2, hM.tr_off t a f h1 h2]
  rw [cut, sum_apply, map_sum, Finset.sum_congr rfl fun a _ => this a, ← sum_apply,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp [tcut]

end Cut


/-! ### Cellwise matrices -/

/-- A cellwise operator: `C i j s r` leads from slot `r` to slot `s`. -/
abbrev CW := Fin 4 → Fin 4 → Fin 3 → Fin 3 → FOp

/-- Families of values. -/
abbrev St (D : Type) := Cell D → Fin 3 → Fib

def CW.ap {D : Type} (C : CW) (f : St D) : St D :=
  fun c s => ∑ r, C c.2.1 c.2.2 s r (f c r)

def CW.mul (C C' : CW) : CW := fun i j s r => ∑ m, C i j s m * C' i j m r
def CW.add (C C' : CW) : CW := fun i j s r => C i j s r + C' i j s r
def CW.tp (C : CW) : CW := fun i j s r => C i j r s
def CW.adj (C : CW) : CW := fun i j s r => star (C i j r s)

/-- The same operator in every slot of layer `L`. -/
def CW.dg (L : Lay) (T : FOp) : CW := fun i j s r => if s = r ∧ dom L s i j = true then T else 0

lemma CW.ap_mul {D : Type} (C C' : CW) (f : St D) : (C.mul C').ap f = C.ap (C'.ap f) := by
  funext c s
  simp only [CW.ap, CW.mul, sum_apply, mul_ap, map_sum]
  exact Finset.sum_comm

lemma CW.ap_add {D : Type} (C C' : CW) (f : St D) : (C.add C').ap f = C.ap f + C'.ap f := by
  funext c s
  simp [CW.ap, CW.add, Finset.sum_add_distrib]

lemma CW.ap_dg {D : Type} (L : Lay) (T : FOp) (f : St D) (c : Cell D) (s : Fin 3) :
    (CW.dg L T).ap f c s = if dom L s c.2.1 c.2.2 = true then T (f c s) else 0 := by
  unfold CW.ap CW.dg
  rw [Finset.sum_eq_single s (fun r _ hr => by simp [Ne.symm hr]) (by simp)]
  split_ifs <;> simp_all

lemma CW.ap_zero {D : Type} (f : St D) : CW.ap (fun _ _ _ _ => 0) f = 0 := by
  funext c s; simp [CW.ap]

/-- Integer multiple of an operator. -/
def zs (z : ℤ) (T : FOp) : FOp := (z : ℂ) • T

@[simp] lemma zs_apply (z : ℤ) (T : FOp) (f : Fib) : zs z T f = (z : ℂ) • T f := rfl
@[simp] lemma zs_zero (T : FOp) : zs 0 T = 0 := by ext1 f; simp
@[simp] lemma zs_one (T : FOp) : zs 1 T = T := by ext1 f; simp
@[simp] lemma zs_zero' (z : ℤ) : zs z 0 = 0 := by ext1 f; simp
lemma zs_add (z z' : ℤ) (T : FOp) : zs (z + z') T = zs z T + zs z' T := by
  ext1 f; simp [add_smul]
lemma zs_mul (z z' : ℤ) (T : FOp) : zs (z * z') T = zs z (zs z' T) := by
  ext1 f; simp [smul_smul]
lemma zs_sum (z : Fin 3 → ℤ) (T : FOp) : zs (∑ m, z m) T = ∑ m, zs (z m) T := by
  ext1 f; simp [Finset.sum_smul]
lemma zs_sum' (z : ℤ) (T : Fin 3 → FOp) : zs z (∑ m, T m) = ∑ m, zs z (T m) := by
  ext1 f; simp [Finset.smul_sum]
lemma zs_lmul (z : ℤ) (T : FOp) : zs z 1 * T = zs z T := by ext1 f; rfl
lemma zs_rmul (z : ℤ) (T : FOp) : T * zs z 1 = zs z T := by ext1 f; simp [mul_ap]
lemma star_zs (z : ℤ) (T : FOp) : star (zs z T) = zs z (star T) :=
  (star_eq_of_inner (S := zs z (star T)) (T := zs z T) fun x y => by
    rw [zs_apply, zs_apply, inner_smul_left, inner_smul_right, inner_star_left]; simp)

section TabOp
variable (M : Sq)

def wop (w : Option (Fin 3)) (i j : Fin 4) : FOp :=
  match w with
  | none => 1
  | some X => cut M X i j

def cw (T : Tab) : CW := fun i j s r => zs (T.k i j s r) (wop M (T.wt s r) i j)

lemma cw_tp (T : Tab) : cw M T.tp = (cw M T).tp := by
  funext i j s r
  simp only [cw, CW.tp, Tab.k, Tab.tp, Bool.and_comm (dom T.A s i j)]

/-- Interpretation of cutoff coefficients. -/
def ev (κ : Fin 3 → ℤ) (i j : Fin 4) : FOp := ∑ X, zs (κ X) (cut M X i j)

lemma ev_add (κ κ' : Fin 3 → ℤ) (i j : Fin 4) :
    ev M (fun X => κ X + κ' X) i j = ev M κ i j + ev M κ' i j := by
  simp [ev, zs_add, Finset.sum_add_distrib]

lemma ev_single (w : Option (Fin 3)) (hw : w ≠ none) (z : ℤ) (i j : Fin 4) :
    ev M (fun X => if w = some X then z else 0) i j = zs z (wop M w i j) := by
  obtain ⟨X, rfl⟩ := Option.ne_none_iff_exists'.1 hw
  rw [ev, Finset.sum_eq_single X (fun Y _ hY => by simp [Ne.symm hY]) (by simp)]
  simp [wop]

lemma ev_sum (κ : Fin 3 → Fin 3 → ℤ) (i j : Fin 4) :
    ev M (fun X => ∑ m, κ m X) i j = ∑ m, ev M (κ m) i j := by
  simp only [ev, zs_sum]; exact Finset.sum_comm

lemma up_wt : ∀ n s r, (up n).wt s r = none := by decide
lemma dn_wt : ∀ n s r, (dn n).wt s r ≠ none := by decide

lemma cw_up (n : Fin 3) (i j : Fin 4) (s r : Fin 3) :
    cw M (up n) i j s r = zs ((up n).k i j s r) 1 := by
  simp [cw, up_wt, wop]

lemma ev_DU (n : Fin 3) (i j : Fin 4) (s r : Fin 3) :
    ev M (cmpDU (dn n) (up n) i j s r) i j = (cw M (dn n)).mul (cw M (up n)) i j s r := by
  unfold cmpDU
  simp only [sum3, ev_sum, ev_single M _ (dn_wt n _ _), CW.mul, cw_up, zs_rmul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [cw, ← zs_mul, mul_comm]

lemma ev_UD (n : Fin 3) (i j : Fin 4) (s r : Fin 3) :
    ev M (cmpUD (up n) (dn n) i j s r) i j = (cw M (up n)).mul (cw M (dn n)) i j s r := by
  unfold cmpUD
  simp only [sum3, ev_sum, ev_single M _ (dn_wt n _ _), CW.mul, cw_up, zs_lmul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [cw, ← zs_mul]

lemma ev_rowc (hM : M.Valid) (n : Lay) (i j : Fin 4) (s r : Fin 3) :
    ev M (rowc n i j s r) i j = CW.dg n 1 i j s r := by
  have : ev M (rowc n i j s r) i j =
      zs (if s = r ∧ dom n s i j = true then (1 : ℤ) else 0) (∑ X, cut M X i j) := by
    rw [zs_sum']
    refine Finset.sum_congr rfl fun X _ => ?_
    cases h : nzc X i j
    · simp [cut_zero M h]
    · simp only [rowc_eq n i j s r X h]
  rw [this, sum_cut M hM]
  unfold CW.dg; split_ifs <;> simp

lemma row_k (hM : M.Valid) : (cw M (dn 0)).mul (cw M (up 0)) = CW.dg 0 1 := by
  funext i j s r
  rw [← ev_rowc M hM, ← ev_DU]
  congr 1; funext X; simp [rowc]

lemma row_0 (hM : M.Valid) :
    ((cw M (up 0)).mul (cw M (dn 0))).add ((cw M (dn 1)).mul (cw M (up 1))) = CW.dg 1 1 := by
  funext i j s r
  rw [← ev_rowc M hM, CW.add, ← ev_DU, ← ev_UD, add_comm, ← ev_add]
  rfl

lemma row_1 (hM : M.Valid) :
    ((cw M (up 1)).mul (cw M (dn 1))).add ((cw M (dn 2)).mul (cw M (up 2))) = CW.dg 2 1 := by
  funext i j s r
  rw [← ev_rowc M hM, CW.add, ← ev_DU, ← ev_UD, add_comm, ← ev_add]
  rfl

lemma row_2 (hM : M.Valid) : (cw M (up 2)).mul (cw M (dn 2)) = CW.dg 3 1 := by
  funext i j s r
  rw [← ev_rowc M hM, ← ev_UD]
  congr 1; funext X; simp [rowc]

lemma up_up (n : Fin 2) : (cw M (up n.succ)).mul (cw M (up n.castSucc)) = fun _ _ _ _ => 0 := by
  funext i j s r
  have := congrArg (fun z : ℤ => zs z 1) (up_sq n i j s r)
  simp only [cmpUU, sum3, zs_sum, zs_zero] at this
  rw [← this]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [cw_up, cw_up, zs_lmul, zs_mul]

end TabOp


lemma CW.tp_mul (C C' : CW) (h : ∀ i j s m r, C i j s m * C' i j m r = C' i j m r * C i j s m) :
    (C.mul C').tp = C'.tp.mul C.tp := by
  funext i j s r
  simp only [CW.tp, CW.mul]
  exact Finset.sum_congr rfl fun m _ => h i j r m s

lemma CW.tp_add (C C' : CW) : (C.add C').tp = C.tp.add C'.tp := rfl

lemma CW.tp_dg (L : Lay) (T : FOp) : (CW.dg L T).tp = CW.dg L T := by
  funext i j s r
  simp only [CW.tp, CW.dg]
  by_cases h : s = r
  · subst h; rfl
  · simp [h, Ne.symm h]

lemma comm_up (M : Sq) (n : Fin 3) (i j : Fin 4) (s r : Fin 3) (T : FOp) :
    cw M (up n) i j s r * T = T * cw M (up n) i j s r := by
  rw [cw_up, zs_lmul, zs_rmul]

lemma tp_DU (M : Sq) (n : Fin 3) :
    ((cw M (dn n)).mul (cw M (up n))).tp = (cw M (up n).tp).mul (cw M (dn n).tp) := by
  rw [cw_tp, cw_tp]; exact CW.tp_mul _ _ fun i j s m r => (comm_up M n i j m r _).symm

lemma tp_UD (M : Sq) (n : Fin 3) :
    ((cw M (up n)).mul (cw M (dn n))).tp = (cw M (dn n).tp).mul (cw M (up n).tp) := by
  rw [cw_tp, cw_tp]; exact CW.tp_mul _ _ fun i j s m r => comm_up M n i j s m _

lemma tp_UU (M : Sq) (n : Fin 2) :
    (cw M (up n.castSucc).tp).mul (cw M (up n.succ).tp) = fun _ _ _ _ => 0 := by
  rw [cw_tp, cw_tp, ← CW.tp_mul _ _ fun i j s m r => comm_up M _ i j s m _, up_up]; rfl

/-! ### Conformity -/

/-- `f` vanishes off the slots of layer `L`. -/
def Supp {D : Type} (L : Lay) (f : St D) : Prop :=
  ∀ c s, dom L s c.2.1 c.2.2 = false → f c s = 0

lemma supp_dg {D : Type} (L : Lay) (T : FOp) (f : St D) : Supp L ((CW.dg L T).ap f) := by
  intro c s h; rw [CW.ap_dg, if_neg (by simp [h])]

lemma dg_fix {D : Type} {L : Lay} {f : St D} (h : Supp L f) : (CW.dg L 1).ap f = f := by
  funext c s
  rw [CW.ap_dg]
  split_ifs with h'
  · rfl
  · exact (h c s (by simpa using h')).symm

lemma k_of_B {T : Tab} {i j : Fin 4} {s : Fin 3} (r : Fin 3) (h : dom T.B s i j = false) :
    T.k i j s r = 0 := by simp [Tab.k, h]
lemma k_of_A {T : Tab} {i j : Fin 4} {r : Fin 3} (s : Fin 3) (h : dom T.A r i j = false) :
    T.k i j s r = 0 := by simp [Tab.k, h]

lemma supp_cw {D : Type} (M : Sq) (T : Tab) (f : St D) : Supp T.B ((cw M T).ap f) := by
  intro c s h; simp [CW.ap, cw, k_of_B _ h]

lemma cw_dg {D : Type} (M : Sq) (T : Tab) (f : St D) :
    (cw M T).ap ((CW.dg T.A 1).ap f) = (cw M T).ap f := by
  funext c s
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [CW.ap_dg]
  split_ifs with h
  · rfl
  · simp [cw, k_of_A s (Bool.eq_false_iff.2 h)]

section Conf
variable {D : Type} (R : RSys D) (M : Sq)

/-- Matching traces inside the regions of slot `s` of layer `L`. -/
def Cf (L : Lay) (s : Fin 3) (f : Cell D → Fib) : Prop :=
  ∀ c t, lnk L s c.2.1 c.2.2 t = true → M.tr t (f c) = M.tr (R.nbr c t).2 (f (R.nbr c t).1)

/-- Matching traces and vanishing on the boundary. -/
def Cf0 (L : Lay) (s : Fin 3) (f : Cell D → Fib) : Prop :=
  Cf R M L s f ∧ ∀ c t, dom L s c.2.1 c.2.2 = true → lnk L s c.2.1 c.2.2 t = false →
    M.tr t (f c) = 0

variable {R M}

lemma Cf.sum {L : Lay} {s : Fin 3} {f : Fin 3 → Cell D → Fib} (h : ∀ r, Cf R M L s (f r)) :
    Cf R M L s fun c => ∑ r, f r c := fun c t ht => by
  simp only [map_sum]; exact Finset.sum_congr rfl fun r _ => h r c t ht

lemma Cf0.sum {L : Lay} {s : Fin 3} {f : Fin 3 → Cell D → Fib} (h : ∀ r, Cf0 R M L s (f r)) :
    Cf0 R M L s fun c => ∑ r, f r c :=
  ⟨Cf.sum fun r => (h r).1, fun c t h1 h2 => by
    simp only [map_sum]; exact Finset.sum_eq_zero fun r _ => (h r).2 c t h1 h2⟩

lemma Cf.add {L : Lay} {s : Fin 3} {f g : Cell D → Fib} (h : Cf R M L s f) (h' : Cf R M L s g) :
    Cf R M L s fun c => f c + g c := fun c t ht => by simp only [map_add, h c t ht, h' c t ht]

/-- One entry applied to a family. -/
def ent (M : Sq) (T : Tab) (s r : Fin 3) (f : Cell D → Fib) (c : Cell D) : Fib :=
  cw M T c.2.1 c.2.2 s r (f c)

lemma k_eq {T : Tab} {i j i' j' : Fin 4} {s r : Fin 3} (hA : dom T.A r i j = dom T.A r i' j')
    (hB : dom T.B s i j = dom T.B s i' j') : T.k i j s r = T.k i' j' s r := by
  simp [Tab.k, hA, hB]

lemma lnk_symm : ∀ (L : Lay) (s : Fin 3) (i j t : Fin 4),
    lnk L s (loc i j t).2.1.1 (loc i j t).2.1.2 (loc i j t).2.2 = lnk L s i j t := by
  decide +kernel

/-- The trace operator of an entry. -/
def twop (M : Sq) (w : Option (Fin 3)) (i j t : Fin 4) : FOp :=
  match w with
  | none => 1
  | some X => tcut M X i j t

lemma tr_ent' (hM : M.Valid) (T : Tab) (s r : Fin 3) (f : Cell D → Fib) (c : Cell D) (t : Fin 4) :
    M.tr t (ent M T s r f c) = zs (T.k c.2.1 c.2.2 s r) (twop M (T.wt s r) c.2.1 c.2.2 t)
      (M.tr t (f c)) := by
  rw [ent, cw, zs_apply, zs_apply, map_smul]
  congr 1
  rcases T.wt s r with _ | X
  · rfl
  · exact tr_cut M hM X _ _ _ _

lemma twop_loc (w : Option (Fin 3)) (i j t : Fin 4) :
    twop M w (loc i j t).2.1.1 (loc i j t).2.1.2 (loc i j t).2.2 = twop M w i j t := by
  rcases w with _ | X
  · rfl
  · exact tcut_loc M X i j t

/-- Whether the entry can be nonzero on side `t`. -/
def live (w : Option (Fin 3)) (i j t : Fin 4) : Bool :=
  match w with
  | none => true
  | some X => nz X i j t

lemma twop_dead {w : Option (Fin 3)} {i j t : Fin 4} (h : live w i j t = false) :
    twop M w i j t = 0 := by
  rcases w with _ | X
  · simp [live] at h
  · exact tcut_zero M h

lemma okUp_live {A B : Lay} {s r : Fin 3} {w : Option (Fin 3)} {i j t : Fin 4}
    (h : okUp A B s r w i j t = true) (hl : live w i j t = true) (hB : lnk B s i j t = true) :
    lnk A r i j t = true := by
  rcases w with _ | X <;> simp_all [okUp, live]

lemma okDn_live {A B : Lay} {s r : Fin 3} {w : Option (Fin 3)} {i j t : Fin 4}
    (h : okDn A B s r w i j t = true) (hl : live w i j t = true) :
    lnk A r i j t = true → lnk B s i j t = true := by
  intro hA
  rcases w with _ | X <;> simp_all [okDn, live]

lemma ent_both (hM : M.Valid) (T : Tab) (s r : Fin 3) {f : Cell D → Fib} (hf : Cf R M T.A r f)
    (c : Cell D) (t : Fin 4) (hA : lnk T.A r c.2.1 c.2.2 t = true)
    (hB : lnk T.B s c.2.1 c.2.2 t = true) :
    M.tr t (ent M T s r f c) = M.tr (R.nbr c t).2 (ent M T s r f (R.nbr c t).1) := by
  rw [tr_ent' hM, tr_ent' hM, hf c t hA]
  obtain ⟨d, i, j⟩ := c
  rw [nbr_loc]
  have hA' := lnk_dom _ _ _ _ _ hA
  have hB' := lnk_dom _ _ _ _ _ hB
  simp only
  rw [twop_loc, k_eq (hA'.1.trans hA'.2.symm) (hB'.1.trans hB'.2.symm)]

lemma ent_dead (hM : M.Valid) (T : Tab) (s r : Fin 3) (f : Cell D → Fib) (c : Cell D) (t : Fin 4)
    (h : T.co s r = 0 ∨ live (T.wt s r) c.2.1 c.2.2 t = false) :
    M.tr t (ent M T s r f c) = 0 ∧ M.tr (R.nbr c t).2 (ent M T s r f (R.nbr c t).1) = 0 := by
  rw [tr_ent' hM, tr_ent' hM]
  obtain ⟨d, i, j⟩ := c
  rw [nbr_loc]
  simp only at h ⊢
  rw [twop_loc]
  rcases h with h | h
  · simp [Tab.k, h]
  · simp [twop_dead h]

lemma cf_ent (hM : M.Valid) {T : Tab} (hT : T.Ok okUp = true) (s r : Fin 3) {f : Cell D → Fib}
    (hf : Cf R M T.A r f) : Cf R M T.B s (ent M T s r f) := by
  intro c t ht
  by_cases h : T.co s r = 0 ∨ live (T.wt s r) c.2.1 c.2.2 t = false
  · rw [(ent_dead (R := R) hM T s r f c t h).1, (ent_dead (R := R) hM T s r f c t h).2]
  push Not at h
  exact ent_both hM T s r hf c t (okUp_live (Tab.ok hT h.1 _ _ _) (by simpa using h.2) ht) ht

lemma ent_zero (hM : M.Valid) (T : Tab) (s r : Fin 3) {f : Cell D → Fib} (hf : Cf0 R M T.A r f)
    (c : Cell D) (t : Fin 4) (h : lnk T.A r c.2.1 c.2.2 t = false) :
    M.tr t (ent M T s r f c) = 0 := by
  rw [tr_ent' hM]
  cases hd : dom T.A r c.2.1 c.2.2
  · simp [k_of_A s hd]
  · simp [hf.2 c t hd h]

lemma lnk_nbr (L : Lay) (s : Fin 3) (c : Cell D) (t : Fin 4) :
    lnk L s (R.nbr c t).1.2.1 (R.nbr c t).1.2.2 (R.nbr c t).2 = lnk L s c.2.1 c.2.2 t := by
  obtain ⟨d, i, j⟩ := c
  rw [nbr_loc]; exact lnk_symm L s i j t

lemma cf0_ent (hM : M.Valid) {T : Tab} (hT : T.Ok okDn = true) (s r : Fin 3) {f : Cell D → Fib}
    (hf : Cf0 R M T.A r f) : Cf0 R M T.B s (ent M T s r f) := by
  refine ⟨fun c t ht => ?_, fun c t _ ht => ?_⟩
  · by_cases h : T.co s r = 0 ∨ live (T.wt s r) c.2.1 c.2.2 t = false
    · rw [(ent_dead (R := R) hM T s r f c t h).1, (ent_dead (R := R) hM T s r f c t h).2]
    cases hA : lnk T.A r c.2.1 c.2.2 t
    · rw [ent_zero hM T s r hf c t hA, ent_zero hM T s r hf _ _ ((lnk_nbr _ _ c t).trans hA)]
    · exact ent_both hM T s r hf.1 c t hA ht
  · by_cases h : T.co s r = 0 ∨ live (T.wt s r) c.2.1 c.2.2 t = false
    · exact (ent_dead (R := R) hM T s r f c t h).1
    push Not at h
    refine ent_zero hM T s r hf c t (Bool.eq_false_iff.2 fun hA => ?_)
    have := (okDn_live (Tab.ok hT h.1 _ _ _) (by simpa using h.2)) hA
    simp [ht] at this

lemma cf_cw (hM : M.Valid) {T : Tab} (hT : T.Ok okUp = true) {f : St D}
    (hf : ∀ r, Cf R M T.A r fun c => f c r) (s : Fin 3) :
    Cf R M T.B s fun c => (cw M T).ap f c s :=
  Cf.sum (f := fun r => ent M T s r fun c => f c r) fun r => cf_ent hM hT s r (hf r)

lemma cf0_cw (hM : M.Valid) {T : Tab} (hT : T.Ok okDn = true) {f : St D}
    (hf : ∀ r, Cf0 R M T.A r fun c => f c r) (s : Fin 3) :
    Cf0 R M T.B s fun c => (cw M T).ap f c s :=
  Cf0.sum (f := fun r => ent M T s r fun c => f c r) fun r => cf0_ent hM hT s r (hf r)

end Conf

end GapLabelling.Arith.Dat
end
end
