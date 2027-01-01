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

public import GapLabelling.Arith.DatCell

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

open scoped InnerProductSpace

/-! ### Scalars in coordinate `0` -/

/-- `f ↦ incl 0 (φ f)`. -/
def toSc (φ : Fib →L[ℂ] ℂ) : FOp := (incl (0 : ℕ)).comp φ

@[simp] lemma toSc_apply (φ : Fib →L[ℂ] ℂ) (f : Fib) : toSc φ f = incl 0 (φ f) := rfl

/-- `f ↦ f 0 • v`. -/
def ofSc (v : Fib) : FOp := (evl (0 : ℕ) : Fib →L[ℂ] ℂ).smulRight v

@[simp] lemma ofSc_apply (v f : Fib) : ofSc v f = f 0 • v := rfl

/-- The kinds of patch operators. -/
inductive PK | p | r | h0 | h1 | av | ct
  deriving DecidableEq

/-- The block of a patch operator. -/
def PK.blk {C : Type} (P : Finset C) (L : LocOps C) : PK → Blk C
  | .p => L.p
  | .r => L.r
  | .h0 => L.h0
  | .h1 => L.h1
  | .av => fun _ y => toSc (L.avg y)
  | .ct => fun _ _ => toSc (((P.card : ℂ)⁻¹) • (evl (0 : ℕ) : Fib →L[ℂ] ℂ))

/-- Context for the semantics on one rotation system. -/
structure Ctx (D : Type) where
  M : Model
  L : LocFam M.sq
  R : RSys D

lemma up_A : ∀ n, (up n).A = n.castSucc := by decide
lemma up_B : ∀ n, (up n).B = n.succ := by decide
lemma dn_A : ∀ n, (dn n).A = n.succ := by decide
lemma dn_B : ∀ n, (dn n).B = n.castSucc := by decide

lemma cf0_glob {D : Type} {R : RSys D} {M : Sq} {s : Fin 3} {f : Cell D → Fib}
    (h : Cf R M 0 s f) : Cf0 R M 0 s f := ⟨h, fun c t h1 h2 => by simp_all⟩

lemma conf_congr {C : Type} {M : Sq} {nb : Nbr C} {P : Finset C} {f g : C → Fib}
    (h : ∀ c ∈ P, f c = g c) (hf : M.Conf nb P f) : M.Conf nb P g := fun c hc t ht => by
  rw [← h c hc, ← h _ ht]; exact hf c hc t ht

lemma ap_congr {C : Type} {P : Finset C} (B : Blk C) {f g : C → Fib}
    (h : ∀ c ∈ P, f c = g c) (x : C) : B.ap P f x = B.ap P g x :=
  Finset.sum_congr rfl fun c hc => by rw [h c hc]

lemma sum_incl {C : Type} (P : Finset C) (z : C → ℂ) :
    ∑ y ∈ P, (incl 0 (z y) : Fib) = incl 0 (∑ y ∈ P, z y) := (map_sum _ _ _).symm

namespace Ctx
variable {D : Type} [DecidableEq D] (K : Ctx D)

abbrev sq : Sq := K.M.sq
abbrev P (l s : Fin 3) (c : Cell D) : Finset (Cell D) := pat K.R l s c
abbrev lo (Q : Finset (Cell D)) : LocOps (Cell D) := K.L.ops K.R.nbr Q

/-- Action of a patch operator on level `l`. -/
def pop (k : PK) (l : Fin 3) (f : St D) : St D :=
  fun c s => (k.blk (K.P l s c) (K.lo (K.P l s c))).ap (K.P l s c) (fun y => f y s) c

def Act (l s : Fin 3) (c : Cell D) : Prop := act l s c.2.1 c.2.2 = true

lemma mem_self {l s : Fin 3} {c : Cell D} (h : Act l s c) : c ∈ K.P l s c :=
  (self_mem_pat _ _ _ _).2 h

lemma act_of_mem {l s : Fin 3} {c y : Cell D} (h : y ∈ K.P l s c) : Act l s y :=
  ((same_iff _ _ _ _ _).1 ((mem_pat _ _ _ _ _).1 h)).2.1

lemma act_of_mem' {l s : Fin 3} {c y : Cell D} (h : y ∈ K.P l s c) : Act l s c :=
  ((same_iff _ _ _ _ _).1 ((mem_pat _ _ _ _ _).1 h)).1

lemma exact {l s : Fin 3} {c : Cell D} (h : Act l s c) : K.sq.Exact K.R.nbr (K.P l s c) := by
  obtain ⟨k, d, e⟩ := exists_kind K.R h
  exact K.M.exact D K.R k d _ e

lemma valid {l s : Fin 3} {c : Cell D} (h : Act l s c) :
    (K.lo (K.P l s c)).Valid K.sq K.R.nbr (K.P l s c) :=
  K.L.valid _ _ ⟨c, K.mem_self h⟩ (K.exact h)

lemma pop_supp (k : PK) (l : Fin 3) (f : St D) : Supp l.succ (K.pop k l f) := by
  intro c s h
  simp [pop, Blk.ap, pat_empty K.R (l := l) (s := s) (c := c) (by simpa using h)]

lemma pop_on (k : PK) (l s : Fin 3) (f : St D) {c y : Cell D} (hy : y ∈ K.P l s c) :
    K.pop k l f y s = (k.blk (K.P l s c) (K.lo (K.P l s c))).ap (K.P l s c) (fun y => f y s) y := by
  simp only [pop, P, pat_eq K.R hy]

lemma ext_supp {l : Fin 3} {f g : St D} (hf : Supp l.succ f) (hg : Supp l.succ g)
    (h : ∀ c s, Act l s c → f c s = g c s) : f = g := by
  funext c s
  cases hc : act l s c.2.1 c.2.2
  · rw [hf c s hc, hg c s hc]
  · exact h c s hc

/-! #### Conformity on patches -/

lemma conf_of_cf {l s : Fin 3} {c : Cell D} {f : Cell D → Fib} (hf : Cf K.R K.sq l.succ s f) :
    K.sq.Conf K.R.nbr (K.P l s c) f := fun y hy t ht => by
  rw [show K.P l s c = K.P l s y from (pat_eq K.R hy).symm] at ht
  exact hf y t ((mem_pat_nbr _ _ _ _ _).1 ht)

lemma conf0_of_cf0 {l s : Fin 3} {c : Cell D} {f : Cell D → Fib}
    (hf : Cf0 K.R K.sq l.succ s f) : K.sq.Conf0 K.R.nbr (K.P l s c) f :=
  ⟨K.conf_of_cf hf.1, fun y hy t ht => by
    rw [show K.P l s c = K.P l s y from (pat_eq K.R hy).symm] at ht
    exact hf.2 y t (act_of_mem K hy) (Bool.eq_false_iff.2 fun e => ht ((mem_pat_nbr _ _ _ _ _).2 e))⟩

lemma cf_of_conf {l s : Fin 3} {f : Cell D → Fib}
    (hf : ∀ c, Act l s c → K.sq.Conf K.R.nbr (K.P l s c) f) : Cf K.R K.sq l.succ s f :=
  fun c t ht => by
    have h := (mem_pat_nbr K.R l s c t).2 ht
    exact hf c (act_of_mem' K h) c (K.mem_self (act_of_mem' K h)) t h

lemma cf0_of_conf0 {l s : Fin 3} {f : Cell D → Fib}
    (hf : ∀ c, Act l s c → K.sq.Conf0 K.R.nbr (K.P l s c) f) : Cf0 K.R K.sq l.succ s f :=
  ⟨K.cf_of_conf fun c h => (hf c h).1, fun c t h ht =>
    (hf c h).2 c (K.mem_self h) t fun e => by
      have := (mem_pat_nbr K.R l s c t).1 e; simp_all⟩

/-- Conforming states on a layer. -/
def Gd (L : Lay) (f : St D) : Prop := Supp L f ∧ ∀ s, Cf K.R K.sq L s fun c => f c s
def Gd0 (L : Lay) (f : St D) : Prop := Supp L f ∧ ∀ s, Cf0 K.R K.sq L s fun c => f c s

lemma gd_p (l : Fin 3) (f : St D) : K.Gd l.succ (K.pop .p l f) :=
  ⟨K.pop_supp _ _ _, fun s => K.cf_of_conf fun c h =>
    conf_congr (fun y hy => (K.pop_on .p l s f hy).symm) ((K.valid h).p_mem _)⟩

lemma gd_h0 (l : Fin 3) (f : St D) : K.Gd l.succ (K.pop .h0 l f) :=
  ⟨K.pop_supp _ _ _, fun s => K.cf_of_conf fun c h =>
    conf_congr (fun y hy => (K.pop_on .h0 l s f hy).symm) ((K.valid h).h0_mem _)⟩

lemma gd0_r (l : Fin 3) (f : St D) : K.Gd0 l.succ (K.pop .r l f) :=
  ⟨K.pop_supp _ _ _, fun s => K.cf0_of_conf0 fun c h =>
    ⟨conf_congr (fun y hy => (K.pop_on .r l s f hy).symm) ((K.valid h).r_mem _).1,
      fun y hy t ht => by dsimp only; rw [K.pop_on .r l s f hy]; exact ((K.valid h).r_mem _).2 y hy t ht⟩⟩

lemma p_fix {l : Fin 3} {f : St D} (hf : K.Gd l.succ f) : K.pop .p l f = f :=
  ext_supp (K.pop_supp _ _ _) hf.1 fun c s h =>
    (K.valid h).p_fix _ (K.conf_of_cf (hf.2 s)) c (K.mem_self h)

lemma r_fix {l : Fin 3} {f : St D} (hf : K.Gd0 l.succ f) : K.pop .r l f = f :=
  ext_supp (K.pop_supp _ _ _) hf.1 fun c s h =>
    (K.valid h).r_fix _ (K.conf0_of_cf0 (hf.2 s)) c (K.mem_self h)

end Ctx


/-! ### Rows for an abstract family of projections -/

/-- A family of projections compatible with the upward maps `A` and downward maps `B`. -/
structure Row {D : Type} (S : Lay → St D → St D) (A B : Fin 3 → CW) : Prop where
  supp : ∀ L f, Supp L (S L f)
  idem : ∀ L f, S L (S L f) = S L f
  up : ∀ n f, S n.succ ((A n).ap (S n.castSucc f)) = (A n).ap (S n.castSucc f)
  dn : ∀ n f, S n.castSucc ((B n).ap (S n.succ f)) = (B n).ap (S n.succ f)
  rk : (B 0).mul (A 0) = CW.dg 0 1
  r0 : ((A 0).mul (B 0)).add ((B 1).mul (A 1)) = CW.dg 1 1
  r1 : ((A 1).mul (B 1)).add ((B 2).mul (A 2)) = CW.dg 2 1
  r2 : (A 2).mul (B 2) = CW.dg 3 1

namespace Row
variable {D : Type} {S : Lay → St D → St D} {A B : Fin 3 → CW} (h : Row S A B)
include h

lemma rowk (f : St D) : (B 0).ap (S (Fin.succ 0) ((A 0).ap (S (Fin.castSucc 0) f))) =
    S (Fin.castSucc 0) f := by
  rw [h.up, ← CW.ap_mul, h.rk]; exact dg_fix (h.supp _ f)

lemma rowm (n : Fin 2) (hr : ((A n.castSucc).mul (B n.castSucc)).add ((B n.succ).mul (A n.succ)) =
    CW.dg n.castSucc.succ 1) (f : St D) :
    (A n.castSucc).ap (S n.castSucc.castSucc ((B n.castSucc).ap (S n.castSucc.succ f))) +
      (B n.succ).ap (S n.succ.succ ((A n.succ).ap (S n.castSucc.succ f))) =
      S n.castSucc.succ f := by
  have e := h.up n.succ f
  rw [← Fin.succ_castSucc] at e
  rw [h.dn, e, ← CW.ap_mul, ← CW.ap_mul, ← CW.ap_add, hr, dg_fix (h.supp _ f)]

lemma row2 (f : St D) : (A 2).ap (S (Fin.castSucc 2) ((B 2).ap (S (Fin.succ 2) f))) =
    S (Fin.succ 2) f := by
  rw [h.dn, ← CW.ap_mul, h.r2]; exact dg_fix (h.supp _ f)

lemma rowsq (n : Fin 2) (hs : (A n.succ).mul (A n.castSucc) = fun _ _ _ _ => 0) (f : St D) :
    (A n.succ).ap (S n.castSucc.succ ((A n.castSucc).ap (S n.castSucc.castSucc f))) = 0 := by
  rw [h.up, ← CW.ap_mul, hs, CW.ap_zero]

lemma rowsq' (n : Fin 2) (hs : (B n.castSucc).mul (B n.succ) = fun _ _ _ _ => 0) (f : St D) :
    (B n.castSucc).ap (S n.succ.castSucc ((B n.succ).ap (S n.succ.succ f))) = 0 := by
  rw [h.dn, ← CW.ap_mul, hs, CW.ap_zero]

end Row

lemma supp_add {D : Type} {L : Lay} {f g : St D} (hf : Supp L f) (hg : Supp L g) :
    Supp L (f + g) := fun c s h => by simp [hf c s h, hg c s h]

lemma dg_dg {D : Type} (L : Lay) (T T' : FOp) (f : St D) :
    (CW.dg L T).ap ((CW.dg L T').ap f) = (CW.dg L (T * T')).ap f := by
  funext c s; simp only [CW.ap_dg]; split_ifs <;> rfl

lemma dg_fix' {D : Type} (L : Lay) (T : FOp) (f : St D) :
    (CW.dg L 1).ap ((CW.dg L T).ap f) = (CW.dg L T).ap f := dg_fix (supp_dg L T f)

lemma dg_pre {D : Type} {L : Lay} (T : FOp) {f : St D} (hf : Supp L f) (c : Cell D) (s : Fin 3) :
    (CW.dg L T).ap f c s = T (f c s) := by
  rw [CW.ap_dg]; split_ifs with h
  · rfl
  · rw [hf c s (Bool.eq_false_iff.2 h), map_zero]

lemma dg_comm_gen {D : Type} (A B : Lay) (k : Fin 4 → Fin 4 → Fin 3 → Fin 3 → ℤ)
    (hA : ∀ i j s r, dom A r i j = false → k i j s r = 0)
    (hB : ∀ i j s r, dom B s i j = false → k i j s r = 0) (T : FOp) (f : St D) :
    (CW.dg B T).ap (CW.ap (fun i j s r => zs (k i j s r) 1) f) =
      CW.ap (fun i j s r => zs (k i j s r) 1) ((CW.dg A T).ap f) := by
  funext c s
  rw [CW.ap_dg]
  change _ = ∑ r, zs (k c.2.1 c.2.2 s r) 1 ((CW.dg A T).ap f c r)
  simp only [CW.ap_dg, zs_apply]
  split_ifs with h
  · change T (∑ r, zs (k c.2.1 c.2.2 s r) 1 (f c r)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs with h'
    · simp
    · simp [hA _ _ s r (Bool.eq_false_iff.2 h')]
  · refine (Finset.sum_eq_zero fun r _ => ?_).symm
    simp [hB _ _ s r (Bool.eq_false_iff.2 h)]

lemma dg_comm {D : Type} (M : Sq) (n : Fin 3) (T : FOp) (f : St D) :
    (CW.dg n.succ T).ap ((cw M (up n)).ap f) = (cw M (up n)).ap ((CW.dg n.castSucc T).ap f) := by
  rw [show cw M (up n) = fun i j s r => zs ((up n).k i j s r) 1 from
    funext fun i => funext fun j => funext fun s => funext fun r => cw_up M n i j s r]
  exact dg_comm_gen _ _ _ (fun i j s r h => k_of_A s (by rwa [up_A]))
    (fun i j s r h => k_of_B r (by rwa [up_B])) T f

lemma dg_comm' {D : Type} (M : Sq) (n : Fin 3) (T : FOp) (f : St D) :
    (CW.dg n.castSucc T).ap ((cw M (up n).tp).ap f) =
      (cw M (up n).tp).ap ((CW.dg n.succ T).ap f) := by
  rw [cw_tp, show (cw M (up n)).tp = fun i j s r => zs ((up n).k i j r s) 1 from
    funext fun i => funext fun j => funext fun s => funext fun r => cw_up M n i j r s]
  exact dg_comm_gen _ _ (fun i j s r => (up n).k i j r s)
    (fun i j s r h => k_of_B s (by rwa [up_B])) (fun i j s r h => k_of_A r (by rwa [up_A])) T f

abbrev UA (M : Sq) (n : Fin 3) : CW := cw M (up n)
abbrev DA (M : Sq) (n : Fin 3) : CW := cw M (dn n)
/-- Homological: the map going up (towards higher layers) is the transposed homotopy. -/
abbrev UB (M : Sq) (n : Fin 3) : CW := cw M (dn n).tp
abbrev DB (M : Sq) (n : Fin 3) : CW := cw M (up n).tp

lemma rowA {D : Type} {M : Sq} (hM : M.Valid) {S : Lay → St D → St D}
    (supp : ∀ L f, Supp L (S L f)) (idem : ∀ L f, S L (S L f) = S L f)
    (u : ∀ n f, S n.succ ((UA M n).ap (S n.castSucc f)) = (UA M n).ap (S n.castSucc f))
    (d : ∀ n f, S n.castSucc ((DA M n).ap (S n.succ f)) = (DA M n).ap (S n.succ f)) :
    Row S (UA M) (DA M) :=
  ⟨supp, idem, u, d, row_k M hM, row_0 M hM, row_1 M hM, row_2 M hM⟩

lemma rowB {D : Type} {M : Sq} (hM : M.Valid) {S : Lay → St D → St D}
    (supp : ∀ L f, Supp L (S L f)) (idem : ∀ L f, S L (S L f) = S L f)
    (u : ∀ n f, S n.succ ((UB M n).ap (S n.castSucc f)) = (UB M n).ap (S n.castSucc f))
    (d : ∀ n f, S n.castSucc ((DB M n).ap (S n.succ f)) = (DB M n).ap (S n.succ f)) :
    Row S (UB M) (DB M) where
  supp := supp
  idem := idem
  up := u
  dn := d
  rk := by rw [UB, DB, ← tp_DU, row_k M hM, CW.tp_dg]
  r0 := by rw [UB, DB, UB, DB, ← tp_DU, ← tp_UD, ← CW.tp_add, ← CW.tp_dg 1,
    ← row_0 M hM]
  r1 := by rw [UB, DB, UB, DB, ← tp_DU, ← tp_UD, ← CW.tp_add, ← CW.tp_dg 2,
    ← row_1 M hM]
  r2 := by rw [UB, DB, ← tp_UD, row_2 M hM, CW.tp_dg]

lemma row1' {D : Type} {M : Sq} (hM : M.Valid) : Row (fun L => (CW.dg L 1).ap (D := D)) (UA M) (DA M) :=
  rowA hM (fun L f => supp_dg L 1 f) (fun L f => dg_fix' L 1 f)
    (fun n f => dg_fix (up_B n ▸ supp_cw M (up n) _))
    (fun n f => dg_fix (dn_B n ▸ supp_cw M (dn n) _))


namespace Ctx
variable {D : Type} [DecidableEq D] (K : Ctx D)

lemma gd_up (n : Fin 3) {f : St D} (hf : K.Gd n.castSucc f) : K.Gd n.succ ((UA K.sq n).ap f) := by
  rw [← up_A n] at hf; rw [← up_B n]
  exact ⟨supp_cw _ _ _, cf_cw K.M.valid (up_ok n) hf.2⟩

lemma gd_dn (n : Fin 3) {f : St D} (hf : K.Gd n.succ f) : K.Gd n.castSucc ((DA K.sq n).ap f) := by
  rw [← dn_A n] at hf; rw [← dn_B n]
  exact ⟨supp_cw _ _ _, cf_cw K.M.valid (dn_ok n) hf.2⟩

lemma gd0_up (n : Fin 3) {f : St D} (hf : K.Gd0 n.castSucc f) :
    K.Gd0 n.succ ((UB K.sq n).ap f) := by
  rw [← dn_B n] at hf; rw [← dn_A n]
  exact ⟨supp_cw K.sq (dn n).tp f, cf0_cw K.M.valid (dn_ok' n) hf.2⟩

lemma gd0_dn (n : Fin 3) {f : St D} (hf : K.Gd0 n.succ f) :
    K.Gd0 n.castSucc ((DB K.sq n).ap f) := by
  rw [← up_B n] at hf; rw [← up_A n]
  exact ⟨supp_cw K.sq (up n).tp f, cf0_cw K.M.valid (up_ok' n) hf.2⟩

/-- The projection onto global functions. -/
def q (f : St D) : St D := (DA K.sq 0).ap (K.pop .p 0 ((UA K.sq 0).ap f))

lemma gd_q (f : St D) : K.Gd 0 (K.q f) := K.gd_dn 0 (K.gd_p 0 _)

lemma q_fix {f : St D} (hf : K.Gd 0 f) : K.q f = f := by
  have : K.pop .p 0 ((UA K.sq 0).ap f) = (UA K.sq 0).ap f := K.p_fix (K.gd_up 0 hf)
  rw [q, this, ← CW.ap_mul, DA, UA, row_k _ K.M.valid, dg_fix hf.1]

lemma gd_gd0 {f : St D} (hf : K.Gd0 0 f) : K.Gd 0 f := ⟨hf.1, fun s => (hf.2 s).1⟩
lemma gd0_gd {f : St D} (hf : K.Gd 0 f) : K.Gd0 0 f := ⟨hf.1, fun s => cf0_glob (hf.2 s)⟩

/-- Projections of the layers in degree `0`. -/
def S0 : Lay → St D → St D := Fin.cases K.q (K.pop .p)
/-- Projections of the layers for the homological row. -/
def S2 : Lay → St D → St D := Fin.cases K.q (K.pop .r)

@[simp] lemma S0_zero : K.S0 0 = K.q := rfl
@[simp] lemma S0_succ (l : Fin 3) : K.S0 l.succ = K.pop .p l := rfl
@[simp] lemma S2_zero : K.S2 0 = K.q := rfl
@[simp] lemma S2_succ (l : Fin 3) : K.S2 l.succ = K.pop .r l := rfl

lemma gd_S0 (L : Lay) (f : St D) : K.Gd L (K.S0 L f) := by
  induction L using Fin.cases
  · exact K.gd_q f
  · exact K.gd_p _ f

lemma S0_fix {L : Lay} {f : St D} (hf : K.Gd L f) : K.S0 L f = f := by
  induction L using Fin.cases
  · exact K.q_fix hf
  · exact K.p_fix hf

lemma gd0_S2 (L : Lay) (f : St D) : K.Gd0 L (K.S2 L f) := by
  induction L using Fin.cases
  · exact K.gd0_gd (K.gd_q f)
  · exact K.gd0_r _ f

lemma S2_fix {L : Lay} {f : St D} (hf : K.Gd0 L f) : K.S2 L f = f := by
  induction L using Fin.cases
  · exact K.q_fix (K.gd_gd0 hf)
  · exact K.r_fix hf

lemma row0' : Row K.S0 (UA K.sq) (DA K.sq) :=
  rowA K.M.valid (fun L f => (K.gd_S0 L f).1) (fun L f => K.S0_fix (K.gd_S0 L f))
    (fun n f => K.S0_fix (K.gd_up n (K.gd_S0 _ f))) (fun n f => K.S0_fix (K.gd_dn n (K.gd_S0 _ f)))

lemma row2' : Row K.S2 (UB K.sq) (DB K.sq) :=
  rowB K.M.valid (fun L f => (K.gd0_S2 L f).1) (fun L f => K.S2_fix (K.gd0_S2 L f))
    (fun n f => K.S2_fix (K.gd0_up n (K.gd0_S2 _ f)))
    (fun n f => K.S2_fix (K.gd0_dn n (K.gd0_S2 _ f)))

end Ctx


/-- `∇* J`. -/
def gj (M : Sq) : FOp := star M.grad * M.J

lemma gj_apply (M : Sq) (w : Fib) : gj M w = ContinuousLinearMap.adjoint M.grad (M.J w) := rfl

namespace Ctx
variable {D : Type} [DecidableEq D] (K : Ctx D)

def d0 (l : Fin 3) (f : St D) : St D := (CW.dg l.succ K.sq.grad).ap (K.pop .p l f)
def d1 (l : Fin 3) (f : St D) : St D := K.pop .r l ((CW.dg l.succ (gj K.sq)).ap f)
def hh0 (l : Fin 3) (f : St D) : St D := K.pop .h0 l ((CW.dg l.succ 1).ap f)
def inc (l : Fin 3) (f : St D) : St D := (CW.dg l.succ (ofSc K.sq.one)).ap (K.pop .ct l f)
def pr (l : Fin 3) (f : St D) : St D := K.pop .av l (K.pop .p l f)

/-- The value of the average on the patch of `c`. -/
def av (l s : Fin 3) (f : St D) (c : Cell D) : ℂ :=
  ∑ y ∈ K.P l s c, (K.lo (K.P l s c)).avg y (f y s)

def ct (l s : Fin 3) (f : St D) (c : Cell D) : ℂ :=
  ∑ y ∈ K.P l s c, ((K.P l s c).card : ℂ)⁻¹ * f y s 0

lemma pop_av (l s : Fin 3) (f : St D) {c : Cell D} (h : Act l s c) :
    K.pop .av l f c s = incl 0 (K.av l s f c) := by
  rw [av, ← sum_incl]; rfl

lemma pop_ct (l s : Fin 3) (f : St D) {c : Cell D} (h : Act l s c) :
    K.pop .ct l f c s = incl 0 (K.ct l s f c) := by
  rw [ct, ← sum_incl]; rfl

lemma pop_congr (k : PK) {l s : Fin 3} {f g : St D} {c : Cell D}
    (h : ∀ y ∈ K.P l s c, f y s = g y s) : K.pop k l f c s = K.pop k l g c s :=
  ap_congr _ h c

lemma pop_congr' (k : PK) (l : Fin 3) {f g : St D}
    (h : ∀ c s, Act l s c → f c s = g c s) : K.pop k l f = K.pop k l g := by
  funext c s; exact K.pop_congr k fun y hy => h y s (act_of_mem K hy)

lemma ct_const {l s : Fin 3} {f : St D} {c : Cell D} (h : Act l s c) (z : ℂ)
    (hf : ∀ y ∈ K.P l s c, f y s 0 = z) : K.ct l s f c = z := by
  have hc : ((K.P l s c).card : ℂ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.2 ⟨c, K.mem_self h⟩).ne'
  rw [ct, Finset.sum_congr rfl fun y hy => by rw [hf y hy], Finset.sum_const, nsmul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hc, one_mul]

lemma ct_fix {l : Fin 3} {f : St D} (hs : Supp l.succ f)
    (hf : ∀ c s, Act l s c → ∃ z : ℂ, ∀ y ∈ K.P l s c, f y s 0 = z ∧ f c s = incl 0 z) :
    K.pop .ct l f = f :=
  ext_supp (K.pop_supp _ _ _) hs fun c s h => by
    obtain ⟨z, hz⟩ := hf c s h
    rw [K.pop_ct l s f h, K.ct_const h z fun y hy => (hz y hy).1, (hz c (K.mem_self h)).2]

lemma ct_idem (l : Fin 3) (f : St D) : K.pop .ct l (K.pop .ct l f) = K.pop .ct l f :=
  K.ct_fix (K.pop_supp _ _ _) fun c s h => ⟨K.ct l s f c, fun y hy => by
    have : K.pop .ct l f y s = incl 0 (K.ct l s f c) := by
      rw [K.pop_on .ct l s f hy, ← K.pop_ct l s f h]; rfl
    rw [this, K.pop_ct l s f h]; simp⟩

lemma ct_av (l : Fin 3) (f : St D) : K.pop .ct l (K.pop .av l f) = K.pop .av l f :=
  K.ct_fix (K.pop_supp _ _ _) fun c s h => ⟨K.av l s f c, fun y hy => by
    have : K.pop .av l f y s = incl 0 (K.av l s f c) := by
      rw [K.pop_on .av l s f hy, ← K.pop_av l s f h]; rfl
    rw [this, K.pop_av l s f h]; simp⟩

lemma ct_on {l s : Fin 3} (f : St D) {c y : Cell D} (hy : y ∈ K.P l s c) :
    K.pop .ct l f y s = incl 0 (K.ct l s f c) := by
  rw [K.pop_on .ct l s f hy, ← K.pop_ct l s f (act_of_mem' K hy)]; rfl

lemma inc_on {l s : Fin 3} (f : St D) {c y : Cell D} (hy : y ∈ K.P l s c) :
    K.inc l f y s = K.ct l s f c • K.sq.one := by
  rw [inc, dg_pre _ (K.pop_supp _ _ _), K.ct_on f hy]; simp

lemma gd_inc (l : Fin 3) (f : St D) : K.Gd l.succ (K.inc l f) :=
  ⟨supp_dg _ _ _, fun s => K.cf_of_conf fun c _ y hy t ht => by
    rw [K.inc_on f hy, K.inc_on f ht, map_smul, map_smul, K.M.valid.tr_one t]⟩

lemma col_c (l : Fin 3) (f : St D) : K.pr l (K.inc l f) = K.pop .ct l f := by
  rw [pr, K.p_fix (K.gd_inc l f)]
  refine ext_supp (K.pop_supp _ _ _) (K.pop_supp _ _ _) fun c s h => ?_
  rw [K.pop_av l s _ h, K.pop_ct l s _ h, av,
    Finset.sum_congr rfl fun y hy => by rw [K.inc_on f hy, map_smul], ← Finset.smul_sum,
    (K.valid h).avg_one, smul_eq_mul, mul_one]

lemma inc_d (l : Fin 3) (f : St D) : K.d0 l (K.inc l f) = 0 := by
  rw [d0, K.p_fix (K.gd_inc l f)]
  refine ext_supp (supp_dg _ _ _) (fun _ _ _ => rfl) fun c s h => ?_
  rw [dg_pre _ (K.gd_inc l f).1, K.inc_on f (K.mem_self h), map_smul, K.M.valid.grad_one,
    smul_zero]; rfl

lemma hh0_eq (l : Fin 3) (f : St D) : K.hh0 l f = K.pop .h0 l f :=
  K.pop_congr' _ _ fun c s h => by rw [CW.ap_dg, if_pos (show dom l.succ s _ _ = true from h)]; rfl

lemma col0 (l : Fin 3) (f : St D) : K.inc l (K.pr l f) + K.hh0 l (K.d0 l f) = K.pop .p l f := by
  rw [inc, pr, show K.pop .ct l (K.pop .av l (K.pop .p l f)) = _ from K.ct_av l _, hh0_eq]
  refine ext_supp (supp_add (supp_dg _ _ _) (K.pop_supp _ _ _)) (K.pop_supp _ _ _)
    fun c s h => ?_
  have hg := K.gd_p l f
  have := (K.valid h).col0 _ (K.conf_of_cf (c := c) (hg.2 s)) c (K.mem_self h)
  simp only [Pi.add_apply]
  rw [dg_pre _ (K.pop_supp _ _ _), K.pop_av l s _ h, ofSc_apply, incl_apply_self,
    K.pop_congr .h0 (c := c) (s := s) (f := K.d0 l f) (g := fun y s => K.sq.grad (K.pop .p l f y s))
      fun y _ => dg_pre _ hg.1 y s]
  exact this

lemma d1_on {l s : Fin 3} (f : St D) {c y : Cell D} (hy : y ∈ K.P l s c) :
    K.d1 l f y s = (K.lo (K.P l s c)).d1 K.sq (K.P l s c) (fun y => f y s) y := by
  refine (K.pop_on .r l s _ hy).trans (ap_congr _ (fun z hz => ?_) y)
  rw [CW.ap_dg, if_pos (show dom l.succ s _ _ = true from act_of_mem K hz)]; rfl

lemma col1 (l : Fin 3) (f : St D) :
    K.d0 l (K.hh0 l f) + K.pop .h1 l (K.d1 l f) = (CW.dg l.succ 1).ap f := by
  rw [d0, hh0_eq, K.p_fix (K.gd_h0 l f)]
  refine ext_supp (supp_add (supp_dg _ _ _) (K.pop_supp _ _ _)) (supp_dg _ _ _)
    fun c s h => ?_
  simp only [Pi.add_apply]
  rw [dg_pre _ (K.pop_supp _ _ _), K.pop_congr .h1 (g := fun y s =>
    (K.lo (K.P l s c)).d1 K.sq (K.P l s c) (fun y => f y s) y) fun y hy => K.d1_on f hy,
    CW.ap_dg, if_pos (show dom l.succ s _ _ = true from h)]
  exact (K.valid h).col1 _ c (K.mem_self h)

lemma h1_r (l : Fin 3) (f : St D) : K.pop .h1 l (K.pop .r l f) = K.pop .h1 l f :=
  ext_supp (K.pop_supp _ _ _) (K.pop_supp _ _ _) fun c s h => by
    rw [K.pop_congr .h1 (g := fun y s => (K.lo (K.P l s c)).r.ap (K.P l s c) (fun y => f y s) y)
      fun y hy => K.pop_on .r l s f hy]
    exact (K.valid h).h1_r _ c (K.mem_self h)

lemma col2 (l : Fin 3) (f : St D) : K.d1 l (K.pop .h1 l f) = K.pop .r l f :=
  ext_supp (K.pop_supp _ _ _) (K.pop_supp _ _ _) fun c s h => by
    rw [K.d1_on _ (K.mem_self h), ← (K.valid h).col2 _ (K.conf0_of_cf0 (c := c) ((K.gd0_r l f).2 s))
      c (K.mem_self h)]
    refine ap_congr _ (fun y hy => ?_) c
    have e : K.pop .h1 l f y s = (K.lo (K.P l s c)).h1.ap (K.P l s c) (fun c => K.pop .r l f c s) y := by
      rw [← K.h1_r l f, K.pop_on .h1 l s _ hy]; rfl
    simp only [e]

end Ctx


lemma nest_up : ∀ (n : Fin 2) (s r : Fin 3), (up n.succ).co s r ≠ 0 →
    (n = 0 ∧ has 1 s r = true) ∨ (n = 1 ∧ s = 0) := by decide +kernel

lemma up_succ_A : ∀ n : Fin 2, (up n.succ).A = n.castSucc.succ := by decide
lemma up_succ_B : ∀ n : Fin 2, (up n.succ).B = n.succ.succ := by decide

namespace Ctx
variable {D : Type} [DecidableEq D] (K : Ctx D)

lemma nest {n : Fin 2} {s r : Fin 3} (hc : (up n.succ).co s r ≠ 0) {c y : Cell D}
    (hy : y ∈ K.P n.succ s c) : y ∈ K.P n.castSucc r c := by
  rcases nest_up n s r hc with ⟨rfl, h⟩ | ⟨rfl, rfl⟩
  · exact pat_nest K.R h hy
  · exact pat_nest2 K.R r hy

lemma up_apply (n : Fin 3) (f : St D) (c : Cell D) (s : Fin 3) :
    (UA K.sq n).ap f c s = ∑ r, ((up n).k c.2.1 c.2.2 s r : ℂ) • f c r := by
  simp only [CW.ap, cw_up, zs_apply]; rfl

lemma b_fix (n : Fin 2) (f : St D) :
    K.pop .ct n.succ ((UA K.sq n.succ).ap (K.pop .ct n.castSucc f)) =
      (UA K.sq n.succ).ap (K.pop .ct n.castSucc f) := by
  have hs : Supp n.succ.succ ((UA K.sq n.succ).ap (K.pop .ct n.castSucc f)) :=
    up_succ_B n ▸ supp_cw K.sq (up n.succ) _
  refine K.ct_fix hs fun c s h => ⟨∑ r, ((up n.succ).k c.2.1 c.2.2 s r : ℂ) *
    K.ct n.castSucc r f c, fun y hy => ?_⟩
  have key : ∀ y ∈ K.P n.succ s c, (UA K.sq n.succ).ap (K.pop .ct n.castSucc f) y s =
      incl 0 (∑ r, ((up n.succ).k c.2.1 c.2.2 s r : ℂ) * K.ct n.castSucc r f c) := by
    intro y hy
    rw [up_apply, ← sum_incl]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hc : (up n.succ).co s r = 0
    · simp [Tab.k, hc]
    have e : ∀ z ∈ K.P n.succ s c, (up n.succ).k z.2.1 z.2.2 s r = (up n.succ).co s r := by
      intro z hz
      have a1 : act n.succ s z.2.1 z.2.2 = true := act_of_mem K hz
      have a2 : act n.castSucc r z.2.1 z.2.2 = true := act_of_mem K (K.nest hc hz)
      simp [Tab.k, up_succ_A, up_succ_B, a1, a2]
    rw [e y hy, e c (K.mem_self h), K.ct_on f (K.nest hc hy), ← smul_eq_mul, map_smul]
  rw [key y hy, key c (K.mem_self h)]; exact ⟨incl_apply_self _ _, rfl⟩

lemma inc_comm (n : Fin 2) (f : St D) :
    (UA K.sq n.succ).ap (K.pop .p n.castSucc (K.inc n.castSucc f)) =
      K.inc n.succ ((UA K.sq n.succ).ap (K.pop .ct n.castSucc f)) := by
  rw [K.p_fix (K.gd_inc _ f), inc, inc, K.b_fix]
  exact (dg_comm K.sq n.succ _ _).symm

/-- `a = ∇ q`. -/
def a (f : St D) : St D := (CW.dg 0 K.sq.grad).ap (K.q f)

lemma comm0 (n : Fin 3) (f : St D) :
    (CW.dg n.succ K.sq.grad).ap (K.S0 n.succ ((UA K.sq n).ap (K.S0 n.castSucc f))) =
      (UA K.sq n).ap ((CW.dg n.castSucc 1).ap ((CW.dg n.castSucc K.sq.grad).ap
        (K.S0 n.castSucc f))) := by
  rw [K.row0'.up, dg_fix', dg_comm]

/-- `J* ∇`. -/
def jg : FOp := star K.sq.J * K.sq.grad

lemma comm2 (n : Fin 3) (f : St D) :
    (DB K.sq n).ap ((CW.dg n.succ K.jg).ap (K.S2 n.succ f)) =
      (CW.dg n.castSucc K.jg).ap (K.S2 n.castSucc ((DB K.sq n).ap (K.S2 n.succ f))) := by
  rw [K.row2'.dn, dg_comm']

end Ctx


lemma dn0_co : ∀ X, (dn 0).co 0 X = 1 ∧ (dn 0).wt 0 X = some X := by decide

lemma inner_gj (M : Sq) (g w : Fib) : ⟪g, gj M w⟫_ℂ = ⟪M.grad g, M.J w⟫_ℂ :=
  inner_star_right M.grad g (M.J w)

lemma d1_d0 {C : Type} [DecidableEq C] {M : Sq} {nb : Nbr C} {Q : Finset C} {V : LocOps C}
    (hV : V.Valid M nb Q) (hE : M.Exact nb Q) {f : C → Fib} (hf : M.Conf nb Q f) {c : C}
    (hc : c ∈ Q) : V.d1 M Q (fun y => M.grad (f y)) c = 0 := by
  set v := V.d1 M Q (fun y => M.grad (f y)) c with hv
  have hz := hE.green f _ hf (hV.r_mem fun y => if y = c then v else 0)
  rw [← inner_self_eq_zero (𝕜 := ℂ), ← hz, Sq.wedge]
  have e : ⟪v, v⟫_ℂ = ∑ y ∈ Q, ⟪v, V.r c y (gj M (M.grad (f y)))⟫_ℂ := by
    rw [← inner_sum]; rfl
  rw [e]
  refine Finset.sum_congr rfl fun y _ => ?_
  have e2 : V.r.ap Q (fun y => if y = c then v else 0) y = V.r y c v := by
    rw [Blk.ap, Finset.sum_eq_single_of_mem c hc fun z _ hz => by simp [hz]]; simp
  simp only [e2]
  rw [← hV.r_star c y, ← inner_gj, inner_star_left]

namespace Ctx
variable {D : Type} [DecidableEq D] (K : Ctx D)

lemma d_sq (l : Fin 3) (f : St D) : K.d1 l (K.d0 l f) = 0 := by
  refine ext_supp (K.pop_supp _ _ _) (fun _ _ _ => rfl) fun c s h => ?_
  rw [K.d1_on _ (K.mem_self h)]
  refine (ap_congr _ (g := fun y => gj K.sq (K.sq.grad (K.pop .p l f y s)))
    (fun y _ => ?_) c).trans (d1_d0 (K.valid h) (K.exact h)
      (K.conf_of_cf (c := c) ((K.gd_p l f).2 s)) (K.mem_self h))
  have : K.d0 l f y s = K.sq.grad (K.pop .p l f y s) := dg_pre _ (K.pop_supp _ _ _) y s
  simp only [this]; rfl

/-- The part of `q f` coming from family `X`. -/
def qx (X : Fin 3) (f : St D) : Cell D → Fib :=
  ent K.sq (dn 0) 0 X fun y => K.pop .p 0 ((UA K.sq 0).ap f) y X

lemma q_eq (f : St D) (c : Cell D) : K.q f c 0 = ∑ X, K.qx X f c := rfl

lemma qx_eq (X : Fin 3) (f : St D) (c : Cell D) :
    K.qx X f c = cut K.sq X c.2.1 c.2.2 (K.pop .p 0 ((UA K.sq 0).ap f) c X) := by
  have e1 : (dn 0).A = 1 := rfl
  have e2 : (dn 0).B = 0 := rfl
  simp only [qx, ent, cw, Tab.k, (dn0_co X).1, (dn0_co X).2, e1, e2, wop]
  cases h : act 0 X c.2.1 c.2.2
  · rw [K.pop_supp .p 0 _ c X h]; simp [show dom 1 X c.2.1 c.2.2 = false from h]
  · simp [show dom 1 X c.2.1 c.2.2 = true from h]

lemma nz_lnk : ∀ (X : Fin 3) (i j t : Fin 4), nz X i j t = true → adj 0 X i j t = true := by
  decide +kernel

lemma qx_conf0 (X : Fin 3) (f : St D) (c : Cell D) :
    K.sq.Conf0 K.R.nbr (K.P 0 X c) (K.qx X f) := by
  have hc := K.conf_of_cf (l := 0) (c := c) ((K.gd_p 0 ((UA K.sq 0).ap f)).2 X)
  refine ⟨fun y hy t ht => ?_, fun y hy t ht => ?_⟩
  · rw [qx_eq, qx_eq, tr_cut _ K.M.valid, tr_cut _ K.M.valid, hc y hy t ht]
    obtain ⟨d, i, j⟩ := y
    rw [nbr_loc]; simp only [tcut_loc]
  · rw [qx_eq, tr_cut _ K.M.valid]
    have : nz X y.2.1 y.2.2 t = false := Bool.eq_false_iff.2 fun e => ht (by
      rw [show K.P 0 X c = K.P 0 X y from (pat_eq K.R hy).symm]
      exact (mem_pat_nbr _ _ _ _ _).2 (nz_lnk X _ _ _ e))
    simp [tcut_zero _ this]

/-- `f` vanishes off the square `c`. -/
def At (c : Cell D) (f : St D) : Prop := ∀ y, y ≠ c → ∀ s, f y s = 0

lemma pop_at (k : PK) (l s : Fin 3) {c y : Cell D} {f : St D} (hf : At c f)
    (hy : y ∉ K.P l s c) : K.pop k l f y s = 0 := by
  refine Finset.sum_eq_zero fun z hz => ?_
  have : z ≠ c := by
    rintro rfl
    exact hy (by rw [show K.P l s z = K.P l s y from pat_eq K.R hz]; exact K.mem_self (act_of_mem' K hz))
  simp [hf z this s]

lemma up0_at {c : Cell D} {f : St D} (hf : At c f) : At c ((UA K.sq 0).ap f) := fun y hy s => by
  rw [up_apply]; simp [hf y hy]

lemma qx_at (X : Fin 3) {c y : Cell D} {f : St D} (hf : At c f) (hy : y ∉ K.P 0 X c) :
    K.qx X f y = 0 := by
  rw [qx_eq, K.pop_at _ _ _ (K.up0_at hf) hy, map_zero]

/-- The squares reached from `c` by `q`. -/
def reach (c : Cell D) : Finset (Cell D) := Finset.univ.biUnion fun X => K.P 0 X c

lemma a_apply (f : St D) (c : Cell D) : K.a f c 0 = K.sq.grad (K.q f c 0) :=
  dg_pre _ (K.gd_q f).1 c 0

lemma a_at {c y : Cell D} {f : St D} (hf : At c f) (hy : y ∉ K.reach c) (s : Fin 3) :
    K.a f y s = 0 := by
  by_cases hs : s = 0
  · subst hs
    rw [a_apply, q_eq, Finset.sum_eq_zero fun X _ => K.qx_at X hf fun e =>
      hy (Finset.mem_biUnion.2 ⟨X, Finset.mem_univ _, e⟩), map_zero]
  · exact supp_dg _ _ _ y s (by simp [hs])

lemma green {c : Cell D} {f : St D} (hf : At c f) (g : St D) :
    ∑ y ∈ K.reach c, ⟪K.a f y 0, K.sq.J (K.a g y 0)⟫_ℂ = 0 := by
  simp only [a_apply]
  simp only [show ∀ y, K.sq.grad (K.q f y 0) = ∑ X, K.sq.grad (K.qx X f y) from fun y => by
    rw [q_eq, map_sum], sum_inner]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun X _ => ?_
  rw [← Finset.sum_subset (s₁ := K.P 0 X c)
    (show K.P 0 X c ⊆ K.reach c from fun y hy => Finset.mem_biUnion.2 ⟨X, Finset.mem_univ _, hy⟩)
    fun y _ hy => by rw [K.qx_at X hf hy]; simp]
  by_cases h : Act 0 X c
  · exact (K.exact h).green (fun y => K.q g y 0) _ (fun y _ t _ => (K.gd_q g).2 0 y t rfl)
      (K.qx_conf0 X f c)
  · simp [P, pat_empty K.R h]

end Ctx

end GapLabelling.Arith.Dat
end
end
