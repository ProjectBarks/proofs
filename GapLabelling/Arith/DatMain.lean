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

public import GapLabelling.Arith.DatOp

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

/-! ### More identities in one context -/

lemma comm1 {D : Type} [DecidableEq D] (K : Ctx D) (n : Fin 3) (f : St D) :
    K.S2 n.succ ((CW.dg n.succ (gj K.sq)).ap ((UA K.sq n).ap ((CW.dg n.castSucc 1).ap f))) =
      K.S2 n.succ ((UA K.sq n).ap ((CW.dg n.castSucc (gj K.sq)).ap f)) := by
  rw [dg_comm]
  congr 2
  funext c s
  simp only [CW.ap_dg]
  split_ifs <;> simp

lemma dg_dg_k {o : Off} {S : Surf o} (L : Lay) (T T' : FOp) :
    (cwOp (S := S) (CW.dg L T)).ker * (cwOp (CW.dg L T')).ker =
      (cwOp (S := S) (CW.dg L (T * T'))).ker := by
  exact Op.ext (A := cwOp (CW.dg L T) * cwOp (CW.dg L T')) (B := cwOp (CW.dg L (T * T')))
    fun _ f => dg_dg L T T' f

lemma star_dg {o : Off} {S : Surf o} (L : Lay) (T : FOp) :
    star (cwOp (S := S) (CW.dg L T)).ker = (cwOp (S := S) (CW.dg L (star T))).ker := by
  rw [cwOp_star, adj_dg]

lemma star_DB {o : Off} {S : Surf o} (M : Sq) (n : Fin 3) :
    star (cwOp (S := S) (DB M n)).ker = (cwOp (S := S) (UA M n)).ker := by
  rw [← adj_up, ← cwOp_star, Ker.star_star']

lemma fin2 (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp

/-! ### The datum -/

section Main
variable {o : Off} (S : Surf o) (M : Model) (L : LocFam M.sq)

def dgO (l : Lay) (T : FOp) : Op S := cwOp (CW.dg l T)

def qO : Op S := (cwOp (DA M.sq 0) * pOp S M L .p 0 * cwOp (UA M.sq 0)).cast
  (fun p => (ctx S M L p).q) fun _ _ => rfl

def S0O (l : Lay) : Op S := (Fin.cases (motive := fun _ => Op S) (qO S M L) (pOp S M L .p) l).cast
  (fun p => (ctx S M L p).S0 l) fun _ _ => by induction l using Fin.cases <;> rfl
def S1O : Lay → Op S := fun l => dgO S l 1
def S2O (l : Lay) : Op S := (Fin.cases (motive := fun _ => Op S) (qO S M L) (pOp S M L .r) l).cast
  (fun p => (ctx S M L p).S2 l) fun _ _ => by induction l using Fin.cases <;> rfl

lemma row0 (p : Pl) : Row (fun l => (S0O S M L l).sem p) (UA M.sq) (DA M.sq) := by
  exact (ctx S M L p).row0'

lemma row2 (p : Pl) : Row (fun l => (S2O S M L l).sem p) (UB M.sq) (DB M.sq) := by
  exact (ctx S M L p).row2'

def aO : Op S := dgO S 0 M.sq.grad * qO S M L
def d0O (i : Fin 3) : Op S := dgO S i.succ M.sq.grad * pOp S M L .p i
def d1O (i : Fin 3) : Op S := pOp S M L .r i * dgO S i.succ (gj M.sq)
def h0O (i : Fin 3) : Op S := pOp S M L .h0 i * dgO S i.succ 1
def incO (i : Fin 3) : Op S := dgO S i.succ (ofSc M.sq.one) * pOp S M L .ct i
def prO (i : Fin 3) : Op S := pOp S M L .av i * pOp S M L .p i
def bO (i : Fin 2) : Op S := cwOp (UA M.sq i.succ) * pOp S M L .ct i.castSucc

/-- Choose by degree. -/
def sel {α : Type*} (x y z : α) : Fin 3 → α := ![x, y, z]

abbrev KR := Ker o (Ty S.n) Fib

def U0 (n : Fin 3) : KR S := (cwOp (UA M.sq n) * S0O S M L n.castSucc).ker
def D0 (n : Fin 3) : KR S := (cwOp (DA M.sq n) * S0O S M L n.succ).ker
def U1 (n : Fin 3) : KR S := (cwOp (UA M.sq n) * S1O S n.castSucc).ker
def D1 (n : Fin 3) : KR S := (cwOp (DA M.sq n) * S1O S n.succ).ker
def U2 (n : Fin 3) : KR S := star (cwOp (DB M.sq n) * S2O S M L n.succ).ker
def D2 (n : Fin 3) : KR S := star (cwOp (UB M.sq n) * S2O S M L n.castSucc).ker

def datum : Datum o (Ty S.n) ℕ where
  q := (qO S M L).ker
  w := (dgO S 0 1).ker
  a := (aO S M L).ker
  j := (dgO S 0 M.sq.J).ker
  s i := sel (pOp S M L .p i).ker (dgO S i.succ 1).ker (pOp S M L .r i).ker
  d i := ![(d0O S M L i).ker, (d1O S M L i).ker]
  r := sel (U0 S M L 0) (U1 S M 0) (U2 S M L 0)
  e i := sel (U0 S M L i.succ) (U1 S M i.succ) (U2 S M L i.succ)
  hr := sel (D0 S M L 0) (D1 S M 0) (D2 S M L 0)
  he i := sel (D0 S M L i.succ) (D1 S M i.succ) (D2 S M L i.succ)
  c i := (pOp S M L .ct i).ker
  b i := (bO S M L i).ker
  inc i := (incO S M L i).ker
  pr i := (prO S M L i).ker
  h i := ![(h0O S M L i).ker, (pOp S M L .h1 i).ker]
  F := {0}

lemma kr0 : KRow (fun l => (S0O S M L l).ker) (U0 S M L) (D0 S M L) := krow _ _ _ (row0 S M L)
lemma kr1 : KRow (fun l => (S1O S l).ker) (U1 S M) (D1 S M) := krow _ _ _ fun _ => row1' M.valid
lemma kr2' : KRow (fun l => (S2O S M L l).ker) (fun n => (cwOp (UB M.sq n) * S2O S M L n.castSucc).ker)
    (fun n => (cwOp (DB M.sq n) * S2O S M L n.succ).ker) := krow _ _ _ (row2 S M L)

lemma star_S2 (i : Fin 3) : star (S2O S M L i.succ).ker = (pOp S M L .r i).ker := pOp_star S M L i

lemma kr2 : KRow (Fin.cases (star (qO S M L).ker) fun i => (pOp S M L .r i).ker)
    (U2 S M L) (D2 S M L) := by
  rw [show (Fin.cases (star (qO S M L).ker) fun i => (pOp S M L .r i).ker : Lay → KR S) =
    fun l => star (S2O S M L l).ker from funext fun l => by
      induction l using Fin.cases
      · rfl
      · exact (pOp_star S M L _).symm]
  exact (kr2' S M L).star

end Main


section Laws
variable {o : Off} {S : Surf o}

lemma mm {A B C : Op S} (h : ∀ p f, A.sem p (B.sem p f) = C.sem p f) : A.ker * B.ker = C.ker :=
  Op.ext (A := A * B) h
lemma mz {A B : Op S} (h : ∀ p f, A.sem p (B.sem p f) = 0) : A.ker * B.ker = 0 :=
  Op.ext (A := A * B) (B := 0) h
lemma mc {A B C D : Op S} (h : ∀ p f, A.sem p (B.sem p f) = C.sem p (D.sem p f)) :
    A.ker * B.ker = C.ker * D.ker := Op.ext (A := A * B) (B := C * D) h
lemma ms {A B C D E : Op S} (h : ∀ p f, A.sem p (B.sem p f) + C.sem p (D.sem p f) = E.sem p f) :
    A.ker * B.ker + C.ker * D.ker = E.ker := Op.ext (A := A * B + C * D) h
lemma mp {A B C : Op S} (h : ∀ p f, C.sem p (A.sem p f) = C.sem p f)
    (h' : ∀ p f, B.sem p (C.sem p f) = C.sem p f) : Maps A.ker B.ker C.ker := ⟨mm h, mm h'⟩

end Laws

section Laws2
variable {o : Off} (S : Surf o) (M : Model) (L : LocFam M.sq)

lemma p_idem (i : Fin 3) (p : Pl) (f) :
    (ctx S M L p).pop .p i ((ctx S M L p).pop .p i f) = (ctx S M L p).pop .p i f :=
  Ctx.p_fix _ (Ctx.gd_p _ i f)
lemma r_idem (i : Fin 3) (p : Pl) (f) :
    (ctx S M L p).pop .r i ((ctx S M L p).pop .r i f) = (ctx S M L p).pop .r i f :=
  Ctx.r_fix _ (Ctx.gd0_r _ i f)

lemma a_maps : Maps (qO S M L).ker (dgO S 0 1).ker (aO S M L).ker :=
  mp (fun p f => congrArg (CW.dg 0 M.sq.grad).ap (Ctx.q_fix _ (Ctx.gd_q _ f)))
    fun _ _ => dg_fix' _ _ _

lemma j_maps : Maps (dgO S 0 1).ker (dgO S 0 1).ker (dgO S 0 M.sq.J).ker :=
  mp (fun _ f => (dg_dg 0 M.sq.J 1 f).trans (by rw [mul_one]; rfl)) fun _ _ => dg_fix' _ _ _

lemma j_sq : (dgO S 0 M.sq.J).ker * (dgO S 0 M.sq.J).ker = -(dgO S 0 1).ker :=
  mm (C := -dgO S 0 1) fun _ f => (dg_dg 0 _ _ f).trans (by
    rw [M.valid.J_sq]; funext c s
    simp only [Op.neg_sem, dgO, cwOp_sem, Pi.neg_apply, CW.ap_dg]; split_ifs <;> simp)

lemma d0_maps (i : Fin 3) : Maps (pOp S M L .p i).ker (dgO S i.succ 1).ker (d0O S M L i).ker :=
  mp (fun p f => congrArg (CW.dg i.succ M.sq.grad).ap (p_idem S M L i p f))
    fun _ _ => dg_fix' _ _ _

lemma d1_maps (i : Fin 3) : Maps (dgO S i.succ 1).ker (pOp S M L .r i).ker (d1O S M L i).ker :=
  mp (fun p f => congrArg ((ctx S M L p).pop .r i) ((dg_dg i.succ (gj M.sq) 1 f).trans
    (by rw [mul_one]; rfl))) fun p f => r_idem S M L i p _

lemma h0_maps (i : Fin 3) : Maps (dgO S i.succ 1).ker (pOp S M L .p i).ker (h0O S M L i).ker :=
  mp (fun p f => congrArg ((ctx S M L p).pop .h0 i) (dg_fix' _ _ f))
    fun p f => Ctx.p_fix _ (Ctx.gd_h0 _ i _)

lemma h1_maps (i : Fin 3) :
    Maps (pOp S M L .r i).ker (dgO S i.succ 1).ker (pOp S M L .h1 i).ker :=
  mp (fun p f => Ctx.h1_r _ i f) fun p f => dg_fix (Ctx.pop_supp _ _ _ f)

lemma inc_maps (i : Fin 3) :
    Maps (pOp S M L .ct i).ker (pOp S M L .p i).ker (incO S M L i).ker :=
  mp (fun p f => congrArg (CW.dg i.succ (ofSc M.sq.one)).ap (Ctx.ct_idem _ i f))
    fun p f => Ctx.p_fix _ (Ctx.gd_inc _ i f)

lemma pr_maps (i : Fin 3) :
    Maps (pOp S M L .p i).ker (pOp S M L .ct i).ker (prO S M L i).ker :=
  mp (fun p f => congrArg ((ctx S M L p).pop .av i) (p_idem S M L i p f))
    fun p f => Ctx.ct_av _ i _

lemma b_maps (i : Fin 2) :
    Maps (pOp S M L .ct i.castSucc).ker (pOp S M L .ct i.succ).ker (bO S M L i).ker :=
  mp (fun p f => congrArg (UA M.sq i.succ).ap (Ctx.ct_idem _ _ f))
    fun p f => Ctx.b_fix _ i f

lemma b_sq' {D : Type} [DecidableEq D] (K : Ctx D) (f : St D) :
    (UA K.sq 2).ap (K.pop .ct (Fin.succ 0) ((UA K.sq (Fin.succ 0)).ap
      (K.pop .ct (Fin.castSucc 0) f))) = 0 := by
  rw [K.b_fix, ← CW.ap_mul]
  change ((cw K.sq (up (Fin.succ 1))).mul (cw K.sq (up (Fin.castSucc 1)))).ap _ = 0
  rw [up_up, CW.ap_zero]

lemma b_sq : (bO S M L 1).ker * (bO S M L 0).ker = 0 := mz fun p f => b_sq' (ctx S M L p) f

/-! #### Commutation -/

lemma comm0 (n : Fin 3) :
    (dgO S n.succ M.sq.grad * S0O S M L n.succ).ker * U0 S M L n =
      U1 S M n * (dgO S n.castSucc M.sq.grad * S0O S M L n.castSucc).ker :=
  mc (A := dgO S n.succ M.sq.grad * S0O S M L n.succ)
    (B := cwOp (UA M.sq n) * S0O S M L n.castSucc)
    (C := cwOp (UA M.sq n) * S1O S n.castSucc)
    (D := dgO S n.castSucc M.sq.grad * S0O S M L n.castSucc)
    fun p f => (ctx S M L p).comm0 n f

lemma U2_eq (n : Fin 3) : U2 S M L n = (S2O S M L n.succ).ker * (cwOp (UA M.sq n)).ker := by
  rw [U2, Op.mul_ker, Ker.star_mul', star_DB]
  exact congrArg (· * _) (pOp_star S M L n)

lemma comm_gen {X G U X' W Q G' : KR S} (e : X' = X * U) (e' : X' * Q = X')
    (h : X * G * (U * W) = X * U * G') : X * G * (U * W) = X' * (Q * G') := by
  rw [← mul_assoc_k X' Q, e', e, h]

lemma comm2a (n : Fin 3) :
    (S2O S M L n.succ * dgO S n.succ (gj M.sq)).ker * (cwOp (UA M.sq n) * S1O S n.castSucc).ker =
      (S2O S M L n.succ * cwOp (UA M.sq n)).ker * (dgO S n.castSucc (gj M.sq)).ker :=
  mc fun p f => comm1 (ctx S M L p) n f

lemma comm2b (n : Fin 3) : U2 S M L n * star (S2O S M L n.castSucc).ker = U2 S M L n :=
  star_mm ((kr2' S M L).dm n).2

lemma comm2 (n : Fin 3) :
    (S2O S M L n.succ).ker * (dgO S n.succ (gj M.sq)).ker * U1 S M n =
      U2 S M L n * (star (S2O S M L n.castSucc).ker * (dgO S n.castSucc (gj M.sq)).ker) :=
  comm_gen S (U2_eq S M L n) (comm2b S M L n) (comm2a S M L n)

lemma dk1_eq : star (aO S M L).ker * (dgO S 0 M.sq.J).ker =
    star (S2O S M L (Fin.castSucc 0)).ker * (dgO S (Fin.castSucc 0) (gj M.sq)).ker := by
  rw [aO, Op.mul_ker, Ker.star_mul', mul_assoc_k, dgO, dgO, dgO, star_dg, dg_dg_k]; rfl

lemma d1_eq (i : Fin 3) : (d1O S M L i).ker =
    star (S2O S M L i.succ).ker * (dgO S i.succ (gj M.sq)).ker := by
  rw [star_S2]; rfl

end Laws2


/-! ### Green's identity -/

lemma rd_single {o : Off} {S : Surf o} {p : Pl} (c : Cell (Dt S p)) (s : Fin 3) (v : Fib) :
    Ctx.At c (rd S p (Pi.single (emb S c s) v)) := fun y hy r =>
  Pi.single_eq_of_ne (fun e => hy ((emb_inj S).1 e).1) _

lemma green_gen {o : Off} {S : Surf o} (A B : Op S) (T : ∀ p, Cell (Dt S p) → Finset (Cell (Dt S p)))
    (hT : ∀ p c f, Ctx.At c f → ∀ y, y ∉ T p c → ∀ s, A.sem p f y s = 0)
    (h0 : ∀ p f y s, s ≠ 0 → A.sem p f y s = 0)
    (hg : ∀ p c f g, Ctx.At c f → ∑ y ∈ T p c, ⟪A.sem p f y 0, B.sem p g y 0⟫_ℂ = 0) :
    star A.ker * B.ker = 0 := by
  refine Ker.ext fun p a b => ?_
  ext1 v
  refine ext_inner_left ℂ fun u => ?_
  rw [inner_mul_star, Ker.zero_k]
  change _ = ⟪u, (0 : Fib)⟫_ℂ
  rw [inner_zero_right]
  by_cases ha : On S p (sdt a)
  swap
  · exact Finset.sum_eq_zero fun z _ => by
      rw [not_not.1 fun e => ha (A.supp p z a e).2]; simp
  by_cases hb : On S p (sdt b)
  swap
  · exact Finset.sum_eq_zero fun z _ => by
      rw [not_not.1 fun e => hb (B.supp p z b e).2]; simp
  obtain ⟨c, s, rfl⟩ := exists_emb S ha
  obtain ⟨c', s', rfl⟩ := exists_emb S hb
  have hinj : Set.InjOn (fun y => emb S (p := p) y 0) (T p c) :=
    fun y _ y' _ e => ((emb_inj S).1 e).1
  let F : Site S.n → ℂ := fun z => ⟪A.ker.k p z (emb S c s) u, B.ker.k p z (emb S c' s') v⟫_ℂ
  have hF : ∀ z, z ∉ (T p c).image (fun y => emb S y 0) → F z = 0 := fun z hz => by
    by_cases hz' : On S p (sdt z)
    · obtain ⟨y, r, rfl⟩ := exists_emb S hz'
      simp only [F, Op.k_emb]
      by_cases hr : r = 0
      · subst hr
        rw [hT p c _ (rd_single c s u) y fun e => hz (Finset.mem_image_of_mem _ e)]
        simp
      · rw [h0 p _ y r hr]; simp
    · simp only [F]
      rw [not_not.1 fun e => hz' (A.supp p z _ e).1]; simp
  change ∑ z ∈ A.ker.nb' (emb S c s), F z = 0
  rw [Finset.sum_subset (s₂ := A.ker.nb' (emb S c s) ∪ (T p c).image (fun y => emb S y 0))
    Finset.subset_union_left fun z _ hz => by
      simp only [F]; rw [not_not.1 fun e => hz (A.ker.mem_nb' e)]; simp,
    ← Finset.sum_subset Finset.subset_union_right fun z _ hz => hF z hz,
    Finset.sum_image hinj]
  simp only [F, Op.k_emb]
  exact hg p c _ _ (rd_single c s u)

section Green
variable {o : Off} (S : Surf o) (M : Model) (L : LocFam M.sq)

lemma green : star (aO S M L).ker * (dgO S 0 M.sq.J).ker * (aO S M L).ker = 0 := by
  rw [mul_assoc_k]
  refine green_gen (aO S M L) (dgO S 0 M.sq.J * aO S M L) (fun p => (ctx S M L p).reach)
    (fun p c f h y hy s => (ctx S M L p).a_at h hy s)
    (fun p f y s hs => supp_dg 0 _ _ y s (by simp [hs])) fun p c f g h => ?_
  refine Eq.trans (Finset.sum_congr rfl fun y _ => ?_) ((ctx S M L p).green h g)
  change ⟪_, (CW.dg 0 M.sq.J).ap ((ctx S M L p).a g) y 0⟫_ℂ = _
  rw [dg_pre (L := 0) (f := (ctx S M L p).a g) _ (supp_dg 0 M.sq.grad _)]; rfl

end Green


section Valid
variable {o : Off} (S : Surf o) (M : Model) (L : LocFam M.sq)

lemma c_fin (i : Fin 3) : (pOp S M L .ct i).ker.RangeIn {0} := fun p a b v m hm =>
  pOp_cases S M L .ct i (fun T => T v m = 0) rfl (fun _ _ _ _ _ =>
    incl_apply_ne (by simpa using hm) _) p a b

lemma valid : (datum S M L).Valid where
  q_idem := (kr0 S M L).idem 0
  w_idem := (kr1 S M).idem 0
  w_star := (star_dg 0 1).trans (by rw [star_one]; rfl)
  a_maps := a_maps S M L
  j_maps := j_maps S M
  j_sq := j_sq S M
  j_star := (star_dg 0 _).trans (by
    rw [M.valid.J_star]
    exact Op.ext (A := cwOp (CW.dg 0 (-M.sq.J))) (B := -dgO S 0 M.sq.J) fun _ f => by
      funext c s
      simp only [Op.neg_sem, dgO, cwOp_sem, Pi.neg_apply, CW.ap_dg]; split_ifs <;> simp)
  green := green S M L
  real := ⟨isReal_mul (isReal_mul (cwOp_real (re_cw M.valid _)) (pOp_real S M L 0))
      (cwOp_real (re_cw M.valid _)), cwOp_real (re_dg 0 re_one),
    isReal_mul (cwOp_real (re_dg 0 M.valid.real.1)) (isReal_mul (isReal_mul
      (cwOp_real (re_cw M.valid _)) (pOp_real S M L 0)) (cwOp_real (re_cw M.valid _))),
    cwOp_real (re_dg 0 M.valid.real.2.1)⟩
  s_idem i l := by
    rcases fin3 l with rfl | rfl | rfl
    · exact (kr0 S M L).idem i.succ
    · exact (kr1 S M).idem i.succ
    · exact (kr2 S M L).idem i.succ
  c_idem i := mm fun p f => (ctx S M L p).ct_idem i f
  c_fin := c_fin S M L
  d_maps i l := by
    rcases fin2 l with rfl | rfl
    exacts [d0_maps S M L i, d1_maps S M L i]
  h_maps i l := by
    rcases fin2 l with rfl | rfl
    exacts [h0_maps S M L i, h1_maps S M L i]
  b_maps := b_maps S M L
  inc_maps := inc_maps S M L
  pr_maps := pr_maps S M L
  d_sq i := mz fun p f => (ctx S M L p).d_sq i f
  b_sq := b_sq S M L
  r_comm l := by
    rcases fin2 l with rfl | rfl
    · exact comm0 S M L 0
    · change (d1O S M L 0).ker * U1 S M 0 = U2 S M L 0 * (star (aO S M L).ker * (dgO S 0 M.sq.J).ker)
      rw [dk1_eq]; exact comm2 S M L 0
  e_comm i l := by
    rcases fin2 l with rfl | rfl
    · exact comm0 S M L i.succ
    · change (d1O S M L i.succ).ker * U1 S M i.succ = U2 S M L i.succ * (d1O S M L i.castSucc).ker
      rw [d1_eq S M L i.castSucc]; exact comm2 S M L i.succ
  inc_comm i := mc (A := cwOp (UA M.sq i.succ) * S0O S M L i.succ.castSucc)
    (B := incO S M L i.castSucc) (C := incO S M L i.succ) (D := bO S M L i)
    fun p f => (ctx S M L p).inc_comm i f
  inc_d i := mz fun p f => (ctx S M L p).inc_d i f
  col_c i := mm fun p f => (ctx S M L p).col_c i f
  col_0 i := ms fun p f => (ctx S M L p).col0 i f
  col_1 i := ms (E := dgO S i.succ 1) fun p f => (ctx S M L p).col1 i f
  col_2 i := mm fun p f => (ctx S M L p).col2 i f
  r_maps l := by
    rcases fin3 l with rfl | rfl | rfl
    · exact (kr0 S M L).um 0
    · exact (kr1 S M).um 0
    · exact (kr2 S M L).um 0
  hr_maps l := by
    rcases fin3 l with rfl | rfl | rfl
    · exact (kr0 S M L).dm 0
    · exact (kr1 S M).dm 0
    · exact (kr2 S M L).dm 0
  e_maps i l := by
    rcases fin2 i with rfl | rfl <;> rcases fin3 l with rfl | rfl | rfl
    · exact (kr0 S M L).um 1
    · exact (kr1 S M).um 1
    · exact (kr2 S M L).um 1
    · exact (kr0 S M L).um 2
    · exact (kr1 S M).um 2
    · exact (kr2 S M L).um 2
  he_maps i l := by
    rcases fin2 i with rfl | rfl <;> rcases fin3 l with rfl | rfl | rfl
    · exact (kr0 S M L).dm 1
    · exact (kr1 S M).dm 1
    · exact (kr2 S M L).dm 1
    · exact (kr0 S M L).dm 2
    · exact (kr1 S M).dm 2
    · exact (kr2 S M L).dm 2
  row_k l := by
    rcases fin3 l with rfl | rfl | rfl
    · exact (kr0 S M L).rk
    · exact (kr1 S M).rk
    · exact (kr2 S M L).rk
  row_0 l := by
    rcases fin3 l with rfl | rfl | rfl
    · exact (kr0 S M L).r0
    · exact (kr1 S M).r0
    · exact (kr2 S M L).r0
  row_1 l := by
    rcases fin3 l with rfl | rfl | rfl
    · exact (kr0 S M L).r1
    · exact (kr1 S M).r1
    · exact (kr2 S M L).r1
  row_2 l := by
    rcases fin3 l with rfl | rfl | rfl
    · exact (kr0 S M L).r2
    · exact (kr1 S M).r2
    · exact (kr2 S M L).r2
  e_r l := by
    rcases fin3 l with rfl | rfl | rfl
    · exact krow_sq _ _ _ (row0 S M L) 0 (up_up _ 0)
    · exact krow_sq _ _ _ (fun _ => row1' M.valid) 0 (up_up _ 0)
    · exact star_mz (krow_sq' _ _ _ (row2 S M L) 0 (tp_UU _ 0))
  e_sq l := by
    rcases fin3 l with rfl | rfl | rfl
    · exact krow_sq _ _ _ (row0 S M L) 1 (up_up _ 1)
    · exact krow_sq _ _ _ (fun _ => row1' M.valid) 1 (up_up _ 1)
    · exact star_mz (krow_sq' _ _ _ (row2 S M L) 1 (tp_UU _ 1))
end Valid

end GapLabelling.Arith.Dat
end
end
