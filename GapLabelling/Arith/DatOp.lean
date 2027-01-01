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

public import GapLabelling.Arith.DatKer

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

lemma cmap_id {D : Type} (c : Cell D) : cmap id c = c := rfl

lemma mem_of_pent {D : Type} [DecidableEq D] {M : Sq} {L : LocFam M} {V : Nav D} {k : PK}
    {l s : Fin 3} {c y : Cell D} (h : pent L V k l s c y ≠ 0) : y ∈ V.pat l s c := by
  by_contra hn; exact h (if_neg hn)

lemma pop_eq {D : Type} [DecidableEq D] (K : Ctx D) (k : PK) (l : Fin 3) (f : St D)
    (c : Cell D) (s : Fin 3) :
    K.pop k l f c s = ∑ y ∈ K.P l s c, pent K.L (navOf K.R) k l s c y (f y s) :=
  Finset.sum_congr rfl fun y hy => by rw [pent, if_pos hy]; rfl

section POp
variable {o : Off} (S : Surf o) (M : Model) (L : LocFam M.sq)

/-- The context over `p`. -/
def ctx (p : Pl) : Ctx (Dt S p) := ⟨M, L, rsys S p⟩

@[simp] lemma ctx_sq (p : Pl) : (ctx S M L p).sq = M.sq := rfl

lemma pat_up {p : Pl} (l s : Fin 3) (c : Cell (Dt S p)) :
    (nav S p).pat l s (up' c) = (pat (rsys S p) l s c).image up' :=
  ((ag_S S p _ c.1).pat Subtype.val_injective (fun _ => per_S S p _) l s).1

lemma pent_up {p : Pl} (k : PK) (l s : Fin 3) (c y : Cell (Dt S p)) :
    pent L (nav S p) k l s (up' c) (up' y) = pent L (navOf (rsys S p)) k l s c y :=
  pent_map L Subtype.val_injective (ag_S S p _ c.1) (fun _ => per_S S p _)
    (self_of_mem S) k l s y

def pE (k : PK) (l : Fin 3) : Ent S := fun p c s y r =>
  if s = r then pent L (nav S p) k l s c y else 0

def pW (l : Fin 3) (p : Pl) (c : Cell (Dart S.n)) : Finset (Cell (Dart S.n)) :=
  Finset.univ.biUnion fun s => (nav S p).pat l s c

lemma pat_ag {p q : Pl} {c : Cell (Dart S.n)} (a : Ag (nav S p) (nav S q) id (rad S.N) c.1)
    (l s : Fin 3) : (nav S q).pat l s c = (nav S p).pat l s c :=
  (a.pat (c := c) injective_id (fun _ => per_nav S p _) l s).1.trans Finset.image_id

lemma pE_ok (k : PK) (l : Fin 3) : EntOk S (pE S M L k l) (pW S l) where
  equi p c s y r h hc := by
    unfold pE
    rw [pent_map L (shift_inj h) (ag_sh S p h _ c.1) (fun _ => per_nav S p _) (self_nav S hc)]
  win p c s y r _ h := by
    unfold pE at h; split_ifs at h
    · exact Finset.mem_biUnion.2 ⟨s, Finset.mem_univ _, mem_of_pent h⟩
    · exact absurd rfl h
  wlcl c := lcl_ag S c.1 (rad S.N) fun p q _ a => by simp only [pW, pat_ag S a]
  lcl c s y r := by
    obtain ⟨A, hA⟩ := lcl_on S y.1
    obtain ⟨B, hB⟩ := lcl_rel S c.1 (rad S.N)
    refine ⟨A ∪ B, fun p q h => ?_⟩
    have e1 : On S p y.1 = On S q y.1 := hA p q fun l hl => h l (Finset.mem_union_left _ hl)
    obtain ⟨e2, a⟩ := hB p q fun l hl => h l (Finset.mem_union_right _ hl)
    change gate S _ p c s y r = gate S _ q c s y r
    by_cases hc : On S p c.1 ∧ On S p y.1
    · rw [gate_on S s r hc.1 hc.2, gate_on S s r (e2 ▸ hc.1) (e1 ▸ hc.2)]
      unfold pE
      rw [← pent_map L (c := c) injective_id a (fun _ => per_nav S p _) (self_nav S hc.1) k l s y]
      rfl
    · rw [gate_off s r hc, gate_off s r (by rwa [← e1, ← e2])]

/-- The patch operator `k` on level `l`. -/
def pOp (k : PK) (l : Fin 3) : Op S :=
  mkOp (pE S M L k l) _ (pE_ok S M L k l) (fun p => (ctx S M L p).pop k l) fun p x c s => by
    rw [mkKer_act _ _ _ p x c s ((pat (rsys S p) l s c) ×ˢ {s}) fun y r h => ?_,
      Finset.sum_product, pop_eq]
    · refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_singleton, pE, if_pos rfl, pent_up]; rfl
    · unfold pE at h
      split_ifs at h with e
      · subst e
        rw [pent_up] at h
        simpa using mem_of_pent h
      · exact absurd rfl h

@[simp] lemma pOp_sem (k : PK) (l : Fin 3) (p : Pl) :
    (pOp S M L k l).sem p = (ctx S M L p).pop k l := rfl

lemma pOp_k (k : PK) (l : Fin 3) (p : Pl) (a b : Site S.n) : (pOp S M L k l).ker.k p a b =
    gate S (pE S M L k l) p (scl a) (ssl a) (scl b) (ssl b) := rfl

/-- Entries of a patch operator, seen in the context. -/
lemma pOp_cases (k : PK) (l : Fin 3) (P : FOp → Prop) (h0 : P 0)
    (h : ∀ p c s y, y ∈ (ctx S M L p).P l s c →
      P (k.blk ((ctx S M L p).P l s c) ((ctx S M L p).lo ((ctx S M L p).P l s c)) c y))
    (p : Pl) (a b : Site S.n) : P ((pOp S M L k l).ker.k p a b) := by
  by_cases hab : On S p (sdt a) ∧ On S p (sdt b)
  · obtain ⟨c, s, rfl⟩ := exists_emb S hab.1
    obtain ⟨y, r, rfl⟩ := exists_emb S hab.2
    change P ((mkKer S _ _ (pE_ok S M L k l)).k p _ _)
    rw [mkKer_k, pE]
    split_ifs with e
    · subst e
      rw [pent_up, pent]
      split_ifs with hy
      exacts [h p c s y hy, h0]
    · exact h0
  · rw [pOp_k, gate_off _ _ hab]; exact h0

lemma pOp_real (l : Fin 3) : (pOp S M L .p l).ker.IsReal :=
  pOp_cases S M L .p l IsRe re_zero fun p c s y hy =>
    ((ctx S M L p).valid (Ctx.act_of_mem' _ hy)).p_real c y

lemma pOp_star (l : Fin 3) : star (pOp S M L .r l).ker = (pOp S M L .r l).ker := by
  refine Ker.ext fun p a b => star_gate (E := pE S M L .r l) (E' := pE S M L .r l) p a b
    fun c s y r => ?_
  unfold pE
  by_cases e : s = r
  swap
  · rw [if_neg e, if_neg (Ne.symm e)]; exact star_zero FOp
  subst e
  rw [if_pos rfl, if_pos rfl, pent_up, pent_up, pent, pent]
  by_cases hy : y ∈ pat (rsys S p) l s c
  · have hc : c ∈ pat (rsys S p) l s y := by rw [pat_eq _ hy]; exact self_of_mem S l s y hy
    rw [if_pos hc, if_pos hy, show (navOf (rsys S p)).pat l s y = _ from pat_eq _ hy]
    exact ((ctx S M L p).valid (Ctx.act_of_mem' (ctx S M L p) hy)).r_star y c
  · have hc : c ∉ pat (rsys S p) l s y := fun hc => hy (by
      rw [pat_eq _ hc]; exact self_of_mem S l s c hc)
    rw [if_neg hc, if_neg hy]; exact star_zero FOp

end POp


/-! ### Rows of kernels -/

/-- A contracting row of kernels. -/
structure KRow {o : Off} {τ : Type} [Fintype τ] (P : Lay → Ker o τ Fib)
    (U D : Fin 3 → Ker o τ Fib) : Prop where
  idem : ∀ L, P L * P L = P L
  um : ∀ n, Maps (P n.castSucc) (P n.succ) (U n)
  dm : ∀ n, Maps (P n.succ) (P n.castSucc) (D n)
  rk : D 0 * U 0 = P 0
  r0 : U 0 * D 0 + D 1 * U 1 = P 1
  r1 : U 1 * D 1 + D 2 * U 2 = P 2
  r2 : U 2 * D 2 = P 3

section KR
variable {o : Off} {τ : Type} [Fintype τ]

lemma star_mm {A B C : Ker o τ Fib} (h : A * B = C) : star B * star A = star C := by
  rw [← Ker.star_mul', h]
lemma star_mz {A B : Ker o τ Fib} (h : A * B = 0) : star B * star A = 0 := by
  rw [← Ker.star_mul', h, star_zero_k]
lemma star_ms {A B C D E : Ker o τ Fib} (h : A * B + C * D = E) :
    star B * star A + star D * star C = star E := by
  rw [← Ker.star_mul', ← Ker.star_mul', ← Ker.star_add', h]
lemma star_mc {A B C D : Ker o τ Fib} (h : A * B = C * D) :
    star B * star A = star D * star C := by
  rw [← Ker.star_mul', ← Ker.star_mul', h]

lemma KRow.star {P : Lay → Ker o τ Fib} {U D : Fin 3 → Ker o τ Fib} (h : KRow P U D) :
    KRow (fun L => Star.star (P L)) (fun n => Star.star (D n)) (fun n => Star.star (U n)) where
  idem L := star_mm (h.idem L)
  um n := maps_star (h.dm n)
  dm n := maps_star (h.um n)
  rk := star_mm h.rk
  r0 := star_ms h.r0
  r1 := star_ms h.r1
  r2 := star_mm h.r2

end KR


section KR2
variable {o : Off} {S : Surf o}

lemma krow (P : Lay → Op S) (A B : Fin 3 → CW)
    (h : ∀ p, Row (fun L => (P L).sem p) A B) :
    KRow (fun L => (P L).ker) (fun n => (cwOp (A n) * P n.castSucc).ker)
      (fun n => (cwOp (B n) * P n.succ).ker) where
  idem L := Op.ext (A := P L * P L) fun p f => (h p).idem L f
  um n := ⟨Op.ext (A := cwOp (A n) * P n.castSucc * P n.castSucc) fun p f => by
      simp only [Op.mul_sem, (h p).idem],
    Op.ext (A := P n.succ * (cwOp (A n) * P n.castSucc)) fun p f => (h p).up n f⟩
  dm n := ⟨Op.ext (A := cwOp (B n) * P n.succ * P n.succ) fun p f => by
      simp only [Op.mul_sem, (h p).idem],
    Op.ext (A := P n.castSucc * (cwOp (B n) * P n.succ)) fun p f => (h p).dn n f⟩
  rk := Op.ext (A := cwOp (B 0) * P (Fin.succ 0) * (cwOp (A 0) * P (Fin.castSucc 0)))
    fun p f => (h p).rowk f
  r0 := Op.ext (A := cwOp (A 0) * P (Fin.castSucc 0) * (cwOp (B 0) * P (Fin.succ 0)) +
    cwOp (B 1) * P (Fin.succ 1) * (cwOp (A 1) * P (Fin.castSucc 1)))
    fun p f => (h p).rowm 0 (h p).r0 f
  r1 := Op.ext (A := cwOp (A 1) * P (Fin.castSucc 1) * (cwOp (B 1) * P (Fin.succ 1)) +
    cwOp (B 2) * P (Fin.succ 2) * (cwOp (A 2) * P (Fin.castSucc 2)))
    fun p f => (h p).rowm 1 (h p).r1 f
  r2 := Op.ext (A := cwOp (A 2) * P (Fin.castSucc 2) * (cwOp (B 2) * P (Fin.succ 2)))
    fun p f => (h p).row2 f

lemma krow_sq (P : Lay → Op S) (A B : Fin 3 → CW)
    (h : ∀ p, Row (fun L => (P L).sem p) A B) (n : Fin 2)
    (hs : (A n.succ).mul (A n.castSucc) = fun _ _ _ _ => 0) :
    (cwOp (A n.succ) * P n.succ.castSucc).ker * (cwOp (A n.castSucc) * P n.castSucc.castSucc).ker
      = 0 := by
  rw [← Fin.succ_castSucc]
  exact Op.ext (A := cwOp (A n.succ) * P n.castSucc.succ *
    (cwOp (A n.castSucc) * P n.castSucc.castSucc)) (B := 0) fun p f => (h p).rowsq n hs f

lemma krow_sq' (P : Lay → Op S) (A B : Fin 3 → CW)
    (h : ∀ p, Row (fun L => (P L).sem p) A B) (n : Fin 2)
    (hs : (B n.castSucc).mul (B n.succ) = fun _ _ _ _ => 0) :
    (cwOp (B n.castSucc) * P n.castSucc.succ).ker * (cwOp (B n.succ) * P n.succ.succ).ker
      = 0 :=
  Op.ext (A := cwOp (B n.castSucc) * P n.succ.castSucc *
    (cwOp (B n.succ) * P n.succ.succ)) (B := 0) fun p f => (h p).rowsq' n hs f

end KR2

end GapLabelling.Arith.Dat
end
end
