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

public import GapLabelling.Oper.Half
public import GapLabelling.Shared.Datum

@[expose] public section

section
/-!
# Half the Euler characteristic of a datum is a trace
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace GapLabelling.Oper

open MeasureTheory GapLabelling.Shared Filter Topology ContinuousLinearMap Pert
open scoped InnerProductSpace ENNReal ComplexConjugate

noncomputable section

/-- `p * e : e → p` and `e * p : p → e` are mutually inverse. -/
def Iso {R : Type*} [Ring R] (e p : R) : Prop := e * (p * e) = e ∧ p * (e * p) = p

section
variable {R : Type*} [Ring R]

theorem Iso.back {e p x : R} (h : Iso e p) (hx : e * x = x) : e * (p * x) = x := by
  have : e * p * e = e := by rw [mul_assoc, h.1]
  rw [← hx, ← mul_assoc, ← mul_assoc, this]

/-- Replace the spaces of the de Rham complex by isomorphic ones. -/
def mvK (Z : Dbl R) (K : Fin 3 → R) : Dbl R :=
  { Z with
    k := K
    r := fun l => Z.r l * (Z.k l * K l)
    hr := fun l => K l * Z.hr l }

theorem mvK_ok {Z : Dbl R} {K : Fin 3 → R} (hZ : Z.Ok) (hK : ∀ l, Iso (Z.k l) (K l))
    (iK : ∀ l, K l * K l = K l) (d1 : ∀ l, Z.dk l * K l.castSucc = Z.dk l)
    (d2 : ∀ l, K l.succ * Z.dk l = Z.dk l) : (mvK Z K).Ok := {
  k_idem := iK
  s_idem := hZ.s_idem
  c_idem := hZ.c_idem
  dk_maps := fun l => ⟨d1 l, d2 l⟩
  d_maps := hZ.d_maps
  r_maps := fun l => ⟨by simp only [mvK, mul_assoc, iK],
      by simp only [mvK, ← mul_assoc, (hZ.r_maps l).2]⟩
  e_maps := hZ.e_maps
  hr_maps := fun l => ⟨by simp only [mvK, mul_assoc, (hZ.hr_maps l).1],
      by simp only [mvK, ← mul_assoc, iK]⟩
  he_maps := hZ.he_maps
  b_maps := hZ.b_maps
  inc_maps := hZ.inc_maps
  pr_maps := hZ.pr_maps
  h_maps := hZ.h_maps
  dk_sq := hZ.dk_sq
  d_sq := hZ.d_sq
  e_sq := hZ.e_sq
  e_r := fun l => by simp only [mvK, ← mul_assoc, hZ.e_r, zero_mul]
  b_sq := hZ.b_sq
  r_comm := fun l => by
      have e1 : Z.r l.succ * Z.dk l * (Z.k l.castSucc * K l.castSucc) = Z.r l.succ * Z.dk l := by
        rw [mul_assoc, ← mul_assoc (Z.dk l), (hZ.dk_maps l).1, d1]
      have e2 : Z.r l.succ * (Z.k l.succ * K l.succ) * Z.dk l = Z.r l.succ * Z.dk l := by
        rw [mul_assoc, mul_assoc, d2, (hZ.dk_maps l).2]
      simp only [mvK]
      rw [e2, ← mul_assoc, hZ.r_comm, e1]
  e_comm := hZ.e_comm
  inc_comm := hZ.inc_comm
  inc_d := hZ.inc_d
  row_k := fun l => by
      simp only [mvK]
      rw [mul_assoc, ← mul_assoc (Z.hr l), hZ.row_k, ← mul_assoc (Z.k l), hZ.k_idem, (hK l).2]
  row_0 := fun l => by
      simp only [mvK]
      rw [mul_assoc, mul_assoc, ← mul_assoc (K l), iK, (hK l).back (hZ.hr_maps l).2, hZ.row_0]
  row_1 := hZ.row_1
  row_2 := hZ.row_2
  col_c := hZ.col_c
  col_0 := hZ.col_0
  col_1 := hZ.col_1
  col_2 := hZ.col_2
  }

theorem mvK_in {Z : Dbl R} {K : Fin 3 → R} {B : Subring R} (hB : Z.In B) (mK : ∀ l, K l ∈ B) :
    (mvK Z K).In B :=
  { hB with
    k := mK
    r := fun l => mul_mem (hB.r l) (mul_mem (hB.k l) (mK l))
    hr := fun l => mul_mem (mK l) (hB.hr l) }

end

namespace Frame

variable {n : ℕ} {X : Type} [MeasurableSpace X] {μ : Measure X} {ι E : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {Φ : Frame n μ ι E}
  [TopologicalSpace X] [AddAction (Lattice n) X]
  [IsFiniteMeasure μ] [OpensMeasurableSpace X] [CompactSpace X] [Invariant n μ]
  [ContinuousVAdd (Lattice n) X]

theorem half_euler_of_idem (Z : Dbl (E →L[ℂ] E)) (hZ : Z.Ok) (hB : Z.In Φ.Mult.toSubring)
    (tc : ∀ i, Z.c i ∈ Φ.TC) {q w a j : E →L[ℂ] E} (hq : q * q = q) (mq : q ∈ Φ.Mult)
    (sw : Φ.Sub w) (ma : Mp q w a) (maa : a ∈ Φ.Mult) (cj : Φ.CStr w j)
    (gr : star a * j * a = 0) (c : AntiInv E)
    (hV : ∀ i x, c.toFun (Φ.V i x) = Φ.V i (lpConj.toFun x))
    (cq : c.op q = q) (cw : c.op w = w) (ca : c.op a = a) (cjj : c.op j = j)
    (hk : Z.k = ![q, w, star q]) (hd : Z.dk = ![a, star a * j]) :
    (Φ.tr (Z.c 0) - Φ.tr (Z.c 1) + Φ.tr (Z.c 2)) / 2 ∈ traceRange n μ := by
  have hsq : star q * star q = star q := by rw [← star_mul, hq]
  obtain ⟨P, sP, rP⟩ := exists_rangeProj hsq (star_mem mq)
  have pq : P * q = P := by
    have := congrArg star rP.1; rwa [star_mul, star_star, sP.adj] at this
  have qp : q * P = q := by
    have := congrArg star rP.2; rwa [star_mul, star_star, sP.adj] at this
  have ap : a * P = a := by rw [← ma.1, mul_assoc, qp, ma.1]
  have pa : P * (star a * j) = star a * j := by rw [← mul_assoc, ← sP.adj, ← star_mul, ap]
  have i0 : Iso q P := ⟨by rw [pq, qp], by rw [qp, pq]⟩
  have i1 : Iso w w := ⟨by rw [sw.idem, sw.idem], by rw [sw.idem, sw.idem]⟩
  have i2 : Iso (star q) P := ⟨by rw [rP.2, hsq], by rw [rP.1, sP.idem]⟩
  have sK : ∀ l, Φ.Sub (![P, w, P] l) := Fin.forall_fin_succ.2 ⟨sP, Fin.forall_fin_two.2 ⟨sw, sP⟩⟩
  have ok := mvK_ok (K := ![P, w, P]) hZ
    (by rw [hk]; exact Fin.forall_fin_succ.2 ⟨i0, Fin.forall_fin_two.2 ⟨i1, i2⟩⟩)
    (fun l => (sK l).idem)
    (by rw [hd]; exact Fin.forall_fin_two.2 ⟨ap, by
      change star a * j * w = _; rw [mul_assoc, cj.mor.right]; rfl⟩)
    (by rw [hd]; exact Fin.forall_fin_two.2 ⟨ma.2, pa⟩)
  exact half_euler (mvK Z ![P, w, P]) ok (mvK_in hB fun l => (sK l).mem) tc
    ⟨sP, sw, maa, ap, ma.2⟩ cj gr c hV (sP.op_eq rP c (by rw [c.op_star, cq])) cw ca cjj rfl hd

end Frame


variable {o : Off} {τ κ : Type} [Fintype τ]


theorem op_mp {A B C : Ker o τ (HSum κ ℂ)} (h : Maps A B C) : Mp A.op B.op C.op :=
  ⟨by rw [← Ker.op_mul, h.1], by rw [← Ker.op_mul, h.2]⟩

theorem op_mm {A B C : Ker o τ (HSum κ ℂ)} (h : A * B = C) : A.op * B.op = C.op := by
  rw [← Ker.op_mul, h]

theorem op_mz {A B : Ker o τ (HSum κ ℂ)} (h : A * B = 0) : A.op * B.op = 0 := by
  rw [← Ker.op_mul, h, Ker.op_zero]

theorem op_mc {A B C D : Ker o τ (HSum κ ℂ)} (h : A * B = C * D) :
    A.op * B.op = C.op * D.op := by rw [← Ker.op_mul, ← Ker.op_mul, h]

theorem op_ms {A B C D F : Ker o τ (HSum κ ℂ)} (h : A * B + C * D = F) :
    A.op * B.op + C.op * D.op = F.op := by rw [← Ker.op_mul, ← Ker.op_mul, ← Ker.op_add, h]

/-- The operators of a datum. -/
def dblOf (X : Datum o τ κ) : Dbl (Big o τ κ →L[ℂ] Big o τ κ) where
  k := ![X.q.op, X.w.op, star X.q.op]
  dk := ![X.a.op, star X.a.op * X.j.op]
  s := fun i l => (X.s i l).op
  d := fun i l => (X.d i l).op
  r := fun i => (X.r i).op
  e := fun i l => (X.e i l).op
  hr := fun i => (X.hr i).op
  he := fun i l => (X.he i l).op
  c := fun i => (X.c i).op
  b := fun i => (X.b i).op
  inc := fun i => (X.inc i).op
  pr := fun i => (X.pr i).op
  h := fun i l => (X.h i l).op

theorem dblOf_k (X : Datum o τ κ) (l : Fin 3) : (dblOf X).k l = (X.k l).op := by
  fin_cases l
  · rfl
  · rfl
  · exact (Ker.op_star _).symm

theorem dblOf_dk (X : Datum o τ κ) (l : Fin 2) : (dblOf X).dk l = (X.dk l).op := by
  fin_cases l
  · rfl
  · change star X.a.op * X.j.op = (star X.a * X.j).op
    rw [Ker.op_mul, Ker.op_star]

theorem dblOf_ok {X : Datum o τ κ} (hX : X.Valid) : (dblOf X).Ok := {
  k_idem := Fin.forall_fin_succ.2 ⟨op_mm hX.q_idem, Fin.forall_fin_two.2 ⟨op_mm hX.w_idem,
    show star X.q.op * star X.q.op = star X.q.op by rw [← star_mul, op_mm hX.q_idem]⟩⟩
  s_idem := fun i l => op_mm (hX.s_idem i l)
  c_idem := fun i => op_mm (hX.c_idem i)
  dk_maps := Fin.forall_fin_two.2 ⟨op_mp hX.a_maps,
    show Mp X.w.op (star X.q.op) (star X.a.op * X.j.op) from
      ⟨by rw [mul_assoc, op_mm hX.j_maps.1],
        by rw [← mul_assoc, ← star_mul, op_mm hX.a_maps.1]⟩⟩
  d_maps := fun i l => op_mp (hX.d_maps i l)
  r_maps := fun l => by rw [dblOf_k]; exact op_mp (hX.r_maps l)
  e_maps := fun i l => op_mp (hX.e_maps i l)
  hr_maps := fun l => by rw [dblOf_k]; exact op_mp (hX.hr_maps l)
  he_maps := fun i l => op_mp (hX.he_maps i l)
  b_maps := fun i => op_mp (hX.b_maps i)
  inc_maps := fun i => op_mp (hX.inc_maps i)
  pr_maps := fun i => op_mp (hX.pr_maps i)
  h_maps := fun i l => op_mp (hX.h_maps i l)
  dk_sq := show star X.a.op * X.j.op * X.a.op = 0 by rw [← Ker.op_star]; exact op_mz (A := star X.a * X.j) hX.green |> fun h => by rwa [Ker.op_mul] at h
  d_sq := fun i => op_mz (hX.d_sq i)
  e_sq := fun l => op_mz (hX.e_sq l)
  e_r := fun l => op_mz (hX.e_r l)
  b_sq := op_mz hX.b_sq
  r_comm := fun l => by rw [dblOf_dk]; exact op_mc (hX.r_comm l)
  e_comm := fun i l => op_mc (hX.e_comm i l)
  inc_comm := fun i => op_mc (hX.inc_comm i)
  inc_d := fun i => op_mz (hX.inc_d i)
  row_k := fun l => by rw [dblOf_k]; exact op_mm (hX.row_k l)
  row_0 := fun l => op_ms (hX.row_0 l)
  row_1 := fun l => op_ms (hX.row_1 l)
  row_2 := fun l => op_mm (hX.row_2 l)
  col_c := fun i => op_mm (hX.col_c i)
  col_0 := fun i => op_ms (hX.col_0 i)
  col_1 := fun i => op_ms (hX.col_1 i)
  col_2 := fun i => op_mm (hX.col_2 i)
  }

variable [Countable κ]

theorem dblOf_in (X : Datum o τ κ) : (dblOf X).In (bigFrame o τ κ).Mult.toSubring := {
  k := fun l => by rw [dblOf_k]; exact Ker.op_mem_mult _
  dk := fun l => by rw [dblOf_dk]; exact Ker.op_mem_mult _
  s := fun _ _ => Ker.op_mem_mult _
  d := fun _ _ => Ker.op_mem_mult _
  r := fun _ => Ker.op_mem_mult _
  e := fun _ _ => Ker.op_mem_mult _
  hr := fun _ => Ker.op_mem_mult _
  he := fun _ _ => Ker.op_mem_mult _
  c := fun _ => Ker.op_mem_mult _
  b := fun _ => Ker.op_mem_mult _
  inc := fun _ => Ker.op_mem_mult _
  pr := fun _ => Ker.op_mem_mult _
  h := fun _ _ => Ker.op_mem_mult _
  }

/-- **Half the Euler characteristic of a valid datum is a trace.** -/
theorem datumIndex : DatumIndex := by
  intro o τ κ _ _ X hX
  obtain ⟨rq, rw', ra, rj⟩ := hX.real
  have sw : (bigFrame o τ κ).Sub X.w.op :=
    ⟨⟨op_mm hX.w_idem, show star X.w.op = X.w.op by rw [← Ker.op_star, hX.w_star]⟩,
      Ker.op_mem_mult _⟩
  have cj : (bigFrame o τ κ).CStr X.w.op X.j.op :=
    ⟨Frame.mor_of_mp sw sw (op_mp hX.j_maps) (Ker.op_mem_mult _),
      by rw [op_mm hX.j_sq, Ker.op_neg], by rw [← Ker.op_star, hX.j_star, Ker.op_neg]⟩
  have := Frame.half_euler_of_idem (dblOf X) (dblOf_ok hX) (dblOf_in X)
    (fun i => Ker.op_mem_tc _ (hX.c_fin i)) (op_mm hX.q_idem) (Ker.op_mem_mult _) sw
    (op_mp hX.a_maps) (Ker.op_mem_mult _) cj (dblOf_ok hX).dk_sq
    ((vConj (kConj κ)).pi (τ × Idx))
    (fun a x => by rw [nestFrame_V, nestFrame_V, AntiInv.pi_incl, vConj_tens])
    (X.q.conj_op rq) (X.w.conj_op rw') (X.a.conj_op ra) (X.j.conj_op rj) rfl rfl
  change ((bigFrame o τ κ).tr (X.c 0).op - (bigFrame o τ κ).tr (X.c 1).op +
    (bigFrame o τ κ).tr (X.c 2).op) / 2 ∈ _ at this
  rwa [Ker.tr_op _ (hX.c_fin 0), Ker.tr_op _ (hX.c_fin 1), Ker.tr_op _ (hX.c_fin 2)] at this

end

end GapLabelling.Oper
end
