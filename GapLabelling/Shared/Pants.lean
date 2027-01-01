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

public import GapLabelling.Shared.Piece

@[expose] public section

section
/-!
# The pair of pants
-/

noncomputable section

namespace GapLabelling.Shared

open MeasureTheory Set GapLabelling.Arith

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Pants

/-- Corners of the model: slot and offset. -/
def cv : Fin 5 → Fin 3 → Fin 3 × ℤ × ℤ :=
  ![![(1, 0, 0), (0, -1, 0), (0, 0, 0)],
    ![(0, 0, 0), (2, 1, 1), (2, 0, 0)],
    ![(2, 0, 0), (1, 0, -1), (1, 0, 0)],
    ![(0, 0, 0), (2, 0, 0), (1, 0, 0)],
    ![(1, 0, 0), (2, 0, 1), (0, -1, 0)]]

def cb : Fin 5 → Fin 3 → Bool :=
  ![![false, true, false], ![false, true, false], ![false, true, false],
    ![false, false, false], ![false, false, false]]

/-- Opposite sides: type, side, shift of the anchor. -/
def ct : Fin 5 → Fin 3 → Fin 5 × Fin 3 × ℤ × ℤ :=
  ![![(4, 2, 0, 0), (0, 1, 0, 0), (3, 2, 0, 0)],
    ![(4, 1, 1, 0), (1, 1, 0, 0), (3, 0, 0, 0)],
    ![(4, 0, 0, -1), (2, 1, 0, 0), (3, 1, 0, 0)],
    ![(1, 2, 0, 0), (2, 2, 0, 0), (0, 2, 0, 0)],
    ![(2, 0, 0, 1), (1, 0, -1, 0), (0, 0, 0, 0)]]

def cr : Fin 5 → Fin 3 → ℕ :=
  ![![2, 0, 4], ![2, 0, 4], ![2, 0, 4], ![3, 3, 3], ![1, 1, 1]]

/-- Outgoing boundary side of each slot: type and shift of the anchor. -/
def co : Fin 3 → Fin 5 × ℤ × ℤ := ![(0, 1, 0), (2, 0, 1), (1, -1, -1)]

/-- Step of each slot in model coordinates. -/
def cs : Fin 3 → ℤ × ℤ := ![(1, 0), (0, 1), (-1, -1)]

lemma tab_tw : ∀ t k, cb t k = false →
    let u := ct t k
    let w := ct u.1 u.2.1
    cb u.1 u.2.1 = false ∧ w.1 = t ∧ w.2.1 = k ∧ u.2.2.1 + w.2.2.1 = 0 ∧ u.2.2.2 + w.2.2.2 = 0 ∧
    (u.1, u.2.1) ≠ (t, k) ∧
    (cv u.1 (u.2.1 + 1)).1 = (cv t k).1 ∧
    (cv u.1 (u.2.1 + 1)).2.1 + u.2.2.1 = (cv t k).2.1 ∧
    (cv u.1 (u.2.1 + 1)).2.2 + u.2.2.2 = (cv t k).2.2 ∧
    cr u.1 (u.2.1 + 1) < cr t k := by decide

lemma tab_bd : ∀ t k, cb t k = true →
    let v := cv t k
    let w := cv t (k + 1)
    w.1 = v.1 ∧ w.2.1 = v.2.1 + (cs v.1).1 ∧ w.2.2 = v.2.2 + (cs v.1).2 ∧
    k = 1 ∧ (co v.1).1 = t ∧ v.2.1 + (co v.1).2.1 = 0 ∧ v.2.2 + (co v.1).2.2 = 0 := by decide

lemma tab_out : ∀ s, cb (co s).1 1 = true ∧ (cv (co s).1 1).1 = s ∧
    (cv (co s).1 1).2.1 + (co s).2.1 = 0 ∧ (cv (co s).1 1).2.2 + (co s).2.2 = 0 := by decide

lemma tab_r : ∀ t k, cr t k ≤ 4 := by decide

lemma tab_nb : ∀ t : Fin 5, (Finset.univ.filter fun k => cb t k = true).card =
    if t.val < 3 then 1 else 0 := by decide

structure Par where
  B : Base
  a : Lam
  b : Lam
  ha : ¬ Dep B.x B.c a
  hb : ¬ Dep B.x B.c b
  hab : ¬ Dep B.x B.c (a + b)

lemma even_aux (w : ℤ) : Even (NN ^ 2 * w - w) := by
  rw [← sub_one_mul]; exact (odd_NN.pow.sub_odd odd_one).mul_right w

lemma holds_abs (x c : Lam) : ∃ z, Holds (-|dt x c|) z ∧ Even (z - u0 x c) := by
  rw [dt_eq]
  have h := holds_emb (odet x c)
  have he := even_aux (u0 x c)
  rcases le_total 0 (emb (odet x c)) with h0 | h0
  · refine ⟨-(NN ^ 2 * u0 x c), by rw [abs_of_nonneg h0]; exact h.neg, ?_⟩
    have : -(NN ^ 2 * u0 x c) - u0 x c = -(NN ^ 2 * u0 x c - u0 x c) - 2 * u0 x c := by ring
    rw [this]; exact he.neg.sub (even_two_mul _)
  · refine ⟨NN ^ 2 * u0 x c, by rw [abs_of_nonpos h0, neg_neg]; exact h, he⟩

namespace Par
variable (q : Par)

/-- The vector with model coordinates `(m, n)`. -/
def o (m n : ℤ) : Lam := zs m q.a + zs n q.b

lemma o_add (m n m' n' : ℤ) : q.o (m + m') (n + n') = q.o m n + q.o m' n' := by
  simp only [o, zs_add]; abel

lemma o_zero : q.o 0 0 = 0 := by simp [o]
lemma o_a : q.o (cs 0).1 (cs 0).2 = q.a := by simp [o, cs]
lemma o_b : q.o (cs 1).1 (cs 1).2 = q.b := by simp [o, cs]
lemma o_c : q.o (cs 2).1 (cs 2).2 = -(q.a + q.b) := by simp [o, cs]; abel

lemma nd (s : Fin 3) : ¬ Dep q.B.x q.B.c (q.o (cs s).1 (cs s).2) := by
  fin_cases s
  · exact (congrArg (fun v => ¬ Dep q.B.x q.B.c v) q.o_a).mpr q.ha
  · exact (congrArg (fun v => ¬ Dep q.B.x q.B.c v) q.o_b).mpr q.hb
  · exact (congrArg (fun v => ¬ Dep q.B.x q.B.c v) q.o_c).mpr (not_dep_neg q.hab)

/-- The present point at model offset `(m, n)` from `g`. -/
def pt (p : Pl) (g : Lam) (m n : ℤ) : Lam := q.B.rp p (g + q.o m n)

lemma pt_pt {p : Pl} {g : Lam} {m n m' n' M N : ℤ} (h1 : m + m' = M) (h2 : n + n' = N) :
    q.pt p (q.pt p g m n) m' n' = q.pt p g M N := by
  rw [pt, pt, pt, Base.rp_rp_add, add_assoc, ← o_add, h1, h2]

lemma pt_pt0 {p : Pl} {g : Lam} {m n m' n' : ℤ} (hg : q.B.Pres p g) (h1 : m + m' = 0)
    (h2 : n + n' = 0) : q.pt p (q.pt p g m n) m' n' = g := by
  rw [q.pt_pt h1 h2, pt, o_zero, add_zero, Base.rp_self hg]

lemma pt_mv (h : Lam) (p : Pl) (g : Lam) (m n : ℤ) :
    q.pt (p + proj h) (g + h) m n = q.pt p g m n + h := by
  rw [pt, pt, add_right_comm, Base.rp_add]

lemma loc_pt (m n : ℤ) : LocOn (fun p => q.B.Pres p 0) fun p => q.pt p 0 m n :=
  locOn_rp q.B (Base.loc_pres 0) (q.B.bdd_pres 0) _

def raw : Raw (Fin 3) (Fin 5) where
  slot s := ⟨q.B, q.o (cs s).1 (cs s).2, q.nd s⟩
  on p _ g := q.B.Pres p g
  vert p d := ((cv d.1 d.2.2).1, q.pt p d.2.1 (cv d.1 d.2.2).2.1 (cv d.1 d.2.2).2.2)
  bd := cb
  twin p d := ((ct d.1 d.2.2).1,
    q.pt p d.2.1 (ct d.1 d.2.2).2.2.1 (ct d.1 d.2.2).2.2.2, (ct d.1 d.2.2).2.1)
  out p s g := ((co s).1, q.pt p g (co s).2.1 (co s).2.2, 1)

lemma euler_raw : q.raw.euler = -|dt q.B.x q.B.c| := by
  have h : ∀ t : Fin 5, q.raw.nb t = if t.val < 3 then 1 else 0 := tab_nb
  have e : ∀ t, area (fun p => q.raw.on p t 0) = |dt q.B.x q.B.c| := fun t => q.B.area_pres
  simp only [Raw.euler, h, e, Fin.sum_univ_five]
  norm_num
  ring

def piece : Piece (Fin 3) (Fin 5) where
  toRaw := q.raw
  on_mv h p _ g := Base.pres_add h p g
  vert_mv h p d _ := by simp only [raw, Sd.mv_fst, Sd.mv_g, Sd.mv_k, pt_mv]
  twin_mv h p d _ _ := by simp only [raw, Sd.mv, pt_mv]
  out_mv h p s g _ := by simp only [raw, Sd.mv, pt_mv]
  loc_on _ := Base.loc_pres 0
  bdd_on _ := q.B.bdd_pres 0
  loc_vert t k := (q.loc_pt _ _).map fun g => ((cv t k).1, g)
  loc_twin t k _ := (q.loc_pt _ _).map fun g => ((ct t k).1, g, (ct t k).2.1)
  loc_out s := (q.loc_pt _ _).map fun g => ((co s).1, g, (1 : Fin 3))
  bd_edge p d _ hd := by
    obtain ⟨t, g, k⟩ := d
    obtain ⟨h1, h2, h3, -⟩ := tab_bd t k hd
    exact ⟨h1, Base.pres_rp _ _, (q.pt_pt h2.symm h3.symm).symm⟩
  out_vert p d hg hd := by
    obtain ⟨t, g, k⟩ := d
    obtain ⟨-, -, -, rfl, h4, h5, h6⟩ := tab_bd t k hd
    simp only [raw, h4, q.pt_pt0 hg h5 h6]
  out_spec p s g hg := by
    obtain ⟨h1, h2, h3, h4⟩ := tab_out s
    exact ⟨Base.pres_rp _ _, h1, Prod.ext h2 (q.pt_pt0 hg (by rw [add_comm]; exact h3)
      (by rw [add_comm]; exact h4))⟩
  twin_on p d _ hd := ⟨Base.pres_rp _ _, (tab_tw d.1 d.2.2 hd).1⟩
  twin_twin p d hg hd := by
    obtain ⟨t, g, k⟩ := d
    obtain ⟨-, h1, h2, h3, h4, -⟩ := tab_tw t k hd
    simp only [raw, h1, h2, q.pt_pt0 hg h3 h4]
  twin_ne p d _ hd e := by
    obtain ⟨t, g, k⟩ := d
    obtain ⟨-, -, -, -, -, h5, -⟩ := tab_tw t k hd
    simp only [raw, Prod.mk.injEq] at e
    exact h5 (by rw [e.1, e.2.2])
  twin_vert p d _ hd := by
    obtain ⟨t, g, k⟩ := d
    obtain ⟨-, -, -, -, -, -, h6, h7, h8, -⟩ := tab_tw t k hd
    exact Prod.ext h6 (q.pt_pt (by rw [add_comm]; exact h7) (by rw [add_comm]; exact h8))
  rank _ d := cr d.1 d.2.2
  K := 4
  rank_le _ d _ := tab_r _ _
  rank_lt _ d _ hd := (tab_tw d.1 d.2.2 hd).2.2.2.2.2.2.2.2.2
  z := (holds_abs q.B.x q.B.c).choose
  holds := by rw [euler_raw]; exact (holds_abs q.B.x q.B.c).choose_spec.1

lemma cyc_raw : q.raw.cyc = (Trail.raw q.B q.a q.ha).cyc + (Trail.raw q.B q.b q.hb).cyc -
    (Trail.raw q.B (q.a + q.b) q.hab).cyc := by
  simp only [Raw.cyc, Fin.sum_univ_three, sub_eq_add_neg, ← Trail.cyc_rev]
  rw [Trail.cyc_congr (s := q.raw.slot 0) (t := Trail.raw q.B q.a q.ha) rfl q.o_a,
    Trail.cyc_congr (s := q.raw.slot 1) (t := Trail.raw q.B q.b q.hb) rfl q.o_b,
    Trail.cyc_congr (s := q.raw.slot 2) (t := (Trail.raw q.B (q.a + q.b) q.hab).rev) rfl q.o_c]

end Par
end Pants

theorem pantsExist : PantsExist := by
  intro x c a b ha hb hab
  have hx := Base.mk'_x x c ha.1
  have hc := Base.mk'_c x c ha.1
  have tr : ∀ {v}, ¬ Dep x c v → ¬ Dep (Base.mk' x c ha.1).x (Base.mk' x c ha.1).c v :=
    fun h => by rw [hx, hc]; exact h
  let q : Pants.Par := ⟨Base.mk' x c ha.1, a, b, tr ha.2, tr hb.2, tr hab.2⟩
  refine ⟨⟨_, _, q.piece⟩, ?_, ?_⟩
  · change q.raw.cyc = _ ∨ q.raw.cyc = _
    rw [q.cyc_raw, tcyc_raw ha q.ha, tcyc_raw hb q.hb, tcyc_raw hab q.hab]
    split_ifs
    · exact Or.inl rfl
    · right; simp only [q]; abel
  · have := (Pants.holds_abs q.B.x q.B.c).choose_spec.2
    have e : u0 q.B.x q.B.c = u0 x c := by simp only [q, hx, hc]
    exact e ▸ this

end GapLabelling.Shared
end
end
