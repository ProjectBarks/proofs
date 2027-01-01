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

public import GapLabelling.Shared.Tile

@[expose] public section

section
/-!
# Area of tiles, canonical bases, oriented path systems and their free group
-/

noncomputable section

namespace GapLabelling.Shared

open MeasureTheory Set GapLabelling.Arith Module

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-! ### Area -/

/-- Area of the set where `P` holds. -/
def area (P : Pl → Prop) : ℝ := ∫ p, ({p | P p} : Set Pl).indicator (fun _ => (1 : ℝ)) p

lemma integrable_area {P : Pl → Prop} (hP : Loc P) (hb : Bdd P) :
    Integrable (({p | P p} : Set Pl).indicator fun _ => (1 : ℝ)) := by
  classical
  have e : ({p | P p} : Set Pl).indicator (fun _ => (1 : ℝ)) = fun p => if P p then 1 else 0 := by
    funext p; simp [indicator]
  rw [e]
  exact integrable_of_loc (hP.map fun a => if a then (1 : ℝ) else 0)
    (hb.mono fun p hp => by by_contra h; simp [h] at hp)

lemma area_eq {P : Pl → Prop} (hP : Loc P) : area P = (volume {p | P p}).toReal := by
  rw [area, integral_indicator_const _ hP.measurableSet]; simp [Measure.real]

lemma area_slabs {i j : Fin 9} (hij : i ≠ j) {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) :
    (volume {p : Pl | (0 ≤ ht i p ∧ ht i p < A) ∧ (0 ≤ ht j p ∧ ht j p < C)}).toReal =
      A * C / |ndet i j| := by
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    !![emb (nrm i).1, emb (nrm i).2; emb (nrm j).1, emb (nrm j).2]
  let f : Pl →ₗ[ℝ] Pl := Matrix.toLin (Basis.finTwoProd ℝ) (Basis.finTwoProd ℝ) M
  have hdet : LinearMap.det f = ndet i j := by
    simp [f, M, LinearMap.det_toLin, Matrix.det_fin_two, ndet]
  have e : {p : Pl | (0 ≤ ht i p ∧ ht i p < A) ∧ (0 ≤ ht j p ∧ ht j p < C)} =
      f ⁻¹' (Ico (off i) (off i + A) ×ˢ Ico (off j) (off j + C)) := by
    ext p
    simp only [mem_setOf_eq, mem_preimage, mem_prod, mem_Ico, f, M,
      Matrix.toLin_finTwoProd_apply, ht, ellR, sub_nonneg]
    constructor <;> rintro ⟨⟨h1, h2⟩, h3, h4⟩ <;>
      exact ⟨⟨h1, by linarith⟩, h3, by linarith⟩
  rw [e, Measure.addHaar_preimage_linearMap _ (hdet ▸ ndet_ne_zero hij),
    Measure.volume_eq_prod, Measure.prod_prod]
  simp only [Real.volume_Ico, add_sub_cancel_left, ENNReal.toReal_mul, abs_inv]
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal hA,
    ENNReal.toReal_ofReal hC, hdet]
  ring

lemma Base.area_pres (B : Base) : area (fun p => B.Pres p 0) = |dt B.x B.c| := by
  rw [area_eq (Base.loc_pres 0)]
  have e : {p | B.Pres p 0} = {p : Pl | (0 ≤ ht B.i p ∧ ht B.i p < |eta B.i B.c|) ∧
      (0 ≤ ht B.j p ∧ ht B.j p < |eta B.j B.x|)} := by
    ext p; simp [Base.Pres, InSlab]
  rw [e, area_slabs B.ne (abs_nonneg _) (abs_nonneg _), div_eq_iff (abs_ne_zero.2
    (ndet_ne_zero B.ne)), mul_comm (|dt _ _|), ← abs_mul, ← abs_mul, ndet_mul_dt, B.eta_x]
  simp [mul_comm]

/-! ### Canonical bases -/

/-- The family of `x`, if any. -/
def famOf (x : Lam) : Fin 9 := Classical.epsilon fun i => ell i x = 0

lemma ell_famOf {x : Lam} (h : ∃ i, ell i x = 0) : ell (famOf x) x = 0 :=
  Classical.epsilon_spec h

lemma famOf_eq {i : Fin 9} {x : Lam} (h0 : x ≠ 0) (h : ell i x = 0) : famOf x = i :=
  fam_unique h0 (ell_famOf ⟨i, h⟩) h

/-- A family other than `i`. -/
def other (i : Fin 9) : Fin 9 := if i = 8 then 0 else 8

lemma other_ne (i : Fin 9) : other i ≠ i := by
  unfold other; split_ifs with h
  · subst h; decide
  · exact Ne.symm h

lemma ne_zero_left {x c : Lam} (h : odet x c ≠ 0) : x ≠ 0 := by
  rintro rfl; apply h; rw [← dt_eq_zero]; simp [dt, pdet]

lemma ne_zero_right {x c : Lam} (h : odet x c ≠ 0) : c ≠ 0 := by
  rintro rfl; apply h; rw [← dt_eq_zero]; simp [dt, pdet]

lemma ell_ne_of_dt {i : Fin 9} {x c : Lam} (hx : ell i x = 0) (h : dt x c ≠ 0) :
    ell i c ≠ 0 := fun hc => h (by rw [dt_eq_along hx, eta_of_eq_zero hc, mul_zero])

/-- The second family of the canonical base of `(x, c)`. -/
def secOf (x c : Lam) : Fin 9 :=
  open Classical in if ∃ j, ell j c = 0 then famOf c else other (famOf x)

lemma secOf_eq {x c : Lam} (hc : ∃ j, ell j c = 0) : secOf x c = famOf c := if_pos hc

lemma famOf_ne_secOf {x c : Lam} (h : IsBase x c) : famOf x ≠ secOf x c := by
  unfold secOf
  split_ifs with hc
  · intro e
    exact ell_ne_of_dt (ell_famOf h.2) (mt dt_eq_zero.1 h.1) (e ▸ ell_famOf hc)
  · exact (other_ne _).symm

/-- The canonical base of `(x, c)`. -/
def Base.mk' (x c : Lam) (h : IsBase x c) : Base :=
  ⟨famOf x, secOf x c, x, c, famOf_ne_secOf h, ell_famOf h.2, ne_zero_left h.1,
    ell_ne_of_dt (ell_famOf h.2) (mt dt_eq_zero.1 h.1)⟩

@[simp] lemma Base.mk'_x (x c : Lam) (h : IsBase x c) : (Base.mk' x c h).x = x := rfl
@[simp] lemma Base.mk'_c (x c : Lam) (h : IsBase x c) : (Base.mk' x c h).c = c := rfl
@[simp] lemma Base.mk'_i (x c : Lam) (h : IsBase x c) : (Base.mk' x c h).i = famOf x := rfl

lemma Base.mk'_j (x c : Lam) (h : IsBase x c) (hc : ∃ j, ell j c = 0) :
    (Base.mk' x c h).j = famOf c := secOf_eq hc

lemma Base.pres_exch {x c : Lam} (h : IsBase x c) (h' : IsBase c x) (p : Pl) (g : Lam) :
    (Base.mk' c x h').Pres p g ↔ (Base.mk' x c h).Pres p g := by
  simp only [Base.Pres, Base.mk'_i, Base.mk'_x, Base.mk'_c, Base.mk'_j x c h h'.2,
    Base.mk'_j c x h' h.2]
  exact and_comm

lemma Base.rp_exch {x c : Lam} (h : IsBase x c) (h' : IsBase c x) (p : Pl) (g : Lam) :
    (Base.mk' c x h').rp p g = (Base.mk' x c h).rp p g := by
  obtain ⟨m, n, e⟩ := Base.exists_rp (B := Base.mk' x c h) p g
  have hp := (Base.pres_exch h h' p _).2 (Base.pres_rp (B := Base.mk' x c h) p g)
  rw [e] at hp ⊢
  simp only [Base.mk'_x, Base.mk'_c] at hp ⊢
  have e2 : g + zs n c + zs m x = g + zs m x + zs n c := by abel
  have := Base.rp_eq (B := Base.mk' c x h') (g := g) (m := n) (n := m) (p := p)
  simp only [Base.mk'_x, Base.mk'_c, e2] at this
  exact this hp

/-! ### Oriented path systems -/

/-- An oriented path system: edges from each present `g` to `rp (g + y)`. -/
structure Trail where
  B : Base
  y : Lam
  hy : ¬ Dep B.x B.c y

/-- The edges of an oriented path system at each point. -/
abbrev Graph : Type := Pl → Lam → Lam → Prop

/-- The reversed edges. -/
def Graph.rev (G : Graph) : Graph := fun p g h => G p h g

@[simp] lemma Graph.rev_rev (G : Graph) : G.rev.rev = G := rfl

namespace Trail

variable (t : Trail)

/-- Successor of the vertex over `g`. -/
def succ (p : Pl) (g : Lam) : Lam := t.B.rp p (g + t.y)

/-- Predecessor of the vertex over `g`. -/
def pred (p : Pl) (g : Lam) : Lam := t.B.rp p (g - t.y)

/-- The edges. -/
def graph : Graph := fun p g h => t.B.Pres p g ∧ h = t.succ p g

/-- The same path system traversed backwards. -/
def rev : Trail := ⟨t.B, -t.y, not_dep_neg t.hy⟩

variable {t}

lemma pres_succ (p : Pl) (g : Lam) : t.B.Pres p (t.succ p g) := Base.pres_rp _ _
lemma pres_pred (p : Pl) (g : Lam) : t.B.Pres p (t.pred p g) := Base.pres_rp _ _

lemma succ_rp (p : Pl) (g : Lam) : t.succ p (t.B.rp p g) = t.succ p g := Base.rp_rp_add _ _ _
lemma pred_rp (p : Pl) (g : Lam) : t.pred p (t.B.rp p g) = t.pred p g := Base.rp_rp_sub _ _ _

lemma pred_succ (p : Pl) (g : Lam) : t.pred p (t.succ p g) = t.B.rp p g := by
  rw [succ, pred_rp, pred, add_sub_cancel_right]
lemma succ_pred (p : Pl) (g : Lam) : t.succ p (t.pred p g) = t.B.rp p g := by
  rw [pred, succ_rp, succ, sub_add_cancel]

lemma succ_add (h : Lam) (p : Pl) (g : Lam) : t.succ (p + proj h) (g + h) = t.succ p g + h := by
  rw [succ, succ, add_right_comm, Base.rp_add]
lemma pred_add (h : Lam) (p : Pl) (g : Lam) : t.pred (p + proj h) (g + h) = t.pred p g + h := by
  rw [pred, pred, add_sub_right_comm, Base.rp_add]

@[simp] lemma rev_B : t.rev.B = t.B := rfl
@[simp] lemma rev_y : t.rev.y = -t.y := rfl
@[simp] lemma succ_rev (p : Pl) (g : Lam) : t.rev.succ p g = t.pred p g := by
  simp [succ, pred, sub_eq_add_neg]
@[simp] lemma pred_rev (p : Pl) (g : Lam) : t.rev.pred p g = t.succ p g := by
  simp [succ, pred]

lemma graph_rev : t.rev.graph = t.graph.rev := by
  funext p g h
  apply propext
  change (_ ∧ _) ↔ (_ ∧ _)
  rw [succ_rev, rev_B]
  constructor
  · rintro ⟨hg, rfl⟩
    exact ⟨pres_pred p g, by rw [succ_pred, Base.rp_self hg]⟩
  · rintro ⟨hh, rfl⟩
    exact ⟨pres_succ p h, by rw [pred_succ, Base.rp_self hh]⟩

lemma graph_add (k : Lam) (p : Pl) (g h : Lam) :
    t.graph (p + proj k) (g + k) (h + k) ↔ t.graph p g h := by
  change (_ ∧ _) ↔ (_ ∧ _)
  rw [Base.pres_add, succ_add, add_left_inj]

lemma exists_succ (p : Pl) (g : Lam) : ∃ m n : ℤ, t.succ p g = g + t.y + zs m t.B.x + zs n t.B.c :=
  Base.exists_rp p _

lemma succ_ne (p : Pl) (g : Lam) : t.succ p g ≠ g := by
  intro e
  obtain ⟨m, n, e'⟩ := exists_succ (t := t) p g
  rw [e] at e'
  refine (dep_iff.not.1 t.hy) ⟨1, -m, -n, one_ne_zero, ?_⟩
  rw [zs_one, zs_neg, zs_neg, ← sub_eq_zero, ← sub_eq_zero.2 e'.symm]; abel

lemma loc_succ {P : Pl → Prop} (hP : Loc P) (hb : Bdd P) (g : Lam) :
    Loc fun p => open Classical in if P p then t.succ p g else 0 := Base.loc_rp _ hP hb _

lemma loc_pred {P : Pl → Prop} (hP : Loc P) (hb : Bdd P) (g : Lam) :
    Loc fun p => open Classical in if P p then t.pred p g else 0 := Base.loc_rp _ hP hb _

/-- The path system `(x, c, y)` in its positive direction. -/
def mk' (x c y : Lam) (h : IsPath x c y) : Trail :=
  ⟨Base.mk' x c h.1, if 0 < dt x c then y else -y, by
    simp only [Base.mk'_x, Base.mk'_c]
    split_ifs
    exacts [h.2, not_dep_neg h.2]⟩

@[simp] lemma mk'_B (x c y : Lam) (h : IsPath x c y) : (mk' x c y h).B = Base.mk' x c h.1 := rfl

lemma mk'_y (x c y : Lam) (h : IsPath x c y) :
    (mk' x c y h).y = if 0 < dt x c then y else -y := rfl

end Trail

/-! ### The free group on path systems -/

/-- A chosen orientation of `G`. -/
def Graph.canon (G : Graph) : Graph := Classical.epsilon fun H => H = G ∨ H = G.rev

lemma Graph.canon_rev (G : Graph) : G.rev.canon = G.canon := by
  unfold Graph.canon
  congr 1
  funext H
  exact propext or_comm

lemma Graph.canon_cases (G : Graph) : G.canon = G ∨ G.canon = G.rev :=
  Classical.epsilon_spec (p := fun H => H = G ∨ H = G.rev) ⟨G, Or.inl rfl⟩

/-- Formal integer combinations of path systems. -/
abbrev Cyc : Type := Graph →₀ ℤ

/-- The generator attached to an oriented path system. -/
def gen (G : Graph) : Cyc :=
  open Classical in if G.canon = G then Finsupp.single G 1 else Finsupp.single G.canon (-1)

lemma gen_rev {G : Graph} (h : G.rev ≠ G) : gen G.rev = -gen G := by
  classical
  unfold gen
  rw [Graph.canon_rev]
  rcases Graph.canon_cases G with e | e
  · rw [e, if_neg (Ne.symm h), if_pos rfl]; simp
  · rw [e, if_pos rfl, if_neg h]; simp

lemma Trail.graph_rev_ne (t : Trail) : t.graph.rev ≠ t.graph := by
  intro e
  have hp := Base.pres_rp (B := t.B) 0 0
  set g := t.B.rp 0 0
  have h1 : t.graph 0 g (t.succ 0 g) := ⟨hp, rfl⟩
  rw [← e] at h1
  obtain ⟨-, h2⟩ : _ ∧ g = t.succ 0 (t.succ 0 g) := h1
  obtain ⟨m, n, e1⟩ := Trail.exists_succ (t := t) 0 g
  obtain ⟨m', n', e2⟩ := Trail.exists_succ (t := t) 0 (t.succ 0 g)
  rw [e2, e1] at h2
  refine (dep_iff.not.1 t.hy) ⟨2, -(m + m'), -(n + n'), by norm_num, ?_⟩
  rw [zs_two, zs_neg, zs_neg, zs_add, zs_add, ← sub_eq_zero,
    ← sub_eq_zero.2 h2.symm]; abel

/-- The class of a path system in the free group. -/
def Trail.cyc (t : Trail) : Cyc := gen t.graph

@[simp] lemma Trail.cyc_rev (t : Trail) : t.rev.cyc = -t.cyc := by
  rw [Trail.cyc, Trail.graph_rev, gen_rev t.graph_rev_ne]; rfl

/-- The generator `T x c y` in the free group, zero on invalid arguments. -/
def tcyc (x c y : Lam) : Cyc := open Classical in if h : IsPath x c y then (Trail.mk' x c y h).cyc else 0

lemma tcyc_eq {x c y : Lam} (h : IsPath x c y) : tcyc x c y = (Trail.mk' x c y h).cyc := by
  rw [tcyc, dif_pos h]

/-- The path system over `B` with step `y`, without regard to the sign of `det`. -/
def Trail.raw (B : Base) (y : Lam) (hy : ¬ Dep B.x B.c y) : Trail := ⟨B, y, hy⟩

lemma Trail.cyc_congr {s t : Trail} (hB : s.B = t.B) (hy : s.y = t.y) : s.cyc = t.cyc := by
  obtain ⟨B, y, _⟩ := s; obtain ⟨B', y', _⟩ := t
  simp only at hB hy; subst hB hy; rfl

/-- `tcyc` in terms of the raw path system. -/
lemma tcyc_raw {x c y : Lam} (h : IsPath x c y) (hy : ¬ Dep (Base.mk' x c h.1).x (Base.mk' x c h.1).c y) :
    tcyc x c y = if 0 < dt x c then (Trail.raw _ y hy).cyc else -(Trail.raw _ y hy).cyc := by
  rw [tcyc_eq h]
  split_ifs with hs
  · exact Trail.cyc_congr rfl (by rw [Trail.mk'_y, if_pos hs]; rfl)
  · rw [← Trail.cyc_rev]
    exact Trail.cyc_congr rfl (by rw [Trail.mk'_y, if_neg hs]; rfl)

end GapLabelling.Shared
end
end
