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

public import GapLabelling.Shared.Transport

@[expose] public section

section
/-!
# Gluing a piece with vanishing boundary into a closed surface
-/

noncomputable section

namespace GapLabelling.Shared

open MeasureTheory Set GapLabelling.Arith Function

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.openClassical false

/-! ### Matching slots -/

lemma gen_apply (G H : Graph) [DecidableEq Graph] :
    gen G H = if G.canon = H then (if G.canon = G then 1 else -1) else 0 := by
  unfold gen
  by_cases h : G.canon = G
  · rw [if_pos h, if_pos h, h]; simp [Finsupp.single_apply]
  · rw [if_neg h, if_neg h]; simp [Finsupp.single_apply]; split_ifs <;> simp

/-- A finite family of oriented path systems with zero sum admits a pairing of opposite ones. -/
theorem exists_matching {S : Type} [Fintype S] (t : S → Trail) (h : ∑ s, (t s).cyc = 0) :
    ∃ m : S → S, ∀ s, m (m s) = s ∧ m s ≠ s ∧ (t (m s)).graph = (t s).graph.rev := by
  classical
  let G : S → Graph := fun s => (t s).graph
  let Pos : S → Prop := fun s => (G s).canon = G s
  have hneg : ∀ s, ¬ Pos s → (G s).canon = (G s).rev := fun s hs =>
    (Graph.canon_cases _).resolve_left hs
  have hcard : ∀ H : Graph, Fintype.card {s // (G s).canon = H ∧ Pos s} =
      Fintype.card {s // (G s).canon = H ∧ ¬ Pos s} := by
    intro H
    have := congrArg (fun c : Cyc => c H) h
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_zero, Pi.zero_apply] at this
    have e : ∀ s, (t s).cyc H = (if (G s).canon = H ∧ Pos s then 1 else 0) -
        (if (G s).canon = H ∧ ¬ Pos s then 1 else 0) := fun s => by
      rw [Trail.cyc, gen_apply]
      simp only [Pos, G]
      split_ifs <;> simp_all
    simp only [e, Finset.sum_sub_distrib, Finset.sum_boole, sub_eq_zero, Nat.cast_inj] at this
    simpa [Fintype.card_subtype] using this
  let E := fun H => Fintype.equivOfCardEq (hcard H)
  let m : S → S := fun s =>
    if hs : Pos s then (E (G s).canon ⟨s, rfl, hs⟩).1 else ((E (G s).canon).symm ⟨s, rfl, hs⟩).1
  have m1 : ∀ H s (h1 : (G s).canon = H) (h2 : Pos s), m s = (E H ⟨s, h1, h2⟩).1 := by
    rintro H s rfl h2; exact dif_pos h2
  have m2 : ∀ H s (h1 : (G s).canon = H) (h2 : ¬ Pos s), m s = ((E H).symm ⟨s, h1, h2⟩).1 := by
    rintro H s rfl h2; exact dif_neg h2
  refine ⟨m, fun s => ?_⟩
  by_cases hs : Pos s
  · obtain ⟨⟨u, u1, u2⟩, hu⟩ : ∃ u, E (G s).canon ⟨s, rfl, hs⟩ = u := ⟨_, rfl⟩
    rw [m1 _ s rfl hs, hu]
    refine ⟨by rw [m2 _ u u1 u2, ← hu, Equiv.symm_apply_apply], fun e => u2 (by simpa [← e] using hs), ?_⟩
    change G u = (G s).rev
    have := hneg u u2
    rw [u1, hs] at this
    rw [this, Graph.rev_rev]
  · obtain ⟨⟨u, u1, u2⟩, hu⟩ : ∃ u, (E (G s).canon).symm ⟨s, rfl, hs⟩ = u := ⟨_, rfl⟩
    rw [m2 _ s rfl hs, hu]
    refine ⟨by rw [m1 _ u u1 u2, ← hu, Equiv.apply_symm_apply], fun e => hs (by simpa [← e] using u2), ?_⟩
    change G u = (G s).rev
    rw [← u2, u1, hneg s hs]

/-! ### Gluing -/

/-- A pairing of the slots of a piece. -/
structure Match {S Ty : Type} [Fintype S] [Fintype Ty] (P : Piece S Ty) where
  m : S → S
  mm : ∀ s, m (m s) = s
  ne : ∀ s, m s ≠ s
  gr : ∀ s, (P.slot (m s)).graph = (P.slot s).graph.rev

/-- Regroup a side. -/
def toD {Ty : Type} (d : Sd Ty) : (Ty × Fin 3) × Lam := ((d.1, d.2.2), d.2.1)
def ofD {Ty : Type} (d : (Ty × Fin 3) × Lam) : Sd Ty := (d.1.1, d.2, d.1.2)

namespace Match
variable {S Ty : Type} [Fintype S] [Fintype Ty] {P : Piece S Ty} (M : Match P)

lemma edge {s : S} {p : Pl} {g : Lam} (hg : (P.slot s).B.Pres p g) :
    (P.slot (M.m s)).B.Pres p ((P.slot s).succ p g) ∧
      (P.slot (M.m s)).succ p ((P.slot s).succ p g) = g := by
  have : (P.slot (M.m s)).graph p ((P.slot s).succ p g) g := by rw [M.gr]; exact ⟨hg, rfl⟩
  exact ⟨this.1, this.2.symm⟩

lemma pres {s : S} {p : Pl} {g : Lam} (hg : (P.slot s).B.Pres p g) :
    (P.slot (M.m s)).B.Pres p g := by
  obtain ⟨h1, h2⟩ := M.edge hg
  exact h2 ▸ Trail.pres_succ p _

/-- The opposite side in the glued surface. -/
def tw (p : Pl) (d : Sd Ty) : Sd Ty :=
  if P.bd d.1 d.2.2 = true then
    P.out p (M.m (P.vert p d).1) ((P.slot (P.vert p d).1).succ p (P.vert p d).2)
  else P.twin p d

lemma tw_bd {p : Pl} {d : Sd Ty} (hb : P.bd d.1 d.2.2 = true) : M.tw p d =
    P.out p (M.m (P.vert p d).1) ((P.slot (P.vert p d).1).succ p (P.vert p d).2) := if_pos hb

lemma tw_in {p : Pl} {d : Sd Ty} (hb : P.bd d.1 d.2.2 = false) : M.tw p d = P.twin p d :=
  if_neg (by simp [hb])

variable {p : Pl} {d : Sd Ty}

lemma tw_bd_spec (hd : P.on p d.1 d.2.1) (hb : P.bd d.1 d.2.2 = true) :
    P.on p (M.tw p d).1 (M.tw p d).2.1 ∧ P.bd (M.tw p d).1 (M.tw p d).2.2 = true ∧
    P.vert p (M.tw p d) = (M.m (P.vert p d).1, (P.slot (P.vert p d).1).succ p (P.vert p d).2) := by
  rw [M.tw_bd hb]
  exact P.out_spec p _ _ (M.edge (P.bd_edge p d hd hb).2.1).1

lemma tw_on (hd : P.on p d.1 d.2.1) : P.on p (M.tw p d).1 (M.tw p d).2.1 := by
  cases hb : P.bd d.1 d.2.2
  · rw [M.tw_in hb]; exact (P.twin_on p d hd hb).1
  · exact (M.tw_bd_spec hd hb).1

lemma tw_tw (hd : P.on p d.1 d.2.1) : M.tw p (M.tw p d) = d := by
  cases hb : P.bd d.1 d.2.2
  · obtain ⟨h1, h2⟩ := P.twin_on p d hd hb
    rw [M.tw_in hb, M.tw_in h2, P.twin_twin p d hd hb]
  · obtain ⟨h1, h2, h3⟩ := M.tw_bd_spec hd hb
    rw [M.tw_bd h2, h3]
    simp only [M.mm, (M.edge (P.bd_edge p d hd hb).2.1).2]
    exact P.out_vert p d hd hb

lemma tw_ne (hd : P.on p d.1 d.2.1) : M.tw p d ≠ d := by
  cases hb : P.bd d.1 d.2.2
  · rw [M.tw_in hb]; exact P.twin_ne p d hd hb
  · intro e
    have := (M.tw_bd_spec hd hb).2.2
    rw [e] at this
    exact M.ne _ (congrArg Prod.fst this).symm

lemma tw_mv (h : Lam) (hd : P.on p d.1 d.2.1) : M.tw (p + proj h) (d.mv h) = (M.tw p d).mv h := by
  cases hb : P.bd d.1 d.2.2
  · rw [M.tw_in (d := d.mv h) hb, M.tw_in hb, P.twin_mv h p d hd hb]
  · rw [M.tw_bd (d := d.mv h) hb, M.tw_bd hb, P.vert_mv h p d hd]
    simp only [Trail.succ_add]
    exact P.out_mv h p _ _ (M.edge (P.bd_edge p d hd hb).2.1).1

lemma loc_tw (t : Ty) (k : Fin 3) : LocOn (fun p => P.on p t 0) fun p => M.tw p (t, 0, k) := by
  cases hb : P.bd t k
  · exact (P.loc_twin t k hb).congr fun p _ => (M.tw_in (d := (t, 0, k)) hb).symm
  · refine ((P.loc_vert t k).bind' (P.loc_on t)
      (F := fun v p => P.out p (M.m v.1) ((P.slot v.1).succ p v.2)) fun v => ?_).congr
      fun p _ => (M.tw_bd (d := (t, 0, k)) hb).symm
    have hv : ∀ p, P.on p t 0 ∧ P.vert p (t, 0, k) = v → (P.slot v.1).B.Pres p v.2 := by
      rintro p ⟨h1, rfl⟩; exact (P.bd_edge p (t, 0, k) h1 hb).2.1
    refine (LocOn.of_ite (Trail.loc_succ (t := P.slot v.1) (Base.loc_pres v.2)
      ((P.slot v.1).B.bdd_pres v.2) v.2)).bind' (Base.loc_pres v.2)
      (F := fun g p => P.out p (M.m v.1) g) (fun g => (P.loc_out' _ g).mono ?_) |>.mono hv
    rintro p ⟨h1, rfl⟩; exact (M.edge h1).1

/-- The fans around the vertices. -/
def fans (p : Pl) : Fans ((Ty × Fin 3) × Lam) where
  L e := P.on p e.1.1 e.2
  B e := P.bd e.1.1 e.1.2 = true
  f e := toD (M.tw p (ofD e)).nx
  rank e := P.rank p (ofD e)
  K := P.K
  tgt e := toD (P.out p (P.vert p (ofD e)).1 (P.vert p (ofD e)).2)
  opp e := toD (P.out p (M.m (P.vert p (ofD e)).1) (P.vert p (ofD e)).2)
  f_L e he := M.tw_on (d := ofD e) he
  rank_le e he := P.rank_le p (ofD e) he
  rank_lt e he hb := by
    have hb' : P.bd (ofD e).1 (ofD e).2.2 = false := by simpa [ofD] using hb
    rw [M.tw_in hb']; exact P.rank_lt p (ofD e) he hb'
  tgt_f e he hb := by
    have hb' : P.bd (ofD e).1 (ofD e).2.2 = false := by simpa [ofD] using hb
    change toD (P.out p (P.vert p (M.tw p (ofD e)).nx).1 (P.vert p (M.tw p (ofD e)).nx).2) = _
    rw [M.tw_in hb', P.twin_vert p (ofD e) he hb']
  tgt_self e he hb := congrArg toD (P.out_vert p (ofD e) he hb)
  opp_B e he hb := by
    have h0 := (P.bd_edge p (ofD e) he hb).2.1
    obtain ⟨h1, h2, h3⟩ := P.out_spec p _ _ (M.pres h0)
    refine ⟨h1, h2, ?_, fun e' => ?_⟩
    · change toD (P.out p (M.m (P.vert p (P.out p _ _)).1) (P.vert p (P.out p _ _)).2) = _
      rw [h3]; simp only [M.mm]; exact congrArg toD (P.out_vert p (ofD e) he hb)
    · have e'' : P.out p (M.m (P.vert p (ofD e)).1) (P.vert p (ofD e)).2 = ofD e :=
        congrArg ofD e'
      rw [e''] at h3
      exact M.ne _ (congrArg Prod.fst h3).symm
  tgt_opp e he hb := by
    have hb' : P.bd (ofD e).1 (ofD e).2.2 = true := hb
    obtain ⟨h1, h2, h3⟩ := M.tw_bd_spec he hb'
    obtain ⟨h4, -, h5⟩ := P.bd_edge p _ h1 h2
    rw [h3] at h4 h5
    simp only [(M.edge (P.bd_edge p (ofD e) he hb).2.1).2] at h5
    change toD (P.out p (P.vert p (M.tw p (ofD e)).nx).1 (P.vert p (M.tw p (ofD e)).nx).2) = _
    rw [h4, h5]
  g e := toD (M.tw p (ofD e).pv)
  g_f e he := by
    have h0 : P.on p (ofD e).pv.1 (ofD e).pv.2.1 := he
    refine ⟨M.tw_on h0, ?_⟩
    change toD (M.tw p (M.tw p (ofD e).pv)).nx = e
    rw [M.tw_tw h0, Sd.nx_pv]; rfl

lemma _root_.GapLabelling.Shared.nx3 {Ty : Type} [DecidableEq Ty] (e : (Ty × Fin 3) × Lam) : minimalPeriod (fun e => toD (ofD e).nx) e = 3 := by
  obtain ⟨⟨t, k⟩, g⟩ := e
  refine minimalPeriod_eq_of (by norm_num) ?_ fun m h0 h3 => ?_
  · change toD (Sd.nx (Sd.nx (Sd.nx (t, g, k)))) = _
    rw [Sd.nx_nx, Sd.pv_nx]; rfl
  · have : ∀ k : Fin 3, k + 1 ≠ k ∧ k + 1 + 1 ≠ k := by decide
    interval_cases m
    · exact fun e => (this k).1 (congrArg (fun e => e.1.2) e)
    · exact fun e => (this k).2 (congrArg (fun e => e.1.2) e)

variable [DecidableEq Ty]

/-- The glued net. -/
def net : Net (Ty × Fin 3) where
  L p e := P.on p e.1.1 e.2
  nx e := toD (ofD e).nx
  tw p e := toD (M.tw p (ofD e))
  B a := P.bd a.1 a.2
  N := 2 * P.K + 2
  nx_L p e h := h
  tw_L p e h := M.tw_on (d := ofD e) h
  tw_tw p e h := congrArg toD (M.tw_tw (d := ofD e) h)
  tw_ne p e h e' := M.tw_ne (d := ofD e) h (congrArg ofD e')
  nx3 := nx3
  cyc p e h := by
    have : DecidablePred (M.fans p).B := fun e => inferInstanceAs (Decidable (P.bd e.1.1 e.1.2 = true))
    obtain ⟨h1, h2, h3⟩ := (M.fans p).main (x := e) h
    refine ⟨h1, h2, Eq.trans (congrArg Finset.card ?_) h3⟩
    ext y; simp only [Finset.mem_filter]; rfl
  L_mv h p e := P.on_mv h p e.1.1 e.2
  nx_mv h e := rfl
  tw_mv h p e he := congrArg toD (M.tw_mv h (d := ofD e) he)
  loc_L a := P.loc_on a.1
  bdd_L a := P.bdd_on a.1
  loc_tw a := (M.loc_tw a.1 a.2).map toD

lemma euler_net : M.net.surf.euler = P.euler := by
  rw [Net.euler_surf, Fintype.sum_prod_type, Raw.euler]
  refine Finset.sum_congr rfl fun t _ => ?_
  change ∑ k : Fin 3, ((if P.bd t k = true then (1 / 2 : ℝ) else 0) - 1 / 6) *
    area (fun p => P.on p t 0) = _
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, Raw.nb, Finset.card_univ, Fintype.card_fin]
  push_cast; ring

end Match

/-- A piece with vanishing boundary glues to a closed surface of the same Euler characteristic. -/
theorem AnyPiece.glue (A : AnyPiece) (h : A.P.cyc = 0) :
    ∃ S : Surf off, Holds S.euler A.P.z := by
  classical
  obtain ⟨m, hm⟩ := exists_matching A.P.slot h
  let M : Match A.P := ⟨m, fun s => (hm s).1, fun s => (hm s).2.1, fun s => (hm s).2.2⟩
  exact ⟨M.net.surf, by rw [M.euler_net]; exact A.P.holds⟩

end GapLabelling.Shared
end
end
