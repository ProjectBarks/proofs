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

public import Fried.Growth.Strip

/-! Walks on the 1-skeleton and the action of shears on them. -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Fried.Growth

open Set Filter Topology Function

noncomputable section

/-- A directed edge: the bottom side of the cell `e.2` in the frame of axis `e.1`. -/
abbrev Ed (Q : Type) := Bool × Fr Q

variable {A B Q : Type} {G : HalfGluing A B Q} {S : Surface}

/-- The reversed edge. -/
def rev (G : HalfGluing A B Q) (e : Ed Q) : Ed Q := (e.1, halfTurn ((fwd G (!e.1)).symm e.2))

@[simp] lemma rev_rev (e : Ed Q) : rev G (rev G e) = e := by
  simp [rev, bwd_turn]

/-- The cell reached after running `e` forward. -/
def nxt (G : HalfGluing A B Q) (e : Ed Q) : Fr Q := fwd G e.1 e.2

/-- The curve crossed by `e`. -/
def crs (G : HalfGluing A B Q) (e : Ed Q) : A ⊕ B := lab G (!e.1) e.2.1

@[simp] lemma crs_rev (e : Ed Q) : crs G (rev G e) = crs G e := by simp [crs, rev]

/-- One lap of the bottom side of the cylinder through `x`. -/
def lap (G : HalfGluing A B Q) (d : Bool) (x : Fr Q) : List (Ed Q) :=
  (List.range (per' G d x)).map fun i => (d, (fwd G d)^[i] x)

lemma length_lap (d : Bool) (x : Fr Q) : (lap G d x).length = per' G d x := by simp [lap]
lemma lap_ne (d : Bool) (x : Fr Q) : lap G d x ≠ [] := by
  rw [← List.length_pos_iff, length_lap]; exact per'_pos d x

open Classical in
/-- The action of the shear about `v` on an edge. -/
def tw (G : HalfGluing A B Q) (v : A ⊕ B) (e : Ed Q) : List (Ed Q) :=
  if crs G e = v then lap G (ax v) e.2 ++ [e] else [e]

lemma ax_crs (e : Ed Q) : ax (crs G e) = !e.1 := lab_ax _ _

variable [DecidableEq A] [DecidableEq B] in
/-- The number of crossings of `v` by the walk `l`. -/
def cnt (G : HalfGluing A B Q) (l : List (Ed Q)) (v : A ⊕ B) : ℕ :=
  (l.map fun e => if crs G e = v then 1 else 0).sum

lemma cnt_append [DecidableEq A] [DecidableEq B] (l l' : List (Ed Q)) (v : A ⊕ B) : cnt G (l ++ l') v = cnt G l v + cnt G l' v := by
  simp [cnt]

lemma cnt_lap [DecidableEq A] [DecidableEq B] (d : Bool) (x : Fr Q) (v : A ⊕ B) :
    cnt G (lap G d x) v = bipartiteAdj G.inter (lab G d x.1) v := by
  have key : cnt G (lap G d x) v =
      Nat.card {q // lab G d q = lab G d x.1 ∧ lab G (!d) q = v} := by
    have e : cnt G (lap G d x) v = ((Finset.range (per' G d x)).filter
        fun i => lab G (!d) ((fwd G d)^[i] x).1 = v).card := by
      rw [cnt, lap, List.map_map, sum_map_range, Finset.card_filter]; rfl
    rw [e, ← Nat.card_eq_finsetCard]
    refine Nat.card_congr (Equiv.ofBijective (fun i => ⟨((fwd G d)^[i.1] x).1, ?_, ?_⟩) ⟨?_, ?_⟩)
    · rw [← zpow_nat_apply, lab_zpow]
    · exact (Finset.mem_filter.1 i.2).2
    · intro i j h
      exact Subtype.ext (iterate_inj d x (Finset.mem_range.1 (Finset.mem_filter.1 i.2).1)
        (Finset.mem_range.1 (Finset.mem_filter.1 j.2).1) (congrArg Subtype.val h))
    · rintro ⟨q, h1, h2⟩
      obtain ⟨i, hi, rfl⟩ := exists_iterate h1
      exact ⟨⟨i, Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, h2⟩⟩, rfl⟩
  rw [key]
  cases d <;> cases v <;> simp [lab, bipartiteAdj, HalfGluing.inter]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun q => and_comm)

lemma cnt_flatMap_tw [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (v : A ⊕ B)
    (l : List (Ed Q)) (u : A ⊕ B) :
    cnt G (l.flatMap (tw G v)) u = cnt G l u + cnt G l v * bipartiteAdj G.inter v u := by
  induction l with
  | nil => simp [cnt]
  | cons e l ih =>
    rw [List.flatMap_cons, cnt_append, ih, show e :: l = [e] ++ l from rfl, cnt_append, cnt_append]
    by_cases h : crs G e = v
    · rw [show tw G v e = lap G (ax v) e.2 ++ [e] by simp [tw, h], cnt_append, cnt_lap, ← h, ax_crs]
      have : lab G (!e.1) e.2.1 = crs G e := rfl
      rw [this]; simp [cnt]; ring
    · rw [show tw G v e = [e] by simp [tw, h]]; simp [cnt, h, add_assoc]

/-! ### Realization -/

variable (R : HalfRealization G S)

/-- The 1-skeleton. -/
def skel : Graph (Ed Q) S where
  path e u := Pc R e.1 e.2 (u, 0)
  cont e := by fun_prop

/-- The lower left corner of `x`. -/
def vert (x : Fr Q) : S := R.pt x (0, 0)

lemma P_zero (d : Bool) (x : Fr Q) : P R d x (0, 0) = vert R x := by cases d <;> rfl

lemma skel_path (e : Ed Q) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (skel R).path e u = P R e.1 e.2 (u, 0) := Pc_eq R _ _ ⟨hu, mem01⟩

lemma src_skel (e : Ed Q) : (skel R).src e = vert R e.2 := by
  rw [Graph.src, skel_path R e mem01, P_zero]

lemma tgt_skel (e : Ed Q) : (skel R).tgt e = vert R (nxt G e) := by
  rw [Graph.tgt, skel_path R e mem11, P_fwd R _ _ mem01, P_zero]; rfl

lemma skel_rev (e : Ed Q) (u : ℝ) : (skel R).path (rev G e) u = (skel R).path e (1 - u) := by
  have : cl (1 - u) = 1 - cl u := by
    simp only [cl, max_def, min_def]; split_ifs <;> linarith
  change P R e.1 _ (cl u, cl 0) = P R e.1 e.2 (cl (1 - u), cl 0)
  rw [this, cl_eq mem01]; dsimp only [rev]; rw [P_turn']
  have := P_up R e.1 ((fwd G (!e.1)).symm e.2) (one_sub_mem (cl_mem u))
  rw [Equiv.apply_symm_apply] at this
  rw [← this]; simp [turnPt]

lemma joins_lap (d : Bool) (x : Fr Q) : (skel R).Joins (lap G d x) (vert R x) (vert R x) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (per'_pos (G := G) d x).ne'
  have := Graph.joins_range (Γ := skel R) (f := fun i => (d, (fwd G d)^[i] x))
    (x := fun i => vert R ((fwd G d)^[i] x)) n fun i _ =>
      ⟨src_skel R _, by rw [tgt_skel, nxt, iterate_succ_apply']⟩
  rwa [← Nat.succ_eq_add_one, ← hn, iterate_per'] at this

lemma along_lap (d : Bool) (x : Fr Q) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (skel R).along (lap G d x) (lap_ne d x) u = dev R d x (per' G d x * u, 0) := by
  refine ((skel R).eq_along _ (f := fun u => dev R d x (per' G d x * u, 0)) (fun j hj w hw => ?_) hu).symm
  rw [length_lap, mul_div_cancel₀ _ (by exact_mod_cast (per'_pos (G := G) d x).ne'),
    dev_nat R d x j hw mem01, skel_path R _ hw]
  simp [lap]

/-! ### Straight homotopies in the developed cylinder -/

/-- A straight-line homotopy in the developed cylinder. -/
def devHom (d : Bool) (x : Fr Q) (a b : ℝ → Plane) (ha : Continuous a) (hb : Continuous b)
    (h0 : a 0 = b 0) (h1 : a 1 = b 1) {f g : ℝ → S}
    (hf : ∀ u ∈ Icc (0 : ℝ) 1, dev R d x (a u) = f u)
    (hg : ∀ u ∈ Icc (0 : ℝ) 1, dev R d x (b u) = g u) : PathHom f g where
  H r u := dev R d x (lerp r (a u).1 (b u).1, lerp r (a u).2 (b u).2)
  cont := by fun_prop
  zero u hu := by simpa using hf u hu
  one u hu := by simpa using hg u hu
  left r _ := by simpa [← h0] using hf 0 mem01
  right r _ := by simpa [← h1] using hf 1 mem11

lemma joins_tw (v : A ⊕ B) (e : Ed Q) :
    (skel R).Joins (tw G v e) (shear R v ((skel R).src e)) (shear R v ((skel R).tgt e)) := by
  have fix : ∀ x, shear R v (vert R x) = vert R x := fun x => by
    rw [← P_zero R (ax v)]; exact shear_side R v x mem01 (.inl rfl)
  rw [src_skel, tgt_skel, fix, fix]
  have h := Graph.joins_single (Γ := skel R) e
  rw [src_skel, tgt_skel] at h
  unfold tw; split_ifs
  exacts [(joins_lap R _ _).append h, h]

lemma P_cross (d : Bool) (x : Fr Q) (u : ℝ) : P R (!d) x (u, 0) = P R d x (0, u) := P_not R d x _

/-- The corner path in the developed cylinder. -/
def ell (n u : ℝ) : Plane := (min ((n + 1) * u) n, max ((n + 1) * u - n) 0)

lemma along_tw {v : A ⊕ B} {e : Ed Q} (h : crs G e = v) (hl : lap G (ax v) e.2 ++ [e] ≠ [])
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    dev R (ax v) e.2 (ell (per' G (ax v) e.2) u) = (skel R).along _ hl u := by
  subst h
  obtain ⟨d, x⟩ := e
  simp only [ax_crs] at hl ⊢
  set n := per' G (!d) x with hn
  have hf : (skel R).Fits (lap G (!d) x ++ [(d, x)]) := by
    have := (joins_lap R (!d) x).append (x := vert R x) (z := (skel R).tgt (d, x))
      (by rw [← src_skel R (d, x)]; exact Graph.joins_single _)
    exact this.2.1
  refine (skel R).eq_along hl (f := fun u => dev R (!d) x (ell n u)) (fun j hj w hw => ?_) hu
  have hlen : (lap G (!d) x ++ [((d, x) : Ed Q)]).length = n + 1 := by simp [length_lap, hn]
  simp only [hlen] at hj ⊢
  have e1 : ((n : ℝ) + 1) * ((j + w) / ((n + 1 : ℕ) : ℝ)) = j + w := by
    push_cast; field_simp
  simp only [ell, e1]
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
  · have : (j : ℝ) + w ≤ n := by
      have : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
      linarith [hw.2]
    rw [min_eq_left this, max_eq_right (by linarith), dev_nat R _ x j hw mem01,
      List.getElem_append_left (by rwa [length_lap]), skel_path R _ hw]
    simp [lap]
  · rw [min_eq_right (by linarith [hw.1]), max_eq_left (by linarith [hw.1]), add_sub_cancel_left,
      List.getElem_append_right (by rw [length_lap]), skel_path R _ hw]
    simp only [length_lap, ← hn, Nat.sub_self, List.getElem_singleton]
    rw [← zero_add (n : ℝ), dev_add_per, dev_self R _ x mem01 hw, ← P_cross, Bool.not_not]

lemma nonempty_twHom (v : A ⊕ B) (e : Ed Q) :
    Nonempty (PathHom (fun u => shear R v ((skel R).path e u))
      ((skel R).along (tw G v e) (joins_tw R v e).1)) := by
  by_cases h : crs G e = v
  · have hl : lap G (ax v) e.2 ++ [e] ≠ [] := by simp
    have ht : tw G v e = lap G (ax v) e.2 ++ [e] := by simp [tw, h]
    rw [(skel R).along_congr ht _ hl]
    set n : ℝ := (per' G (ax v) e.2 : ℝ)
    have hn : 0 ≤ n := Nat.cast_nonneg _
    refine ⟨devHom R (ax v) e.2 (fun u => (n * u, u)) (ell n) (by fun_prop)
      (by unfold ell; fun_prop) (by simp [ell, hn]) (by simp [ell]) (fun u hu => ?_)
      fun u hu => along_tw R h hl hu⟩
    have e1 : (skel R).path e u = dev R (ax v) e.2 (0, u) := by
      rw [skel_path R e hu, dev_self R _ _ mem01 hu, ← P_cross, ← h, ax_crs, Bool.not_not]
    rw [e1, shear_dev R (x := e.2) (by rw [← h, ax_crs]; rfl) 0 hu, zero_add]
  · have ht : tw G v e = [e] := by simp [tw, h]
    rw [(skel R).along_congr ht _ (by simp)]
    refine ⟨PathHom.refl ((shear R v).continuous.comp ((skel R).cont e)) fun u hu => ?_⟩
    rw [(skel R).along_single e _ hu, skel_path R e hu]
    obtain ⟨d, x⟩ := e
    by_cases hd : ax v = d
    · subst hd; exact shear_side R v x hu (.inl rfl)
    · have : d = !ax v := by revert hd; cases ax v <;> cases d <;> simp
      subst this
      rw [P_cross]
      exact shear_of_not R (fun h' => h (by rw [crs, Bool.not_not]; exact h')) ⟨mem01, hu⟩

lemma homotopic_tw (v : A ⊕ B) {l : List (Ed Q)} (h : (skel R).Closed l) :
    ∃ h' : (skel R).Closed (l.flatMap (tw G v)),
      (Loop.map (shear R v) ((skel R).loop l h)).Homotopic ((skel R).loop _ h') :=
  (skel R).subst h (toC (shear R v)) (tw G v) (joins_tw R v) fun e => (nonempty_twHom R v e).some

/-! ### Core curves and crossings -/

lemma run_lap (d : Bool) (x : Fr Q) (t : ℝ) :
    (skel R).run (lap G d x) (lap_ne d x) t = dev R d x (t, 0) := by
  obtain ⟨k, u, hu, rfl⟩ := exists_int_add t
  have hn := per'_pos (G := G) d x
  obtain ⟨i, hi, ek, ei⟩ := emod_cases hn k
  rw [(skel R).run_apply (joins_lap R d x).closed k hu]
  have : cyc (lap G d x) (lap_ne d x) k = (d, (fwd G d)^[i] x) := by
    simp only [cyc, List.get_eq_getElem]
    simp [lap, ei]
  rw [this, skel_path R _ hu, ← dev_nat R d x i hu mem01, ← dev_per R d x (k / per' G d x)]
  congr 2
  conv_rhs => rw [ek]
  push_cast; ring

/-- The walk along the bottom of the cylinder of `v`. -/
abbrev coreWalk (G : HalfGluing A B Q) (v : A ⊕ B) : List (Ed Q) := lap G (ax v) (base G v)

lemma homotopic_core (v : A ⊕ B) :
    (core R v).Homotopic ((skel R).loop (coreWalk G v) (joins_lap R _ _).closed) := by
  refine homotopic_of_per (fun r t => dev R (ax v) (base G v)
    (per' G (ax v) (base G v) * t, lerp r (1 / 2) 0)) (by fun_prop)
    (fun r _ t => by simp only [mul_add, mul_one, dev_add_per]) (fun t => ?_) fun t => ?_
  · simp [core_apply]
  · rw [Graph.loop_apply, run_lap, length_lap, lerp_one]

lemma crs_of_mem_core {e : Ed Q} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {v : A ⊕ B}
    (h : (skel R).path e u ∈ R.coreSet v) : crs G e = v ∧ u = 1 / 2 := by
  rw [skel_path R e hu] at h
  obtain ⟨d, x⟩ := e
  by_cases hd : ax v = d
  · subst hd
    have := (mem_coreSet ⟨hu, mem01⟩).1 h
    norm_num at this
  · have : d = !ax v := by revert hd; cases ax v <;> cases d <;> simp
    subst this
    rw [P_cross] at h
    obtain ⟨h1, h2⟩ := (mem_coreSet ⟨mem01, hu⟩).1 h
    exact ⟨by rw [crs, Bool.not_not]; exact h2, h1⟩

lemma crossings_skel_le [DecidableEq A] [DecidableEq B] {l : List (Ed Q)} (h : (skel R).Closed l) (v : A ⊕ B) :
    crossings ((skel R).loop l h) (core R v) ≤ cnt G l v := by
  exact (skel R).crossings_loop_le h (injective_core R v) (fun e => crs G e = v)
    fun e u hu hm => crs_of_mem_core R (Ico_subset_Icc_self hu) (range_core R v ▸ hm)

end
end Fried.Growth
