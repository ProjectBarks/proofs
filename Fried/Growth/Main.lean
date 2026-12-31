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

public import Fried.Growth.Lower
public import Fried.Invariance.Weight

/-! Fathi's theorem on the growth of intersection numbers under a product of shears. -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Fried.Growth

open Set Filter Topology Function Matrix
open Fried.Invariance (tws)

noncomputable section

section Mat
variable {V : Type} [Fintype V] [DecidableEq V]

/-- Every coordinate of the orbit of a primitive matrix grows at least like the whole orbit. -/
lemma coord_ge {M : Matrix V V ℕ} {k : ℕ} (hk : ∀ i j, 0 < (M ^ k) i j) (x : V → ℕ) (n : ℕ)
    (i : V) : ∑ j, ((M ^ n) *ᵥ x) j ≤ ((M ^ (n + k)) *ᵥ x) i := by
  rw [add_comm, pow_add, ← mulVec_mulVec]
  exact Finset.sum_le_sum fun j _ => Nat.le_mul_of_pos_left _ (hk i j)

lemma eventually_ge_of_shift {s t : ℕ → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (hg : GrowsAt s ρ) (k : ℕ)
    (h : ∀ n, s n ≤ t (n + k)) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c * ρ ^ n ≤ t n := by
  obtain ⟨c, _, hc, _, hsn⟩ := hg
  refine ⟨c / ρ ^ k, by positivity, eventually_atTop.2 ⟨k, fun m hm => ?_⟩⟩
  obtain ⟨n, rfl⟩ : ∃ n, m = n + k := ⟨m - k, by omega⟩
  have e : c / ρ ^ k * ρ ^ (n + k) = c * ρ ^ n := by rw [pow_add]; field_simp
  rw [e]; exact (hsn n).1.trans (h n)

end Mat

variable {A B Q : Type} {G : HalfGluing A B Q} {S : Surface} (R : HalfRealization G S)

lemma tws_cons (v : A ⊕ B) (w : List (A ⊕ B)) (l : List (Ed Q)) :
    tws G (v :: w) l = tws G w (l.flatMap (tw G v)) := rfl

lemma pos_tws {x y : Fr Q} {l : List (Ed Q)} (h : Pos G x l y) (w : List (A ⊕ B)) :
    Pos G x (tws G w l) y := by
  induction w generalizing l with
  | nil => exact h
  | cons v w ih => exact ih (h.flatMap_tw v)

lemma pos_iterate_tws {x y : Fr Q} {l : List (Ed Q)} (h : Pos G x l y) (w : List (A ⊕ B))
    (n : ℕ) : Pos G x ((tws G w)^[n] l) y := by
  induction n with
  | zero => exact h
  | succ n ih => rw [iterate_succ_apply']; exact pos_tws ih w

lemma homotopic_tws (w : List (A ⊕ B)) {c : Loop S} {l : List (Ed Q)}
    (h : (skel R).Closed l) (hc : c.Homotopic ((skel R).loop l h)) :
    ∃ h' : (skel R).Closed (tws G w l),
      (Loop.map (hcomp (w.map (shear R))) c).Homotopic ((skel R).loop _ h') := by
  induction w generalizing c l with
  | nil => exact ⟨h, hc⟩
  | cons v w ih =>
    obtain ⟨h1, h2⟩ := homotopic_tw R v h
    obtain ⟨h3, h4⟩ := ih h1 ((homotopic_map _ hc).trans h2)
    refine ⟨h3, ?_⟩
    have e : Loop.map (hcomp ((v :: w).map (shear R))) c =
        Loop.map (hcomp (w.map (shear R))) (Loop.map (shear R v) c) := by ext t; simp
    rw [e]; exact h4

lemma homotopic_iterate_tws (w : List (A ⊕ B)) {c : Loop S} {l : List (Ed Q)}
    (h : (skel R).Closed l) (hc : c.Homotopic ((skel R).loop l h)) (n : ℕ) :
    ∃ h' : (skel R).Closed ((tws G w)^[n] l),
      (Loop.map (hpow (hcomp (w.map (shear R))) n) c).Homotopic ((skel R).loop _ h') := by
  induction n with
  | zero => exact ⟨h, hc⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [iterate_succ_apply']
    exact homotopic_tws R w h1 h2

variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

lemma cnt_tws (w : List (A ⊕ B)) (l : List (Ed Q)) :
    cnt G (tws G w l) = fathi (bipartiteAdj G.inter) w *ᵥ cnt G l := by
  induction w generalizing l with
  | nil => rw [fathi, List.reverse_nil, penner_nil, transpose_one, one_mulVec]; rfl
  | cons v w ih =>
    rw [tws_cons, ih, fathi_cons, ← mulVec_mulVec, gen1T_mulVec]
    congr 1; funext u; exact cnt_flatMap_tw v l u

lemma cnt_iterate_tws (w : List (A ⊕ B)) (l : List (Ed Q)) (n : ℕ) :
    cnt G ((tws G w)^[n] l) = (fathi (bipartiteAdj G.inter) w ^ n) *ᵥ cnt G l := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply', cnt_tws, ih, mulVec_mulVec, ← pow_succ']

lemma cnt_coreWalk (v : A ⊕ B) :
    cnt G (coreWalk G v) = bipartiteAdj G.inter *ᵥ Pi.single v 1 := by
  funext u
  rw [cnt_lap, lab_base, mulVec_single_one, col_apply, bipartiteAdj_symm]

lemma inter_le_cnt {c : Loop S} {l : List (Ed Q)} (h : (skel R).Closed l)
    (hc : c.Homotopic ((skel R).loop l h)) (v : A ⊕ B) :
    intersectionNumber c (core R v) ≤ cnt G l v :=
  (intersectionNumber_le _ hc).trans (crossings_skel_le R h v)

/-- The upper bound for every loop. -/
lemma interGrowsLe_shear {w : List (A ⊕ B)} {ρ : ℝ} {p : A ⊕ B → ℝ} (hp : ∀ i, 0 < p i)
    (hMp : toR (penner (bipartiteAdj G.inter) w) *ᵥ p = ρ • p) (c : Loop S) :
    InterGrowsLe (hcomp (w.map (shear R))) c (core R) ρ := by
  obtain ⟨l, hl, hc⟩ := exists_walk (R := R) c
  obtain ⟨hq, hFq⟩ := fathi_eig (bipartiteAdj_symm G.inter) (Fried.Invariance.exists_nb' G) hp hMp
  obtain ⟨C, -, hC⟩ := orbit_le (Fried.Invariance.toR_nonneg _) hq hFq
    (x := fun j => (cnt G l j : ℝ)) fun i => Nat.cast_nonneg _
  refine ⟨Fintype.card (A ⊕ B) * C, Eventually.of_forall fun n => ?_⟩
  obtain ⟨h1, h2⟩ := homotopic_iterate_tws R w hl hc n
  refine ⟨fun v => ne_top_of_le_ne_top (ENat.natCast_ne_top _) (inter_le_cnt R h1 h2 v), ?_⟩
  rw [mul_assoc, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun v _ => le_trans ?_ (hC n v)
  rw [← toR_pow, toR_mulVec, ← cnt_iterate_tws]
  exact_mod_cast ENat.toNat_le_of_le_natCast (inter_le_cnt R h1 h2 v)

/-- The crossings of the rows by the iterates of a core curve are bounded below by the orbit of
the corresponding weight vector. -/
lemma le_totalInter_core (w : List (A ⊕ B)) (v : A ⊕ B) (a : A) (b : B)
    (hab : 0 < G.inter a b) (n : ℕ) :
    (((penner (bipartiteAdj G.inter) w ^ n) *ᵥ Pi.single v 1) (.inr b) : ℝ) ≤
      totalInter (hcomp (w.map (shear R))) (core R v) (core R) n := by
  obtain ⟨h1, h2⟩ := homotopic_iterate_tws R w _ (homotopic_core R v) n
  have h3 := cnt_le_intersectionNumber a (pos_iterate_tws (pos_lap _ _) w n) h1
  rw [← intersectionNumber_congr h2] at h3
  have h4 := ne_top_of_le_ne_top (ENat.natCast_ne_top _) (inter_le_cnt R h1 h2 (.inl a))
  have h5 := ENat.toNat_le_toNat h3 h4
  rw [ENat.toNat_natCast, cnt_iterate_tws, cnt_coreWalk,
    intertwine_pow (bipartiteAdj_symm G.inter)] at h5
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun u => ((intersectionNumber (Loop.map (hpow (hcomp (w.map (shear R))) n) (core R v))
      (core R u)).toNat : ℝ)) (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ (.inl a)))
  refine Nat.cast_le.2 (le_trans ?_ h5)
  set y := (penner (bipartiteAdj G.inter) w ^ n) *ᵥ Pi.single v 1
  exact (Nat.le_mul_of_pos_left (y (.inr b)) hab).trans (Finset.single_le_sum
    (f := fun t => bipartiteAdj G.inter (.inl a) t * y t)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (.inr b)) :)

/-- Fathi's growth of intersection numbers on the model. -/
theorem modelGrowth : Contract.ModelGrowth := by
  intro a b Q G S R w hw
  obtain ⟨q⟩ := G.nonempty
  have ha : 0 < a := (G.row q).pos
  have hb : 0 < b := (G.col q).pos
  have hconn := Fried.Invariance.graphConnected G
  obtain ⟨ρ, hρ, hrad, ⟨p, hp, hMp⟩, hgr⟩ := penner_growth_bipartite ha hb hw hconn
  obtain ⟨k, hk⟩ := hconn
  let v : Fin a ⊕ Fin b := .inl (G.row q)
  have hv : (Pi.single v 1 : Fin a ⊕ Fin b → ℕ) ≠ 0 := fun h => by
    simpa using congrFun h v
  have hge : InterGrowsGe (hcomp (w.map (shear R))) (core R v) (core R) ρ := by
    refine eventually_ge_of_shift (by linarith) (hgr _ hv).2 k fun n => le_trans ?_
      (le_totalInter_core R w v _ _ (Fried.Invariance.inter_pos G q) (n + k))
    exact_mod_cast coord_ge (fun i j => (hk i j).trans_le
      (pow_mono' (fun i j => penner_ge _ w i j (hw i)) k i j)) _ n _
  exact ⟨ha, hb, ⟨k, hk⟩, shear R, core R, ρ, isShear R, carries_core R, hρ, hrad,
    ⟨interGrowsLe_shear R hp hMp, _, hge⟩, v, hge⟩

end
end Fried.Growth
