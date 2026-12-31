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

public import Fried.Anosov.Recut
public import Fried.Anosov.Eigen
public import Fried.Final.Basic

/-! Shapes from a pair of positive vectors, multitwists along lists of curves, and the
affine map obtained by following a re-cutting with the inverse of a cell permutation. -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

namespace Fried.Anosov

open Set Filter Topology

noncomputable section

variable {A B Q I : Type} {G : Gluing A B Q} {S : Surface}

/-- The shape with sides `ex b = (l b, -w b)` and `ey a = (l a, w a)`. -/
def shp (l w : A ⊕ B → ℝ) : Gluing.Shape A B :=
  ⟨fun b => (l (.inr b), -w (.inr b)), fun a => (l (.inl a), w (.inl a))⟩

variable {l w l' w' : A ⊕ B → ℝ}

lemma shp_valid (hl : ∀ v, 0 < l v) (hw : ∀ v, 0 < w v) : (shp l w).Valid G := fun q => by
  have := hl (.inr (G.col q)); have := hl (.inl (G.row q))
  have := hw (.inr (G.col q)); have := hw (.inl (G.row q))
  simp only [shp]; nlinarith

lemma fits_rows (hl : ∀ v, 0 < l v) (hw : ∀ v, 0 < w v) : (rows G).Fits (shp l w) :=
  ⟨fun q => ⟨hl _, by simpa [rows, shp] using hw _⟩, fun a => ⟨hl _, by simpa [rows, shp] using hw _⟩⟩

lemma fits_cols (hl : ∀ v, 0 < l v) (hw : ∀ v, 0 < w v) : (cols G).Fits (shp l w) :=
  ⟨fun q => ⟨hl _, hw _⟩, fun b => ⟨hl _, by simpa [cols, shp] using hw _⟩⟩

/-- Total multiplicity of `v` in a list. -/
def mult {V : Type} [DecidableEq V] (L : List (V × ℕ)) (v : V) : ℕ :=
  (L.map fun p => if p.1 = v then p.2 else 0).sum

namespace Lane

lemma total_eq [Fintype Q] [DecidableEq I] (Λ : Lane G I) (σ : Gluing.Shape A B) (i : I) :
    Λ.total σ i = ∑ q with Λ.lab q = i, Λ.side σ q := by
  rw [total, Finset.sum_subtype (p := fun q => Λ.lab q = i) _ (by simp), ← (Λ.enum i).sum_comp,
    Finset.sum_range]
  rfl

lemma shears_list [DecidableEq I] {Λ : Lane G I} {R : Realization G S} (tw : I → S ≃ₜ S)
    (h : ∀ i, R.IsShear (Λ.vec i) (tw i)) (L : List (I × ℕ)) :
    Λ.Shears R (mult L) (hcomp ((expand L).map tw)) := by
  have rep : ∀ (i : I) (n : ℕ), Λ.Shears R (fun j => if i = j then n else 0)
      (hcomp ((List.replicate n i).map tw)) := by
    intro i n
    induction n with
    | zero => intro j z hz; simp [shr]
    | succ n ih =>
      have := (shears_of_isShear (Λ := Λ) (h i)).comp ih
      intro j z hz
      rw [List.replicate_succ, List.map_cons, hcomp_cons,
        ← Function.comp_apply (f := hcomp ((List.replicate n i).map tw)), this j z hz]
      congr 2; funext j
      by_cases e : i = j
      · subst e; simp [add_comm]
      · simp [e, Ne.symm e]
  induction L with
  | nil => exact shears_id
  | cons p L ih =>
    have := (rep p.1 p.2).comp ih
    intro j z hz
    rw [expand, List.flatMap_cons, List.map_append, hcomp_append]
    exact this j z hz

end Lane

variable [Fintype A] [Fintype B] [Fintype Q] [DecidableEq A] [DecidableEq B]

lemma sum_row (a : A) (y : B → ℝ) :
    ∑ q with G.row q = a, y (G.col q) = nb (bipartiteAdj G.inter) (.inl a) (Sum.elim 0 y) := by
  simp only [nb, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, zero_add]
  rw [← Finset.sum_fiberwise_of_maps_to (g := G.col) (t := Finset.univ) (by simp)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => y b) fun q hq => by rw [(Finset.mem_filter.1 hq).2],
    Finset.sum_const, nsmul_eq_mul, Finset.filter_filter]
  simp [bipartiteAdj, Gluing.inter, Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma sum_col (b : B) (y : A → ℝ) :
    ∑ q with G.col q = b, y (G.row q) = nb (bipartiteAdj G.inter) (.inr b) (Sum.elim y 0) := by
  simp only [nb, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, add_zero]
  rw [← Finset.sum_fiberwise_of_maps_to (g := G.row) (t := Finset.univ) (by simp)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => y a) fun q hq => by rw [(Finset.mem_filter.1 hq).2],
    Finset.sum_const, nsmul_eq_mul, Finset.filter_filter]
  simp [bipartiteAdj, Gluing.inter, Nat.card_eq_fintype_card, Fintype.card_subtype, and_comm]

lemma nb_row (a : A) (y : A ⊕ B → ℝ) :
    nb (bipartiteAdj G.inter) (.inl a) (Sum.elim 0 fun b => y (.inr b)) = nb (bipartiteAdj G.inter) (.inl a) y :=
  nb_congr _ _ fun t ht => by cases t; exacts [absurd rfl ht, rfl]

lemma nb_col (b : B) (y : A ⊕ B → ℝ) :
    nb (bipartiteAdj G.inter) (.inr b) (Sum.elim (fun a => y (.inl a)) 0) = nb (bipartiteAdj G.inter) (.inr b) y :=
  nb_congr _ _ fun t ht => by cases t; exacts [rfl, absurd rfl ht]

/-- `k i` twists about the rows. -/
lemma twisted_rows (hl : ∀ v, 0 < l v) (hw : ∀ v, 0 < w v) (hl' : ∀ v, 0 < l' v) (hw' : ∀ v, 0 < w' v)
    (k : A → ℕ) (hb : ∀ b, l' (.inr b) = l (.inr b) ∧ w' (.inr b) = w (.inr b))
    (ha : ∀ a, l' (.inl a) = l (.inl a) - k a * nb (bipartiteAdj G.inter) (.inl a) l ∧
      w' (.inl a) = w (.inl a) + k a * nb (bipartiteAdj G.inter) (.inl a) w) :
    (rows G).Twisted (shp l w) (shp l' w') k where
  fits := fits_rows hl hw
  fits' := fits_rows hl' hw'
  side q := by simp [rows, shp, hb]
  edge a := by
    rw [Lane.total_eq]
    change ((l' (.inl a), w' (.inl a)) : Plane) = (l (.inl a), w (.inl a)) -
      (k a : ℝ) • ∑ q with G.row q = a, ((l (.inr (G.col q)), -w (.inr (G.col q))) : Plane)
    ext
    · simp only [Prod.fst_sub, Prod.smul_fst, Prod.fst_sum, smul_eq_mul, (ha a).1]
      rw [sum_row a fun b => l (.inr b), nb_row]
    · simp only [Prod.snd_sub, Prod.smul_snd, Prod.snd_sum, smul_eq_mul, (ha a).2, Finset.sum_neg_distrib]
      rw [sum_row a fun b => w (.inr b), nb_row]; ring

/-- `k i` twists about the columns. -/
lemma twisted_cols (hl : ∀ v, 0 < l v) (hw : ∀ v, 0 < w v) (hl' : ∀ v, 0 < l' v) (hw' : ∀ v, 0 < w' v)
    (k : B → ℕ) (ha : ∀ a, l' (.inl a) = l (.inl a) ∧ w' (.inl a) = w (.inl a))
    (hb : ∀ b, l' (.inr b) = l (.inr b) - k b * nb (bipartiteAdj G.inter) (.inr b) l ∧
      w' (.inr b) = w (.inr b) + k b * nb (bipartiteAdj G.inter) (.inr b) w) :
    (cols G).Twisted (shp l w) (shp l' w') k where
  fits := fits_cols hl hw
  fits' := fits_cols hl' hw'
  side q := by simp [cols, shp, ha]
  edge b := by
    rw [Lane.total_eq]
    change ((l' (.inr b), -w' (.inr b)) : Plane) = (l (.inr b), -w (.inr b)) -
      (k b : ℝ) • ∑ q with G.col q = b, ((l (.inl (G.row q)), w (.inl (G.row q))) : Plane)
    ext
    · simp only [Prod.fst_sub, Prod.smul_fst, Prod.fst_sum, smul_eq_mul, (hb b).1]
      rw [sum_col b fun a => l (.inl a), nb_col]
    · simp only [Prod.snd_sub, Prod.smul_snd, Prod.snd_sum, smul_eq_mul, (hb b).2]
      rw [sum_col b fun a => w (.inl a), nb_col]; ring

/-- A re-cutting followed by the inverse of a cell permutation is cellwise affine. -/
lemma isAffineOn_of_finAff {R : Realization G S} {σ σ' : Gluing.Shape A B} {h τ : S ≃ₜ S}
    {π : Q → Q} (H : FinAff R σ σ' h) (hτ : R.IsCellPerm π τ) {M : Mat2}
    (hM : ∀ q r, act M (G.coord σ' (π q) r) = G.coord σ q r) :
    R.IsAffineOn σ (h.trans τ.symm) M := by
  intro q q' p hp r hr e
  have e' : h (R.cell q p) = R.cell (π q') r := by
    rw [← hτ q' r (sq_of_open hr), ← e]; simp
  obtain ⟨t, ht⟩ := H.near h.continuous hp hr e'
  have hadd : ∀ u v, act M (u + v) = act M u + act M v := fun u v => by ext <;> simp [act] <;> ring
  have key : ∀ p' r', G.coord σ' (π q') r' = G.coord σ q p' + t →
      G.coord σ q' r' = act M (G.coord σ q p') + act M t := fun p' r' h => by rw [← hM, h, hadd]
  obtain ⟨r0, hr0, e0, c0⟩ := ht.self_of_nhds
  obtain ⟨-, rfl⟩ := eq_of_cell_eq R hr (sq_of_open hr0) (e'.symm.trans e0)
  refine ⟨act M t, key _ _ c0, ?_⟩
  filter_upwards [ht] with p' ⟨r', hr', e1, c1⟩
  refine ⟨r', hr', ?_, key _ _ c1⟩
  rw [Homeomorph.trans_apply, e1, ← hτ q' r' (sq_of_open hr'), Homeomorph.symm_apply_apply]

end

end Fried.Anosov
