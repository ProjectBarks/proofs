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

public import Fried.Anosov.Multi
public import Fried.SAFContracts
public import Fried.Surface.Model
public import Fried.Thurston.CellFlat

/-! Lemma 2.2: the pseudo-Anosov root of a cyclic datum. -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

namespace Fried.Anosov

open Set Filter Topology

noncomputable section

variable {x : ℝ} {D : CyclicDatum x}

/-! ### The vectors along `g₀` -/

/-- Multiplicities of `g₀`. -/
def kB (b : CB D) : ℕ := if b.2 = 0 then D.n b.1 else 0
def kA (a : CA D) : ℕ := if a.2 = 0 then 1 else 0

def listB (D : CyclicDatum x) : List (CB D × ℕ) := D.cols.attach.toList.map fun c => ((c, 0), D.n c)
def listA (D : CyclicDatum x) : List (CA D × ℕ) := [((false, 0), 1), ((true, 0), 1)]

lemma count_B (b : CB D) : mult (listB D) b = kB b := by
  rw [mult, listB, List.map_map, Finset.sum_map_toList]
  obtain ⟨c, k⟩ := b
  by_cases h : k = 0
  · subst h; simp [kB]
  · simp [kB, h, Ne.symm h]

lemma count_A (a : CA D) : mult (listA D) a = kA a := by
  rw [mult]
  obtain ⟨i, k⟩ := a
  by_cases h : k = 0
  · subst h; cases i <;> simp [kA, listA]
  · simp [kA, listA, h, Ne.symm h]

lemma expand_map {V W : Type} (f : V → W) (L : List (V × ℕ)) :
    expand (L.map fun p => (f p.1, p.2)) = (expand L).map f := by
  simp [expand, List.flatMap_map, List.map_flatMap]

lemma expand_blk : expand (blk D 0) = (expand (listB D)).map Sum.inr ++ (expand (listA D)).map Sum.inl := by
  rw [← expand_map, ← expand_map, blk, expand, List.flatMap_append]
  congr 2
  simp [blkB, listB]

namespace Sol
variable (T : Sol D)

/-- The vector after the twists of `g₀` about `b`-curves. -/
def mid : CV D → ℝ := run (cA D) T.ε (blkB D 0) T.vec

/-- The vector after `g₀`. -/
def fin : CV D → ℝ := run (cA D) T.ε (blk D 0) T.vec

lemma mid_a (a : CA D) : T.mid (.inl a) = T.vec (.inl a) := by rw [mid, act_blkB]; rfl
lemma mid_b (b : CB D) : T.mid (.inr b) = T.vec (.inr b) + T.ε * kB b * nb (cA D) (.inr b) T.vec := by
  rw [mid, act_blkB]; simp only [Sum.elim_inr, kB]; split_ifs <;> simp
lemma fin_b (b : CB D) : T.fin (.inr b) = T.mid (.inr b) := by rw [fin, blk, run_append, act_blkA]; rfl
lemma fin_a (a : CA D) : T.fin (.inl a) = T.mid (.inl a) + T.ε * kA a * nb (cA D) (.inl a) T.mid := by
  rw [fin, blk, run_append, act_blkA, ← mid]; simp only [Sum.elim_inl, kA]; split_ifs <;> simp

lemma fin_pos (v : CV D) : 0 < T.fin v := by
  have := T.root (sh (-1) v)
  rw [sh_sh, neg_add_cancel, sh_zero] at this
  rw [fin, this]; exact mul_pos T.y_pos (T.vec_pos _)

lemma mid_pos (v : CV D) : 0 < T.mid v := by
  cases v
  · rw [mid_a]; exact T.vec_pos _
  · rw [← fin_b]; exact T.fin_pos _

end Sol

/-! ### The model -/

variable (M : CyclicModel D)

lemma inter_model : M.G.inter = cΩ D := by
  ext a b
  classical
  simp only [Gluing.inter, cΩ, M.row_eq, M.col_eq]
  split_ifs with h
  · refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun q q' => ?_⟩, ⟨⟨⟨(a, b), h⟩, rfl, rfl⟩⟩⟩
    exact Subtype.ext (Subtype.ext (Prod.ext (q.2.1.trans q'.2.1.symm) (q.2.2.trans q'.2.2.symm)))
  · have : IsEmpty {q : D.Cross // q.1.1 = a ∧ q.1.2 = b} :=
      ⟨fun ⟨⟨⟨a', b'⟩, h'⟩, e1, e2⟩ => by simp only at e1 e2; subst e1 e2; exact h h'⟩
    exact Nat.card_of_isEmpty

/-- The shift of crossings. -/
def shiftC (q : D.Cross) : D.Cross := ⟨((q.1.1.1, q.1.1.2 + 1), (q.1.2.1, q.1.2.2 + 1)), by
    obtain ⟨⟨a, b⟩, h⟩ := q
    rcases h with h | ⟨h0, h⟩
    · exact Or.inl (by simp only at h ⊢; rw [h])
    · exact Or.inr ⟨h0, by simp only at h ⊢; rw [h]; congr 1; ring⟩⟩

/-- The product of twists of a word. -/
def prodW (L : List (CV D)) : M.S ≃ₜ M.S := hcomp (L.map M.twist)

lemma prodW_shift (L : List (CV D)) (y : M.S) : prodW M (L.map (sh 1)) (M.σ y) = M.σ (prodW M L y) := by
  induction L generalizing y with
  | nil => rfl
  | cons v L ih =>
    simp only [prodW, List.map_cons, hcomp_cons] at ih ⊢
    rw [show sh 1 v = D.shift v from rfl, M.equivariant, ih]

lemma blk_shift (k : ZMod D.m) : expand (blk D (k + 1)) = (expand (blk D k)).map (sh 1) := by
  simp [expand, blk, blkB, blkA, sh, List.map_flatMap, List.flatMap_map]

lemma prodW_shift_n (n : ℕ) (y : M.S) :
    prodW M (expand (blk D n)) (hpow M.σ n y) = hpow M.σ n (prodW M (expand (blk D 0)) y) := by
  induction n with
  | zero => simp
  | succ n ih => rw [hpow_succ, hpow_succ, Nat.cast_succ, blk_shift, prodW_shift, ih]

lemma prodW_pow (n : ℕ) (y : M.S) :
    hpow M.σ n (hpow ((prodW M (expand (blk D 0))).trans M.σ.symm) n y) = prodW M (expand (pre D n)) y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : ∀ z, hpow M.σ (n + 1) (M.σ.symm z) = hpow M.σ n z := fun z => by
      rw [hpow_apply, hpow_apply, Function.iterate_succ_apply, Homeomorph.apply_symm_apply]
    rw [hpow_succ ((prodW M (expand (blk D 0))).trans M.σ.symm), Homeomorph.trans_apply, e,
      ← prodW_shift_n, ih]
    simp [pre, prodW, expand, List.range_succ, hcomp_append]

/-! ### The root -/

variable (hx : 1 < x)

/-- The invariant shape of a cyclic datum. -/
def shape0 : Gluing.Shape (CA D) (CB D) := shp (solL D hx).vec (solW D hx).vec

lemma shape0_valid : (shape0 (D := D) hx).Valid M.G := shp_valid (solL D hx).vec_pos (solW D hx).vec_pos

lemma coord_shift (q : D.Cross) (r : Plane) :
    act (stretch x) (M.G.coord (shp (solL D hx).fin (solW D hx).fin) (shiftC q) r) =
      M.G.coord (shape0 hx) q r := by
  have h1 : ∀ v, (solL D hx).fin (sh 1 v) = x⁻¹ * (solL D hx).vec v := (solL D hx).root
  have h2 : ∀ v, (solW D hx).fin (sh 1 v) = x * (solW D hx).vec v := (solW D hx).root
  have hx0 : x ≠ 0 := by positivity
  simp only [Gluing.coord, M.row_eq, M.col_eq, shape0, shp, shiftC]
  rw [show (solL D hx).fin (.inr (q.1.2.1, q.1.2.2 + 1)) = _ from h1 (.inr q.1.2),
    show (solL D hx).fin (.inl (q.1.1.1, q.1.1.2 + 1)) = _ from h1 (.inl q.1.1),
    show (solW D hx).fin (.inr (q.1.2.1, q.1.2.2 + 1)) = _ from h2 (.inr q.1.2),
    show (solW D hx).fin (.inl (q.1.1.1, q.1.1.2 + 1)) = _ from h2 (.inl q.1.1)]
  ext <;> simp [act, stretch] <;> field_simp

lemma exists_root : ∃ f : M.S ≃ₜ M.S, M.R.IsAffineOn (shape0 hx) f (stretch x) ∧
    ArisesFromPenner (hpow f D.m) := by
  set L := solL D hx
  set W := solW D hx
  have hG : bipartiteAdj M.G.inter = cA D := by rw [inter_model]; rfl
  have hεL : L.ε = -1 := rfl
  have hεW : W.ε = 1 := rfl
  have T1 : (cols M.G).Twisted (shp L.vec W.vec) (shp L.mid W.mid) kB :=
    twisted_cols L.vec_pos W.vec_pos L.mid_pos W.mid_pos kB (fun a => ⟨L.mid_a a, W.mid_a a⟩) fun b => by
      rw [L.mid_b, W.mid_b, hG, hεL, hεW]; constructor <;> ring
  have T2 : (rows M.G).Twisted (shp L.mid W.mid) (shp L.fin W.fin) kA :=
    twisted_rows L.mid_pos W.mid_pos L.fin_pos W.fin_pos kA (fun b => ⟨L.fin_b b, W.fin_b b⟩) fun a => by
      rw [L.fin_a, W.fin_a, hG, hεL, hεW]; constructor <;> ring
  have hperm : M.R.IsCellPerm shiftC M.σ := M.σ_cells
  obtain ⟨h1, f1, g1⟩ : ∃ h : M.S ≃ₜ M.S, FinAff M.R (shp L.vec W.vec) (shp L.mid W.mid) h ∧
      ∀ g : M.S ≃ₜ M.S, (cols M.G).Shears M.R kB g → Homotopic h g :=
    ⟨_, T1.finAff_recut M.R, fun g => T1.homotopic_recut M.R⟩
  obtain ⟨h2, f2, g2⟩ : ∃ h : M.S ≃ₜ M.S, FinAff M.R (shp L.mid W.mid) (shp L.fin W.fin) h ∧
      ∀ g : M.S ≃ₜ M.S, (rows M.G).Shears M.R kA g → Homotopic h g :=
    ⟨_, T2.finAff_recut M.R, fun g => T2.homotopic_recut M.R⟩
  have hfin : FinAff M.R (shp L.vec W.vec) (shp L.fin W.fin) (h1.trans h2) :=
    FinAff.comp (h₁ := h1) (h₂ := h2) (shp_valid L.mid_pos W.mid_pos) f1 f2
  refine ⟨(h1.trans h2).trans M.σ.symm, isAffineOn_of_finAff hfin hperm (coord_shift M hx), ?_⟩
  have s1 := Lane.shears_list (Λ := cols M.G) (fun b => M.twist (.inr b)) (fun b => M.isShear _) (listB D)
  have s2 := Lane.shears_list (Λ := rows M.G) (fun a => M.twist (.inl a)) (fun a => M.isShear _) (listA D)
  rw [show mult (listB D) = kB from funext count_B] at s1
  rw [show mult (listA D) = kA from funext count_A] at s2
  have H : Homotopic (h1.trans h2) (prodW M (expand (blk D 0))) := by
    rw [prodW, expand_blk, List.map_append]
    have := Homotopic.comp (g1 _ s1) (g2 _ s2)
    refine this.trans (homotopic_of_apply_eq fun y => ?_)
    simp [hcomp_append, List.map_map, Function.comp_def]
  refine arisesFromPenner_of ⟨M.P, M.twist, M.isTwist, word D, mem_word D⟩ ?_
  refine ((H.comp (Homotopic.refl _)).pow D.m).trans (homotopic_of_apply_eq fun y => ?_)
  rw [← M.σ_order (hpow _ D.m y), prodW_pow]; rfl

/-! ### Eigenvectors -/

lemma isPennerEigen_x : IsPennerEigen M.G.inter x D.m
    (Fields.edge (shape0 hx) (Fields.dx ∘ₗ Fields.actL 1)) := by
  have e : Fields.edge (shape0 (D := D) hx) (Fields.dx ∘ₗ Fields.actL 1) = (solL D hx).vec := by
    ext (a | b) <;> simp [Fields.edge, Fields.dx, shape0, shp, act]
  rw [e, inter_model]
  refine ⟨expand (pre D D.m).reverse, x ^ D.m, ?_, Or.inl rfl⟩
  rw [Fields.toR_pennerQ]; exact word_dual D hx

lemma isPennerEigen_y : IsPennerEigen M.G.inter x D.m
    (Fields.edge (shape0 hx) (Fields.dy ∘ₗ Fields.actL 1)) := by
  have e : Fields.edge (shape0 (D := D) hx) (Fields.dy ∘ₗ Fields.actL 1) = Fields.flip (solW D hx).vec := by
    ext (a | b) <;> simp [Fields.edge, Fields.dy, shape0, shp, act, Fields.flip, Fields.side]
  rw [e, inter_model]
  have h : (Fields.toR (Fields.pennerQ (cΩ D) (word D))).mulVec (solW D hx).vec = x ^ D.m • (solW D hx).vec := by
    rw [Fields.toR_pennerQ, word]
    exact (pennerR_expand _ (cA_diag D) _ _).trans (solW D hx).full
  exact ⟨_, _, Fields.flip_eigen _ _ (by positivity) h, Or.inr (Or.inr (Or.inl rfl))⟩

/-- Lemma 2.2 with the flat structure exposed, from its two ingredients. -/
theorem cyclicAnosovFlat_of (hS : Contract.CyclicSurface) (hF : Contract.CellFlat) :
    Contract.CyclicAnosovFlat := by
  intro x hx D
  obtain ⟨M⟩ := hS x D
  obtain ⟨f, hf, hP⟩ := exists_root M hx
  obtain ⟨F, hT, hFo, hA⟩ := hF _ _ _ M.G M.S M.R (shape0 hx) 1 1 (shape0_valid M hx) (by simp) (by simp)
  have := hA f _ hf
  rw [one_mul, mul_one] at this
  exact ⟨M.S, f, F, M.genus, hT, this, hP, _, _, _, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, M.G, M.R, _, 1, D.m,
    shape0_valid M hx, by simp, hFo, by have := D.three_le; omega, isPennerEigen_x M hx,
    isPennerEigen_y M hx⟩

/-- Lemma 2.2, from its two ingredients. -/
theorem cyclicAnosov_of (hS : Contract.CyclicSurface) (hF : Contract.CellFlat) : Contract.CyclicAnosov := by
  intro x hx D
  obtain ⟨S, f, F, hg, hT, hA, hP, -⟩ := cyclicAnosovFlat_of hS hF x hx D
  exact ⟨S, f, hg, ⟨hx, F, hT, hA⟩, hP⟩

/-- Lemma 2.2 with the flat structure exposed. -/
theorem cyclicAnosovFlat : Fried.Contract.CyclicAnosovFlat :=
  cyclicAnosovFlat_of Fried.Surface.cyclicSurface Fried.Thurston.cellFlat

/-- **Lemma 2.2.** -/
theorem cyclicAnosov : Fried.Contract.CyclicAnosov :=
  cyclicAnosov_of Fried.Surface.cyclicSurface Fried.Thurston.cellFlat

end

end Fried.Anosov
