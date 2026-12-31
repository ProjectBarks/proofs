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

public import Fried.Full.Cover.Main
public import Fried.Anosov.Multi
public import Fried.Thurston.Preserve

/-! From a step on the cover and re-cutting to the pseudo-Anosov map on the fibre. -/

@[expose] public section


set_option linter.unusedSectionVars false

namespace Fried.Full.Final

open Finset

noncomputable section

variable {d : Datum} {m : ℕ}

lemma sum_cell (g : Bool → Bool → ℤ → Plane) :
    ∑ c : d.Cell, g c.i c.j c.l =
      ∑ i : Bool, ∑ j : Bool, ∑ l ∈ d.D, (d.n i j l : ℝ) • g i j l := by
  rw [Fintype.sum_sigma]
  simp only [Datum.Cell.i, Datum.Cell.j, Datum.Cell.l, sum_const, card_univ, Fintype.card_fin,
    Nat.cast_smul_eq_nsmul]
  rw [← Fintype.sum_equiv (Equiv.ofBijective (fun x : Bool × Bool × d.D =>
      (⟨(x.1, x.2.1, x.2.2), x.2.2.2⟩ : {t : Term // t.2.2 ∈ d.D}))
      ⟨fun x y h => by simpa [Prod.ext_iff] using h, fun t => ⟨(t.1.1, t.1.2.1, ⟨t.1.2.2, t.2⟩), rfl⟩⟩)
    (fun x => d.n x.1 x.2.1 x.2.2 • g x.1 x.2.1 x.2.2) _ fun _ => rfl]
  simp only [Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    sum_coe_sort d.D fun l => d.n i j l • g i j l

lemma per_int {f : ℤ → Plane} {N : ℤ} (h : ∀ q, f (q + N) = f q) (k q : ℤ) : f (q + N * k) = f q := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => rw [mul_add, mul_one, ← add_assoc, h, ih]
  | pred k ih => rw [← h, show q + N * (-(k : ℤ) - 1) + N = q + N * -(k : ℤ) by ring, ih]

variable [NeZero (4 * m)]

lemma per_val {f : CCyl → Plane} (h : ∀ v : CCyl, f (v.1, v.2 + 4 * m) = f v) (i : Bool) (q : ℤ) :
    f (i, ((q : ZMod (4 * m)).val : ℤ)) = f (i, q) := by
  rw [ZMod.val_intCast]
  have := per_int (f := fun q => f (i, q)) (N := 4 * m) (fun q => h (i, q)) (-(q / (4 * m))) q
  rw [show q % ((4 * m : ℕ) : ℤ) = q + 4 * m * -(q / (4 * m)) by
    rw [Int.emod_def]; push_cast; ring]
  exact this

lemma cast_val (q : ZMod (4 * m)) : (((q.val : ℤ)) : ZMod (4 * m)) = q := by simp

variable {σ : CoverShape}

lemma ex_desc (h : σ.Periodic m) (j : Bool) (q : ℤ) :
    (σ.descend m).ex (j, q) = σ.ex (j, q) := per_val (fun v => (h v).1) j q
lemma ey_desc (h : σ.Periodic m) (i : Bool) (q : ℤ) :
    (σ.descend m).ey (i, q) = σ.ey (i, q) := per_val (fun v => (h v).2) i q

variable (F : FibreModel d m)

lemma valid_desc (h : σ.Periodic m) (hv : σ.Valid d) : (σ.descend m).Valid F.G := by
  rintro ⟨c, q⟩
  rw [F.row_eq, F.col_eq]
  simp only [Tile.row, Tile.col]
  rw [← cast_val q, ← Int.cast_add, ex_desc h, ey_desc h]
  exact hv _ _ _ c.1.2 _

lemma inter_cast (a b : Cyl m) : (F.G.inter a b : ℝ) =
    ∑ t : Tile d m, if t.row = a ∧ t.col = b then 1 else 0 := by
  classical
  rw [sum_boole, Gluing.inter, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 2
  ext t; simp [F.row_eq, F.col_eq]

lemma rowTotal_desc (h : σ.Periodic m) (i : Bool) (r : ℤ) :
    rowTotal F.G (σ.descend m) (i, r) = rowHol d σ (i, r) := by
  have e : rowTotal F.G (σ.descend m) (i, r) =
      ∑ t : Tile d m, if t.row = ((i, (r : ZMod (4 * m))) : Cyl m) then (σ.descend m).ex t.col else 0 := by
    simp only [rowTotal, inter_cast, sum_smul, ite_smul, one_smul, zero_smul]
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    simp [ite_and]
  rw [e, Fintype.sum_prod_type]
  have e2 : ∀ c : d.Cell, (∑ q : ZMod (4 * m), if Tile.row (d := d) (c, q) = ((i, (r : ZMod (4 * m))) : Cyl m) then
      (σ.descend m).ex (Tile.col (d := d) (c, q)) else 0) =
      (fun i' j l => if i' = i then σ.ex (j, r - l) else 0) c.i c.j c.l := by
    intro c
    rw [sum_eq_single ((r - c.l : ℤ) : ZMod (4 * m))]
    · simp only [Tile.row, Tile.col, Prod.mk.injEq]
      rw [ex_desc h]; simp
    · intro q _ hq
      refine ite_eq_right fun e => hq ?_
      have := (Prod.mk.inj e).2
      push_cast; rw [← this]; simp
    · simp
  simp only [e2]
  rw [sum_cell fun i' j l => if i' = i then σ.ex (j, r - l) else 0]
  cases i <;> simp [rowHol]

lemma colTotal_desc (h : σ.Periodic m) (j : Bool) (q : ℤ) :
    colTotal F.G (σ.descend m) (j, q) = colHol d σ (j, q) := by
  have e : colTotal F.G (σ.descend m) (j, q) =
      ∑ t : Tile d m, if t.col = ((j, (q : ZMod (4 * m))) : Cyl m) then (σ.descend m).ey t.row else 0 := by
    simp only [colTotal, inter_cast, sum_smul, ite_smul, one_smul, zero_smul]
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    by_cases h1 : t.col = (j, (q : ZMod (4 * m))) <;> simp [h1]
  rw [e, Fintype.sum_prod_type]
  have e2 : ∀ c : d.Cell, (∑ s : ZMod (4 * m), if Tile.col (d := d) (c, s) = ((j, (q : ZMod (4 * m))) : Cyl m) then
      (σ.descend m).ey (Tile.row (d := d) (c, s)) else 0) =
      (fun i j' l => if j' = j then σ.ey (i, q + l) else 0) c.i c.j c.l := by
    intro c
    rw [sum_eq_single (q : ZMod (4 * m))]
    · simp only [Tile.row, Tile.col, Prod.mk.injEq, and_true]
      rw [← Int.cast_add, ey_desc h]
    · intro s _ hs
      exact ite_eq_right fun e => hs (Prod.mk.inj e).2
    · simp
  simp only [e2]
  rw [sum_cell fun i j' l => if j' = j then σ.ey (i, q + l) else 0]
  cases j <;> simp [colHol]

variable {x : ℝ}

lemma exists_map (hR : Contract.Recut) (T : Step d m x) :
    ∃ f : F.S ≃ₜ F.S, F.R.IsAffineOn (T.σ₀.descend m) f (stretch x) := by
  have v0 := valid_desc F T.per₀ T.valid₀
  have v1 := valid_desc F T.per₁ T.valid₁
  have v2 := valid_desc F T.per₂ T.valid₂
  choose k₁ hk₁ using T.ex₁
  choose k₂ hk₂ using T.ey₂
  obtain ⟨h₁, f₁⟩ := hR _ _ _ F.G F.S F.R _ _ v0 v1 (Or.inl ⟨fun b => k₁ (b.1, b.2.val), by
    refine ⟨by simp [CoverShape.descend, T.ey₁], fun ⟨j, q⟩ => ?_⟩
    have := colTotal_desc F T.per₀ j q.val
    rw [cast_val] at this
    rw [this]; exact hk₁ _⟩)
  obtain ⟨h₂, f₂⟩ := hR _ _ _ F.G F.S F.R _ _ v1 v2 (Or.inr ⟨fun a => k₂ (a.1, a.2.val), by
    refine ⟨by simp [CoverShape.descend, T.ex₂], fun ⟨i, q⟩ => ?_⟩
    have := rowTotal_desc F T.per₁ i q.val
    rw [cast_val] at this
    rw [this]; exact hk₂ _⟩)
  have fin : Anosov.FinAff F.R (T.σ₀.descend m) (T.σ₂.descend m) (h₁.trans h₂) :=
    Anosov.FinAff.comp (h₁ := h₁) (h₂ := h₂) v1 f₁ f₂
  refine ⟨_, Anosov.isAffineOn_of_finAff fin F.τ_cells fun ⟨c, q⟩ r => ?_⟩
  simp only [Gluing.coord, F.row_eq, F.col_eq, Tile.row, Tile.col, Tile.shift]
  rw [← cast_val q]
  generalize (q.val : ℤ) = s
  rw [show (s : ZMod (4 * m)) + 1 = ((s + 1 : ℤ) : ZMod (4 * m)) by simp, ← Int.cast_add,
    ← Int.cast_add, ex_desc T.per₀, ey_desc T.per₀, ex_desc T.per₂, ey_desc T.per₂,
    ← T.ex_shift (c.j, s), ← T.ey_shift (c.i, s + c.l), add_right_comm s 1]
  ext <;> simp [act] <;> ring

omit [NeZero (4 * m)] in
theorem direct_of (hB : Contract.BuildFibre) (hS : Contract.Shapes) (hR : Contract.Recut) :
    Contract.Direct := by
  intro d m x p hm hx hp hs
  have : NeZero (4 * m) := ⟨by have := abs_lt.1 (hm 1 d.one_mem); omega⟩
  obtain ⟨F⟩ := hB d m hm
  obtain ⟨T⟩ := hS d m x p hm hx hp hs
  obtain ⟨f, hf⟩ := exists_map F hR T
  obtain ⟨G, hT, -, hA⟩ := Thurston.cellFlat _ _ _ F.G F.S F.R _ 1 1
    (valid_desc F T.per₀ T.valid₀) (by simp) (by simp)
  have := hA f _ hf
  rw [one_mul, mul_one] at this
  exact ⟨F.S, f, F.genus, IsPseudoAnosov.preservesOrientation ⟨hx, G, this⟩, hx, G, hT, this⟩

end
end Fried.Full.Final
