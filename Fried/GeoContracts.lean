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

public import Fried.Contracts
public import Fried.Geometry

/-! The shared model of a surface glued from rectangles, one per crossing, and the geometric
contracts between the parts. -/

@[expose] public section

namespace Fried

open Set Filter Topology

noncomputable section

/-! ### Combinatorial gluing by translations -/

namespace Gluing
variable {A B Q : Type} (G : Gluing A B Q)

/-- The number of crossings. -/
noncomputable def inter : Matrix A B ℕ := fun a b => Nat.card {q // G.row q = a ∧ G.col q = b}

/-- The curve of `A ⊕ B` through cell `q` in the given direction. -/
def label (v : A ⊕ B) (q : Q) : Prop := match v with
  | .inl a => G.row q = a
  | .inr b => G.col q = b

/-- The number of cells on curve `v`. -/
noncomputable def len (v : A ⊕ B) : ℕ := Nat.card {q // G.label v q}

/-- Rectangles of widths `w` and heights `h`. -/
def Shape.rect (w : B → ℝ) (h : A → ℝ) : Shape A B := ⟨fun b => (w b, 0), fun a => (0, h a)⟩

end Gluing

namespace Realization
variable {A B Q : Type} {G : Gluing A B Q} {S : Surface} (R : Realization G S)

/-- The core curve of row `a` or column `b`, as a set. -/
def coreSet : A ⊕ B → Set S
  | .inl a => ⋃ q ∈ {q | G.row q = a}, R.cell q '' (Icc 0 1 ×ˢ {1 / 2})
  | .inr b => ⋃ q ∈ {q | G.col q = b}, R.cell q '' ({1 / 2} ×ˢ Icc 0 1)

/-- Point at position `s` (in cell units, `s ≥ 0`) along the row of `q`, at height `y`. -/
noncomputable def rowPt (q : Q) (s y : ℝ) : S := R.cell ((G.right)^[⌊s⌋₊] q) (Int.fract s, y)

/-- Point at position `s` (in cell units, `s ≥ 0`) along the column of `q`, at abscissa `x`. -/
noncomputable def colPt (q : Q) (x s : ℝ) : S := R.cell ((G.up)^[⌊s⌋₊] q) (x, Int.fract s)

/-- Fathi's twist on the whole cylinder of `v`: the positive shear `(s, y) ↦ (s + n y, y)` for a
row, the negative shear `(x, s) ↦ (x, s + n x)` for a column, `n` the number of cells. -/
def IsShear (v : A ⊕ B) (f : S ≃ₜ S) : Prop :=
  let n : ℝ := G.len v
  (∀ q, G.label v q → ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    match v with
    | .inl _ => f (R.rowPt q s t) = R.rowPt q (s + n * t) t
    | .inr _ => f (R.colPt q t s) = R.colPt q t (s + n * t)) ∧
  ∀ q, ¬ G.label v q → ∀ p ∈ unitSq, f (R.cell q p) = R.cell q p

/-- `P` is the pair of core curves. -/
def Carries (P : FillingPair S A B) : Prop := ∀ v, range (P.curve v) = R.coreSet v

/-- `f` carries cell `q` onto cell `π q` by the identity in cell coordinates. -/
def IsCellPerm (π : Q → Q) (f : S ≃ₜ S) : Prop := ∀ q, ∀ p ∈ unitSq, f (R.cell q p) = R.cell (π q) p

/-- `f` is affine with derivative `M` in the shaped cells, wherever source and image are
interior to cells. -/
def IsAffineOn (σ : Gluing.Shape A B) (f : S ≃ₜ S) (M : Mat2) : Prop :=
  ∀ q q', ∀ p ∈ openSq, ∀ r ∈ openSq, f (R.cell q p) = R.cell q' r →
    ∃ t : Plane, G.coord σ q' r = act M (G.coord σ q p) + t ∧
      ∀ᶠ p' in 𝓝 p, ∃ r' ∈ openSq, f (R.cell q p') = R.cell q' r' ∧
        G.coord σ q' r' = act M (G.coord σ q p') + t

end Realization

/-! ### Cyclic data -/

namespace CyclicDatum
variable {x : ℝ} (D : CyclicDatum x)

instance : NeZero D.m := ⟨by have := D.three_le; omega⟩

/-- The curves `a_{i,k}`. -/
abbrev VA := Bool × ZMod D.m
/-- The curves `b_{c,k}`. -/
abbrev VB := {c // c ∈ D.cols} × ZMod D.m

/-- The crossings. -/
abbrev Cross := {ab : D.VA × D.VB // crosses ab.2.1.1 ab.2.2 ab.1}

noncomputable instance : Fintype D.Cross := Fintype.ofFinite _

open Classical in
/-- The intersection matrix. -/
noncomputable def inter : Matrix D.VA D.VB ℕ := fun a b => if crosses b.1.1 b.2 a then 1 else 0

/-- Shift by one. -/
def shift : D.VA ⊕ D.VB → D.VA ⊕ D.VB := Sum.map (fun a => (a.1, a.2 + 1)) fun b => (b.1, b.2 + 1)

/-- `g_k`: `n c` twists about each `b_{c,k}`, then one about each `a_{i,k}`. -/
noncomputable def block (k : ZMod D.m) : List (D.VA ⊕ D.VB) :=
  (D.cols.attach.toList.flatMap fun c => List.replicate (D.n c.1) (Sum.inr (c, k) : D.VA ⊕ D.VB)) ++
    [.inl (false, k), .inl (true, k)]

/-- The full word `g_0, …, g_{m-1}`. -/
noncomputable def word : List (D.VA ⊕ D.VB) := (List.range D.m).flatMap fun k : ℕ => D.block k

end CyclicDatum

/-- The surface of Lemma 2.1 with its symmetry and twists. -/
structure CyclicModel {x : ℝ} (D : CyclicDatum x) where
  S : Surface
  genus : GenusAtLeastTwo S
  G : Gluing D.VA D.VB D.Cross
  row_eq : ∀ q, G.row q = q.1.1
  col_eq : ∀ q, G.col q = q.1.2
  R : Realization G S
  P : FillingPair S D.VA D.VB
  carries : R.Carries P
  inter_eq : P.inter = D.inter
  distinctA : ∀ a a' : D.VA, a ≠ a' → ¬ SameClass (P.curve (.inl a)) (P.curve (.inl a'))
  distinctB : ∀ b b' : D.VB, (∃ a, D.inter a b ≠ D.inter a b') →
    ¬ SameClass (P.curve (.inr b)) (P.curve (.inr b'))
  σ : S ≃ₜ S
  σ_oriented : PreservesOrientation σ
  σ_order : ∀ y, hpow σ D.m y = y
  σ_free : ∀ k, 0 < k → k < D.m → ∃ y, hpow σ k y ≠ y
  σ_cells : R.IsCellPerm (fun q => ⟨((q.1.1.1, q.1.1.2 + 1), (q.1.2.1, q.1.2.2 + 1)), by
    obtain ⟨⟨a, b⟩, h⟩ := q
    rcases h with h | ⟨h0, h⟩
    · exact Or.inl (by simp only at h ⊢; rw [h])
    · exact Or.inr ⟨h0, by simp only at h ⊢; rw [h]; congr 1; ring⟩⟩) σ
  σ_curves : ∀ v, range (Loop.map σ (P.curve v)) = range (P.curve (D.shift v))
  twist : D.VA ⊕ D.VB → S ≃ₜ S
  isShear : ∀ v, R.IsShear v (twist v)
  isTwist : ∀ v, IsDehnTwist (P.curve v) v.isLeft (twist v)
  equivariant : ∀ v y, twist (D.shift v) (σ y) = σ (twist v y)

/-- A connected bipartite graph, in the form `Converse` takes. -/
def GraphConnected {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (Ω : Matrix A B ℕ) : Prop := ∃ k : ℕ, ∀ i j, 0 < ((1 + bipartiteAdj Ω) ^ k) i j

/-- `ρ` is the spectral radius of the Penner matrix. -/
def PennerRadius {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (Ω : Matrix A B ℕ) (w : List (A ⊕ B)) (ρ : ℝ) : Prop :=
  IsSpectralRadius ((penner (bipartiteAdj Ω) w).map (fun k : ℕ => (k : ℝ))) ρ

/-- The intersection numbers of curves with the family `F` grow under `g` at rate `ρ`:
at most that fast for every closed curve, at least that fast for some closed curve. -/
def HasGrowthRate {X V : Type} [TopologicalSpace X] [Fintype V] (g : X ≃ₜ X)
    (F : V → Loop X) (ρ : ℝ) : Prop :=
  (∀ c : Loop X, InterGrowsLe g c F ρ) ∧ ∃ c : Loop X, InterGrowsGe g c F ρ

end

end Fried

namespace Fried.Contract

/-- Every connected gluing is realized by a surface. -/
def Realize : Prop :=
  ∀ (A B Q : Type) (G : Gluing A B Q), ∃ S : Surface, Nonempty (Realization G S)

/-- Every connected finite simple bipartite graph is the intersection graph
of a filling pair in minimal position, carried by a surface glued from cells. -/
def BuildSurface : Prop :=
  ∀ (a b : ℕ) (Ω : Matrix (Fin a) (Fin b) ℕ), 0 < a → 0 < b → (∀ i j, Ω i j ≤ 1) →
    GraphConnected Ω →
    ∃ (Q : Type) (G : Gluing (Fin a) (Fin b) Q) (S : Surface) (R : Realization G S)
      (P : FillingPair S (Fin a) (Fin b)), G.inter = Ω ∧ P.inter = Ω ∧ R.Carries P

/-- Lemma 2.1. -/
def CyclicSurface : Prop := ∀ (x : ℝ) (D : CyclicDatum x), Nonempty (CyclicModel D)

/-- Lemma 2.2. -/
def CyclicAnosov : Prop :=
  ∀ x : ℝ, 1 < x → ∀ D : CyclicDatum x, ∃ (S : Surface) (f : S ≃ₜ S),
    GenusAtLeastTwo S ∧ IsPseudoAnosovOrientable f x ∧ ArisesFromPenner (hpow f D.m)

/-- Fathi's growth of intersection numbers, for every Penner map. -/
def PennerGrowth : Prop :=
  ∀ (S : Surface) (a b : ℕ) (P : PennerMap S (Fin a) (Fin b)),
    0 < a ∧ 0 < b ∧ GraphConnected P.inter ∧ ∃ ρ : ℝ, 1 < ρ ∧ PennerRadius P.inter P.word ρ ∧
      HasGrowthRate P.prod P.curve ρ

/-- The growth rate of intersection numbers with a filling pair is the
stretch factor. -/
def GrowthInvariance : Prop :=
  ∀ (S : Surface) (f g : S ≃ₜ S) (lam ρ : ℝ) (a b : ℕ) (P : FillingPair S (Fin a) (Fin b)),
    IsPseudoAnosov f lam → Homotopic f g → 0 < ρ → HasGrowthRate g P.curve ρ → ρ = lam

/-- Thurston's construction. -/
def ThurstonGeometry : Prop := ∀ ρ : ℝ, ThurstonRealizes ρ → IsStretchFactor ρ

/-- Shared bridge: shaped cells carry a translation structure, read
through any `L` of positive determinant, in which cellwise affine maps are affine. -/
def CellFlat : Prop :=
  ∀ (A B Q : Type) (G : Gluing A B Q) (S : Surface) (R : Realization G S)
    (σ : Gluing.Shape A B) (L L' : Mat2), Gluing.Shape.Valid G σ → 0 < L.det → L * L' = 1 →
    ∃ F : FlatStructure S, F.IsTranslation ∧ R.IsFlatOf σ L F ∧
      ∀ (f : S ≃ₜ S) (M : Mat2), R.IsAffineOn σ f M → F.IsAffine f (L * M * L')

end Fried.Contract
