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

public import GapLabelling.Shared.Trail

@[expose] public section

section
/-!
# Pieces of surface

A piece is an equivariant family of oriented triangles whose corners are vertices of finitely
many oriented path systems (slots). A triangle is named by a type `t` and an anchor `g`;
all positions are absolute.
-/

noncomputable section

namespace GapLabelling.Shared

open MeasureTheory Set GapLabelling.Arith

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-- A side of a triangle: type, anchor and index. Side `k` runs from corner `k` to `k + 1`. -/
abbrev Sd (Ty : Type) := Ty × Lam × Fin 3

namespace Sd
variable {Ty : Type}
/-- The following side. -/
def nx (d : Sd Ty) : Sd Ty := (d.1, d.2.1, d.2.2 + 1)
/-- The preceding side. -/
def pv (d : Sd Ty) : Sd Ty := (d.1, d.2.1, d.2.2 + 2)
/-- Translate. -/
def mv (h : Lam) (d : Sd Ty) : Sd Ty := (d.1, d.2.1 + h, d.2.2)

@[simp] lemma nx_fst (d : Sd Ty) : d.nx.1 = d.1 := rfl
@[simp] lemma nx_g (d : Sd Ty) : d.nx.2.1 = d.2.1 := rfl
@[simp] lemma nx_k (d : Sd Ty) : d.nx.2.2 = d.2.2 + 1 := rfl
@[simp] lemma pv_fst (d : Sd Ty) : d.pv.1 = d.1 := rfl
@[simp] lemma pv_g (d : Sd Ty) : d.pv.2.1 = d.2.1 := rfl
@[simp] lemma pv_k (d : Sd Ty) : d.pv.2.2 = d.2.2 + 2 := rfl
@[simp] lemma mv_fst (h : Lam) (d : Sd Ty) : (d.mv h).1 = d.1 := rfl
@[simp] lemma mv_g (h : Lam) (d : Sd Ty) : (d.mv h).2.1 = d.2.1 + h := rfl
@[simp] lemma mv_k (h : Lam) (d : Sd Ty) : (d.mv h).2.2 = d.2.2 := rfl
@[simp] lemma nx_pv (d : Sd Ty) : d.pv.nx = d := by
  obtain ⟨t, g, k⟩ := d; simp only [nx, pv]; congr; revert k; decide
@[simp] lemma pv_nx (d : Sd Ty) : d.nx.pv = d := by
  obtain ⟨t, g, k⟩ := d; simp only [nx, pv]; congr; revert k; decide
@[simp] lemma nx_nx (d : Sd Ty) : d.nx.nx = d.pv := by
  obtain ⟨t, g, k⟩ := d; simp only [nx, pv, Prod.mk.injEq, true_and]; revert k; decide
@[simp] lemma nx_mv (h : Lam) (d : Sd Ty) : (d.mv h).nx = d.nx.mv h := rfl
end Sd

/-! ### Locality on a region -/

/-- `f` is locally constant on the region `P`. -/
def LocOn {α : Type*} (P : Pl → Prop) (f : Pl → α) : Prop :=
  ∃ L : Finset Line, ∀ p q, P p → P q → Agree L p q → f p = f q

namespace LocOn
variable {α β γ : Type*} {P Q : Pl → Prop} {f : Pl → α} {g : Pl → β}

lemma const (a : α) : LocOn P fun _ => a := ⟨∅, fun _ _ _ _ _ => rfl⟩
lemma of_loc (h : Loc f) : LocOn P f := let ⟨L, hL⟩ := h; ⟨L, fun p q _ _ e => hL p q e⟩
lemma map (h : LocOn P f) (F : α → β) : LocOn P fun p => F (f p) :=
  let ⟨L, hL⟩ := h; ⟨L, fun p q hp hq e => congrArg F (hL p q hp hq e)⟩
lemma map₂ (h : LocOn P f) (h' : LocOn P g) (F : α → β → γ) : LocOn P fun p => F (f p) (g p) := by
  classical
  obtain ⟨L, hL⟩ := h; obtain ⟨M, hM⟩ := h'
  exact ⟨L ∪ M, fun p q hp hq e => by
    simp only [hL p q hp hq (e.mono Finset.subset_union_left),
      hM p q hp hq (e.mono Finset.subset_union_right)]⟩
lemma congr (h : LocOn P f) {f' : Pl → α} (e : ∀ p, P p → f p = f' p) : LocOn P f' :=
  let ⟨L, hL⟩ := h; ⟨L, fun p q hp hq a => by rw [← e p hp, ← e q hq, hL p q hp hq a]⟩
lemma mono (h : LocOn P f) (e : ∀ p, Q p → P p) : LocOn Q f :=
  let ⟨L, hL⟩ := h; ⟨L, fun p q hp hq a => hL p q (e p hp) (e q hq) a⟩

open Classical in
/-- Extend by a default value. -/
lemma toLoc (hP : Loc P) (h : LocOn P f) (a : α) : Loc fun p => if P p then f p else a :=
  Loc.of_imp hP (let ⟨L, hL⟩ := h; ⟨L, fun p q hp hq e => by simp [hp, hq, hL p q hp hq e]⟩)
    fun p q hp hq => by simp [hp, hq]

lemma of_ite {inst : ∀ p, Decidable (P p)} {a : α} (h : Loc fun p => if P p then f p else a) :
    LocOn P f :=
  (of_loc h).congr fun p hp => if_pos hp

lemma finite_image (hP : Loc P) (h : LocOn P f) : (f '' {p | P p}).Finite := by
  classical
  have h2 := (h.map some).toLoc hP none
  refine Set.Finite.of_finite_image (f := some) (h2.finite_range.subset ?_)
    (Option.some_injective _).injOn
  rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  exact ⟨p, if_pos hp⟩

/-- Dependent composition. -/
lemma bind (hP : Loc P) (h : LocOn P f) {F : α → Pl → β}
    (hF : ∀ a ∈ f '' {p | P p}, LocOn P (F a)) : LocOn P fun p => F (f p) p := by
  classical
  have : Finite (f '' {p | P p}) := (h.finite_image hP).to_subtype
  choose L hL using fun a : f '' {p | P p} => hF a a.2
  have := Fintype.ofFinite (f '' {p | P p})
  obtain ⟨M, hM⟩ := h
  refine ⟨M ∪ Finset.univ.biUnion L, fun p q hp hq e => ?_⟩
  have e1 := hM p q hp hq (e.mono Finset.subset_union_left)
  simp only [e1]
  exact hL ⟨f q, q, hq, rfl⟩ p q hp hq (e.mono ((Finset.subset_biUnion_of_mem L
    (Finset.mem_univ _)).trans Finset.subset_union_right))

/-- Case distinction. -/
lemma ite {c : Pl → Prop} {inst : ∀ p, Decidable (c p)} (hc : LocOn P c) (h : LocOn P f)
    {f' : Pl → α} (h' : LocOn P f') : LocOn P fun p => if c p then f p else f' p := by
  classical
  obtain ⟨L, hL⟩ := hc; obtain ⟨M, hM⟩ := h; obtain ⟨N, hN⟩ := h'
  refine ⟨L ∪ M ∪ N, fun p q hp hq e => ?_⟩
  have e1 : c p = c q := hL p q hp hq (e.mono (Finset.subset_union_left.trans Finset.subset_union_left))
  by_cases hcp : c p
  · simp only [if_pos hcp, if_pos (e1 ▸ hcp)]
    exact hM p q hp hq (e.mono (Finset.subset_union_right.trans Finset.subset_union_left))
  · simp only [if_neg hcp, if_neg (e1 ▸ hcp)]
    exact hN p q hp hq (e.mono Finset.subset_union_right)

/-- A choice among finitely many candidates. -/
lemma of_choice (s : Finset α) {R : α → Pl → Prop} (hR : ∀ a ∈ s, Loc (R a))
    (hs : ∀ p, P p → f p ∈ s ∧ R (f p) p) (hu : ∀ p, ∀ a ∈ s, P p → R a p → f p = a) :
    LocOn P f := by
  obtain ⟨L, hL⟩ := Loc.finset s hR
  refine ⟨L, fun p q hp hq e => ?_⟩
  obtain ⟨h1, h2⟩ := hs p hp
  have e' : R (f p) p = R (f p) q := congrFun (hL p q e) ⟨f p, h1⟩
  exact (hu q _ h1 hq (e' ▸ h2)).symm

end LocOn

lemma locOn_rp (B : Base) {P : Pl → Prop} (hP : Loc P) (hb : Bdd P) (g : Lam) :
    LocOn P fun p => B.rp p g := LocOn.of_ite (B.loc_rp hP hb g)

lemma locOn_slabRep {i : Fin 9} {w : Lam} (hw : eta i w ≠ 0) {P : Pl → Prop} (hP : Loc P)
    (hb : Bdd P) (g : Lam) : LocOn P fun p => slabRep i w p g := by
  obtain ⟨R, hR⟩ := exists_ht_bound i hb
  exact LocOn.of_ite (loc_slabRep hw hP g (R + |eta i g|) fun p hp =>
    (abs_sub _ _).trans (by gcongr; exact hR p hp))

/-! ### Pieces -/

/-- The raw data of a piece. -/
structure Raw (S Ty : Type) where
  /-- The slots, oriented in the direction in which the triangles traverse them. -/
  slot : S → Trail
  /-- The triangle `(t, g)` is present at `p`. -/
  on : Pl → Ty → Lam → Prop
  /-- The initial vertex of a side. -/
  vert : Pl → Sd Ty → S × Lam
  /-- Whether side `k` of the triangles of type `t` lies on the boundary. -/
  bd : Ty → Fin 3 → Bool
  /-- The opposite side of an interior side. -/
  twin : Pl → Sd Ty → Sd Ty
  /-- The boundary side leaving vertex `g` of slot `s`. -/
  out : Pl → S → Lam → Sd Ty

namespace Raw
variable {S Ty : Type} (R : Raw S Ty)

/-- The side is present. -/
def Live (p : Pl) (d : Sd Ty) : Prop := R.on p d.1 d.2.1

/-- The side lies on the boundary. -/
def IsBd (d : Sd Ty) : Prop := R.bd d.1 d.2.2 = true

/-- Number of boundary sides of a triangle type. -/
def nb (t : Ty) : ℕ := (Finset.univ.filter fun k => R.bd t k = true).card

/-- Contribution to the Euler characteristic. -/
def euler [Fintype Ty] : ℝ := ∑ t, ((R.nb t : ℝ) - 1) / 2 * area fun p => R.on p t 0

/-- The boundary in the free group. -/
def cyc [Fintype S] : Cyc := ∑ s, (R.slot s).cyc

lemma euler_zero [Fintype Ty] (h : ∀ t, R.nb t = 1) : R.euler = 0 := by
  simp [euler, h]

end Raw

/-- A piece with slots `S` and triangle types `Ty`. -/
structure Piece (S Ty : Type) [Fintype S] [Fintype Ty] extends Raw S Ty where
  -- equivariance
  on_mv : ∀ h p t g, on (p + proj h) t (g + h) ↔ on p t g
  vert_mv : ∀ h p d, on p d.1 d.2.1 →
    vert (p + proj h) (d.mv h) = ((vert p d).1, (vert p d).2 + h)
  twin_mv : ∀ h p d, on p d.1 d.2.1 → bd d.1 d.2.2 = false →
    twin (p + proj h) (d.mv h) = (twin p d).mv h
  out_mv : ∀ h p s g, (slot s).B.Pres p g → out (p + proj h) s (g + h) = (out p s g).mv h
  -- locality
  loc_on : ∀ t, Loc fun p => on p t 0
  bdd_on : ∀ t, Bdd fun p => on p t 0
  loc_vert : ∀ t k, LocOn (fun p => on p t 0) fun p => vert p (t, 0, k)
  loc_twin : ∀ t k, bd t k = false → LocOn (fun p => on p t 0) fun p => twin p (t, 0, k)
  loc_out : ∀ s, LocOn (fun p => (slot s).B.Pres p 0) fun p => out p s 0
  -- boundary
  bd_edge : ∀ p d, on p d.1 d.2.1 → bd d.1 d.2.2 = true →
    (vert p d.nx).1 = (vert p d).1 ∧ (slot (vert p d).1).B.Pres p (vert p d).2 ∧
      (vert p d.nx).2 = (slot (vert p d).1).succ p (vert p d).2
  out_vert : ∀ p d, on p d.1 d.2.1 → bd d.1 d.2.2 = true → out p (vert p d).1 (vert p d).2 = d
  out_spec : ∀ p s g, (slot s).B.Pres p g →
    on p (out p s g).1 (out p s g).2.1 ∧ bd (out p s g).1 (out p s g).2.2 = true ∧
      vert p (out p s g) = (s, g)
  -- interior
  twin_on : ∀ p d, on p d.1 d.2.1 → bd d.1 d.2.2 = false →
    on p (twin p d).1 (twin p d).2.1 ∧ bd (twin p d).1 (twin p d).2.2 = false
  twin_twin : ∀ p d, on p d.1 d.2.1 → bd d.1 d.2.2 = false → twin p (twin p d) = d
  twin_ne : ∀ p d, on p d.1 d.2.1 → bd d.1 d.2.2 = false → twin p d ≠ d
  twin_vert : ∀ p d, on p d.1 d.2.1 → bd d.1 d.2.2 = false → vert p (twin p d).nx = vert p d
  /-- A bounded rank dropping at each step `d ↦ (twin d).nx` around a vertex. -/
  rank : Pl → Sd Ty → ℕ
  K : ℕ
  rank_le : ∀ p d, on p d.1 d.2.1 → rank p d ≤ K
  rank_lt : ∀ p d, on p d.1 d.2.1 → bd d.1 d.2.2 = false → rank p (twin p d).nx < rank p d
  /-- The value of `φ` on the Euler characteristic. -/
  z : ℤ
  holds : Holds toRaw.euler z

/-- A piece with hidden index types. -/
structure AnyPiece where
  S : Type
  Ty : Type
  [fS : Fintype S]
  [fT : Fintype Ty]
  P : Piece S Ty

attribute [instance] AnyPiece.fS AnyPiece.fT

/-- Some piece has boundary `±c` and Euler characteristic of the parity of `z`. -/
def Realizes (c : Cyc) (z : ℤ) : Prop :=
  ∃ A : AnyPiece, (A.P.cyc = c ∨ A.P.cyc = -c) ∧ Even (A.P.z - z)

/-- `T x v y` in the free group, zero when `v` lies on the lines of family `i`. -/
def lcyc (i : Fin 9) (x y v : Lam) : Cyc := if ell i v = 0 then 0 else tcyc x v y

/-- The pair of pants. -/
def PantsExist : Prop :=
  ∀ x c a b, IsPath x c a → IsPath x c b → IsPath x c (a + b) →
    Realizes (tcyc x c a + tcyc x c b - tcyc x c (a + b)) (u0 x c)

/-- The ladder. -/
def LadderExist : Prop :=
  ∀ (i : Fin 9) (x y a b : Lam), ell i x = 0 → ell i y = 0 → Indep x y →
    Realizes (lcyc i x y (a + b) - lcyc i x y a - lcyc i x y b) 0

/-- The swap. -/
def SwapExist : Prop :=
  ∀ x u v, IsPath x u v → IsPath x v u → Realizes (tcyc x u v + tcyc x v u) 0

/-- Both strips. -/
def StripsExist : Prop := LadderExist ∧ SwapExist

end GapLabelling.Shared
end
end
