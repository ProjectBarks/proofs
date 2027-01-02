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

public import SuperApproximation.Nori.Reduction

/-!
# Tensor powers and the spanning test at places

The `N`-th tensor power of `diag(g, 1)` determines `g` and `g ^ N` linearly, so a subgroup
whose tensor powers span those of the whole group passes the test of Nori's theorem.
-/

@[expose] public section

set_option linter.all false

namespace StrongApprox

open Finset Matrix Filter
open SuperApproximation (red InGL gen)
open Shared (QMat QVec LieModel killing redM redV Model moduli Presents KCovers)
open ProductTheory (MGrp)

noncomputable section

/-! ### Tensor powers -/

/-- The index set of the `n`-th tensor power of `R^D ⊕ R`. -/
def TI (D : ℕ) : ℕ → Type
  | 0 => Unit
  | n + 1 => Option (Fin D) × TI D n

instance instFTI (D : ℕ) : ∀ n, Fintype (TI D n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n + 1 => letI := instFTI D n; inferInstanceAs (Fintype (Option (Fin D) × TI D n))

instance instDTI (D : ℕ) : ∀ n, DecidableEq (TI D n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n + 1 => letI := instDTI D n; inferInstanceAs (DecidableEq (Option (Fin D) × TI D n))

section Tens
variable {D : ℕ} {R S : Type} [CommRing R] [CommRing S]

/-- `diag(g, 1)`. -/
def augT (g : Mat D R) : Matrix (Option (Fin D)) (Option (Fin D)) R :=
  Matrix.of fun i j => match i, j with
    | some i, some j => g i j
    | none, none => 1
    | _, _ => 0

theorem augT_one : augT (1 : Mat D R) = 1 := by
  ext (_ | i) (_ | j) <;> simp [augT, Matrix.one_apply]

theorem augT_mul (g h : Mat D R) : augT (g * h) = augT g * augT h := by
  ext (_ | i) (_ | j) <;> simp [augT, Matrix.mul_apply, Fintype.sum_option]

/-- The `n`-th tensor power of `diag(g, 1)`. -/
def tp : (n : ℕ) → Mat D R → Matrix (TI D n) (TI D n) R
  | 0, _ => 1
  | n + 1, g => Matrix.kroneckerMap (· * ·) (augT g) (tp n g)

theorem tp_succ (n : ℕ) (g : Mat D R) (i j : Option (Fin D)) (a b : TI D n) :
    tp (n + 1) g (i, a) (j, b) = augT g i j * tp n g a b := rfl

theorem tp_one (n : ℕ) : tp n (1 : Mat D R) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tp, ih, augT_one]; exact Matrix.one_kronecker_one

theorem tp_mul (n : ℕ) (g h : Mat D R) : tp n (g * h) = tp n g * tp n h := by
  induction n with
  | zero => exact (mul_one _).symm
  | succ n ih => rw [tp, ih, augT_mul]; exact Matrix.mul_kronecker_mul _ _ _ _

/-- The tensor power as a homomorphism. -/
def tpHom (n : ℕ) : Mat D R →* Matrix (TI D n) (TI D n) R := ⟨⟨tp n, tp_one n⟩, tp_mul n⟩

theorem tp_map (f : R →+* S) (n : ℕ) (g : Mat D R) : (tp n g).map f = tp n (g.map f) := by
  induction n with
  | zero => exact Matrix.map_one _ (map_zero f) (map_one f)
  | succ n ih =>
    refine Matrix.ext fun (x : Option (Fin D) × TI D n) (y : Option (Fin D) × TI D n) => ?_
    obtain ⟨i, a⟩ := x; obtain ⟨j, b⟩ := y
    change f (augT g i j * tp n g a b) = augT (g.map f) i j * tp n (g.map f) a b
    rw [map_mul, ← ih]
    congr 1
    rcases i with _ | i <;> rcases j with _ | j <;> simp [augT]

/-- A block of a tensor. -/
def blk {n : ℕ} (i j : Option (Fin D)) :
    Matrix (TI D (n + 1)) (TI D (n + 1)) R →ₗ[R] Matrix (TI D n) (TI D n) R where
  toFun T := Matrix.of fun a b => T (i, a) (j, b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The constant coordinate. -/
def cst1 : (n : ℕ) → TI D n
  | 0 => ()
  | n + 1 => (none, cst1 n)

theorem tp_cst1 (n : ℕ) (g : Mat D R) : tp n g (cst1 n) (cst1 n) = 1 := by
  induction n with
  | zero => exact Matrix.one_apply_eq _
  | succ n ih => change (1 : R) * _ = _; rw [one_mul]; exact ih

/-- The contraction recovering `g ^ n`. -/
def ctr : (n : ℕ) → Matrix (TI D n) (TI D n) R →ₗ[R] Mat D R
  | 0 => LinearMap.smulRight (Matrix.entryLinearMap R R (cst1 0) (cst1 0)) (1 : Mat D R)
  | n + 1 =>
    { toFun := fun T => Matrix.of fun i j => ∑ k, ctr n (blk (some i) (some k) T) k j
      map_add' := fun T T' => Matrix.ext fun i j => by simp [sum_add_distrib]
      map_smul' := fun c T => Matrix.ext fun i j => by simp [mul_sum] }

theorem ctr_succ (n : ℕ) (T : Matrix (TI D (n + 1)) (TI D (n + 1)) R) (i j : Fin D) :
    ctr (n + 1) T i j = ∑ k, ctr n (blk (some i) (some k) T) k j := rfl

theorem blk_tp (n : ℕ) (g : Mat D R) (i j : Option (Fin D)) :
    blk i j (tp (n + 1) g) = augT g i j • tp n g := rfl

theorem ctr_tp (n : ℕ) (g : Mat D R) : ctr n (tp n g) = g ^ n := by
  induction n with
  | zero => change tp 0 g (cst1 0) (cst1 0) • (1 : Mat D R) = _; rw [tp_cst1, one_smul, pow_zero]
  | succ n ih =>
    refine Matrix.ext fun i j => ?_
    simp only [ctr_succ, blk_tp, map_smul, ih, pow_succ', Matrix.mul_apply, Matrix.smul_apply,
      smul_eq_mul]
    rfl

/-- The block recovering `g`. -/
def fstT (n : ℕ) : Matrix (TI D (n + 1)) (TI D (n + 1)) R →ₗ[R] Mat D R where
  toFun T := Matrix.of fun i j => T (some i, cst1 n) (some j, cst1 n)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem fstT_tp (n : ℕ) (g : Mat D R) : fstT n (tp n.succ g) = g :=
  Matrix.ext fun i j => by
    change g i j * tp n g (cst1 n) (cst1 n) = _; rw [tp_cst1, mul_one]

theorem mem_span_image {V W : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (L : V →ₗ[R] W) {f : Mat D R → V} {f' : Mat D R → W} (hL : ∀ g, L (f g) = f' g)
    {H : Set (Mat D R)} {g : Mat D R} (h : f g ∈ Submodule.span R (f '' H)) :
    f' g ∈ Submodule.span R (f' '' H) := by
  have := Submodule.mem_map_of_mem (f := L) h
  rw [Submodule.map_span, hL, Set.image_image] at this
  simpa only [hL] using this

end Tens

/-! ### The test -/

/-- The exponent of the tensor power, minus one. -/
def tN (D : ℕ) : ℕ := jN D - 1

theorem tN_succ (D : ℕ) : tN D + 1 = jN D := Nat.sub_add_cancel (jN_pos D)

/-- The tensor power used for the test. -/
abbrev TT (D : ℕ) (R : Type) := Matrix (TI D (tN D + 1)) (TI D (tN D + 1)) R

/-- The tensor power used for the test. -/
abbrev tt {D : ℕ} {R : Type} [CommRing R] (g : Mat D R) : TT D R := tp (tN D + 1) g

section Test
variable {𝔤 : LieModel} {p : ℕ}

/-- The Killing retraction as a linear map. -/
def prL (𝔤 : LieModel) (p : ℕ) : Mat 𝔤.D (ZMod p) →ₗ[ZMod p] Vec 𝔤.D (ZMod p) :=
  (redM p (killing 𝔤.ad)⁻¹).mulVecLin ∘ₗ LinearMap.pi fun i =>
    Matrix.traceLinearMap (Fin 𝔤.D) (ZMod p) (ZMod p) ∘ₗ
      LinearMap.mulLeft (ZMod p) (redM p (𝔤.ad (Pi.single i 1)))

/-- The linear map recovering the test vector. -/
def wvT (𝔤 : LieModel) (p : ℕ) : TT 𝔤.D (ZMod p) →ₗ[ZMod p] Vec 𝔤.D (ZMod p) :=
  prL 𝔤 p ∘ₗ (ctr (tN 𝔤.D + 1) - LinearMap.smulRight
    (Matrix.entryLinearMap (ZMod p) (ZMod p) (cst1 _) (cst1 _)) (1 : Mat 𝔤.D (ZMod p)))

theorem wvT_tt (g : Mat 𝔤.D (ZMod p)) : wvT 𝔤 p (tt g) = wvM 𝔤 g := by
  change prL 𝔤 p (ctr _ (tt g) - tt g (cst1 _) (cst1 _) • 1) = _
  rw [ctr_tp, show tt g (cst1 _) (cst1 _) = 1 from tp_cst1 _ _, one_smul, wvM]
  exact congrArg (fun n => prM 𝔤 p (g ^ n - 1)) (tN_succ _)

/-- `H` spans the tensor powers of `G`. -/
def TSpan {D : ℕ} {R : Type} [CommRing R] (G H : Set (Mat D R)) : Prop :=
  ∀ g ∈ G, tt g ∈ Submodule.span R (tt '' H)

theorem TSpan.crit {e : Mat 𝔤.D (ZMod p)} {G H : Set (Mat 𝔤.D (ZMod p))} (h : TSpan G H)
    (hC : CritM 𝔤 e G) : CritM 𝔤 e H :=
  hC.of_span fun g hg => mem_span_image (wvT 𝔤 p) wvT_tt (h g hg)

theorem TSpan.spans {e : Mat 𝔤.D (ZMod p)} {G H : Set (Mat 𝔤.D (ZMod p))} (h : TSpan G H)
    (hsp : SpansM 𝔤 e G) : SpansM 𝔤 e H := fun x => by
  refine (Submodule.span_le.2 ?_) (hsp x)
  rintro _ ⟨g, hg, rfl⟩
  exact mem_span_image (f' := (e * ·)) (LinearMap.mulLeft (ZMod p) e ∘ₗ fstT (tN 𝔤.D))
    (fun g => congrArg (e * ·) (fstT_tp _ g)) (h g hg)

end Test

/-- The dimension of the tensor power. -/
abbrev tdim (D : ℕ) : ℕ := Fintype.card (TI D (tN D + 1))

/-- Reindexing the tensor power. -/
def tEq (D : ℕ) (R : Type) [CommRing R] : TT D R ≃ₐ[R] Mat (tdim D) R :=
  Matrix.reindexAlgEquiv R R (Fintype.equivFin _)

theorem tspan_of_reindex {D : ℕ} {R : Type} [CommRing R] {G H : Set (Mat D R)}
    (h : Submodule.span R ((fun g => tEq D R (tt g)) '' G) ≤
      Submodule.span R ((fun g => tEq D R (tt g)) '' H)) : TSpan G H := fun g hg =>
  mem_span_image (tEq D R).symm.toLinearMap (fun g => (tEq D R).symm_apply_apply _)
    (h (Submodule.subset_span ⟨g, hg, rfl⟩))

/-! ### Places -/

section Model
variable {q₀ d p : ℕ} {Ω : Finset (GL (Fin d) ℚ)} {M : Model q₀ d Ω}

/-- The data of a presentation at a place. -/
theorem prim_of_place {e : QMat M.𝔤.D} (he : M.𝔤.IsPlace p e) :
    Expansion.Prim (Expansion.zred M.𝔤 p) (redM p e) := ((Expansion.isPlace_iff M.𝔤).1 he).2.2

theorem RedAt.cut_eq_one_iff [Fact p.Prime] (h : RedAt M p) {e : QMat M.𝔤.D}
    (he : M.𝔤.IsPlace p e) {G : Type} [Group G] {π : gen Ω →* G}
    (hπ : Presents (M.placeKer p e) π) (g : gen Ω) : π g = 1 ↔ h.cut (prim_of_place he).1 g = 1 := by
  rw [hπ.2, Expansion.mem_placeKer M h.mod he]
  exact (h.cut_eq_one _ g).symm

/-- The corner matrices of a presentation at a place. -/
def RedAt.rep [Fact p.Prime] (h : RedAt M p) {e : QMat M.𝔤.D}
    (he : M.𝔤.IsPlace p e) {G : Type} [Group G] {π : gen Ω →* G}
    (hπ : Presents (M.placeKer p e) π) : G →* Mat M.𝔤.D (ZMod p) :=
  descend hπ.1 (h.cut (prim_of_place he).1) fun g => (h.cut_eq_one_iff he hπ g).1

theorem RedAt.rep_apply [Fact p.Prime] (h : RedAt M p) {e : QMat M.𝔤.D}
    (he : M.𝔤.IsPlace p e) {G : Type} [Group G] {π : gen Ω →* G}
    (hπ : Presents (M.placeKer p e) π) (g : gen Ω) :
    h.rep he hπ (π g) = h.cut (prim_of_place he).1 g := descend_apply _ _ _ _

theorem RedAt.range_rep [Fact p.Prime] (h : RedAt M p) {e : QMat M.𝔤.D}
    (he : M.𝔤.IsPlace p e) {G : Type} [Group G] {π : gen Ω →* G}
    (hπ : Presents (M.placeKer p e) π) :
    Set.range (h.rep he hπ) = Set.range (h.cut (prim_of_place he).1) := range_descend _ _ _

theorem RedAt.rep_inj [Fact p.Prime] (h : RedAt M p) {e : QMat M.𝔤.D}
    (he : M.𝔤.IsPlace p e) {G : Type} [Group G] {π : gen Ω →* G}
    (hπ : Presents (M.placeKer p e) π) : Function.Injective (h.rep he hπ) := by
  intro x y hxy
  obtain ⟨g, rfl⟩ := hπ.1 x
  obtain ⟨k, rfl⟩ := hπ.1 y
  rw [rep_apply, rep_apply, hom_eq_iff, ← h.cut_eq_one_iff he hπ, map_mul, map_inv,
    inv_mul_eq_one] at hxy
  exact hxy

/-- Unpacking a statement at places. -/
theorem atPlaces_of_red {P : ℕ → QMat M.𝔤.D → ∀ (G : Type) [Group G] [Fintype G],
    (gen Ω →* G) → Prop}
    (H : ∀ (p : ℕ) [Fact p.Prime], RedAt M p → ∀ e, M.𝔤.IsPlace p e →
      ∀ (G : Type) [Group G] [Fintype G] (π : gen Ω →* G), Presents (M.placeKer p e) π →
        P p e G π) : ∃ p₀, M.AtPlaces p₀ P := by
  obtain ⟨p₀, h⟩ := large_red_elim (M := M) (P := fun p => ∀ e, M.𝔤.IsPlace p e →
      ∀ (G : Type) [Group G] [Fintype G] (π : gen Ω →* G), Presents (M.placeKer p e) π →
        P p e G π) ⟨0, fun p _ _ _ h => H p h⟩
  exact ⟨p₀, h⟩

end Model

theorem placeSpan : Shared.PlaceSpanC := by
  intro q₀ d Ω M
  obtain ⟨p₀, h⟩ := atPlaces_of_red (M := M) (P := fun p _ G _ _ _ =>
    ∃ φ : G →* Matrix (Fin (tdim M.𝔤.D)) (Fin (tdim M.𝔤.D)) (ZMod p), ∀ H : Subgroup G,
      Submodule.span (ZMod p) (Set.range φ) ≤ Submodule.span (ZMod p) (φ '' H) → H = ⊤)
    fun p _ h e he G _ _ π hπ => by
    let φ := h.rep he hπ
    refine ⟨(tEq M.𝔤.D (ZMod p)).toAlgHom.toRingHom.toMonoidHom.comp
      ((tpHom (tN M.𝔤.D + 1)).comp φ), fun H hH => ?_⟩
    have hT : TSpan (Set.range φ) (φ '' H) := tspan_of_reindex (by
      rw [Set.image_image, ← Set.range_comp]; exact hH)
    rw [h.range_rep he hπ] at hT
    have hP := h.pair_cut (prim_of_place he).1
    have hsub := h.sub_cut_of_crit (prim_of_place he).1 (mgrp_image φ H)
      (h.range_rep he hπ ▸ Set.image_subset_range _ _) (hT.spans hP.spans)
      (hT.crit (h.crit_cut _))
    refine eq_top_iff.2 fun x _ => ?_
    have hx : φ x ∈ Set.range (h.cut (prim_of_place he).1) := by
      rw [← h.range_rep he hπ]; exact ⟨x, rfl⟩
    obtain ⟨y, hy, e'⟩ := hsub hx
    rwa [← h.rep_inj he hπ e']
  exact ⟨_, p₀, h⟩

end

end StrongApprox
