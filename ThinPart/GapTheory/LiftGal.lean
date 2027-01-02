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

public import ThinPart.GapTheory.CoreLift

@[expose] public section

set_option linter.all false

/-!
# Counting by Galois cocycles; blocks of one matrix; descent of representations
-/

set_option autoImplicit false
set_option linter.all false

namespace GapTheory.Lift

open NumberField Finset Matrix Module
open GapTheory.Sel (index_le_of_label)

noncomputable section

/-! ### Descent count -/

section Gal

variable {G Y Z : Type*} [Group Y] [Group Z]

/-- The elements of `Y` whose image is fixed by all `σ g`. -/
def fixSub (φ : Y →* Z) (σ : G → Z →* Z) : Subgroup Y where
  carrier := {y | ∀ g, σ g (φ y) = φ y}
  one_mem' g := by simp
  mul_mem' hx hy g := by rw [map_mul, map_mul, hx, hy]
  inv_mem' hx g := by rw [map_inv, map_inv, hx]

theorem mem_fixSub {φ : Y →* Z} {σ : G → Z →* Z} {y : Y} :
    y ∈ fixSub φ σ ↔ ∀ g, σ g (φ y) = φ y := Iff.rfl

/-- **Counting by cocycles.** If the differences `σ g (φ y) * (φ y)⁻¹` lie in a set of at most
`e` elements, the elements with fixed image have index at most `e ^ #G`. -/
theorem index_le_of_cocycle [Finite G] (φ : Y →* Z) (σ : G → Z →* Z) {C : Set Z} (hC : C.Finite)
    {e : ℕ} (he : C.ncard ≤ e) (h : ∀ g y, σ g (φ y) * (φ y)⁻¹ ∈ C) (H : Subgroup Y)
    (hH : fixSub φ σ ≤ H) : H.index ≠ 0 ∧ H.index ≤ e ^ Nat.card G := by
  have := hC.to_subtype
  obtain ⟨h0, h1⟩ := index_le_of_label H (Q := G → C) (fun y g => ⟨_, h g y⟩) fun y y' eq =>
    hH fun g => by
      have eq' : σ g (φ y) * (φ y)⁻¹ = σ g (φ y') * (φ y')⁻¹ :=
        congrArg Subtype.val (congrFun eq g)
      rw [map_mul, map_inv, map_mul, map_inv, ← mul_inv_eq_one]
      calc (σ g (φ y))⁻¹ * σ g (φ y') * ((φ y)⁻¹ * φ y')⁻¹
          = (σ g (φ y))⁻¹ * (σ g (φ y') * (φ y')⁻¹) * φ y := by group
        _ = 1 := by rw [← eq']; group
  rw [Nat.card_fun, Nat.card_coe_set_eq] at h1
  exact ⟨h0, h1.trans (Nat.pow_le_pow_left he _)⟩

variable {k L : Type} [Field k] [Field L] [Algebra k L] [FiniteDimensional k L] [IsGalois k L]

/-- **The descent count** for a Galois extension `L / k`. -/
theorem index_le_of_galois (φ : Y →* Z) (σ : (L ≃ₐ[k] L) → Z →* Z) {C : Set Z} (hC : C.Finite)
    {e : ℕ} (he : C.ncard ≤ e) (h : ∀ g y, σ g (φ y) * (φ y)⁻¹ ∈ C) (H : Subgroup Y)
    (hH : fixSub φ σ ≤ H) : H.index ≠ 0 ∧ H.index ≤ e ^ finrank k L := by
  rw [← IsGalois.card_aut_eq_finrank k L]; exact index_le_of_cocycle φ σ hC he h H hH

end Gal

section GalMat

variable {k L : Type} [Field k] [Field L] [Algebra k L] {n : ℕ}

/-- The action of a Galois automorphism on invertible matrices. -/
def galGL (g : L ≃ₐ[k] L) : (Mt n L)ˣ →* (Mt n L)ˣ :=
  Units.map (g : L →+* L).mapMatrix.toMonoidHom

theorem coe_galGL (g : L ≃ₐ[k] L) (u : (Mt n L)ˣ) : (galGL g u : Mt n L) = (u : Mt n L).map g :=
  rfl

theorem rat_iff_galGL [FiniteDimensional k L] [IsGalois k L] (u : (Mt n L)ˣ) :
    Rat k (u : Mt n L) ↔ ∀ g : L ≃ₐ[k] L, galGL g u = u := by
  rw [rat_iff]
  constructor
  · intro h g
    ext i j
    exact (IsGalois.mem_range_algebraMap_iff_fixed _).1 (h i j) g
  · exact fun h i j => (IsGalois.mem_range_algebraMap_iff_fixed _).2 fun g =>
      congrArg (fun w : (Mt n L)ˣ => (w : Mt n L) i j) (h g)

/-- **The descent count for matrices**: the elements whose image is defined over `k` have
index at most `e ^ [L : k]`. -/
theorem index_le_of_galois_mat [FiniteDimensional k L] [IsGalois k L] {Y : Type*} [Group Y]
    (φ : Y →* (Mt n L)ˣ) {C : Set (Mt n L)ˣ} (hC : C.Finite) {e : ℕ} (he : C.ncard ≤ e)
    (h : ∀ (g : L ≃ₐ[k] L) y, galGL g (φ y) * (φ y)⁻¹ ∈ C) (H : Subgroup Y)
    (hH : ∀ y, Rat k (φ y : Mt n L) → y ∈ H) : H.index ≠ 0 ∧ H.index ≤ e ^ finrank k L :=
  index_le_of_galois φ galGL hC he h H fun y hy => hH y ((rat_iff_galGL _).2 hy)

end GalMat

/-! ### Descent of a rational representation -/

section Desc

variable {E F : Type} [Field E] [Field F] [Algebra E F] {n : ℕ} {Y : Type*} [Group Y]

/-- The matrix over `E` underlying a rational matrix. -/
def down {X : Mt n F} (h : Rat E X) : Mt n E := h.choose

theorem up_down {X : Mt n F} (h : Rat E X) : (up (down h) : Mt n F) = X := h.choose_spec

/-- A representation with entries in `E` as a representation over `E`. -/
def desc (ρ : Y →* (Mt n F)ˣ) (h : ∀ y, Rat E (ρ y : Mt n F)) : Y →* (Mt n E)ˣ :=
  MonoidHom.toHomUnits
    { toFun := fun y => down (h y)
      map_one' := up_inj (F := F) (by rw [up_down, up_one, map_one, Units.val_one])
      map_mul' := fun x y => up_inj (F := F) (by
        rw [up_mul, up_down, up_down, up_down, map_mul, Units.val_mul]) }

theorem up_desc (ρ : Y →* (Mt n F)ˣ) (h : ∀ y, Rat E (ρ y : Mt n F)) (y : Y) :
    (up (desc ρ h y : Mt n E) : Mt n F) = ρ y := up_down (h y)

end Desc

/-! ### Blocks of one matrix -/

section Blk

variable {K : Type} [Field K] {ι : Type} {n : ι → ℕ} {m : ℕ}
  (e : (Σ i, Fin (n i)) ≃ Fin m)

/-- The `i`-th diagonal block. -/
def blk (i : ι) (X : Mt m K) : Mt (n i) K := X.submatrix (fun a => e ⟨i, a⟩) fun b => e ⟨i, b⟩

/-- `X` is block diagonal. -/
def IsBlk (X : Mt m K) : Prop := ∀ p q : Σ i, Fin (n i), p.1 ≠ q.1 → X (e p) (e q) = 0

variable {e}

theorem blk_one (i : ι) : blk e i (1 : Mt m K) = 1 :=
  submatrix_one _ fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.1 (e.injective h)).2

theorem IsBlk.blk_mul [Fintype ι] {X : Mt m K} (hX : IsBlk e X) (Y : Mt m K) (i : ι) :
    blk e i (X * Y) = blk e i X * blk e i Y := by
  classical
  ext a b
  change ∑ l, X (e ⟨i, a⟩) l * Y l (e ⟨i, b⟩) = ∑ c, X (e ⟨i, a⟩) (e ⟨i, c⟩) * Y (e ⟨i, c⟩) _
  rw [← e.sum_comp, Fintype.sum_sigma]
  exact Fintype.sum_eq_single i fun j hj =>
    sum_eq_zero fun c _ => by rw [hX ⟨i, a⟩ ⟨j, c⟩ hj.symm, zero_mul]

/-- The action on the `i`-th block. -/
def blkHom [Fintype ι] {Y : Type*} [Group Y] (ρ : Y →* (Mt m K)ˣ)
    (h : ∀ y, IsBlk e (ρ y : Mt m K)) (i : ι) : Y →* (Mt (n i) K)ˣ :=
  MonoidHom.toHomUnits
    { toFun := fun y => blk e i (ρ y)
      map_one' := by rw [map_one, Units.val_one, blk_one]
      map_mul' := fun x y => by rw [map_mul, Units.val_mul, (h x).blk_mul] }

theorem coe_blkHom [Fintype ι] {Y : Type*} [Group Y] (ρ : Y →* (Mt m K)ˣ)
    (h : ∀ y, IsBlk e (ρ y : Mt m K)) (i : ι) (y : Y) :
    (blkHom ρ h i y : Mt (n i) K) = blk e i (ρ y) := rfl

/-- A block diagonal matrix is rational when its blocks are. -/
theorem IsBlk.rat_iff {E : Type} [Field E] [Algebra E K] {X : Mt m K} (hX : IsBlk e X) :
    Rat E X ↔ ∀ i, Rat E (blk e i X) := by
  simp only [Lift.rat_iff]
  refine ⟨fun h i a b => h _ _, fun h l l' => ?_⟩
  obtain ⟨⟨i, a⟩, rfl⟩ := e.surjective l
  obtain ⟨⟨j, b⟩, rfl⟩ := e.surjective l'
  by_cases hij : i = j
  · subst hij; exact h i a b
  · rw [hX ⟨i, a⟩ ⟨j, b⟩ hij]; exact zero_mem _

/-- Conjugation on a block. -/
theorem blk_cj [Fintype ι] {Y : Type*} [Group Y] (ρ : Y →* (Mt m K)ˣ)
    (h : ∀ y, IsBlk e (ρ y : Mt m K)) (i : ι) (y : Y) (X : Mt m K) (hX : IsBlk e X) :
    blk e i (cj (ρ y) X) = cj (blkHom ρ h i y) (blk e i X) := by
  have hX' : IsBlk e ((ρ y : Mt m K) * X) := fun p q hpq => by
    rw [Matrix.mul_apply, ← e.sum_comp]
    refine sum_eq_zero fun r _ => ?_
    by_cases hr : p.1 = r.1
    · rw [hX r q (hr ▸ hpq), mul_zero]
    · rw [h y p r hr, zero_mul]
  rw [cj, cj, hX'.blk_mul, (h y).blk_mul, ← map_inv]; rfl

end Blk

/-! ### Trivial action modulo `v` from generators -/

section Gen

variable {E : Type} [Field E] [NumberField E] {n : ℕ} {M : Submodule (𝓞 E) (Fin n → E)} {v : Pl E}

theorem Pres.of_mem {X : Mt n E} (h : ∀ y ∈ M, X *ᵥ y ∈ M) : Pres M v X := fun y hy =>
  inPow_zero.2 (Loc.of_mem (h y hy))

/-- If `g` has determinant one and preserves `M` at `v`, so does its inverse. -/
theorem LB.im_inv (T : LB M v) {g : (Mt n E)ˣ} (hd : (g : Mt n E).det = 1) (hg : Pres M v g) :
    IM v (T.co (g⁻¹ : (Mt n E)ˣ)) := by
  have hX := T.pres_iff.1 hg
  have e : T.co (g⁻¹ : (Mt n E)ˣ) = (T.co g).adjugate := by
    have h1 : T.co g * (T.co g).adjugate = 1 := by rw [mul_adjugate, T.co_det, hd, one_smul]
    calc T.co (g⁻¹ : (Mt n E)ˣ) = T.co (g⁻¹ : (Mt n E)ˣ) * (T.co g * (T.co g).adjugate) := by
          rw [h1, mul_one]
      _ = _ := by rw [← mul_assoc, ← T.co_mul, Units.inv_mul, T.co_one, one_mul]
  rw [e, ← hX.map_lift, ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate]
  exact fun i j => (hX.lift.adjugate i j).2

/-- In coordinates, trivial conjugation action means commuting modulo `v`. -/
theorem LB.agree_cj_iff (T : LB M v) {g : (Mt n E)ˣ} (hg : IM v (T.co g))
    (hg' : IM v (T.co (g⁻¹ : (Mt n E)ˣ))) {X : Mt n E} (hX : IM v (T.co X)) :
    AgreeAt M v 1 (cj g X) X ↔ Commute ((T.co g).map (rd v)) ((T.co X).map (rd v)) := by
  have e1 : T.co g * T.co (g⁻¹ : (Mt n E)ˣ) = 1 := by rw [← T.co_mul, Units.mul_inv, T.co_one]
  have e2 : T.co (g⁻¹ : (Mt n E)ˣ) * T.co g = 1 := by rw [← T.co_mul, Units.inv_mul, T.co_one]
  have f1 := hg.rd_mul hg'
  have f2 := hg'.rd_mul hg
  rw [e1, Matrix.map_one _ rd_zero rd_one] at f1
  rw [e2, Matrix.map_one _ rd_zero rd_one] at f2
  rw [T.agree_iff, cj, T.co_mul, T.co_mul, ← ((hg.mul hX).mul hg').rd_eq_iff hX,
    (hg.mul hX).rd_mul hg', hg.rd_mul hX]
  constructor
  · intro h
    change _ = _
    conv_rhs => rw [← h]
    rw [mul_assoc, ← f2, mul_one]
  · intro h
    rw [h.eq, mul_assoc, ← f1, mul_one]

/-- It suffices to test the triviality of the conjugation action modulo `v` on a set of
generators of an algebra which is `End M` at `v`. -/
theorem TrivAt.of_adjoin (hM : IsLat M) {s : Set (Mt n E)} (hs : ∀ X ∈ s, Pres M v X)
    (hA : EndAt M (Algebra.adjoin (𝓞 E) s).toSubmodule v) {g : (Mt n E)ˣ}
    (hd : (g : Mt n E).det = 1) (hg : Pres M v g) (h : ∀ X ∈ s, AgreeAt M v 1 (cj g X) X) :
    TrivAt M v g := by
  obtain ⟨T⟩ := nonempty_LB hM v
  have h1 := T.pres_iff.1 hg
  have h2 := T.im_inv hd hg
  have key : ∀ X ∈ Algebra.adjoin (𝓞 E) s,
      IM v (T.co X) ∧ Commute ((T.co g).map (rd v)) ((T.co X).map (rd v)) := fun X hX => by
    induction hX using Algebra.adjoin_induction with
    | mem X hX =>
      exact ⟨T.pres_iff.1 (hs X hX), (T.agree_cj_iff h1 h2 (T.pres_iff.1 (hs X hX))).1 (h X hX)⟩
    | algebraMap r =>
      rw [am_eq, T.co_smul, T.co_one, rd_smul_one]
      exact ⟨IM.smul (v.valuation_le_one r) IM.one, (Commute.one_right _).smul_right _⟩
    | add X Y _ _ hX hY =>
      have e : T.co (X + Y) = T.co X + T.co Y := by simp [LB.co, mul_add, add_mul]
      have e' : (T.co X + T.co Y).map (rd v) = (T.co X).map (rd v) + (T.co Y).map (rd v) := by
        ext i j
        change rd v (T.co X i j + T.co Y i j) = rd v (T.co X i j) + rd v (T.co Y i j)
        have := rd_sub ((val v).map_add_le (hX.1 i j) (hY.1 i j)) (hY.1 i j)
        rw [add_sub_cancel_right] at this; rw [this, sub_add_cancel]
      rw [e, e']
      exact ⟨fun i j => (val v).map_add_le (hX.1 i j) (hY.1 i j), hX.2.add_right hY.2⟩
    | mul X Y _ _ hX hY =>
      rw [T.co_mul, hX.1.rd_mul hY.1]; exact ⟨hX.1.mul hY.1, hX.2.mul_right hY.2⟩
  refine ⟨hg, fun X hX => ?_⟩
  obtain ⟨d, hd', hX'⟩ := (hA X).2 hX
  obtain ⟨-, hc⟩ := key _ hX'
  rw [osm', T.co_smul] at hc
  have hX1 := T.pres_iff.1 hX
  have hd1 : val v (d : E) ≤ 1 := v.valuation_le_one d
  have e : ((d : E) • T.co X).map (rd v) = rd v d • (T.co X).map (rd v) := by
    ext i j
    change rd v ((d : E) * T.co X i j) = rd v d * rd v (T.co X i j)
    rw [show rd v d = _ from rd_coe ⟨_, hd1⟩, show rd v (T.co X i j) = _ from rd_coe ⟨_, hX1 i j⟩,
      ← map_mul, ← rd_coe]; rfl
  have hne : rd v d ≠ 0 := fun h0 => ((rd_eq_zero hd1).1 h0).ne (val_eq_one hd')
  rw [e] at hc
  refine (T.agree_cj_iff h1 h2 hX1).2 ?_
  have := hc.smul_right (rd v d)⁻¹
  rwa [inv_smul_smul₀ hne] at this

/-- Relative form of `index_le_of_trivAt`. -/
theorem relIndex_le_of_trivAt {ι : Type} [Fintype ι] {n : ι → ℕ}
    {M : ∀ i, Submodule (𝓞 E) (Fin (n i) → E)} (hM : ∀ i, IsLat (M i)) (hn : ∀ i, 0 < n i)
    {Y : Type*} [Group Y] (ρ : ∀ i, Y →* (Mt (n i) E)ˣ) (K H : Subgroup Y)
    (hd : ∀ i, ∀ y ∈ K, (ρ i y : Mt (n i) E).det = 1) (hg : ∀ i, ∀ y ∈ K, TrivAt (M i) v (ρ i y))
    (hH : ∀ y ∈ K, (∀ i, AgreeAt (M i) v 1 (ρ i y) 1) → y ∈ H) :
    H.relIndex K ≠ 0 ∧ H.relIndex K ≤ ∏ i, n i :=
  index_le_of_trivAt hM hn (fun i => (ρ i).comp K.subtype) (fun i y => hd i y y.2)
    (fun i y => hg i y y.2) (H.subgroupOf K) fun y => hH y y.2

end Gen

end

end GapTheory.Lift
