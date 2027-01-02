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

public import ThinPart.GapTheory.LiftGal

@[expose] public section

set_option linter.all false

/-!
# The lifting index for one block diagonal matrix and the standard lattice

Blocks are given by a map `blk : Fin n → β`. An element `u` of `GL n F` is controlled by the
modulus `a ∈ 𝓞 E` when it is block diagonal with determinant one on each block and conjugates
every matrix unit inside a block to a matrix over `E` with denominator dividing `a`.
-/

set_option autoImplicit false
set_option linter.all false

namespace GapTheory.Lift

open NumberField IsDedekindDomain Finset Matrix Module Real
open GapTheory.Sel

noncomputable section

/-! ### Blocks given by a map -/

section Bk

variable {K β : Type} [Field K] [DecidableEq β] {n : ℕ} (blk : Fin n → β)

/-- The size of block `i`. -/
abbrev sz (i : β) : ℕ := Fintype.card {p // blk p = i}

/-- The coordinates of block `i`. -/
def ix (i : β) (p : Fin (sz blk i)) : Fin n := ((Fintype.equivFin {p // blk p = i}).symm p).1

/-- Block `i` of `X`. -/
def bk (i : β) (X : Mt n K) : Mt (sz blk i) K := X.submatrix (ix blk i) (ix blk i)

/-- `X` is block diagonal. -/
def BD (X : Mt n K) : Prop := ∀ p q, blk p ≠ blk q → X p q = 0

variable {blk} {X Y : Mt n K}

theorem blk_ix (i : β) (p : Fin (sz blk i)) : blk (ix blk i p) = i :=
  ((Fintype.equivFin {p // blk p = i}).symm p).2

theorem ix_inj (i : β) : Function.Injective (ix blk i) :=
  Subtype.val_injective.comp (Equiv.injective _)

theorem exists_ix (p : Fin n) : ∃ q, ix blk (blk p) q = p :=
  ⟨Fintype.equivFin {p' // blk p' = blk p} ⟨p, rfl⟩, by simp [ix]⟩

theorem sz_le (i : β) : sz blk i ≤ n := by simpa using Fintype.card_subtype_le fun p => blk p = i

theorem sz_pos (p : Fin n) : 0 < sz blk (blk p) := Fintype.card_pos_iff.2 ⟨⟨p, rfl⟩⟩

theorem bk_apply (i : β) (X : Mt n K) (p q : Fin (sz blk i)) :
    bk blk i X p q = X (ix blk i p) (ix blk i q) := rfl

/-- The determinant of a block, independently of the numbering. -/
theorem det_bk (i : β) (X : Mt n K) : (bk blk i X).det = (X.toSquareBlock blk i).det :=
  det_submatrix_equiv_self (Fintype.equivFin {p // blk p = i}).symm (X.toSquareBlock blk i)

/-- The determinant of a block as the determinant of the block completed by the identity. -/
theorem det_bk' (i : β) (X : Mt n K) : (bk blk i X).det =
    (Matrix.of fun p q => if blk p = i ∧ blk q = i then X p q else (1 : Mt n K) p q).det := by
  rw [det_bk, twoBlockTriangular_det _ (fun p => blk p = i) fun p hp q _ => by
    simp [hp, one_apply_ne (show p ≠ q by rintro rfl; contradiction)]]
  rw [show (Matrix.toSquareBlockProp _ fun p => ¬blk p = i) = (1 : Matrix _ _ K) from
    Matrix.ext fun p q => by
      change (if blk p = i ∧ blk q = i then X p q else (1 : Mt n K) p q) = _
      rw [if_neg fun h => p.2 h.1]; simp [Matrix.one_apply, Subtype.ext_iff],
    det_one, mul_one]
  congr 1; ext p q; simp [toSquareBlock, toSquareBlockProp, toBlock, p.2, q.2]

theorem bk_one (i : β) : bk blk i (1 : Mt n K) = 1 := submatrix_one _ (ix_inj i)

theorem bk_sub (i : β) (X Y : Mt n K) : bk blk i (X - Y) = bk blk i X - bk blk i Y := rfl

theorem BD.bk_mul (hX : BD blk X) (Y : Mt n K) (i : β) : bk blk i (X * Y) = bk blk i X * bk blk i Y := by
  ext p q
  change ∑ l, X (ix blk i p) l * Y l (ix blk i q) = ∑ c, X (ix blk i p) (ix blk i c) * Y _ _
  refine Eq.trans ?_ ((Fintype.equivFin {p // blk p = i}).symm.sum_comp
    fun c => X (ix blk i p) c * Y c (ix blk i q)).symm
  rw [← sum_subtype (univ.filter fun l => blk l = i) (by simp)
    fun l => X (ix blk i p) l * Y l (ix blk i q)]
  refine (sum_filter_of_ne fun l _ h => ?_).symm
  by_contra hl
  exact h (by rw [hX _ _ (by rw [blk_ix (blk := blk)]; exact Ne.symm hl), zero_mul])

theorem BD.mul (hX : BD blk X) (hY : BD blk Y) : BD blk (X * Y) := fun p q h => by
  rw [Matrix.mul_apply]
  refine sum_eq_zero fun l _ => ?_
  by_cases hl : blk p = blk l
  · rw [hY l q (hl ▸ h), mul_zero]
  · rw [hX p l hl, zero_mul]

theorem BD.single {p q : Fin n} (h : blk p = blk q) (c : K) : BD blk (Matrix.single p q c) :=
  fun l m hlm => single_apply_of_ne _ _ _ _ _ fun ⟨e1, e2⟩ => hlm (e1 ▸ e2 ▸ h)

theorem bk_single (i : β) (p q : Fin (sz blk i)) (c : K) :
    bk blk i (Matrix.single (ix blk i p) (ix blk i q) c) = Matrix.single p q c := by
  ext l m
  simp only [bk_apply, Matrix.single_apply, (ix_inj i).eq_iff]

theorem BD.forall {P : K → Prop} (hX : BD blk X) (h0 : P 0)
    (h : ∀ i p q, P (bk blk i X p q)) (p q : Fin n) : P (X p q) := by
  by_cases hpq : blk p = blk q
  · obtain ⟨p', hp'⟩ := exists_ix (blk := blk) p
    obtain ⟨q', hq'⟩ : ∃ q', ix blk (blk p) q' = q := by rw [hpq]; exact exists_ix q
    have := h _ p' q'
    rwa [bk_apply, hp', hq'] at this
  · rw [hX p q hpq]; exact h0

theorem BD.sub_one (hX : BD blk X) : BD blk (X - 1) := fun p q h => by
  rw [Matrix.sub_apply, hX p q h, one_apply_ne fun e => h (congrArg blk e), sub_zero]

theorem BD.bk_cj {u : (Mt n K)ˣ} (hu : BD blk (u : Mt n K)) (hX : BD blk X) (i : β) :
    bk blk i (cj u X) = bk blk i u * bk blk i X * bk blk i ((u⁻¹ : (Mt n K)ˣ) : Mt n K) := by
  rw [cj, (hu.mul hX).bk_mul, hu.bk_mul]

theorem BD.bk_mul_inv {u : (Mt n K)ˣ} (hu : BD blk (u : Mt n K)) (i : β) :
    bk blk i u * bk blk i ((u⁻¹ : (Mt n K)ˣ) : Mt n K) = 1 := by rw [← hu.bk_mul, Units.mul_inv, bk_one]

theorem BD.bk_cj_single {u : (Mt n K)ˣ} (hu : BD blk (u : Mt n K)) (i : β)
    (p q r s : Fin (sz blk i)) :
    cj u (Matrix.single (ix blk i q) (ix blk i r) (1 : K)) (ix blk i p) (ix blk i s) =
      bk blk i u p q * bk blk i ((u⁻¹ : (Mt n K)ˣ) : Mt n K) r s := by
  rw [← bk_apply i (cj u _), hu.bk_cj (BD.single ((blk_ix (blk := blk) i _).trans (blk_ix i _).symm) _), bk_single,
    mul_single_mul]

/-- The action on block `i`. -/
def bkHom {Y : Type*} [Group Y] (ρ : Y →* (Mt n K)ˣ) (h : ∀ y, BD blk (ρ y : Mt n K)) (i : β) :
    Y →* (Mt (sz blk i) K)ˣ :=
  MonoidHom.toHomUnits
    { toFun := fun y => bk blk i (ρ y)
      map_one' := by rw [map_one, Units.val_one, bk_one]
      map_mul' := fun x y => by rw [map_mul, Units.val_mul, (h x).bk_mul] }

theorem coe_bkHom {Y : Type*} [Group Y] (ρ : Y →* (Mt n K)ˣ) (h : ∀ y, BD blk (ρ y : Mt n K))
    (i : β) (y : Y) : (bkHom ρ h i y : Mt (sz blk i) K) = bk blk i (ρ y) := rfl

theorem BD.rat_iff {E : Type} [Field E] [Algebra E K] (hX : BD blk X) :
    Rat E X ↔ ∀ i, Rat E (bk blk i X) := by
  simp only [Lift.rat_iff]
  exact ⟨fun h i p q => h _ _, fun h => hX.forall (P := (· ∈ (algebraMap E K).range))
    (zero_mem _) h⟩

end Bk

/-! ### Controlled elements -/

variable {E F : Type} [Field E] [NumberField E] [Field F] [Algebra E F] {β : Type}
  [DecidableEq β] {n : ℕ}

/-- `x` lies in `E` and `a x` is an algebraic integer. -/
def Bd (a : 𝓞 E) (x : F) : Prop := ∃ c : E, algebraMap E F c = x ∧ IsIntegral ℤ ((a : E) * c)

/-- `u` is block diagonal, has determinant one on each block, and conjugates the matrix units
inside blocks to matrices over `E` with denominator dividing `a`. -/
structure Ctl (blk : Fin n → β) (a : 𝓞 E) (u : (Mt n F)ˣ) : Prop where
  bd : BD blk (u : Mt n F)
  det : ∀ i, (bk blk i (u : Mt n F)).det = 1
  ent : ∀ p q, blk p = blk q → ∀ l m, Bd a (cj u (Matrix.single p q (1 : F)) l m)

variable {blk : Fin n → β} {a : 𝓞 E} {u : (Mt n F)ˣ}

theorem up_single (p q : Fin n) : (up (Matrix.single p q (1 : E)) : Mt n F) =
    Matrix.single p q 1 := by rw [up, Matrix.map_single, map_one]

/-- Control from the conjugates of all integral block diagonal matrices. -/
theorem Ctl.of_int (hbd : BD blk (u : Mt n F)) (hdet : ∀ i, (bk blk i (u : Mt n F)).det = 1)
    (h : ∀ A : Mt n E, BD blk A → (∀ p q, IsIntegral ℤ (A p q)) →
      ∃ A' : Mt n E, cj u (up A) = up A' ∧ ∀ p q, IsIntegral ℤ ((a : E) * A' p q)) :
    Ctl blk a u := ⟨hbd, hdet, fun p q hpq l m => by
  obtain ⟨A', e, hA'⟩ := h _ (BD.single hpq 1) fun l m => by
    rw [Matrix.single_apply]; split_ifs
    exacts [isIntegral_one, isIntegral_zero]
  rw [← up_single (E := E), e]; exact ⟨_, rfl, hA' l m⟩⟩

theorem Ctl.prod (h : Ctl blk a u) (i : β) (p q r s : Fin (sz blk i)) :
    Bd a (bk blk i u p q * bk blk i ((u⁻¹ : (Mt n F)ˣ) : Mt n F) r s) :=
  h.bd.bk_cj_single i p q r s ▸ h.ent _ _ ((blk_ix (blk := blk) i _).trans (blk_ix i _).symm) _ _

theorem val_le_of_int {v : Pl E} (hv : a ∉ v.asIdeal) {c : E} (hc : IsIntegral ℤ ((a : E) * c)) :
    val v c ≤ 1 := by
  have := v.valuation_le_one (K := E) (⟨_, hc⟩ : 𝓞 E)
  change val v ((a : E) * c) ≤ 1 at this
  rwa [map_mul, val_eq_one hv, one_mul] at this

/-- The weaker form: control only at the primes off `a`. -/
structure CtlOff (blk : Fin n → β) (a : 𝓞 E) (u : (Mt n F)ˣ) : Prop where
  bd : BD blk (u : Mt n F)
  det : ∀ i, (bk blk i (u : Mt n F)).det = 1
  ent : ∀ p q, blk p = blk q → ∀ l m, ∃ c : E,
    algebraMap E F c = cj u (Matrix.single p q (1 : F)) l m ∧
      ∀ v : Pl E, a ∉ v.asIdeal → val v c ≤ 1

theorem Ctl.off (h : Ctl blk a u) : CtlOff blk a u := ⟨h.bd, h.det, fun p q hpq l m =>
  let ⟨c, hc, hi⟩ := h.ent p q hpq l m; ⟨c, hc, fun _ hv => val_le_of_int hv hi⟩⟩

theorem CtlOff.projOff (h : CtlOff blk a u) (i : β) :
    ProjOff E a (bk blk i u) (bk blk i ((u⁻¹ : (Mt n F)ˣ) : Mt n F)) :=
  ⟨h.bd.bk_mul_inv i, h.det i, fun _ q r _ =>
    h.bd.bk_cj_single i _ q r _ ▸ h.ent _ _ ((blk_ix (blk := blk) i q).trans (blk_ix i r).symm) _ _⟩

/-- **Bounded denominators**: `a • u` has integral entries. -/
theorem Ctl.isIntegral (h : Ctl blk a u) (p q : Fin n) :
    IsIntegral ℤ (algebraMap E F a * (u : Mt n F) p q) := by
  refine h.bd.forall (P := fun x => IsIntegral ℤ (algebraMap E F a * x))
    (by simpa using isIntegral_zero) (fun i p q => ?_) p q
  set X := bk blk i (u : Mt n F)
  set Y := bk blk i ((u⁻¹ : (Mt n F)ˣ) : Mt n F)
  have hY : Y.det = 1 := by
    have := congrArg Matrix.det (h.bd.bk_mul_inv i)
    rwa [det_mul, h.det i, one_mul, det_one] at this
  have := LieArith.Den.det (d := 1) (A := (algebraMap E F a * X p q) • Y) fun r s => by
    obtain ⟨c, hc, hi⟩ := h.prod i p q r s
    rw [LieArith.den_one_iff, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← hc, ← map_mul]
    exact hi.algebraMap
  rw [one_pow, LieArith.den_one_iff, det_smul, hY, mul_one, Fintype.card_fin] at this
  exact IsIntegral.of_pow (Fin.pos p) this

/-- The same for a rational element. -/
theorem Ctl.isIntegral' (h : Ctl blk a u) {X : Mt n E} (hX : up X = (u : Mt n F)) (p q : Fin n) :
    IsIntegral ℤ ((a : E) * X p q) := by
  have := h.isIntegral p q
  rw [← hX] at this
  exact (isIntegral_algebraMap_iff (B := F)).1 (by rwa [map_mul])

/-! ### The index -/

section Idx

variable [Fintype β] {Y : Type*} [Group Y]

variable (E) in
/-- The elements of `Y` with entries in `E`. -/
def ratG (ρ : Y →* (Mt n F)ˣ) : Subgroup Y where
  carrier := {y | Rat E (ρ y : Mt n F)}
  one_mem' := ⟨1, by rw [map_one, up_one]; rfl⟩
  mul_mem' hx hy := by rw [Set.mem_setOf_eq, map_mul, Units.val_mul]; exact Rat.mul hx hy
  inv_mem' hx := by rw [Set.mem_setOf_eq, map_inv]; exact Rat.inv hx

theorem mem_ratG {ρ : Y →* (Mt n F)ˣ} {y : Y} : y ∈ ratG E ρ ↔ Rat E (ρ y : Mt n F) := Iff.rfl

/-- The nonempty blocks. -/
abbrev NB (blk : Fin n → β) : Type := {i // 0 < sz blk i}

theorem ratSub_bkHom (ρ : Y →* (Mt n F)ˣ) (h : ∀ y, BD blk (ρ y : Mt n F)) :
    ratSub E (fun i : NB blk => bkHom ρ h i.1) = ratG E ρ := by
  ext y
  rw [mem_ratSub, mem_ratG, (h y).rat_iff]
  refine ⟨fun H i => ?_, fun H i => H i⟩
  rcases Nat.eq_zero_or_pos (sz blk i) with e | e
  · exact ⟨0, Matrix.ext fun p => absurd p.2 (by omega)⟩
  · exact H ⟨i, e⟩

/-- **The lifting index for block diagonal matrices**, explicit form. -/
theorem index_le_of_ctlOff (ha : a ≠ 0) (ρ : Y →* (Mt n F)ˣ) (h : ∀ y, CtlOff blk a (ρ y))
    (H : Subgroup Y) (hH : ratG E ρ ≤ H) :
    H.index ≠ 0 ∧ H.index ≤ ∏ i : NB blk, sz blk i.1 * bnd (sz blk i.1) a :=
  index_le_of_root ha (fun i : NB blk => i.2) (fun i => bkHom ρ (fun y => (h y).bd) i.1)
    (fun i y => ((h y).projOff i.1).exists_root i.2) H ((ratSub_bkHom ρ _).le.trans hH)

theorem index_le_of_ctl (ha : a ≠ 0) (ρ : Y →* (Mt n F)ˣ) (h : ∀ y, Ctl blk a (ρ y))
    (H : Subgroup Y) (hH : ratG E ρ ≤ H) :
    H.index ≠ 0 ∧ H.index ≤ ∏ i : NB blk, sz blk i.1 * bnd (sz blk i.1) a :=
  index_le_of_ctlOff ha ρ (fun y => (h y).off) H hH

/-- **Uniform exponent for block diagonal matrices.** -/
theorem pow_mem_ratG_of_ctlOff {N : ℕ} (hN : ∀ i, sz blk i ≤ N) (ρ : Y →* (Mt n F)ˣ)
    (h : ∀ y, CtlOff blk a (ρ y)) (y : Y) : y ^ N.factorial ∈ ratG E ρ := by
  rw [← ratSub_bkHom ρ fun y => (h y).bd]
  refine pow_mem_ratSub (fun i : NB blk => ⟨i.2, hN i⟩) (fun i => bkHom ρ (fun y => (h y).bd) i.1)
    (fun i y => (h y).det i.1) (fun i y Z => ?_) y
  refine rat_iff.2 fun p s => ?_
  have : cj (bkHom ρ (fun y => (h y).bd) i.1 y) (up Z) p s = ∑ r, ∑ q, bk blk i.1 (ρ y) p q *
      bk blk i.1 (((ρ y)⁻¹ : (Mt n F)ˣ) : Mt n F) r s * algebraMap E F (Z q r) := by
    change (bk blk i.1 (ρ y) * up Z * bk blk i.1 (ρ y⁻¹) : Mt _ F) p s = _
    rw [map_inv]
    simp only [Matrix.mul_apply, sum_mul, map_apply]
    exact sum_congr rfl fun r _ => sum_congr rfl fun q _ => by ring
  rw [this]
  exact sum_mem fun r _ => sum_mem fun q _ => mul_mem
    (let ⟨c, hc, _⟩ := ((h y).projOff i.1).2.2 p q r s; ⟨c, hc⟩) ⟨_, rfl⟩

theorem pow_mem_ratG {N : ℕ} (hN : ∀ i, sz blk i ≤ N) (ρ : Y →* (Mt n F)ˣ)
    (h : ∀ y, Ctl blk a (ρ y)) (y : Y) : y ^ N.factorial ∈ ratG E ρ :=
  pow_mem_ratG_of_ctlOff hN ρ (fun y => (h y).off) y

/-- The index of the image of a subgroup of finite index. -/
theorem relIndex_map_le {G : Type*} [Group G] (φ : Y →* G) {H : Subgroup Y} (h0 : H.index ≠ 0) :
    (H.map φ).relIndex φ.range ≠ 0 ∧ (H.map φ).relIndex φ.range ≤ H.index := by
  rw [← Subgroup.index_comap]
  have hle : H ≤ (H.map φ).comap φ := Subgroup.le_comap_map _ _
  have hd := Subgroup.index_dvd_of_le hle
  exact ⟨ne_zero_of_dvd_ne_zero h0 hd, Nat.le_of_dvd h0.bot_lt hd⟩

/-- **The quantitative lifting index for block diagonal matrices** under control off `a`. -/
theorem exists_lift_bound_blkOff (R N : ℕ) : ∃ (e : ℕ) (C : ℝ), 0 < e ∧ 0 ≤ C ∧
    ∀ (E F : Type) [Field E] [NumberField E] [Field F] [Algebra E F] (β : Type) [Fintype β]
      [DecidableEq β] (n : ℕ) (blk : Fin n → β) (a : 𝓞 E) (Y : Type) [Group Y]
      (ρ : Y →* (Mt n F)ˣ), Fintype.card β ≤ R → (∀ i, sz blk i ≤ N) → a ≠ 0 →
      (∀ y, CtlOff blk a (ρ y)) →
      (ratG E ρ).index ≠ 0 ∧ log (ratG E ρ).index ≤ C * size a ∧ ∀ y : Y, y ^ e ∈ ratG E ρ := by
  obtain ⟨C, hC, h⟩ := exists_log_le R N
  refine ⟨N.factorial, C, N.factorial_pos, hC,
    fun E F _ _ _ _ β _ _ n blk a Y _ ρ hR hN ha hc => ?_⟩
  obtain ⟨h0, h1⟩ := index_le_of_ctlOff ha ρ hc _ le_rfl
  exact ⟨h0, h E (NB blk) _ a _ ((Fintype.card_subtype_le _).trans hR) (fun i => ⟨i.2, hN i⟩)
    ha h0 h1, pow_mem_ratG_of_ctlOff hN ρ hc⟩

/-- **The quantitative lifting index for block diagonal matrices** with at most `R` blocks of
size at most `N`: the rational elements have finite index with logarithm at most
`C * Sel.size a`, `e`-th powers are rational, and `a • y` is integral for rational `y`. -/
theorem exists_lift_bound_blk (R N : ℕ) : ∃ (e : ℕ) (C : ℝ), 0 < e ∧ 0 ≤ C ∧
    ∀ (E F : Type) [Field E] [NumberField E] [Field F] [Algebra E F] (β : Type) [Fintype β]
      [DecidableEq β] (n : ℕ) (blk : Fin n → β) (a : 𝓞 E) (Y : Type) [Group Y]
      (ρ : Y →* (Mt n F)ˣ), Fintype.card β ≤ R → (∀ i, sz blk i ≤ N) → a ≠ 0 →
      (∀ y, Ctl blk a (ρ y)) →
      (ratG E ρ).index ≠ 0 ∧ log (ratG E ρ).index ≤ C * size a ∧
        (∀ y : Y, y ^ e ∈ ratG E ρ) ∧
        ∀ (y : Y) (X : Mt n E), up X = (ρ y : Mt n F) → ∀ p q, IsIntegral ℤ ((a : E) * X p q) := by
  obtain ⟨e, C, he, hC, h⟩ := exists_lift_bound_blkOff R N
  refine ⟨e, C, he, hC, fun E F _ _ _ _ β _ _ n blk a Y _ ρ hR hN ha hc => ?_⟩
  obtain ⟨h0, h1, h2⟩ := h E F β n blk a Y ρ hR hN ha fun y => (hc y).off
  exact ⟨h0, h1, h2, fun y X hX => (hc y).isIntegral' hX⟩

end Idx

end

end GapTheory.Lift
