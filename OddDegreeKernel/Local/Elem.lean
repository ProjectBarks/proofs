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

public import OddDegreeKernel.Prelude
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import all TauCeti.Algebra.Group.NormalizerQuotient.Basic
import all TauCeti.Algebra.Group.Subgroup.Centralizer
import all TauCeti.Algebra.Group.Torsion
import all TauCeti.GroupTheory.Commutator
import all TauCeti.LinearAlgebra.Matrix.Diagonal
import all TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import all TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
import all TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
import all TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Equivalence
import all TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
import all TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Diagonal.Basic
import all TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection

/-!  # Gaussian elimination over a division ring -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace LayerPart.Loc

open Matrix TauCeti
open scoped commutatorElement

noncomputable section

variable {n A : Type} [Fintype n] [DecidableEq n] [DivisionRing A]

/-- The elementary subgroup. -/
abbrev El (n A : Type) [Fintype n] [DecidableEq n] [DivisionRing A] : Subgroup (GL n A) :=
  elementarySubgroup n A

/-- The action on column vectors. -/
def mv (g : GL n A) (w : n → A) : n → A := (g : Matrix n n A) *ᵥ w

@[simp] theorem mv_mul (g h : GL n A) (w : n → A) : mv (g * h) w = mv g (mv h w) := by
  rw [mv, Units.val_mul, ← mulVec_mulVec]; rfl

@[simp] theorem mv_one (w : n → A) : mv (1 : GL n A) w = w := one_mulVec w

@[simp] theorem mv_inv_mv (g : GL n A) (w : n → A) : mv g⁻¹ (mv g w) = w := by
  rw [← mv_mul, inv_mul_cancel, mv_one]

@[simp] theorem mv_mv_inv (g : GL n A) (w : n → A) : mv g (mv g⁻¹ w) = w := by
  rw [← mv_mul, mul_inv_cancel, mv_one]

theorem mv_add (g : GL n A) (v w : n → A) : mv g (v + w) = mv g v + mv g w := mulVec_add _ _ _
theorem mv_sub (g : GL n A) (v w : n → A) : mv g (v - w) = mv g v - mv g w := mulVec_sub _ _ _
theorem mv_neg (g : GL n A) (v : n → A) : mv g (-v) = -mv g v := mulVec_neg _ _
@[simp] theorem mv_zero (g : GL n A) : mv g 0 = 0 := mulVec_zero _

theorem mv_inj (g : GL n A) : Function.Injective (mv g) :=
  Function.LeftInverse.injective (mv_inv_mv g)

theorem mv_ne_zero (g : GL n A) {w : n → A} (h : w ≠ 0) : mv g w ≠ 0 :=
  fun e ↦ h (mv_inj g (e.trans (mv_zero g).symm))

theorem gl_ext {g h : GL n A} (H : ∀ w i, mv g w i = mv h w i) : g = h :=
  Units.ext (ext_iff_mulVec.2 fun w ↦ funext (H w))

/-- Right scaling. -/
def rs (w : n → A) (c : A) : n → A := fun i ↦ w i * c

@[simp] theorem rs_apply (w : n → A) (c : A) (i : n) : rs w c i = w i * c := rfl

theorem mv_rs (g : GL n A) (w : n → A) (c : A) : mv g (rs w c) = rs (mv g w) c := by
  ext i; simp [mv, mulVec, dotProduct, Finset.sum_mul, mul_assoc]

/-- The standard basis vector. -/
abbrev ev (k : n) : n → A := Pi.single k 1

theorem ev_apply (k i : n) : (ev k : n → A) i = if i = k then 1 else 0 := Pi.single_apply _ _ _

theorem mv_apply (g : GL n A) (w : n → A) (i : n) : mv g w i = ∑ j, mv g (ev j) i * w j := by
  simp [mv, mulVec_single_one]; rfl

theorem gl_ext_ev {g h : GL n A} (H : ∀ j, mv g (ev j) = mv h (ev j)) : g = h :=
  gl_ext fun w i ↦ by rw [mv_apply g, mv_apply h]; simp [H]

/-! ## Elementary matrices -/

theorem tv_mem {i j : n} (h : i ≠ j) (c : A) : transvectionUnit h c ∈ El n A :=
  transvectionUnit_mem_elementarySubgroup h c

theorem mv_tv {i j : n} (h : i ≠ j) (c : A) (w : n → A) (r : n) :
    mv (transvectionUnit h c) w r = if r = i then w r + c * w j else w r := by
  rw [mv, coe_transvectionUnit_eq_one_add_single, add_mulVec, one_mulVec, single_mulVec]
  by_cases hr : r = i <;> simp [hr]

/-- The diagonal matrix with `a` in position `i`. -/
def dg (i : n) : Aˣ →* GL n A where
  toFun a := diagGL (Pi.mulSingle i a)
  map_one' := by simp
  map_mul' a b := by rw [Pi.mulSingle_mul, map_mul]

theorem mv_dg (i : n) (a : Aˣ) (w : n → A) (r : n) :
    mv (dg i a) w r = if r = i then a * w r else w r := by
  change (diagonal (fun i' ↦ ((Pi.mulSingle i a : n → Aˣ) i' : A)) *ᵥ w) r = _
  rw [mulVec_diagonal]
  by_cases hr : r = i <;> simp [hr]

/-- A column shear. -/
theorem exists_cs (k : n) (c : n → A) (hc : c k = 0) :
    ∃ g ∈ El n A, ∀ w i, mv g w i = w i + c i * w k := by
  suffices ∀ s : Finset n, ∃ g ∈ El n A, ∀ w i,
      mv g w i = w i + (if i ∈ s then c i else 0) * w k by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, by simp⟩
  | insert j s hj ih =>
    obtain ⟨g, hg, h⟩ := ih
    by_cases hjk : j = k
    · subst hjk
      refine ⟨g, hg, fun w i ↦ ?_⟩
      rw [h]; by_cases hi : i = j <;> simp [hi, hc]
    · refine ⟨transvectionUnit hjk (c j) * g, mul_mem (tv_mem _ _) hg, fun w i ↦ ?_⟩
      rw [mv_mul, mv_tv, h, h]
      by_cases hi : i = j
      · subst hi; simp [hj, hc]
      · simp [hi]

/-- Move `v` onto the line of `e k`, using the nonzero coordinate `j`. -/
theorem exists_align (k : n) {j : n} {v : n → A} (hj : v j ≠ 0) :
    ∃ g ∈ El n A, mv g v k ≠ 0 ∧ (∀ i, i ≠ k → mv g v i = 0) ∧
      ∀ l, l ≠ k → l ≠ j → mv g (ev l) = ev l := by
  obtain ⟨g, hg, hk, hfix⟩ : ∃ g ∈ El n A, mv g v k ≠ 0 ∧
      ∀ l, l ≠ k → l ≠ j → mv g (ev l) = ev l := by
    by_cases h0 : v k = 0
    · have hkj : k ≠ j := by rintro rfl; exact hj h0
      refine ⟨transvectionUnit hkj 1, tv_mem _ _, by simpa [mv_tv, h0] using hj, fun l _ hl ↦ ?_⟩
      ext r; rw [mv_tv]; simp [ev_apply, hl.symm]
    · exact ⟨1, one_mem _, by simpa using h0, by simp⟩
  set u := mv g v with hu
  obtain ⟨s, hs, hs'⟩ := exists_cs k (fun i ↦ if i = k then 0 else -(u i * (u k)⁻¹)) (by simp)
  refine ⟨s * g, mul_mem hs hg, by simpa [hs'] using hk, fun i hi ↦ ?_, fun l hl hlj ↦ ?_⟩
  · rw [mv_mul, hs', ← hu]; simp [hi, inv_mul_cancel_right₀ hk]
  · rw [mv_mul, hfix l hl hlj]; ext r; rw [hs']; simp [ev_apply, hl.symm]

/-! ## Whitehead's lemma -/

/-- The Weyl element attached to `a`. -/
def wl {i j : n} (h : i ≠ j) (a : A) : GL n A :=
  transvectionUnit h a * transvectionUnit h.symm (-a⁻¹) * transvectionUnit h a

theorem wl_mem {i j : n} (h : i ≠ j) (a : A) : wl h a ∈ El n A :=
  mul_mem (mul_mem (tv_mem _ _) (tv_mem _ _)) (tv_mem _ _)

theorem mv_wl {i j : n} (h : i ≠ j) {a : A} (ha : a ≠ 0) (w : n → A) (r : n) :
    mv (wl h a) w r = if r = i then a * w j else if r = j then -(a⁻¹ * w i) else w r := by
  simp only [wl, mv_mul, mv_tv, h, h.symm, ite_true, ite_false]
  by_cases h1 : r = i
  · subst h1; simp [h, mul_add, mul_neg, ← mul_assoc, ha]
  by_cases h2 : r = j
  · subst h2; simp [h1, mul_add, ← mul_assoc, ha]
  simp [h1, h2]

theorem dg_mul_dg_mem {i j : n} (h : i ≠ j) (a : Aˣ) : dg i a * dg j a⁻¹ ∈ El n A := by
  have : dg i a * dg j a⁻¹ = wl h (a : A) * wl h (-1) := by
    refine gl_ext fun w r ↦ ?_
    simp only [mv_mul, mv_dg, mv_wl h a.ne_zero, mv_wl h (neg_ne_zero.2 (one_ne_zero (α := A))),
      h, h.symm, ite_true, ite_false]
    by_cases h1 : r = i
    · subst h1; simp [h]
    by_cases h2 : r = j
    · subst h2; simp [h1]
    simp [h1, h2]
  rw [this]; exact mul_mem (wl_mem _ _) (wl_mem _ _)

theorem dg_comm {i j : n} (h : i ≠ j) (a b : Aˣ) : dg j a * dg i b = dg i b * dg j a :=
  gl_ext fun w r ↦ by
    simp only [mv_mul, mv_dg]
    split_ifs with h1 h2 <;> simp_all

/-- Commutators of `Aˣ` give elementary matrices. -/
theorem commutator_le_comap_dg {i j : n} (h : i ≠ j) :
    commutator Aˣ ≤ (El n A).comap (dg i) := by
  rw [commutator_def, Subgroup.commutator_le]
  intro a _ b _
  have key : dg i ⁅a, b⁆ = (dg i a * dg j a⁻¹) * (dg i b * dg j b⁻¹) *
      (dg i (b * a)⁻¹ * dg j (b * a)⁻¹⁻¹) := by
    have e1 : ∀ (x y z w : Aˣ), dg i x * dg j y * (dg i z * dg j w) =
        dg i (x * z) * dg j (y * w) := fun x y z w ↦ by
      rw [map_mul, map_mul, mul_assoc, ← mul_assoc (dg j y), dg_comm h, mul_assoc, mul_assoc]
    rw [e1, e1]
    have e2 : a⁻¹ * b⁻¹ * (b * a)⁻¹⁻¹ = 1 := by group
    rw [e2, map_one, mul_one, commutatorElement_def]; congr 1; group
  rw [Subgroup.mem_comap, key]
  exact mul_mem (mul_mem (dg_mul_dg_mem h _) (dg_mul_dg_mem h _)) (dg_mul_dg_mem h _)

/-! ## The subgroup generated by `El` and the diagonal -/

theorem conj_dg_mem (o : n) (a : Aˣ) {g : GL n A} (hg : g ∈ El n A) :
    dg o a * g * (dg o a)⁻¹ ∈ El n A := by
  have : El n A ≤ (El n A).comap (MulAut.conj (dg o a)).toMonoidHom := by
    refine elementarySubgroup_le_iff.2 fun i j h c ↦ ?_
    let d : n → Aˣ := Pi.mulSingle o a
    have hd : ∀ w r, mv (dg o a) w r = d r * w r := fun w r ↦ by
      rw [mv_dg]; by_cases hr : r = o <;> simp [d, hr]
    have : dg o a * transvectionUnit h c * (dg o a)⁻¹ =
        transvectionUnit h (d i * c * ((d j)⁻¹ : Aˣ)) := by
      rw [mul_inv_eq_iff_eq_mul]
      refine gl_ext fun w r ↦ ?_
      simp only [mv_mul, hd, mv_tv]
      split_ifs with hr
      · subst hr; simp [mul_add, mul_assoc]
      · rfl
    change dg o a * transvectionUnit h c * (dg o a)⁻¹ ∈ El n A
    rw [this]; exact tv_mem _ _
  exact this hg

/-- Products of an elementary matrix and `dg o a`. -/
def gen (o : n) : Subgroup (GL n A) where
  carrier := {g | ∃ a : Aˣ, (dg o a)⁻¹ * g ∈ El n A}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by
    rintro g h ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a * b, ?_⟩
    have := mul_mem (conj_dg_mem o b⁻¹ ha) hb
    convert this using 1
    simp only [map_mul, map_inv]; group
  inv_mem' := by
    rintro g ⟨a, ha⟩
    refine ⟨a⁻¹, ?_⟩
    have := conj_dg_mem o a (inv_mem ha)
    convert this using 1
    simp only [map_inv]; group

theorem el_le_gen (o : n) : El n A ≤ gen o := fun g hg ↦ ⟨1, by simpa using hg⟩

theorem dg_mem_gen (o i : n) (a : Aˣ) : dg i a ∈ gen o := by
  refine ⟨a, ?_⟩
  by_cases h : o = i
  · subst h; simp
  · rw [← map_inv]
    simpa using dg_mul_dg_mem h a⁻¹

/-! ## Elimination -/

/-- `g` fixes the basis vectors indexed by `t`. -/
def Fix (t : Finset n) (g : GL n A) : Prop := ∀ l ∈ t, mv g (ev l) = ev l

theorem Fix.exists_ne {t : Finset n} {g : GL n A} (hg : Fix t g) {k : n} (hk : k ∉ t) :
    ∃ j, j ∉ t ∧ mv g (ev k) j ≠ 0 := by
  by_contra! H
  set u := mv g (ev k) with hu
  have : u = mv g u := by
    ext r
    rw [mv_apply g u, Finset.sum_eq_single r]
    · by_cases hr : r ∈ t
      · rw [hg r hr]; simp
      · rw [H r hr, mul_zero]
    · intro j _ hj
      by_cases hjt : j ∈ t
      · rw [hg j hjt]; simp [hj.symm]
      · rw [H j hjt, mul_zero]
    · simp
  have := congrFun (mv_inj g (hu.symm.trans this)) k
  rw [H k hk] at this
  simp at this

theorem Fix.align {t : Finset n} {g : GL n A} (hg : Fix t g) {k : n} (hk : k ∉ t) :
    ∃ s ∈ El n A, Fix t (s * g) ∧ mv (s * g) (ev k) k ≠ 0 ∧
      ∀ i, i ≠ k → mv (s * g) (ev k) i = 0 := by
  obtain ⟨j, hjt, hj⟩ := hg.exists_ne hk
  obtain ⟨s, hs, h1, h2, h3⟩ := exists_align k hj
  refine ⟨s, hs, fun l hl ↦ ?_, by rwa [mv_mul], fun i hi ↦ by rw [mv_mul]; exact h2 i hi⟩
  rw [mv_mul, hg l hl]
  exact h3 l (by rintro rfl; exact hk hl) (by rintro rfl; exact hjt hl)

theorem exists_fix (o : n) (t : Finset n) (ht : o ∉ t) (g : GL n A) :
    ∃ p ∈ gen o, Fix t (p * g) := by
  induction t using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, by simp [Fix]⟩
  | insert k t hk ih =>
    rw [Finset.mem_insert, not_or] at ht
    obtain ⟨p, hp, hfix⟩ := ih ht.2
    obtain ⟨s, hs, hfix', h1, h2⟩ := hfix.align hk
    obtain ⟨b, hb⟩ : ∃ b : Aˣ, (b : A) = mv (s * (p * g)) (ev k) k := ⟨Units.mk0 _ h1, rfl⟩
    refine ⟨dg k b⁻¹ * (s * p), mul_mem (dg_mem_gen _ _ _)
      (mul_mem (el_le_gen o hs) hp), fun l hl ↦ ?_⟩
    rw [mul_assoc (dg k _), mul_assoc s]
    ext r
    rw [mv_mul (dg k _), mv_dg]
    rcases Finset.mem_insert.1 hl with rfl | hl
    · by_cases hr : r = l
      · subst hr; rw [ite_eq_left rfl, ← hb]; simp
      · rw [ite_eq_right hr, h2 r hr]; simp [hr]
    · rw [hfix' l hl]
      have hne : k ≠ l := by rintro rfl; exact hk hl
      by_cases hr : r = k
      · subst hr
        simp [hne]

      · simp [hr]

/-- Every invertible matrix is an elementary matrix times `dg o a`. -/
theorem exists_dg_inv_mul_mem (o : n) (g : GL n A) : ∃ a : Aˣ, (dg o a)⁻¹ * g ∈ El n A := by
  obtain ⟨p, hp, hfix⟩ := exists_fix o (Finset.univ.erase o) (by simp) g
  obtain ⟨s, hs, hfix', h1, h2⟩ := hfix.align (k := o) (by simp)
  have : s * (p * g) = dg o (Units.mk0 _ h1) := gl_ext_ev fun l ↦ by
    ext r
    rw [mv_dg]
    by_cases hl : l = o
    · subst hl
      by_cases hr : r = l
      · subst hr; simp
      · simp [hr, h2 r hr, ev_apply]
    · rw [hfix' l (by simp [hl])]
      by_cases hr : r = o
      · subst hr; simp [ev_apply, Ne.symm hl]
      · simp [hr]
  have hm : s * (p * g) ∈ gen o := this ▸ dg_mem_gen o o _
  exact (Subgroup.mul_mem_cancel_left _ hp).1 ((Subgroup.mul_mem_cancel_left _ (el_le_gen o hs)).1 hm)

/-- A subgroup containing `El` and the `dg o a` with `ν a = 1` contains the kernel of `ν`. -/
theorem mem_of_eq_one {M : Type} [Monoid M] (o : n) (ν : GL n A →* M) {S : Subgroup (GL n A)}
    (hS : El n A ≤ S) (hν : El n A ≤ ν.ker) (h : ∀ a : Aˣ, ν (dg o a) = 1 → dg o a ∈ S)
    {g : GL n A} (hg : ν g = 1) : g ∈ S := by
  obtain ⟨a, ha⟩ := exists_dg_inv_mul_mem o g
  have h1 : ν ((dg o a)⁻¹ * g) = 1 := hν ha
  have : g = dg o a * ((dg o a)⁻¹ * g) := by group
  rw [this]
  refine mul_mem (h a ?_) (hS ha)
  rwa [this, map_mul, h1, mul_one] at hg

end

end LayerPart.Loc
