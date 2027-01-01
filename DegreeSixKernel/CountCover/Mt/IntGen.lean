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

public import DegreeSixKernel.Imports
public import DegreeSixKernel.CountCover.Mt.Cv.Fld
public import DegreeSixKernel.CountCover.Mt.Tame
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Generation of `SL_r(O_v)` by integral transvections -/

set_option autoImplicit false
set_option linter.all false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.deprecated false

noncomputable section

namespace CountCover.Mt

open Matrix Cov DegreeSixKernel KernelCore KernelCore.Ord

variable {v : Place} {r : ℕ}

/-- An integral matrix. -/
def MI (M : Matrix (Fin r) (Fin r) (Kv v)) : Prop := ∀ i j, VDeep v 0 (M i j)

theorem MI.mul {M N : Matrix (Fin r) (Fin r) (Kv v)} (hM : MI M) (hN : MI N) : MI (M * N) :=
  fun i j => vdeep_sum _ fun l _ => vd_mul0 (hM i l) (hN l j)

theorem mi_tm {i j : Fin r} {t : Kv v} (ht : VDeep v 0 t) : MI (tm i j t) := fun a b => by
  rw [tm, Matrix.add_apply, Matrix.one_apply, single_apply]
  refine vd_add ?_ ?_
  · split_ifs
    exacts [vdeep_one, vdeep_null _]
  · split_ifs
    exacts [ht, vdeep_null _]

theorem mul_tm_apply' (i j : Fin r) (t : Kv v) (M : Matrix (Fin r) (Fin r) (Kv v)) (a b : Fin r) :
    (M * tm i j t) a b = M a b + if b = j then M a i * t else 0 := by
  rw [tm, mul_add, mul_one, Matrix.add_apply]
  split_ifs with h
  · subst h; rw [mul_single_apply_same]
  · rw [mul_single_apply_of_ne _ _ _ _ _ h]

theorem vdeep_one_of_lt {x : Kv v} (h : Valued.v x < 1) : VDeep v 1 x := by
  rw [VDeep]
  by_cases h0 : Valued.v x = 0
  · simp [h0]
  rw [← WithZero.exp_log h0] at h ⊢
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h
  rw [WithZero.exp_le_exp]; omega

theorem ne_zero_of_unit {x : Kv v} (h : Valued.v x = 1) : x ≠ 0 := by
  rintro rfl; simp at h

theorem vd_neg_div {x y : Kv v} (hx : VDeep v 0 x) (hy : Valued.v y = 1) :
    VDeep v 0 (-(x / y)) := vd_neg (by rw [div_eq_mul_inv]; exact vd_mul0 hx (vdeep_inv hy))

/-- The index `l` is cleared in `M`. -/
def Clr (M : Matrix (Fin r) (Fin r) (Kv v)) (l : Fin r) : Prop :=
  ∀ j, j ≠ l → M l j = 0 ∧ M j l = 0

namespace St

variable {G E : Type} [Group G] [Group E] {n : ℕ} [NeZero n] (Z : St G E (Kv v) r n)
variable {K : Subgroup G} (hK : ∀ i j t, i ≠ j → VDeep v 0 t → Z.S.x i j t ∈ K)
  (hdet : ∀ g, (Z.S.m g).det = 1)

include hK

theorem h_mem {i j : Fin r} (hij : i ≠ j) {u : (Kv v)ˣ} (hu : Valued.v (u : Kv v) = 1) :
    Z.h i j u ∈ K := by
  have h1 : VDeep v 0 (u : Kv v) := vdeep_zero_iff.2 hu.le
  have h2 : VDeep v 0 ((-1 : (Kv v)ˣ) : Kv v) := by simpa using vd_neg (vdeep_one (v := v))
  have h3 : VDeep v 0 (-((-1 : (Kv v)ˣ) : Kv v)⁻¹) := by simpa using vdeep_one (v := v)
  exact mul_mem (mul_mem (mul_mem (hK _ _ _ hij h1)
    (hK _ _ _ hij.symm (vd_neg (vdeep_inv hu)))) (hK _ _ _ hij h1))
    (mul_mem (mul_mem (hK _ _ _ hij h2) (hK _ _ _ hij.symm h3)) (hK _ _ _ hij h2))

include hdet in
theorem mem_of_diag {g : G} (hg : ∀ i j, i ≠ j → Z.S.m g i j = 0) (hI : MI (Z.S.m g))
    (hI' : MI (Z.S.m g⁻¹)) : g ∈ K := by
  set d : Fin r → Kv v := (Z.S.m g).diag with hdd
  have hg : Z.S.m g = diagonal d := by
    ext i j
    by_cases h : i = j
    · subst h; simp [d]
    · rw [diagonal_apply_ne _ h, hg i j h]
  have hd : ∏ l, d l = 1 := by rw [← det_diagonal, ← hg, hdet]
  have hne : ∀ l, d l ≠ 0 := fun l =>
    Finset.prod_ne_zero_iff.1 (hd ▸ one_ne_zero) l (Finset.mem_univ l)
  let x : Fin r → (Kv v)ˣ := fun l => mkU (d l)
  have hx : ∀ l, (x l : Kv v) = d l := fun l => coe_mkU (hne l)
  have hg' : Z.DgF (RingHom.id _) g x := dgF_id (by simp only [hx]; exact hg)
  have hx1 : ∏ l, x l = 1 := Units.ext (by simpa [hx] using hd)
  have hinv : Z.S.m g⁻¹ = diagonal fun l => (d l)⁻¹ := by
    have := hg'.inv
    rw [DgF, DgG, mon_one] at this
    simpa [hx] using this
  have hu : ∀ l, Valued.v ((x l : Kv v)) = 1 := fun l => by
    rw [hx]
    have a1 := vdeep_zero_iff.1 (hI l l)
    have a2 := vdeep_zero_iff.1 (hI' l l)
    rw [hg, diagonal_apply_eq] at a1
    rw [hinv, diagonal_apply_eq, map_inv₀] at a2
    exact le_antisymm a1 ((inv_le_one₀ (zero_lt_iff.2 (by simpa using hne l))).1 a2)
  have key : ∀ S : Finset (Fin r), Z.i0 ∉ S → ∃ g' y, Z.DgF (RingHom.id _) g' y ∧ g' ∈ K ∧
      (∏ l, y l) = 1 ∧ ∀ l, l ≠ Z.i0 → y l = if l ∈ S then x l else 1 := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact fun _ => ⟨1, 1, dgF_one, one_mem _, by simp, by simp⟩
    | insert j S hjS ih =>
      intro hS
      rw [Finset.mem_insert, not_or] at hS
      obtain ⟨g', y, hy, hP, hy1, hy'⟩ := ih hS.2
      refine ⟨_, _, hy.mul (dgF_h hS.1 (x j)⁻¹), mul_mem hP (h_mem Z hK hS.1 ?_),
        by simp [Finset.prod_mul_distrib, hy1, prod_ha hS.1], fun l hl => ?_⟩
      · simp [hu j]
      rw [Pi.mul_apply, hy' l hl]
      by_cases hlj : l = j
      · subst hlj; simp [hjS, ha_right hS.1]
      · simp [hlj, ha_other hl hlj]
  obtain ⟨g', y, hy, hP, hy1, hy'⟩ := key (Finset.univ.erase Z.i0) (by simp)
  have he : ∀ l, l ≠ Z.i0 → y l = x l := fun l hl => by rw [hy' l hl]; simp [hl]
  obtain rfl : y = x := funext fun l => by
    by_cases hl : l = Z.i0
    · subst hl
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ Z.i0)] at hy1 hx1
      rw [Finset.prod_congr rfl fun l hl => he l (Finset.ne_of_mem_erase hl)] at hy1
      exact mul_right_cancel (hy1.trans hx1.symm)
    · exact he l hl
  rwa [DgG.eq hg' hy]

end St

/-- `g` and `g⁻¹` are integral. -/
def GI {G : Type} [Group G] (S : Sys G (Kv v) r) (g : G) : Prop := MI (S.m g) ∧ MI (S.m g⁻¹)

namespace GI

variable {G : Type} [Group G] {S : Sys G (Kv v) r} {g h : G}

theorem mul (hg : GI S g) (hh : GI S h) : GI S (g * h) :=
  ⟨by rw [map_mul]; exact hg.1.mul hh.1, by rw [_root_.mul_inv_rev, map_mul]; exact hh.2.mul hg.2⟩

theorem x {i j : Fin r} (hij : i ≠ j) {t : Kv v} (ht : VDeep v 0 t) : GI S (S.x i j t) := by
  have : (S.x i j t)⁻¹ = S.x i j (-t) := inv_eq_of_mul_eq_one_right (S.inj (by
    rw [map_mul, map_one, S.m_x _ _ _ hij, S.m_x _ _ _ hij, ← tm_add hij]; simp))
  exact ⟨by rw [S.m_x _ _ _ hij]; exact mi_tm ht,
    by rw [this, S.m_x _ _ _ hij]; exact mi_tm (vd_neg ht)⟩

theorem exists_unit (hg : GI S g) (l : Fin r) : ∃ i, Valued.v (S.m g i l) = 1 := by
  by_contra hno
  have h1 : ∀ i, VDeep v 1 (S.m g i l) := fun i =>
    vdeep_one_of_lt ((vdeep_zero_iff.1 (hg.1 i l)).lt_of_ne fun e => hno ⟨i, e⟩)
  have h2 : VDeep v 1 ((S.m g⁻¹ * S.m g) l l) :=
    vdeep_sum _ fun i _ => vd_mul0 (hg.2 l i) (h1 i)
  rw [← map_mul, inv_mul_cancel, map_one, one_apply_eq, VDeep, map_one, ← WithZero.exp_zero,
    WithZero.exp_le_exp] at h2
  omega

end GI

namespace St

variable {G E : Type} [Group G] [Group E] {n : ℕ} [NeZero n] (Z : St G E (Kv v) r n)
variable {K : Subgroup G} (hK : ∀ i j t, i ≠ j → VDeep v 0 t → Z.S.x i j t ∈ K)

/-- `g'` is obtained from `g` by multiplying with elements of `K`. -/
def Red (K : Subgroup G) (g g' : G) : Prop :=
  GI Z.S g' ∧ ∃ a ∈ K, ∃ b ∈ K, g' = a * g * b

variable {Z}

theorem Red.refl {g : G} (hg : GI Z.S g) : Z.Red K g g := ⟨hg, 1, one_mem _, 1, one_mem _, by simp⟩

theorem Red.trans {g g' g'' : G} (h : Z.Red K g g') (h' : Z.Red K g' g'') : Z.Red K g g'' := by
  obtain ⟨-, a, ha, b, hb, rfl⟩ := h
  obtain ⟨hI, a', ha', b', hb', rfl⟩ := h'
  exact ⟨hI, _, mul_mem ha' ha, _, mul_mem hb hb', by simp only [mul_assoc]⟩

theorem Red.mem {g g' : G} (h : Z.Red K g g') (h' : g' ∈ K) : g ∈ K := by
  obtain ⟨-, a, ha, b, hb, rfl⟩ := h
  exact (mul_mem_cancel_left ha).1 ((mul_mem_cancel_right hb).1 h')

include hK

theorem Red.row {g g' : G} (h : Z.Red K g g') {i j : Fin r} (hij : i ≠ j) {t : Kv v}
    (ht : VDeep v 0 t) : Z.Red K g (Z.S.x i j t * g') ∧
      ∀ a b, Z.S.m (Z.S.x i j t * g') a b = Z.S.m g' a b + if a = i then t * Z.S.m g' j b else 0 := by
  refine ⟨?_, fun a b => by rw [map_mul, Z.S.m_x _ _ _ hij, tm_mul_apply]⟩
  obtain ⟨hI, a, ha, b, hb, rfl⟩ := h
  exact ⟨(GI.x hij ht).mul hI, _, mul_mem (hK _ _ _ hij ht) ha, b, hb, by simp only [mul_assoc]⟩

theorem Red.col {g g' : G} (h : Z.Red K g g') {i j : Fin r} (hij : i ≠ j) {t : Kv v}
    (ht : VDeep v 0 t) : Z.Red K g (g' * Z.S.x i j t) ∧
      ∀ a b, Z.S.m (g' * Z.S.x i j t) a b = Z.S.m g' a b + if b = j then Z.S.m g' a i * t else 0 := by
  refine ⟨?_, fun a b => by rw [map_mul, Z.S.m_x _ _ _ hij, mul_tm_apply']⟩
  obtain ⟨hI, a, ha, b, hb, rfl⟩ := h
  exact ⟨hI.mul (GI.x hij ht), a, ha, _, mul_mem hb (hK _ _ _ hij ht), by simp only [mul_assoc]⟩

/-- Clearing one more index. -/
theorem exists_clr {g : G} (hg : GI Z.S g) {D : Finset (Fin r)}
    (hD : ∀ l ∈ D, Clr (Z.S.m g) l) {c : Fin r} (hc : c ∉ D) :
    ∃ g', Z.Red K g g' ∧ ∀ l ∈ insert c D, Clr (Z.S.m g') l := by
  -- a unit pivot
  obtain ⟨g1, r1, p1, d1⟩ : ∃ g1, Z.Red K g g1 ∧ Valued.v (Z.S.m g1 c c) = 1 ∧
      ∀ l ∈ D, Clr (Z.S.m g1) l := by
    by_cases hp : Valued.v (Z.S.m g c c) = 1
    · exact ⟨g, .refl hg, hp, hD⟩
    obtain ⟨i, hi⟩ := hg.exists_unit c
    have hci : c ≠ i := by rintro rfl; exact hp hi
    have hiD : i ∉ D := fun h => ne_zero_of_unit hi (hD i h c hci).1
    obtain ⟨r1, e1⟩ := (Red.refl (K := K) hg).row hK hci vdeep_one
    refine ⟨_, r1, ?_, fun l hl j hj => ?_⟩
    · rw [e1, if_pos rfl, one_mul, Valuation.map_add_eq_of_lt_right _
        (by rw [hi]; exact (vdeep_zero_iff.1 (hg.1 c c)).lt_of_ne hp), hi]
    have hlc : l ≠ c := fun e => hc (e ▸ hl)
    have hli : l ≠ i := fun e => hiD (e ▸ hl)
    rw [e1, e1, if_neg hlc, (hD l hl j hj).1, (hD l hl j hj).2, (hD l hl i hli.symm).2]
    simp
  -- clear the column
  have col : ∀ T : Finset (Fin r), ∃ g2, Z.Red K g g2 ∧ Valued.v (Z.S.m g2 c c) = 1 ∧
      (∀ l ∈ D, Clr (Z.S.m g2) l) ∧ ∀ i ∈ T, i ≠ c → Z.S.m g2 i c = 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨g1, r1, p1, d1, by simp⟩
    | insert i T _ ih =>
      obtain ⟨g2, r2, p2, d2, z2⟩ := ih
      by_cases hz : i = c ∨ Z.S.m g2 i c = 0
      · refine ⟨g2, r2, p2, d2, fun i' hi' hne => ?_⟩
        rcases Finset.mem_insert.1 hi' with rfl | h
        · exact hz.resolve_left hne
        · exact z2 i' h hne
      rw [not_or] at hz
      have hic := hz.1
      have hiD : i ∉ D := fun h => hz.2 (d2 i h c (Ne.symm hic)).1
      obtain ⟨r3, e3⟩ := r2.row hK hic (vd_neg_div (r2.1.1 i c) p2)
      refine ⟨_, r3, by rw [e3, if_neg (Ne.symm hic), add_zero]; exact p2, fun l hl j hj => ?_,
        fun i' hi' hne => ?_⟩
      · have hli : l ≠ i := fun e => hiD (e ▸ hl)
        have hlc : l ≠ c := fun e => hc (e ▸ hl)
        rw [e3, e3, if_neg hli, (d2 l hl j hj).1, (d2 l hl j hj).2, (d2 l hl c hlc.symm).2]
        simp
      · rw [e3]
        rcases Finset.mem_insert.1 hi' with rfl | h
        · rw [if_pos rfl, neg_mul, div_mul_cancel₀ _ (ne_zero_of_unit p2), add_neg_cancel]
        · by_cases e : i' = i
          · rw [if_pos e, e, neg_mul, div_mul_cancel₀ _ (ne_zero_of_unit p2), add_neg_cancel]
          · rw [if_neg e, add_zero]; exact z2 i' h hne
  -- clear the row
  have row : ∀ T : Finset (Fin r), ∃ g2, Z.Red K g g2 ∧ Valued.v (Z.S.m g2 c c) = 1 ∧
      (∀ l ∈ D, Clr (Z.S.m g2) l) ∧ (∀ i, i ≠ c → Z.S.m g2 i c = 0) ∧
      ∀ j ∈ T, j ≠ c → Z.S.m g2 c j = 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      obtain ⟨g2, r2, p2, d2, z2⟩ := col Finset.univ
      exact ⟨g2, r2, p2, d2, fun i => z2 i (Finset.mem_univ i), by simp⟩
    | insert j T _ ih =>
      obtain ⟨g2, r2, p2, d2, z2, w2⟩ := ih
      by_cases hz : j = c ∨ Z.S.m g2 c j = 0
      · refine ⟨g2, r2, p2, d2, z2, fun i' hi' hne => ?_⟩
        rcases Finset.mem_insert.1 hi' with rfl | h
        · exact hz.resolve_left hne
        · exact w2 i' h hne
      rw [not_or] at hz
      have hjc := hz.1
      have hjD : j ∉ D := fun h => hz.2 (d2 j h c (Ne.symm hjc)).2
      obtain ⟨r3, e3⟩ := r2.col hK (Ne.symm hjc) (vd_neg_div (r2.1.1 c j) p2)
      refine ⟨_, r3, by rw [e3, if_neg (Ne.symm hjc), add_zero]; exact p2, fun l hl i hi => ?_,
        fun i hi => by rw [e3, if_neg (Ne.symm hjc), add_zero]; exact z2 i hi, fun i' hi' hne => ?_⟩
      · have hlj : l ≠ j := fun e => hjD (e ▸ hl)
        have hlc : l ≠ c := fun e => hc (e ▸ hl)
        rw [e3, e3, if_neg hlj, (d2 l hl i hi).1, (d2 l hl i hi).2, (d2 l hl c hlc.symm).1]
        simp
      · rw [e3]
        by_cases e : i' = j
        · rw [if_pos e, e, mul_neg, mul_div_cancel₀ _ (ne_zero_of_unit p2), add_neg_cancel]
        · rw [if_neg e, add_zero]
          exact w2 i' ((Finset.mem_insert.1 hi').resolve_left e) hne
  obtain ⟨g2, r2, -, d2, z2, w2⟩ := row Finset.univ
  refine ⟨g2, r2, fun l hl => ?_⟩
  rcases Finset.mem_insert.1 hl with rfl | h
  · exact fun j hj => ⟨w2 j (Finset.mem_univ j) hj, z2 j hj⟩
  · exact d2 l h

/-- An element with integral entries and integral inverse lies in every subgroup containing
the integral transvections. -/
theorem mem_of_GI (hdet : ∀ g, (Z.S.m g).det = 1) {g : G} (hg : GI Z.S g) : g ∈ K := by
  have key : ∀ D : Finset (Fin r), ∃ g', Z.Red K g g' ∧ ∀ l ∈ D, Clr (Z.S.m g') l := by
    intro D
    induction D using Finset.induction_on with
    | empty => exact ⟨g, .refl hg, by simp⟩
    | insert c D hc ih =>
      obtain ⟨g', r1, d1⟩ := ih
      obtain ⟨g'', r2, d2⟩ := exists_clr hK r1.1 d1 hc
      exact ⟨g'', r1.trans r2, d2⟩
  obtain ⟨g', r1, d1⟩ := key Finset.univ
  exact r1.mem (mem_of_diag Z hK hdet (fun i j h => (d1 i (Finset.mem_univ i) j h.symm).1) r1.1.1 r1.1.2)

end St

end CountCover.Mt

end
end
