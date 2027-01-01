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

public import OddDegreeKernel.Metaplectic.IntGen
import all OddDegreeKernel.Metaplectic.IntGen

/-!
# Generation of deep congruence subgroups by transvections

The elimination follows the one for integral transvections.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

noncomputable section

namespace CoverPart

open Matrix Cov OddDegreeKernel Inputs LayerPart.Ord

variable {v : Place} {r : ℕ}

/-- `M ≡ 1 mod p^k`. -/
def DC (k : ℕ) (M : Matrix (Fin r) (Fin r) (Kv v)) : Prop :=
  ∀ i j, VDeep v k (M i j - (1 : Matrix (Fin r) (Fin r) (Kv v)) i j)

theorem ddiag {k : ℕ} {M : Matrix (Fin r) (Fin r) (Kv v)} (h : DC k M) (i : Fin r) :
    VDeep v k (M i i - 1) := by simpa using h i i

theorem doff {k : ℕ} {M : Matrix (Fin r) (Fin r) (Kv v)} (h : DC k M) {i j : Fin r}
    (hij : i ≠ j) : VDeep v k (M i j) := by simpa [Matrix.one_apply_ne hij] using h i j

theorem dunit {k : ℕ} (hk : 1 ≤ k) {x : Kv v} (h : VDeep v k (x - 1)) : Valued.v x = 1 := by
  have h1 : VDeep v 1 (x - 1) := vd_mono h (by exact_mod_cast hk)
  rw [← add_sub_cancel 1 x]; exact Valuation.map_one_add_of_lt _ (vdeep_one_iff.1 h1)

theorem dneg_div {k : ℤ} {x y : Kv v} (hx : VDeep v k x) (hy : Valued.v y = 1) :
    VDeep v k (-(x / y)) := vd_neg (by rwa [VDeep, map_div₀, hy, div_one])

theorem dint {k : ℕ} {M : Matrix (Fin r) (Fin r) (Kv v)} (h : DC k M) (i j : Fin r) :
    VDeep v 0 (M i j) := by
  have := vd_add (vd_mono (h i j) (Int.natCast_nonneg k))
    (mi_tm (i := i) (j := i) (vdeep_null (v := v) 0) i j)
  simpa [tm] using this

theorem dprin_inv {k : ℕ} (hk : 1 ≤ k) {x : Kv v} (h : VDeep v k (x - 1)) :
    VDeep v k (x⁻¹ - 1) := by
  have hu := dunit hk h
  have : x⁻¹ - 1 = -((x - 1) / x) := by field_simp [ne_zero_of_unit hu]; ring
  rw [this]; exact dneg_div h hu

theorem tm_four {F : Type} [Field F] {i j : Fin r} (h : i ≠ j) (a : Fˣ) {t u : F}
    (e : (a : F) = 1 + t * u) :
    tm i j t * tm j i u * tm i j (-(t / a)) * tm j i (-(u * a)) = mon 1 (ha i j a) := by
  have h0 := a.ne_zero
  have h1 : tm i j t * tm j i u = 1 + single i j t + single j i u + single i i (t * u) := by
    simp only [tm, mul_add, add_mul, mul_one, one_mul, single_mul_single_same]; abel
  have h2 : (1 + single i j t + single j i u + single i i (t * u)) * tm i j (-(t / a)) =
      1 + single j i u + single i i (t * u) + single j j (u * -(t / a)) := by
    simp only [tm, mul_add, add_mul, mul_one, one_mul, single_mul_single_same,
      single_mul_single_of_ne _ _ _ _ h.symm, add_zero]
    have : single i j t + single i j (-(t / a)) + single i j (t * u * -(t / a)) = 0 := by
      rw [← single_add, ← single_add, ← single_zero i j]
      congr 1; field_simp; rw [e]; ring
    rw [← add_zero (1 + single j i u + single i i (t * u) + single j j (u * -(t / a))), ← this]
    abel
  rw [h1, h2, mon_one]
  simp only [tm, mul_add, add_mul, mul_one, one_mul, single_mul_single_same,
    single_mul_single_of_ne _ _ _ _ h, add_zero]
  have h3 : single j i u + single j i (-(u * a)) + single j i (u * -(t / a) * -(u * a)) = 0 := by
    rw [← single_add, ← single_add, ← single_zero j i]
    congr 1; field_simp; rw [e]; ring
  have h4 : 1 + single j i u + single i i (t * u) + single j j (u * -(t / a)) +
      (single j i (-(u * a)) + single j i (u * -(t / a) * -(u * a))) =
      1 + single i i (t * u) + single j j (u * -(t / a)) +
        (single j i u + single j i (-(u * a)) + single j i (u * -(t / a) * -(u * a))) := by abel
  rw [h4, h3, add_zero]
  ext p q
  simp only [Matrix.add_apply, Matrix.one_apply, single_apply, diagonal_apply]
  by_cases hpq : p = q
  · subst hpq
    by_cases hpi : i = p
    · subst hpi; simp [h.symm, h, e]
    · by_cases hpj : j = p
      · subst hpj; simp [hpi, ha_right h]; field_simp; rw [e]; ring
      · simp [hpi, hpj, ha_other (Ne.symm hpi) (Ne.symm hpj)]
  · have : ¬ (i = p ∧ i = q) := fun ⟨a1, a2⟩ => hpq (a1.symm.trans a2)
    have : ¬ (j = p ∧ j = q) := fun ⟨a1, a2⟩ => hpq (a1.symm.trans a2)
    simp [*]

namespace St

variable {G E : Type} [Group G] [Group E] {n : ℕ} [NeZero n] (Z : St G E (Kv v) r n)
variable {K : Subgroup G} {k : ℕ} (hk : 1 ≤ k)
  (hK : ∀ i j t, i ≠ j → VDeep v k t → Z.S.x i j t ∈ K)

/-- `g'` is obtained from `g` by multiplying with elements of `K`. -/
def DRed (K : Subgroup G) (k : ℕ) (g g' : G) : Prop :=
  DC k (Z.S.m g') ∧ ∃ a ∈ K, ∃ b ∈ K, g' = a * g * b

variable {Z}

theorem DRed.refl {g : G} (hg : DC k (Z.S.m g)) : Z.DRed K k g g :=
  ⟨hg, 1, one_mem _, 1, one_mem _, by simp⟩

theorem DRed.trans {g g' g'' : G} (h : Z.DRed K k g g') (h' : Z.DRed K k g' g'') :
    Z.DRed K k g g'' := by
  obtain ⟨-, a, ha, b, hb, rfl⟩ := h
  obtain ⟨hI, a', ha', b', hb', rfl⟩ := h'
  exact ⟨hI, _, mul_mem ha' ha, _, mul_mem hb hb', by simp only [mul_assoc]⟩

theorem DRed.mem {g g' : G} (h : Z.DRed K k g g') (h' : g' ∈ K) : g ∈ K := by
  obtain ⟨-, a, ha, b, hb, rfl⟩ := h
  exact (mul_mem_cancel_left ha).1 ((mul_mem_cancel_right hb).1 h')

include hK

theorem DRed.row {g g' : G} (h : Z.DRed K k g g') {i j : Fin r} (hij : i ≠ j) {t : Kv v}
    (ht : VDeep v k t) : Z.DRed K k g (Z.S.x i j t * g') ∧
      ∀ a b, Z.S.m (Z.S.x i j t * g') a b = Z.S.m g' a b + if a = i then t * Z.S.m g' j b else 0 := by
  have e : ∀ a b, Z.S.m (Z.S.x i j t * g') a b =
      Z.S.m g' a b + if a = i then t * Z.S.m g' j b else 0 := fun a b => by
    rw [map_mul, Z.S.m_x _ _ _ hij, tm_mul_apply]
  refine ⟨?_, e⟩
  obtain ⟨hI, a, ha, b, hb, rfl⟩ := h
  refine ⟨fun c d => ?_, _, mul_mem (hK _ _ _ hij ht) ha, b, hb, by simp only [mul_assoc]⟩
  rw [e, add_sub_right_comm]
  refine vd_add (hI c d) ?_
  split_ifs
  exacts [vd_mul0' ht (dint hI j d), vdeep_null _]

theorem DRed.col {g g' : G} (h : Z.DRed K k g g') {i j : Fin r} (hij : i ≠ j) {t : Kv v}
    (ht : VDeep v k t) : Z.DRed K k g (g' * Z.S.x i j t) ∧
      ∀ a b, Z.S.m (g' * Z.S.x i j t) a b = Z.S.m g' a b + if b = j then Z.S.m g' a i * t else 0 := by
  have e : ∀ a b, Z.S.m (g' * Z.S.x i j t) a b =
      Z.S.m g' a b + if b = j then Z.S.m g' a i * t else 0 := fun a b => by
    rw [map_mul, Z.S.m_x _ _ _ hij, mul_tm_apply']
  refine ⟨?_, e⟩
  obtain ⟨hI, a, ha, b, hb, rfl⟩ := h
  refine ⟨fun c d => ?_, a, ha, _, mul_mem hb (hK _ _ _ hij ht), by simp only [mul_assoc]⟩
  rw [e, add_sub_right_comm]
  refine vd_add (hI c d) ?_
  split_ifs
  exacts [vd_mul0 (dint hI c i) ht, vdeep_null _]

include hk

theorem exists_dclr {g : G} (hg : DC k (Z.S.m g)) {D : Finset (Fin r)}
    (hD : ∀ l ∈ D, Clr (Z.S.m g) l) {c : Fin r} (hc : c ∉ D) :
    ∃ g', Z.DRed K k g g' ∧ ∀ l ∈ insert c D, Clr (Z.S.m g') l := by
  obtain ⟨g1, r1, p1, d1⟩ : ∃ g1, Z.DRed K k g g1 ∧ Valued.v (Z.S.m g1 c c) = 1 ∧
      ∀ l ∈ D, Clr (Z.S.m g1) l := ⟨g, .refl hg, dunit hk (ddiag hg c), hD⟩
  -- clear the column
  have col : ∀ T : Finset (Fin r), ∃ g2, Z.DRed K k g g2 ∧ Valued.v (Z.S.m g2 c c) = 1 ∧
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
      obtain ⟨r3, e3⟩ := r2.row hK hic (dneg_div (doff r2.1 hic) p2)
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
  have row : ∀ T : Finset (Fin r), ∃ g2, Z.DRed K k g g2 ∧ Valued.v (Z.S.m g2 c c) = 1 ∧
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
      obtain ⟨r3, e3⟩ := r2.col hK (Ne.symm hjc) (dneg_div (doff r2.1 (Ne.symm hjc)) p2)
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

theorem h_mem_deep {m : ℕ} (hm : m + m ≤ k) (hK' : ∀ i j t, i ≠ j → VDeep v m t → Z.S.x i j t ∈ K)
    {i j : Fin r} (hij : i ≠ j) {a : (Kv v)ˣ} (had : VDeep v k ((a : Kv v) - 1)) :
    Z.h i j (um (RingHom.id _) a) ∈ K := by
  have hu := dunit hk had
  set t : Kv v := (v.prime : Kv v) ^ ((m : ℕ) : ℤ) with ht
  have t0 : t ≠ 0 := zpow_ne_zero _ prime_ne_zero'
  have htd : VDeep v m t := by rw [VDeep, ht, valued_pow_prime]
  have hud : VDeep v m (((a : Kv v) - 1) / t) := by
    rw [← vdeep_zpow_mul (m := m), ← ht, mul_div_cancel₀ _ t0]
    exact vd_mono had (by exact_mod_cast hm)
  set u : Kv v := ((a : Kv v) - 1) / t
  have e : (a : Kv v) = 1 + t * u := by simp only [u]; field_simp; ring
  have : Z.h i j (um (RingHom.id _) a) =
      Z.S.x i j t * Z.S.x j i u * Z.S.x i j (-(t / a)) * Z.S.x j i (-(u * a)) := by
    refine Z.S.inj ?_
    rw [dgG_h hij, map_mul, map_mul, map_mul, Z.S.m_x _ _ _ hij, Z.S.m_x _ _ _ hij.symm,
      Z.S.m_x _ _ _ hij, Z.S.m_x _ _ _ hij.symm, tm_four hij a e]
    rfl
  rw [this]
  exact mul_mem (mul_mem (mul_mem (hK' _ _ _ hij htd) (hK' _ _ _ hij.symm hud))
    (hK' _ _ _ hij (dneg_div htd hu)))
    (hK' _ _ _ hij.symm (vd_neg (vd_mul0' hud (vdeep_zero_iff.2 hu.le))))

/-- Transvections of depth `m` generate the congruence subgroup of depth `k ≥ 2 m`. -/
theorem mem_of_deep {m : ℕ} (hm : m + m ≤ k)
    (hK' : ∀ i j t, i ≠ j → VDeep v m t → Z.S.x i j t ∈ K)
    (hdet : ∀ g, (Z.S.m g).det = 1) {g : G} (hg : DC k (Z.S.m g)) : g ∈ K := by
  have key : ∀ D : Finset (Fin r), ∃ g', Z.DRed K k g g' ∧ ∀ l ∈ D, Clr (Z.S.m g') l := by
    intro D
    induction D using Finset.induction_on with
    | empty => exact ⟨g, .refl hg, by simp⟩
    | insert c D hc ih =>
      obtain ⟨g', r1, d1⟩ := ih
      obtain ⟨g'', r2, d2⟩ := exists_dclr hk hK r1.1 d1 hc
      exact ⟨g'', r1.trans r2, d2⟩
  obtain ⟨g', r1, d1⟩ := key Finset.univ
  refine r1.mem ?_
  set d : Fin r → Kv v := (Z.S.m g').diag with hdd
  have hg' : Z.S.m g' = diagonal d := by
    ext i j
    by_cases h : i = j
    · subst h; simp [d]
    · rw [diagonal_apply_ne _ h, (d1 i (Finset.mem_univ i) j (Ne.symm h)).1]
  have hd : ∏ l, d l = 1 := by rw [← det_diagonal, ← hg', hdet]
  let x : Fin r → (Kv v)ˣ := fun l => mkU (d l)
  have hx : ∀ l, (x l : Kv v) = d l := fun l =>
    coe_mkU (ne_zero_of_unit (dunit hk (ddiag r1.1 l)))
  have hx1 : ∏ l, x l = 1 := Units.ext (by simpa [hx] using hd)
  have hxd : ∀ l, VDeep v k ((x l : Kv v) - 1) := fun l => by rw [hx]; exact ddiag r1.1 l
  have hg'' : Z.DgF (RingHom.id _) g' x := dgF_id (by simp only [hx]; exact hg')
  have key : ∀ S : Finset (Fin r), Z.i0 ∉ S → ∃ g' y, Z.DgF (RingHom.id _) g' y ∧ g' ∈ K ∧
      (∏ l, y l) = 1 ∧ ∀ l, l ≠ Z.i0 → y l = if l ∈ S then x l else 1 := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact fun _ => ⟨1, 1, dgF_one, one_mem _, by simp, by simp⟩
    | insert j S hjS ih =>
      intro hS
      rw [Finset.mem_insert, not_or] at hS
      obtain ⟨g', y, hy, hP, hy1, hy'⟩ := ih hS.2
      refine ⟨_, _, hy.mul (dgF_h hS.1 (x j)⁻¹), mul_mem hP (h_mem_deep hk hK hm hK' hS.1 ?_),
        by simp [Finset.prod_mul_distrib, hy1, prod_ha hS.1], fun l hl => ?_⟩
      · rw [Units.val_inv_eq_inv_val]; exact dprin_inv hk (hxd j)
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
  rwa [DgG.eq hg'' hy]

end St

end CoverPart

end
