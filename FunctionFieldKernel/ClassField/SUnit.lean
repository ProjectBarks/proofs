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

import all FunctionFieldKernel.ClassField.Exposed

public import FunctionFieldKernel.ClassField.RayMain
public import FunctionFieldKernel.ClassField.Herb

/-! S-units of a global function field and their lattice of valuations. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace ClassField

open TauCeti Filter
open scoped Topology

noncomputable section

variable {F K : Type} [Field F] [Field K] [Algebra F K]

/-- The lattice of divisors supported on `T`. -/
abbrev Lat (T : Finset (Pl F K)) := T → Multiplicative ℤ

/-- The valuations at the places of `T`. -/
def valT (T : Finset (Pl F K)) : Kˣ →* Lat T :=
  MonoidHom.mk' (fun x v => Multiplicative.ofAdd (v.1.ord x)) fun x y => funext fun v => by
    simp [v.1.ord_mul x.ne_zero y.ne_zero]

theorem valT_apply (T : Finset (Pl F K)) (x : Kˣ) (v : T) :
    Multiplicative.toAdd (valT T x v) = v.1.ord x := rfl

theorem ker_valT (T : Finset (Pl F K)) : (valT T).ker = unitsAt T := by
  ext x
  rw [MonoidHom.mem_ker, mem_unitsAt]
  exact ⟨fun h v hv => congrArg (fun l : Lat T => Multiplicative.toAdd (l ⟨v, hv⟩)) h,
    fun h => funext fun v => congrArg Multiplicative.ofAdd (h v v.2)⟩

theorem valT_surj (T : Finset (Pl F K)) : Function.Surjective (valT T) := by
  classical
  intro l
  obtain ⟨x, hx⟩ := exists_ord_eq T fun v => if h : v ∈ T then Multiplicative.toAdd (l ⟨v, h⟩) else 0
  refine ⟨x, funext fun v => Multiplicative.toAdd.injective ?_⟩
  rw [valT_apply, hx v v.2, dif_pos v.2]

/-- A lattice vector as a divisor. -/
def latDiv {T : Finset (Pl F K)} (l : Lat T) : Dv F K :=
  ∑ v : T, Finsupp.single v.1 (Multiplicative.toAdd (l v))

theorem latDiv_coe {T : Finset (Pl F K)} (l : Lat T) (v : T) :
    latDiv l v = Multiplicative.toAdd (l v) := by
  classical
  rw [latDiv, Finsupp.finsetSum_apply, Finset.sum_eq_single v]
  · simp
  · intro w _ hw; exact Finsupp.single_eq_of_ne fun h => hw (Subtype.ext h.symm)
  · simp

theorem latDiv_of_notMem {T : Finset (Pl F K)} (l : Lat T) {v : Pl F K} (hv : v ∉ T) :
    latDiv l v = 0 := by
  classical
  rw [latDiv, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun w _ => Finsupp.single_eq_of_ne fun h => hv (h ▸ w.2)

theorem latDiv_mul {T : Finset (Pl F K)} (l l' : Lat T) : latDiv (l * l') = latDiv l + latDiv l' := by
  simp [latDiv, Finsupp.single_add, Finset.sum_add_distrib]

theorem latDiv_pow {T : Finset (Pl F K)} (l : Lat T) (n : ℕ) : latDiv (l ^ n) = n • latDiv l := by
  simp [latDiv, Finsupp.smul_single, Finset.smul_sum]

theorem latDiv_zpow {T : Finset (Pl F K)} (l : Lat T) (n : ℤ) : latDiv (l ^ n) = n • latDiv l := by
  simp [latDiv, Finsupp.smul_single, Finset.smul_sum]

theorem latDiv_one {T : Finset (Pl F K)} : latDiv (1 : Lat T) = 0 := by simp [latDiv]

theorem latDiv_inj {T : Finset (Pl F K)} : Function.Injective (latDiv (T := T)) := fun l l' h =>
  funext fun v => Multiplicative.toAdd.injective (by rw [← latDiv_coe, ← latDiv_coe, h])

theorem deg_latDiv {T : Finset (Pl F K)} (l : Lat T) :
    Divisor.degree (latDiv l) = ∑ v : T, Multiplicative.toAdd (l v) * v.1.degree := by
  simp [latDiv, map_sum, Divisor.degree_single]

variable [FF F K]

variable (F) in
/-- `x ↦ (x)` outside `T`. -/
def outT (T : Finset (Pl F K)) : Kˣ →* Multiplicative (away T) :=
  MonoidHom.mk' (fun x => Multiplicative.ofAdd (drop T (pdiv F x))) fun x y => by
    simp [pdiv_mul]

theorem outT_apply (T : Finset (Pl F K)) (x : Kˣ) :
    Multiplicative.toAdd (outT F T x) = drop T (pdiv F x) := rfl

theorem mem_ker_outT {T : Finset (Pl F K)} {x : Kˣ} :
    x ∈ (outT F T).ker ↔ ∀ v ∉ T, v.ord x = 0 := by
  rw [MonoidHom.mem_ker, ← toAdd_eq_zero, outT_apply]
  have : (0 : away T) = drop T 0 := (map_zero _).symm
  rw [this, drop_eq_iff]; simp

theorem latDiv_valT {T : Finset (Pl F K)} {x : Kˣ} (hx : x ∈ (outT F T).ker) :
    latDiv (valT T x) = pdiv F x := Finsupp.ext fun v => by
  by_cases hv : v ∈ T
  · rw [latDiv_coe _ ⟨v, hv⟩, pdiv_apply]; rfl
  · rw [latDiv_of_notMem _ hv, pdiv_apply, mem_ker_outT.1 hx v hv]

theorem exists_of_latDiv {T : Finset (Pl F K)} {l : Lat T} {x : Kˣ} (h : pdiv F x = latDiv l) :
    x ∈ (outT F T).ker ∧ valT T x = l := by
  have hx : x ∈ (outT F T).ker := mem_ker_outT.2 fun v hv => by
    rw [← pdiv_apply, h, latDiv_of_notMem _ hv]
  exact ⟨hx, latDiv_inj ((latDiv_valT hx).trans h)⟩

/-- A constant congruent to `1` at some place is `1`. -/
theorem eq_one_of_const {x : Kˣ} (hx : ∀ v : Pl F K, v.ord x = 0) {v : Pl F K}
    (h : Deep v 1 ((x : K) - 1)) : x = 1 := by
  have h0 : pdiv F x = 0 := Finsupp.ext fun w => by simpa using hx w
  have h1 : (x : K) ∈ riemannRochSpace (0 : Dv F K) := mem_rr.2 (by rw [h0]; simp)
  have h2 : ((1 : Kˣ) : K) ∈ riemannRochSpace (0 : Dv F K) := mem_rr.2 (by rw [pdiv_one]; simp)
  by_contra hne
  have hne' : (x : K) - 1 ≠ 0 := fun e => hne (Units.ext (sub_eq_zero.1 e))
  have h3 := mem_rr (x := Units.mk0 _ hne').1 (sub_mem h1 h2)
  rw [add_zero] at h3
  have h4 : ∀ w : Pl F K, 0 ≤ w.ord ((x : K) - 1) := fun w => by simpa using h3 w

  have h7 : Divisor.degree (pdiv F (Units.mk0 _ hne')) = 0 := deg_pdiv _
  have h6 : (Finsupp.single v 1 : Dv F K) ≤ pdiv F (Units.mk0 _ hne') := fun w => by
    classical
    rw [Finsupp.single_apply, pdiv_apply]
    split_ifs with e
    · subst e; exact h.le hne'
    · exact h4 w
  have h8 : 0 ≤ Divisor.degree (pdiv F (Units.mk0 _ hne') - Finsupp.single v 1) := by
    rw [Divisor.degree_eq_sum_support]
    exact Finset.sum_nonneg fun w _ => mul_nonneg ((sub_nonneg.2 h6) w) (Int.natCast_nonneg _)
  rw [map_sub, h7, Divisor.degree_single] at h8
  have := v.one_le_degree_of_isFunctionField ff
  omega

variable [Finite F]

/-- Outside a finite set every divisor is principal. -/
theorem exists_outT_surj : ∃ T₀ : Finset (Pl F K), ∀ T, T₀ ⊆ T → Function.Surjective (outT F T) := by
  classical
  obtain ⟨R, -, hR⟩ := exists_reps (F := F) (K := K)
  obtain ⟨v⟩ := TauCeti.Place.nonempty (ff (F := F) (K := K))
  obtain ⟨G, -, δ, hδ, hG, hdvd⟩ := exists_degGen (∅ : Finset (Pl F K))
  refine ⟨insert v (R.biUnion Finsupp.support ∪ G.support), fun T hT D => ?_⟩
  obtain ⟨k, hk⟩ := hdvd D.1 fun _ h => absurd h (Finset.notMem_empty _)
  obtain ⟨r, hr, x, hx⟩ := hR (D.1 - k • G) (by rw [map_sub, map_zsmul, hk, hG]; simp [mul_comm])
  refine ⟨x, congrArg Multiplicative.ofAdd ?_⟩
  change drop T (pdiv F x) = Multiplicative.toAdd D
  rw [← drop_coe (Multiplicative.toAdd D), drop_eq_iff, hx]
  intro w hw
  have h1 : r w = 0 := Finsupp.notMem_support_iff.1 fun h => hw (hT (Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨r, hr, h⟩))))
  have h2 : G w = 0 := Finsupp.notMem_support_iff.1 fun h => hw (hT (Finset.mem_insert_of_mem
    (Finset.mem_union_right _ h)))
  simp [h1, h2]; rfl

/-- Some fixed multiple of every divisor of degree zero is principal. -/
theorem exists_nsmul_pdiv : ∃ h : ℕ, 0 < h ∧ ∀ D : Dv F K, Divisor.degree D = 0 →
    ∃ x : Kˣ, pdiv F x = h • D := by
  have hF := ff (F := F) (K := K)
  have := Divisor.finite_ker_degreeClass hF
  refine ⟨Nat.card (Divisor.degreeClass hF).ker, Nat.card_pos, fun D hD => ?_⟩
  exact (Divisor.degreeZeroClassHom_eq_zero_iff hF (D := Nat.card _ • ⟨D, hD⟩)).1
    (by rw [map_nsmul, card_nsmul_eq_zero'])

/-- `(u, m) ↦ (u) + m c`. -/
def unitLat {T : Finset (Pl F K)} (c : Lat T) : (outT F T).ker × Multiplicative ℤ →* Lat T :=
  MonoidHom.mk' (fun p => valT T p.1 * c ^ Multiplicative.toAdd p.2) fun p q => by
    simp only [Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul, map_mul, toAdd_mul, _root_.zpow_add]
    exact mul_mul_mul_comm _ _ _ _

theorem deg_unitLat {T : Finset (Pl F K)} (c : Lat T) (p : (outT F T).ker × Multiplicative ℤ) :
    Divisor.degree (latDiv (unitLat c p)) = Multiplicative.toAdd p.2 * Divisor.degree (latDiv c) := by
  change Divisor.degree (latDiv (valT T p.1 * c ^ Multiplicative.toAdd p.2)) = _
  rw [latDiv_mul, latDiv_valT p.1.2, latDiv_zpow, map_add, deg_pdiv, map_zsmul, zero_add,
    smul_eq_mul]

theorem finite_ker_unitLat {T : Finset (Pl F K)} {c : Lat T} (hc : 0 < Divisor.degree (latDiv c)) :
    Finite (unitLat c).ker := by
  have := finite_rr (0 : Dv F K)
  have key : ∀ p : (unitLat c).ker, p.1.2 = 1 ∧ pdiv F (p.1.1 : Kˣ) = 0 := fun p => by
    have h := deg_unitLat c p.1
    rw [MonoidHom.mem_ker.1 p.2, latDiv_one, map_zero] at h
    have h2 : p.1.2 = 1 := Multiplicative.toAdd.injective
      ((mul_eq_zero.1 h.symm).resolve_right hc.ne')
    refine ⟨h2, ?_⟩
    have h3 : valT T p.1.1 * c ^ Multiplicative.toAdd p.1.2 = 1 := p.2
    rw [h2] at h3
    simp only [toAdd_one, zpow_zero, mul_one] at h3
    rw [← latDiv_valT p.1.1.2, h3, latDiv_one]
  refine Finite.of_injective (fun p : (unitLat c).ker => (⟨((p.1.1 : Kˣ) : K),
    mem_rr.2 (by rw [(key p).2]; simp)⟩ : riemannRochSpace (0 : Dv F K))) fun p q h => ?_
  exact Subtype.ext (Prod.ext (Subtype.ext (Units.ext (congrArg Subtype.val h)))
    ((key p).1.trans (key q).1.symm))

theorem index_unitLat_ne_zero {T : Finset (Pl F K)} {c : Lat T}
    (hc : 0 < Divisor.degree (latDiv c)) : (unitLat c).range.index ≠ 0 := by
  obtain ⟨h, hh, hP⟩ := exists_nsmul_pdiv (F := F) (K := K)
  set δ := Divisor.degree (latDiv c) with hδ
  have hδ' : (δ.toNat : ℤ) = δ := Int.toNat_of_nonneg hc.le
  rw [← Subgroup.relIndex_top_right]
  refine relIndex_ne_zero_of_pow_mem (n := h * δ.toNat) (by have := Int.lt_toNat.2 (show ((0:ℕ):ℤ) < δ from hc); positivity) fun l _ => ?_
  set m := Divisor.degree (latDiv l)
  obtain ⟨x, hx⟩ := hP (latDiv (l ^ δ / c ^ m)) (by
    rw [div_eq_mul_inv, ← zpow_neg_one, latDiv_mul, latDiv_zpow, latDiv_zpow, latDiv_zpow,
      map_add, map_zsmul, map_zsmul, map_zsmul]
    simp only [smul_eq_mul]; rw [← hδ]; ring)
  rw [← latDiv_pow] at hx
  obtain ⟨hx1, hx2⟩ := exists_of_latDiv hx
  refine ⟨(⟨x, hx1⟩, Multiplicative.ofAdd (h * m)), ?_⟩
  change valT T x * c ^ ((h : ℤ) * m) = _
  rw [hx2, mul_comm (h : ℤ), _root_.zpow_mul, zpow_natCast, ← mul_pow, div_mul_cancel, ← zpow_natCast,
    ← _root_.zpow_mul, ← zpow_natCast]
  congr 1; push_cast; rw [hδ']; ring

end

end ClassField
