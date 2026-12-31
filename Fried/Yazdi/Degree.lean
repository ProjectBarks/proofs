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

public import Fried.Algebra

/-! The cubic `h(y) = (y - c)((y - a)^2 + b^2) - 1` of Yazdi, the reciprocal sextic
`x^3 h(x + 1/x)`, and the proof that the latter is irreducible when `h(2) h(-2)` is not a
square. -/

@[expose] public section

namespace Fried.Yazdi

open Polynomial IntermediateField Module

/-- Yazdi's cubic, made monic. -/
def cub {R : Type*} [CommRing R] (a b c : ℤ) (y : R) : R := (y - c) * ((y - a) ^ 2 + b ^ 2) - 1

/-- The sextic `x^3 h(x + 1/x)`. -/
def sext {R : Type*} [CommRing R] (a b c : ℤ) (x : R) : R :=
  (x ^ 2 + 1 - c * x) * ((x ^ 2 + 1 - a * x) ^ 2 + b ^ 2 * x ^ 2) - x ^ 3

lemma sext_eq {R : Type*} [Field R] (a b c : ℤ) {x : R} (hx : x ≠ 0) :
    sext a b c x = x ^ 3 * cub a b c (x + x⁻¹) := by
  unfold sext cub; field_simp

lemma ne_zero_of_sext {R : Type*} [Field R] {a b c : ℤ} {x : R} (h : sext a b c x = 0) :
    x ≠ 0 := by
  rintro rfl; simp [sext] at h

lemma cub_of_sext {R : Type*} [Field R] {a b c : ℤ} {x : R} (h : sext a b c x = 0) :
    cub a b c (x + x⁻¹) = 0 := by
  have hx := ne_zero_of_sext h
  rw [sext_eq _ _ _ hx] at h
  exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hx)

lemma sext_of_cub {R : Type*} [Field R] {a b c : ℤ} {x : R} (hx : x ≠ 0)
    (h : cub a b c (x + x⁻¹) = 0) : sext a b c x = 0 := by
  rw [sext_eq _ _ _ hx, h, mul_zero]

variable (a b c : ℤ)

noncomputable def cubP : ℤ[X] := cub a b c X

noncomputable def sextP : ℤ[X] := sext a b c X

lemma aeval_cubP {R : Type*} [CommRing R] (y : R) : aeval y (cubP a b c) = cub a b c y := by
  simp [cubP, cub]

lemma aeval_sextP {R : Type*} [CommRing R] (y : R) : aeval y (sextP a b c) = sext a b c y := by
  simp [sextP, sext]

lemma eval_cubP (y : ℤ) : (cubP a b c).eval y = cub a b c y := by simp [cubP, cub]

lemma cubP_eq : cubP a b c =
    X ^ 3 + (C (-(2 * a + c)) * X ^ 2 + C (2 * a * c + a ^ 2 + b ^ 2) * X
      + C (-(c * (a ^ 2 + b ^ 2) + 1))) := by
  simp only [cubP, cub, Int.cast_id, ← C_eq_intCast, map_add, map_neg, map_mul, map_pow, map_one, map_ofNat]; ring

lemma sextP_eq : sextP a b c =
    X ^ 6 + (C (-(2 * a + c)) * X ^ 5 + C (2 * a * c + a ^ 2 + b ^ 2 + 3) * X ^ 4
      + C (-(c * (a ^ 2 + b ^ 2) + 1 + 2 * (2 * a + c))) * X ^ 3
      + C (2 * a * c + a ^ 2 + b ^ 2 + 3) * X ^ 2 + C (-(2 * a + c)) * X + 1) := by
  simp only [sextP, sext, Int.cast_id, ← C_eq_intCast, map_add, map_neg, map_mul, map_pow, map_one, map_ofNat]; ring

lemma monic_add {k : ℕ} {q : ℤ[X]} (hq : q.degree < k) :
    (X ^ k + q).Monic ∧ (X ^ k + q).natDegree = k := by
  have hd : q.degree < (X ^ k : ℤ[X]).degree := by rwa [degree_X_pow]
  exact ⟨(monic_X_pow k).add_of_left hd, by rw [natDegree_add_eq_left_of_degree_lt hd,
    natDegree_X_pow]⟩

lemma cubP_monic : (cubP a b c).Monic ∧ (cubP a b c).natDegree = 3 := by
  rw [cubP_eq]; exact monic_add (by compute_degree!)

lemma sextP_monic : (sextP a b c).Monic ∧ (sextP a b c).natDegree = 6 := by
  rw [sextP_eq]; exact monic_add (by compute_degree!)

variable {a b c}

lemma isIntegral_of_sext {x : ℝ} (h : sext a b c x = 0) : IsIntegral ℤ x :=
  ⟨sextP a b c, (sextP_monic a b c).1, by rw [← aeval_def, aeval_sextP, h]⟩

/-- The minimal polynomial of a real root of `h` when `h` has no integer root. -/
lemma minpoly_cub {w : ℝ} (hw : cub a b c w = 0) (hint : ∀ m : ℤ, cub a b c m ≠ 0) :
    minpoly ℚ w = (cubP a b c).map (algebraMap ℤ ℚ) := by
  obtain ⟨hm, hd⟩ := cubP_monic a b c
  have hirr : Irreducible (cubP a b c) := by
    rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
    refine Multiset.eq_zero_of_forall_notMem fun m hm' => hint m ?_
    rw [← eval_cubP]; exact (mem_roots hm.ne_zero).1 hm'
  refine (minpoly.eq_of_irreducible_of_monic
    ((hm.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).1 hirr) ?_ (hm.map _)).symm
  rw [aeval_map_algebraMap, aeval_cubP, hw]

/-- The norm of `t - w` from `ℚ(w)` is the value at `t` of the minimal polynomial. -/
lemma norm_sub_gen {w : ℝ} (hw : IsIntegral ℚ w) (t : ℚ) :
    Algebra.norm ℚ (algebraMap ℚ ℚ⟮w⟯ t - AdjoinSimple.gen ℚ w) = (minpoly ℚ w).eval t := by
  have := adjoin.finiteDimensional hw
  rw [Algebra.norm_apply, map_sub, AlgHom.commutes, ← LinearMap.eval_charpoly,
    ← LinearMap.charpoly_toMatrix _ (adjoin.powerBasis hw).basis]
  have := charpoly_leftMulMatrix (adjoin.powerBasis hw)
  rw [IntermediateField.minpoly_eq] at this
  exact congrArg (eval t) this

/-- If `h(2) h(-2)` is not a square, the sextic is the minimal polynomial of its roots. -/
lemma minpoly_sext {α : ℝ} (hα : sext a b c α = 0) (hint : ∀ m : ℤ, cub a b c m ≠ 0)
    (hsq : ¬ IsSquare (cub a b c 2 * cub a b c (-2))) :
    minpoly ℚ α = (sextP a b c).map (algebraMap ℤ ℚ) := by
  have hα0 := ne_zero_of_sext hα
  have hiα : IsIntegral ℚ α := (isIntegral_of_sext hα).tower_top
  set w := α + α⁻¹ with hwdef
  have hmin := minpoly_cub (cub_of_sext hα) hint
  obtain ⟨hm, hd⟩ := cubP_monic a b c
  obtain ⟨hm6, hd6⟩ := sextP_monic a b c
  have hF : aeval α ((sextP a b c).map (algebraMap ℤ ℚ)) = 0 := by
    rw [aeval_map_algebraMap, aeval_sextP, hα]
  have hd3 : (minpoly ℚ w).natDegree = 3 := by rw [hmin, hm.natDegree_map, hd]
  have hiw : IsIntegral ℚ w := minpoly.ne_zero_iff.1 (by rw [hmin]; exact (hm.map _).ne_zero)
  have := adjoin.finiteDimensional hiw
  have := adjoin.finiteDimensional hiα
  have hle : ℚ⟮w⟯ ≤ ℚ⟮α⟯ := adjoin_simple_le_iff.2
    (add_mem (mem_adjoin_simple_self ℚ α) (inv_mem (mem_adjoin_simple_self ℚ α)))
  have hF6 : ((sextP a b c).map (algebraMap ℤ ℚ)).natDegree = 6 := by
    rw [hm6.natDegree_map, hd6]
  have hdle : (minpoly ℚ α).natDegree ≤ 6 :=
    ((minpoly.monic hiα).natDegree_le_of_dvd (hm6.map _).ne_zero (minpoly.dvd ℚ α hF)).trans hF6.le
  have hdvd : 3 ∣ (minpoly ℚ α).natDegree := by
    have := finrank_dvd_of_le_right hle
    rwa [adjoin.finrank hiw, adjoin.finrank hiα, hd3] at this
  have hpos := minpoly.natDegree_pos hiα
  suffices h6 : 6 ≤ (minpoly ℚ α).natDegree from
    (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hiα) (hm6.map _)
      (minpoly.dvd ℚ α hF) (hF6.le.trans h6)).symm
  by_contra hlt
  have h3 : (minpoly ℚ α).natDegree ≤ 3 := by
    generalize (minpoly ℚ α).natDegree = d at *
    omega
  have heq : ℚ⟮w⟯ = ℚ⟮α⟯ := eq_of_le_of_finrank_le hle (by
    rw [adjoin.finrank hiw, adjoin.finrank hiα, hd3]; exact h3)
  have hmem : α ∈ ℚ⟮w⟯ := by rw [heq]; exact mem_adjoin_simple_self ℚ α
  let x : ℚ⟮w⟯ := ⟨α, hmem⟩
  let g : ℚ⟮w⟯ := AdjoinSimple.gen ℚ w
  have hrel : (x - x⁻¹) ^ 2 =
      (algebraMap ℚ ℚ⟮w⟯ 2 - g) * (algebraMap ℚ ℚ⟮w⟯ (-2) - g) := by
    apply (algebraMap ℚ⟮w⟯ ℝ).injective
    simp only [map_pow, map_sub, map_mul, map_inv₀, map_neg, map_ofNat]
    change (α - α⁻¹) ^ 2 = (2 - (α + α⁻¹)) * (-2 - (α + α⁻¹))
    field_simp; ring
  have hn := congrArg (Algebra.norm ℚ) hrel
  rw [map_pow, map_mul, norm_sub_gen hiw, norm_sub_gen hiw, hmin] at hn
  have hev : ∀ t : ℤ, ((cubP a b c).map (algebraMap ℤ ℚ)).eval (t : ℚ) = (cub a b c t : ℤ) := by
    intro t; rw [← eval_cubP, eval_map]; exact eval₂_at_apply _ t
  have e1 := hev 2
  have e2 := hev (-2)
  push_cast at e1 e2
  rw [e1, e2, ← Int.cast_mul] at hn
  exact hsq (Rat.isSquare_intCast_iff.1 ⟨_, by rw [← hn, sq]⟩)

end Fried.Yazdi
