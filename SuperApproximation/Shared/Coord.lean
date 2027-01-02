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

public import SuperApproximation.Escape.Height

/-!
# Integral coordinates on a rational subspace

For a subspace `V` of `ι → ℚ` we choose coordinates in which `V ∩ ℤ^ι` is `ℤ^n`.
-/

@[expose] public section

set_option linter.all false

namespace Shared

open Finset SuperApproximation Module
open Expansion (sint)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

theorem den_one_iff (x : ℚ) : x.den = 1 ↔ ∃ z : ℤ, (z : ℚ) = x :=
  ⟨fun h => ⟨x.num, (Rat.den_eq_one_iff x).1 h⟩, fun ⟨z, hz⟩ => hz ▸ Rat.den_intCast z⟩

theorem den_one_intCast (z : ℤ) : (z : ℚ).den = 1 := Rat.den_intCast z

theorem num_cast {x : ℚ} (h : x.den = 1) : (x.num : ℚ) = x := (Rat.den_eq_one_iff x).1 h

theorem sint_of_den {q₀ : ℕ} {x : ℚ} (h : x.den = 1) : x ∈ sint q₀ := ⟨0, by simp [h]⟩

/-- A common denominator for a finite family of rationals. -/
theorem exists_common_den {ι : Type*} [Fintype ι] (y : ι → ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∀ i, ((N : ℚ) * y i).den = 1 := by
  refine ⟨∏ i, (y i).den, prod_pos fun i _ => (y i).den_pos, fun i => ?_⟩
  obtain ⟨k, hk⟩ := dvd_prod_of_mem (fun i => (y i).den) (mem_univ i)
  refine (den_one_iff _).2 ⟨k * (y i).num, ?_⟩
  rw [hk]; push_cast; rw [Expansion.num_eq]; ring

theorem exists_common_pow {q₀ : ℕ} (hq : 1 ≤ q₀) {ι : Type*} [Fintype ι] (y : ι → ℚ)
    (hy : ∀ i, y i ∈ sint q₀) : ∃ K : ℕ, ∀ i, ((q₀ ^ K : ℕ) * y i : ℚ).den = 1 := by
  obtain ⟨K, B, -, h⟩ := Expansion.exists_small hq y hy
  exact ⟨K, fun i => let ⟨z, hz, _⟩ := h i; (den_one_iff _).2 ⟨z, hz⟩⟩

variable {ι : Type*} [Fintype ι]

/-- Coordinates on `V` adapted to the lattice `V ∩ ℤ^ι`. -/
structure Coord (V : Submodule ℚ (ι → ℚ)) where
  n : ℕ
  emb : QVec n →ₗ[ℚ] (ι → ℚ)
  co : (ι → ℚ) →ₗ[ℚ] QVec n
  co_emb : ∀ x, co (emb x) = x
  emb_co : ∀ y ∈ V, emb (co y) = y
  emb_mem : ∀ x, emb x ∈ V
  int : ∀ x, IntV x ↔ ∀ i, (emb x i).den = 1

/-- Casting integral vectors. -/
def castV (ι : Type*) : (ι → ℤ) →ₗ[ℤ] (ι → ℚ) where
  toFun z i := z i
  map_add' a b := by ext; simp
  map_smul' c a := by ext; simp

theorem castV_apply (z : ι → ℤ) (i : ι) : castV ι z i = z i := rfl

theorem exists_castV {y : ι → ℚ} (h : ∀ i, (y i).den = 1) : ∃ z, castV ι z = y :=
  ⟨fun i => (y i).num, funext fun i => num_cast (h i)⟩

theorem castV_inj : Function.Injective (castV ι) := fun a b h =>
  funext fun i => Int.cast_injective (α := ℚ) (congrFun h i)

theorem nonempty_coord (V : Submodule ℚ (ι → ℚ)) : Nonempty (Coord V) := by
  classical
  let L : Submodule ℤ (ι → ℤ) := (V.restrictScalars ℤ).comap (castV ι)
  let b := Module.finBasis ℤ L
  set n := finrank ℤ L
  let emb : QVec n →ₗ[ℚ] (ι → ℚ) := Fintype.linearCombination ℚ fun j => castV ι (b j)
  have hemb : ∀ z : Fin n → ℤ, emb (castV _ z) = castV ι (b.equivFun.symm z) := fun z => by
    rw [Basis.equivFun_symm_apply, Submodule.coe_sum, map_sum]
    simp only [emb, Fintype.linearCombination_apply, Submodule.coe_smul, map_smul]
    exact sum_congr rfl fun j _ => Int.cast_smul_eq_zsmul ℚ _ _
  have hmem : ∀ x, emb x ∈ V := fun x => by
    simp only [emb, Fintype.linearCombination_apply]
    exact V.sum_mem fun j _ => V.smul_mem _ (b j).2
  have hint : ∀ x, IntV x ↔ ∀ i, (emb x i).den = 1 := fun x => by
    constructor
    · intro h i
      obtain ⟨z, rfl⟩ := exists_castV h
      rw [hemb]; exact den_one_intCast _
    · intro h
      obtain ⟨N, hN, hNx⟩ := exists_common_den x
      obtain ⟨z, hz⟩ := exists_castV (y := (N : ℚ) • x) hNx
      obtain ⟨w, hw⟩ := exists_castV h
      have hwL : w ∈ L := by change castV ι w ∈ V; rw [hw]; exact hmem x
      have e : b.equivFun.symm z = (N : ℤ) • (⟨w, hwL⟩ : L) := by
        apply Subtype.ext; apply castV_inj
        rw [← hemb, hz, map_smul, Submodule.coe_smul, map_smul, hw, natCast_zsmul,
          Nat.cast_smul_eq_nsmul]
      have hz' : z = (N : ℤ) • b.equivFun ⟨w, hwL⟩ := by
        rw [← map_smul, ← e, LinearEquiv.apply_symm_apply]
      have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
      have : x = castV _ (b.equivFun ⟨w, hwL⟩) := by
        apply smul_right_injective _ hN'
        change (N : ℚ) • x = (N : ℚ) • _
        rw [← hz, hz', map_smul, natCast_zsmul, Nat.cast_smul_eq_nsmul]
      rw [this]; exact fun j => den_one_intCast _
  have hinj : LinearMap.ker emb = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨N, hN, hNx⟩ := exists_common_den x
    obtain ⟨z, hz⟩ := exists_castV (y := (N : ℚ) • x) hNx
    have e : b.equivFun.symm z = 0 := by
      apply Subtype.ext; apply castV_inj
      rw [← hemb, hz, map_smul, hx]; simp
    have : z = 0 := (LinearEquiv.map_eq_zero_iff _).1 e
    rw [this, map_zero, eq_comm, smul_eq_zero] at hz
    exact hz.resolve_left (by exact_mod_cast hN.ne')
  obtain ⟨co, hco⟩ := emb.exists_leftInverse_of_injective hinj
  refine ⟨⟨n, emb, co, fun x => LinearMap.congr_fun hco x, fun y hy => ?_, hmem, hint⟩⟩
  obtain ⟨N, hN, hNy⟩ := exists_common_den y
  obtain ⟨w, hw⟩ := exists_castV (y := (N : ℚ) • y) hNy
  have hwL : w ∈ L := by change castV ι w ∈ V; rw [hw]; exact V.smul_mem _ hy
  have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  apply smul_right_injective _ hN'
  change (N : ℚ) • emb (co y) = (N : ℚ) • y
  rw [← map_smul, ← map_smul, ← hw]
  have := hemb (b.equivFun ⟨w, hwL⟩)
  rw [LinearEquiv.symm_apply_apply] at this
  change emb _ = castV ι w at this
  rw [← this, show ∀ x, co (emb x) = x from fun x => LinearMap.congr_fun hco x]

/-- Chosen coordinates. -/
def coord (V : Submodule ℚ (ι → ℚ)) : Coord V := (nonempty_coord V).some

namespace Coord

variable {V : Submodule ℚ (ι → ℚ)} (C : Coord V)

theorem emb_eq_sum (x : QVec C.n) : C.emb x = ∑ j, x j • C.emb (Pi.single j 1) := by
  conv_lhs => rw [pi_eq_sum_univ' x]
  simp [map_sum]

theorem int_single (j : Fin C.n) (i : ι) : (C.emb (Pi.single j 1) i).den = 1 :=
  (C.int _).1 (fun k => by rw [Pi.single_apply]; split_ifs <;> simp) i

theorem co_sint {q₀ : ℕ} (hq : 1 ≤ q₀) {y : ι → ℚ} (hy : y ∈ V) (hs : ∀ i, y i ∈ sint q₀)
    (j : Fin C.n) : C.co y j ∈ sint q₀ := by
  obtain ⟨K, hK⟩ := exists_common_pow hq y hs
  have h : IntV (C.co ((q₀ ^ K : ℕ) • y)) := (C.int _).2 (by
    rw [C.emb_co _ (V.smul_of_tower_mem _ hy)]; intro i; simpa using hK i)
  refine Expansion.inSInt_of_dvd (n := (C.co ((q₀ ^ K : ℕ) • y) j).num) ⟨K, dvd_rfl⟩
    (by positivity) ?_
  rw [num_cast (h j), map_nsmul]; simp [mul_comm]

theorem emb_sint {q₀ : ℕ} {x : QVec C.n} (hx : ∀ j, x j ∈ sint q₀) (i : ι) :
    C.emb x i ∈ sint q₀ := by
  rw [C.emb_eq_sum, Finset.sum_apply]
  exact (sint q₀).sum_mem fun j _ =>
    (sint q₀).mul_mem (hx j) (sint_of_den (C.int_single j i))

/-- The integral coordinates of a linear form that is integral on the lattice. -/
def form (l : (ι → ℚ) →ₗ[ℚ] ℚ) : Fin C.n → ℤ := fun j => (l (C.emb (Pi.single j 1))).num

theorem form_spec {l : (ι → ℚ) →ₗ[ℚ] ℚ} (hl : ∀ y ∈ V, (∀ i, (y i).den = 1) → (l y).den = 1)
    {y : ι → ℚ} (hy : y ∈ V) : l y = (fun j => (C.form l j : ℚ)) ⬝ᵥ C.co y := by
  conv_lhs => rw [← C.emb_co y hy, C.emb_eq_sum]
  simp only [map_sum, map_smul, smul_eq_mul, dotProduct, form]
  exact sum_congr rfl fun j _ => by rw [num_cast (hl _ (C.emb_mem _) (C.int_single j)), mul_comm]

theorem form_prim {l : (ι → ℚ) →ₗ[ℚ] ℚ} (hl : ∀ y ∈ V, (∀ i, (y i).den = 1) → (l y).den = 1)
    {p : ℕ} (h : ∃ y ∈ V, (∀ i, (y i).den = 1) ∧ ¬ (p : ℤ) ∣ (l y).num) :
    ∃ j, ¬ (p : ℤ) ∣ C.form l j := by
  obtain ⟨y, hy, hi, hp⟩ := h
  by_contra hc
  push Not at hc
  have hx : IntV (C.co y) := (C.int _).2 (by rwa [C.emb_co y hy])
  apply hp
  have : l y = ((∑ j, C.form l j * (C.co y j).num : ℤ) : ℚ) := by
    rw [C.form_spec hl hy, dotProduct]; push_cast
    exact sum_congr rfl fun j _ => by rw [num_cast (hx j)]
  rw [this, Rat.num_intCast]
  exact dvd_sum fun j _ => (hc j).mul_right _

end Coord

end

end Shared
