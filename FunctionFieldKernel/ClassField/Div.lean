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

public import FunctionFieldKernel.ClassField.RayAbs
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.ClassNumber
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Principal
public import TauCeti.FieldTheory.FunctionField.Divisor.DisjointSupport
public import TauCeti.FieldTheory.FunctionField.Place.Filtration

/-! Divisors of a function field `K` over a finite field `F`, eventual exactness of
Riemann–Roch, and the pole of the zeta function. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ClassField

open TauCeti Filter
open scoped Topology

noncomputable section

/-- `K` is a function field over `F`. -/
class FF (F K : Type) [Field F] [Field K] [Algebra F K] : Prop where
  out : IsFunctionField F K

/-- Effective divisors as integer divisors. -/
def toDiv {ι : Type} (D : ι →₀ ℕ) : ι →₀ ℤ := D.mapRange (fun n : ℕ => (n : ℤ)) rfl

def ofDiv {ι : Type} (D : ι →₀ ℤ) : ι →₀ ℕ := D.mapRange Int.toNat rfl

@[simp] theorem toDiv_apply {ι : Type} (D : ι →₀ ℕ) (i : ι) : toDiv D i = D i := rfl
@[simp] theorem ofDiv_apply {ι : Type} (D : ι →₀ ℤ) (i : ι) : ofDiv D i = (D i).toNat := rfl

theorem toDiv_nonneg {ι : Type} (D : ι →₀ ℕ) : 0 ≤ toDiv D := fun i => Int.natCast_nonneg _

theorem toDiv_ofDiv {ι : Type} {D : ι →₀ ℤ} (h : 0 ≤ D) : toDiv (ofDiv D) = D :=
  Finsupp.ext fun i => Int.toNat_of_nonneg (h i)

@[simp] theorem ofDiv_toDiv {ι : Type} (D : ι →₀ ℕ) : ofDiv (toDiv D) = D :=
  Finsupp.ext fun i => Int.toNat_natCast _

theorem toDiv_injective {ι : Type} : Function.Injective (toDiv (ι := ι)) :=
  Function.LeftInverse.injective ofDiv_toDiv

theorem toDiv_add {ι : Type} (D E : ι →₀ ℕ) : toDiv (D + E) = toDiv D + toDiv E :=
  Finsupp.ext fun i => by simp

theorem toDiv_single {ι : Type} (i : ι) (n : ℕ) : toDiv (Finsupp.single i n) = Finsupp.single i (n : ℤ) :=
  Finsupp.mapRange_single

theorem support_toDiv {ι : Type} (D : ι →₀ ℕ) : (toDiv D).support = D.support :=
  Finsupp.support_mapRange_of_injective _ _ Nat.cast_injective

theorem toDiv_zero {ι : Type} : toDiv (0 : ι →₀ ℕ) = 0 := Finsupp.mapRange_zero

variable (F K : Type) [Field F] [Field K] [Algebra F K]

/-- Places. -/
abbrev Pl := TauCeti.Place F K
/-- Divisors. -/
abbrev Dv := TauCeti.Divisor F K

variable {F K} [FF F K]

theorem ff : IsFunctionField F K := FF.out

variable (F) in
/-- The principal divisor. -/
def pdiv (x : Kˣ) : Dv F K := Divisor.principal ff x

@[simp] theorem pdiv_apply (x : Kˣ) (v : Pl F K) : pdiv F x v = v.ord x :=
  Divisor.coeff_principal ff x v

theorem pdiv_mul (x y : Kˣ) : pdiv F (x * y) = pdiv F x + pdiv F y := Divisor.principal_mul ff x y
theorem pdiv_one : pdiv F (1 : Kˣ) = 0 := Divisor.principal_one ff
theorem pdiv_inv (x : Kˣ) : pdiv F x⁻¹ = -pdiv F x := Divisor.principal_inv ff x
theorem pdiv_div (x y : Kˣ) : pdiv F (x / y) = pdiv F x - pdiv F y := Divisor.principal_div ff x y

theorem deg_pdiv (x : Kˣ) : Divisor.degree (pdiv F x) = 0 := Divisor.degree_principal ff x

variable (F) in
/-- Principal divisors of a subgroup. -/
def pdivs (H : Subgroup Kˣ) : AddSubgroup (Dv F K) :=
  (Subgroup.toAddSubgroup' H).map (Divisor.principalHom ff)

theorem mem_pdivs {H : Subgroup Kˣ} {D : Dv F K} : D ∈ pdivs F H ↔ ∃ x ∈ H, pdiv F x = D :=
  ⟨fun ⟨x, hx, h⟩ => ⟨x.toMul, hx, h⟩, fun ⟨x, hx, h⟩ => ⟨Additive.ofMul x, hx, h⟩⟩

theorem mem_rr {D : Dv F K} {x : Kˣ} : (x : K) ∈ riemannRochSpace D ↔ 0 ≤ pdiv F x + D :=
  mem_riemannRochSpace_units_iff ff

theorem exists_mem_rr {D : Dv F K} (h : 0 < Divisor.dim D) : ∃ x : Kˣ, 0 ≤ pdiv F x + D := by
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1
    ((Divisor.one_le_dim_iff_riemannRochSpace_ne_bot ff D).1 h)
  exact ⟨Units.mk0 x hx0, mem_rr.1 hx⟩

theorem exists_pdiv_of_deg (D : Dv F K) (h : genus F K ≤ Divisor.degree D) :
    ∃ x : Kˣ, 0 ≤ pdiv F x + D :=
  exists_mem_rr (by have := Divisor.degree_add_one_sub_genus_le_dim (ff (F := F) (K := K)) D; omega)

/-- Riemann–Roch is exact in large degree, without assuming exact constants. -/
theorem exists_dim_eq : ∃ c c' : ℤ, ∀ D : Dv F K, c ≤ Divisor.degree D →
    (Divisor.dim D : ℤ) = Divisor.degree D - c' := by
  obtain ⟨B, hB⟩ := Divisor.bddAbove_range_degree_sub_dim (ff (F := F) (K := K))
  obtain ⟨_, ⟨A, rfl⟩, hA⟩ := Int.exists_greatest_of_bdd
    (P := fun n => n ∈ Set.range fun D : Dv F K => Divisor.degree D - (Divisor.dim D : ℤ))
    ⟨B, hB⟩ ⟨_, 0, rfl⟩
  refine ⟨Divisor.degree A + genus F K, Divisor.degree A - Divisor.dim A, fun D hD => ?_⟩
  obtain ⟨x, hx⟩ := exists_pdiv_of_deg (D - A) (by rw [map_sub]; omega)
  have h1 := Divisor.dim_sub_degree_le_of_riemannRochSpace_ne_bot ff (A := A) (E := D)
    ((Submodule.ne_bot_iff _).2 ⟨x, mem_rr.2 hx, x.ne_zero⟩)
  have h2 := hA _ ⟨D, rfl⟩
  dsimp only at h2 ⊢
  omega

theorem deg_toDiv (D : Pl F K →₀ ℕ) :
    Divisor.degree (toDiv D : Dv F K) = mdeg (fun v : Pl F K => v.degree) D := by
  induction D using Finsupp.induction with
  | zero => simp [toDiv_zero, mdeg]
  | single_add i n D _ _ ih =>
    rw [toDiv_add, map_add, ih, mdeg_add, mdeg_single, toDiv_single, Divisor.degree_single]
    push_cast; ring

theorem finite_layer (m : ℕ) [Finite F] :
    {D : Pl F K →₀ ℕ | mdeg (fun v : Pl F K => v.degree) D = m}.Finite :=
  ((Divisor.finite_setOf_nonneg_degree_le ff m).preimage toDiv_injective.injOn).subset
    fun D (hD : _ = m) => ⟨toDiv_nonneg D, by rw [deg_toDiv, hD]⟩

variable [Finite F]

theorem finite_rr (D : Dv F K) : Finite (riemannRochSpace D) :=
  have := finiteDimensional_riemannRochSpace ff D
  Module.finite_of_finite F

theorem card_rr (D : Dv F K) : Nat.card (riemannRochSpace D) = Nat.card F ^ Divisor.dim D :=
  have := finiteDimensional_riemannRochSpace ff D
  Module.natCard_eq_pow_finrank (K := F)

/-- A finite set of representatives of the divisor classes of degree zero. -/
theorem exists_reps : ∃ R : Finset (Dv F K), (∀ r ∈ R, Divisor.degree r = 0) ∧
    ∀ D : Dv F K, Divisor.degree D = 0 → ∃ r ∈ R, ∃ x : Kˣ, pdiv F x = D - r := by
  classical
  have hF := ff (F := F) (K := K)
  have := Divisor.finite_ker_degreeClass hF
  have := Fintype.ofFinite (Divisor.degreeClass hF).ker
  choose g hg using Divisor.degreeZeroClassHom_surjective hF
  refine ⟨Finset.univ.image fun c => (g c).1, fun r hr => ?_, fun D hD => ?_⟩
  · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hr
    exact (g c).2
  · let c := Divisor.degreeZeroClassHom hF ⟨D, hD⟩
    refine ⟨g c, Finset.mem_image_of_mem _ (Finset.mem_univ c), ?_⟩
    exact (Divisor.degreeZeroClassHom_eq_zero_iff hF (D := ⟨D, hD⟩ - g c)).1
      (by rw [map_sub, hg, sub_self])

open Classical in
/-- `(x) + D`. -/
def shift (D : Dv F K) (x : K) : Dv F K := if hx : x = 0 then 0 else pdiv F (Units.mk0 x hx) + D

theorem shift_units (D : Dv F K) (x : Kˣ) : shift D x = pdiv F x + D := by
  rw [shift, dite_eq_right x.ne_zero, Units.mk0_val]

theorem shift_of_ne (D : Dv F K) {x : K} (hx : x ≠ 0) :
    shift D x = pdiv F (Units.mk0 x hx) + D := dite_eq_right hx

open Classical in
/-- The complete linear system of `D`. -/
def lin (D : Dv F K) : Finset (Dv F K) :=
  have := finite_rr D
  have := Fintype.ofFinite (riemannRochSpace D)
  ((Finset.univ : Finset (riemannRochSpace D)).erase 0).image fun x : riemannRochSpace D => shift D (x : K)

theorem card_lin_le (D : Dv F K) : (lin D).card ≤ Nat.card (riemannRochSpace D) := by
  classical
  have := finite_rr D
  have := Fintype.ofFinite (riemannRochSpace D)
  rw [Nat.card_eq_fintype_card]
  exact Finset.card_image_le.trans (Finset.card_le_univ _)

theorem mem_lin {D E : Dv F K} : E ∈ lin D ↔ 0 ≤ E ∧ ∃ x : Kˣ, pdiv F x + D = E := by
  classical
  unfold lin
  simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : (x : K) ≠ 0 := fun h => hx (Subtype.ext h)
    rw [shift_of_ne D hx']
    exact ⟨(mem_rr (x := Units.mk0 _ hx')).1 x.2, _, rfl⟩
  · rintro ⟨hE, x, rfl⟩
    exact ⟨⟨x, mem_rr.2 hE⟩, fun h => x.ne_zero (congrArg Subtype.val h), shift_units D x⟩

theorem card_layer_le_bound : ∃ C : ℝ, ∀ m : ℕ,
    (Nat.card {D : Pl F K →₀ ℕ | mdeg (fun v : Pl F K => v.degree) D = m} : ℝ) ≤
      C * (Nat.card F : ℝ) ^ m := by
  classical
  obtain ⟨R, hR, hrep⟩ := exists_reps (F := F) (K := K)
  set f := Module.finrank F (algebraicClosure F K)
  refine ⟨R.card * (Nat.card F : ℝ) ^ f, fun m => ?_⟩
  let T := (finite_layer (F := F) (K := K) m).toFinset
  have hT : Nat.card {D : Pl F K →₀ ℕ | mdeg (fun v : Pl F K => v.degree) D = m} = T.card := by
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ (finite_layer m)]
  rw [hT]
  rcases T.eq_empty_or_nonempty with h | ⟨D₀, hD₀⟩
  · rw [h]; simp
  have hdeg : ∀ D ∈ T, Divisor.degree (toDiv D : Dv F K) = m := fun D hD => by
    rw [deg_toDiv, (Set.Finite.mem_toFinset _).1 hD]
  let S : Dv F K → Finset (Dv F K) := fun r => lin (toDiv D₀ + r)
  have hS : ∀ r ∈ R, (S r).card ≤ Nat.card F ^ (m + f) := fun r hr => by
    refine (card_lin_le _).trans ?_
    rw [card_rr]
    refine Nat.pow_le_pow_right Nat.card_pos ?_
    by_cases hb : riemannRochSpace (toDiv D₀ + r : Dv F K) = ⊥
    · rw [Divisor.dim_def, hb]; simp
    · have := Divisor.dim_le_degree_add_finrank_of_riemannRochSpace_ne_bot ff hb
      rw [map_add, hdeg D₀ hD₀, hR r hr] at this
      omega
  have hsub : T.image toDiv ⊆ R.biUnion S := by
    intro E hE
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.1 hE
    obtain ⟨r, hr, x, hx⟩ := hrep (toDiv D - toDiv D₀) (by rw [map_sub, hdeg D hD, hdeg D₀ hD₀, sub_self])
    have e : pdiv F x + (toDiv D₀ + r) = toDiv D := by rw [hx]; abel
    exact Finset.mem_biUnion.2 ⟨r, hr, mem_lin.2 ⟨toDiv_nonneg D, x, e⟩⟩
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_biUnion_le_card_mul _ _ _ hS)
  rw [Finset.card_image_of_injective _ toDiv_injective] at h1
  calc (T.card : ℝ) ≤ ((R.card * Nat.card F ^ (m + f) : ℕ) : ℝ) := by exact_mod_cast h1
    _ = _ := by push_cast; ring

variable (F K) in
/-- The zeta system of `K`. -/
def zsys : ZSys (Pl F K) where
  q := Nat.card F
  w v := v.degree
  hq := Finite.one_lt_card
  hw v := v.one_le_degree_of_isFunctionField ff
  fin m := finite_layer m
  C := (card_layer_le_bound (F := F) (K := K)).choose
  hC := (card_layer_le_bound (F := F) (K := K)).choose_spec

theorem two_le_q : 2 ≤ Nat.card F := Finite.one_lt_card

/-- The number of effective divisors in a class is at least `(|L(D)| - 1)/|L(0)|`. -/
theorem card_rr_le_card_layer (D : Dv F K) {m : ℕ} (hm : Divisor.degree D = m) :
    (Nat.card (riemannRochSpace D) : ℝ) ≤
      ((zsys F K).layer m).card * Nat.card (riemannRochSpace (0 : Dv F K)) + 1 := by
  classical
  have := finite_rr D
  have := finite_rr (0 : Dv F K)
  have := Fintype.ofFinite (riemannRochSpace D)
  let g : riemannRochSpace D → Pl F K →₀ ℕ := fun x => ofDiv (shift D x)
  let T := (Finset.univ : Finset (riemannRochSpace D)).erase 0
  have hne : ∀ x ∈ T, (x : K) ≠ 0 := fun x hx h => (Finset.mem_erase.1 hx).1 (Subtype.ext h)
  have hg : ∀ (x : riemannRochSpace D) (hx : (x : K) ≠ 0),
      toDiv (g x) = pdiv F (Units.mk0 (x : K) hx) + D := fun x hx => by
    simp only [g, shift_of_ne D hx]; exact toDiv_ofDiv ((mem_rr (x := Units.mk0 _ hx)).1 x.2)
  have h1 : T.card ≤ Nat.card (riemannRochSpace (0 : Dv F K)) * ((zsys F K).layer m).card := by
    refine Finset.card_le_mul_card_image_of_maps_to (f := g) (fun x hx => ?_) _ fun E _ => ?_
    · rw [ZSys.mem_layer]
      have h2 := congrArg (Divisor.degree (k := F) (F := K)) (hg x (hne x hx))
      rw [deg_toDiv, map_add, deg_pdiv, zero_add, hm] at h2
      exact_mod_cast h2
    · rcases (T.filter fun x => g x = E).eq_empty_or_nonempty with h | ⟨y, hy0⟩
      · rw [h]; simp
      obtain ⟨hy, rfl⟩ := Finset.mem_filter.1 hy0
      have hy' := hne y hy
      rw [← Nat.card_eq_finsetCard]
      refine Nat.card_le_card_of_injective (fun x => (⟨(x.1 : K) / y, ?_⟩ :
        riemannRochSpace (0 : Dv F K))) fun a b h => ?_
      · obtain ⟨hx, hxy⟩ := Finset.mem_filter.1 x.2
        have h3 := congrArg toDiv hxy
        rw [hg _ (hne _ hx), hg _ hy', add_left_inj] at h3
        have h4 := (mem_rr (F := F) (D := 0) (x := Units.mk0 _ (hne _ hx) / Units.mk0 _ hy')).2
          (by rw [pdiv_div (F := F), h3, sub_self, add_zero])
        simpa using h4
      · have := congrArg Subtype.val h
        exact Subtype.ext (Subtype.ext ((div_left_inj₀ hy').1 this))
  have h2 : Nat.card (riemannRochSpace D) = T.card + 1 := by
    rw [Nat.card_eq_fintype_card, Finset.card_erase_add_one (Finset.mem_univ _), Finset.card_univ]
  rw [h2, mul_comm]
  exact_mod_cast Nat.add_le_add_right h1 1

variable (F K) in
/-- The prime sum over all places is `log (1/(s-1)) + O(1)`. -/
theorem abs_zall_sub_lam : ∃ M : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ), |(zsys F K).zs Set.univ s - lam s| ≤ M := by
  obtain ⟨v⟩ := TauCeti.Place.nonempty (ff (F := F) (K := K))
  have hδ : 0 < v.degree := v.one_le_degree_of_isFunctionField ff
  set g := genus F K
  set q : ℝ := (Nat.card F : ℝ)
  have hq : 2 ≤ q := by simp only [q]; exact_mod_cast two_le_q (F := F)
  set c0 : ℝ := (Nat.card (riemannRochSpace (0 : Dv F K)) : ℝ)
  have hc0 : 0 < c0 := by simp only [c0]; rw [card_rr]; push_cast; positivity
  refine (zsys F K).abs_zs_univ_sub_lam (c := 1 / (c0 * q ^ g)) (by positivity)
    (m₀ := (g + 1) * v.degree) hδ fun j => ?_
  set n := g + 1 + j
  have e : (g + 1) * v.degree + v.degree * j = n * v.degree := by simp only [n]; ring
  rw [e]
  have hD : Divisor.degree (Finsupp.single v (n : ℤ) : Dv F K) = (n * v.degree : ℕ) := by
    rw [Divisor.degree_single]; push_cast; ring
  have h1 := card_rr_le_card_layer _ hD
  rw [card_rr] at h1
  have h2 := Divisor.degree_add_one_sub_genus_le_dim (ff (F := F) (K := K))
    (Finsupp.single v (n : ℤ) : Dv F K)
  rw [hD] at h2
  have h3 : g + 1 ≤ n * v.degree := (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ hδ)
  set d := Divisor.dim (Finsupp.single v (n : ℤ) : Dv F K)
  have hd : 2 ≤ d := by omega
  have h5 : 2 ≤ q ^ d := hq.trans (le_self_pow₀ (by linarith) (by omega))
  push_cast at h1
  change q ^ d ≤ _ * c0 + 1 at h1
  change 1 / (c0 * q ^ g) * q ^ (n * v.degree) ≤ _
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  have h6 : q ^ d ≤ 2 * (((zsys F K).layer (n * v.degree)).card * c0) := by linarith
  have h7 : q ^ (n * v.degree) * 2 ≤ q ^ d * q ^ g := by
    rw [← pow_add]
    calc q ^ (n * v.degree) * 2 ≤ q ^ (n * v.degree) * q := by gcongr
      _ = q ^ (n * v.degree + 1) := by ring
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
  have h8 : 0 < q ^ g := by positivity
  have h9 := mul_le_mul_of_nonneg_right h6 h8.le
  linarith

end

end ClassField
