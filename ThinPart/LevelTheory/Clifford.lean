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

public import ThinPart.LevelTheory.ProdChar

@[expose] public section

set_option linter.all false

/-!
# Clifford theory for an abelian normal subgroup

An abelian normal subgroup of `G` is given by an injective homomorphism `φ : A →* G` from a
finite commutative group and a compatible conjugation action `act` of `G` on `A`.
-/

namespace LevelTheory

open Finset

noncomputable section

section Linear

variable {A : Type*} [CommGroup A] [Fintype A]

theorem chi_mul_of_comm (j : Irr A) (a b : A) : chi j (a * b) = chi j a * chi j b := by
  have h1 : Module.finrank ℂ (Fin (deg j) → ℂ) = 1 := by simp [deg_eq_one_of_comm j]
  have key : ∀ f : Module.End ℂ (Fin (deg j) → ℂ), f = LinearMap.trace ℂ _ f • 1 := by
    intro f
    obtain ⟨c, rfl, -⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one h1 f
    simp [h1, Module.End.one_eq_id]
  rw [← character_rep]
  simp only [Representation.character, map_mul]
  conv_lhs => rw [key (rep j a), key (rep j b)]
  simp [h1, mul_comm]

/-- An irreducible character of a commutative group as a homomorphism. -/
def linChar (j : Irr A) : A →* ℂ where
  toFun := chi j
  map_one' := by simp [deg_eq_one_of_comm j]
  map_mul' := chi_mul_of_comm j

@[simp] theorem linChar_apply (j : Irr A) (a : A) : linChar j a = chi j a := rfl

theorem chi_one_of_comm (j : Irr A) : chi j 1 = 1 := map_one (linChar j)

theorem norm_chi_of_comm (j : Irr A) (a : A) : ‖chi j a‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one (n := Fintype.card A)
    (by rw [← linChar_apply, ← map_pow, pow_card_eq_one, map_one]) Fintype.card_ne_zero

theorem sum_chi_of_comm (j : Irr A) :
    ∑ a, chi j a = Nat.card A * ind (j = triv A) := by
  have h := ip_chi j (triv A)
  simp only [ip, chi_triv, mul_one] at h
  have hA : (Nat.card A : ℂ) ≠ 0 := card_ne_zero'
  rw [inv_mul_eq_iff_eq_mul₀ hA] at h
  rw [h]; unfold ind; congr

theorem sum_all_chi_of_comm (a : A) : ∑ j : Irr A, chi j a = Nat.card A * ind (a = 1) := by
  simpa [deg_eq_one_of_comm] using sum_deg_mul_chi a

/-- Characters separate points. -/
theorem exists_chi_ne_one {a : A} (ha : a ≠ 1) : ∃ j : Irr A, chi j a ≠ 1 := by
  by_contra h
  push Not at h
  have h1 := sum_all_chi_of_comm a
  have h2 := sum_all_chi_of_comm (1 : A)
  rw [ind_neg ha] at h1
  rw [ind_pos rfl] at h2
  simp only [h, chi_one_of_comm] at h1 h2
  rw [h1] at h2
  exact card_ne_zero' (G := A) (by simpa using h2.symm)

end Linear

variable {G : Type*} [Group G] {A : Type*} [CommGroup A] [Fintype A]

/-- An abelian normal subgroup of `G`. -/
structure AbNormal (G A : Type*) [Group G] [CommGroup A] where
  φ : A →* G
  inj : Function.Injective φ
  act : G →* MulAut A
  compat : ∀ g a, φ (act g a) = g * φ a * g⁻¹

namespace AbNormal

variable (N : AbNormal G A)

/-- The conjugate character `a ↦ chi j (act g a)`. -/
def conj (g : G) (j : Irr A) : Irr A := irrEquiv (N.act g) j

theorem chi_conj' (g : G) (j : Irr A) (a : A) : chi (N.conj g j) a = chi j (N.act g a) :=
  chi_irrEquiv _ _ _

theorem conj_mul (g h : G) (j : Irr A) : N.conj (g * h) j = N.conj h (N.conj g j) :=
  chi_injective (funext fun a => by simp [chi_conj'])

theorem conj_one (j : Irr A) : N.conj 1 j = j := chi_injective (funext fun a => by simp [chi_conj'])

/-- Stabilizer of a character. -/
def stab (j : Irr A) : Subgroup G where
  carrier := {g | N.conj g j = j}
  mul_mem' {g h} hg hh := by
    simp only [Set.mem_ofPred_eq] at *; rw [conj_mul, hg, hh]
  one_mem' := N.conj_one j
  inv_mem' {g} hg := by
    simp only [Set.mem_ofPred_eq] at *
    conv_lhs => rw [← hg]
    rw [← conj_mul, mul_inv_cancel, conj_one]

theorem mem_stab {j : Irr A} {g : G} : g ∈ N.stab j ↔ ∀ a, chi j (N.act g a) = chi j a := by
  change N.conj g j = j ↔ _
  rw [← chi_injective.eq_iff, funext_iff]
  simp [chi_conj']

variable [Fintype G]

theorem mult_conj (i : Irr G) (g : G) (j : Irr A) : mult N.φ i (N.conj g j) = mult N.φ i j := by
  have : (mult N.φ i (N.conj g j) : ℂ) = mult N.φ i j := by
    rw [← ip_comp, ← ip_comp]
    unfold ip; congr 1
    refine Fintype.sum_equiv (N.act g).toEquiv _ _ fun a => ?_
    simp only [chi_conj', MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, map_inv, N.compat,
      chi_conj]
  exact_mod_cast this

theorem induce_apply (f : A → ℂ) (a : A) :
    induce N.φ f (N.φ a) = (Nat.card A : ℂ)⁻¹ * ∑ u : G, f (N.act u a) := by
  simp only [induce, conjSum, ← N.compat, ext0_apply N.inj]

/-- Two constituents of the restriction of one irreducible character are conjugate. -/
theorem exists_conj_of_mult {i : Irr G} {j k : Irr A} (hj : mult N.φ i j ≠ 0)
    (hk : mult N.φ i k ≠ 0) : ∃ g, N.conj g k = j := by
  by_contra hno
  push Not at hno
  have lin : ∀ {κ : Type} (c : κ → ℂ) (f : κ → A → ℂ) [Fintype κ],
      ip (fun a => ∑ x, c x * f x a) (chi j) = ∑ x, c x * ip (f x) (chi j) := by
    intro κ c f _
    simp only [ip, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have h1 : ip (fun a => induce N.φ (chi k) (N.φ a)) (chi j) =
      ∑ i' : Irr G, (mult N.φ i' k : ℂ) * mult N.φ i' j := by
    simp only [induce_chi]
    rw [lin]
    simp only [ip_comp]
  have h2 : ip (fun a => induce N.φ (chi k) (N.φ a)) (chi j) =
      ∑ u : G, (Nat.card A : ℂ)⁻¹ * ip (chi (N.conj u k)) (chi j) := by
    have : (fun a => induce N.φ (chi k) (N.φ a)) =
        fun a => ∑ u : G, (Nat.card A : ℂ)⁻¹ * chi (N.conj u k) a := by
      funext a; simp only [induce_apply, chi_conj', mul_sum]
    rw [this]
    simp only [ip, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp only [ip_chi, hno, ite_false, sum_const_zero, mul_zero] at h2
  rw [h2] at h1
  have h3 : ∑ i' : Irr G, mult N.φ i' k * mult N.φ i' j = 0 := by exact_mod_cast h1.symm
  have := (sum_eq_zero_iff.1 h3) i (mem_univ i)
  exact mul_ne_zero hk hj this

theorem deg_eq_sum (i : Irr G) : deg i = ∑ j, mult N.φ i j := by
  simpa [deg_eq_one_of_comm] using deg_eq_sum_mult N.φ i

theorem exists_mult_ne_zero (i : Irr G) : ∃ j, mult N.φ i j ≠ 0 := by
  by_contra h
  push Not at h
  have := N.deg_eq_sum i
  simp only [h, sum_const_zero] at this
  exact (deg_pos i).ne' this

/-- If a constituent is trivial on a `G`-stable set, so is the whole character. -/
theorem chi_eq_deg_of_mult {i : Irr G} {j : Irr A} (hj : mult N.φ i j ≠ 0) {a : A}
    (ha : ∀ g, chi j (N.act g a) = 1) : chi i (N.φ a) = deg i := by
  rw [chi_comp, N.deg_eq_sum i]
  push_cast
  refine sum_congr rfl fun k _ => ?_
  by_cases hk : mult N.φ i k = 0
  · simp [hk]
  obtain ⟨g, rfl⟩ := N.exists_conj_of_mult hk hj
  rw [chi_conj', ha, mul_one]

theorem chi_eq_one_of_mult {i : Irr G} {j : Irr A} (hj : mult N.φ i j ≠ 0) {a : A}
    (ha : chi i (N.φ a) = deg i) : chi j a = 1 := by
  have hre : ∑ k, (mult N.φ i k : ℝ) * (1 - (chi k a).re) = 0 := by
    have := chi_comp N.φ i a
    rw [ha, N.deg_eq_sum i] at this
    have h' := congrArg Complex.re this
    simp only [Complex.natCast_re, Complex.re_sum, Nat.cast_sum] at h'
    simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero] at h'
    simp only [mul_sub, mul_one, sum_sub_distrib, h', sub_self]
  have hle : ∀ k, (chi k a).re ≤ 1 := fun k => (Complex.re_le_norm _).trans (norm_chi_of_comm k a).le
  have := (sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (by positivity)
    (sub_nonneg.2 (hle k))).1 hre j (mem_univ j)
  have h1 : (chi j a).re = 1 := by
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (by exact_mod_cast h) hj
    · linarith
  have h2 := Complex.normSq_eq_norm_sq (chi j a)
  rw [norm_chi_of_comm, Complex.normSq_apply, h1] at h2
  exact Complex.ext h1 (by simp; nlinarith)

/-- The index of the stabilizer of a constituent is at most the degree. -/
theorem index_stab_le {i : Irr G} {j : Irr A} (hj : mult N.φ i j ≠ 0) :
    (N.stab j).index ≤ deg i := by
  classical
  have := Fintype.ofFinite (G ⧸ N.stab j)
  let f : G ⧸ N.stab j → Irr A := fun q => N.conj q.out⁻¹ j
  have hf : Function.Injective f := by
    intro q r hqr
    rw [← q.out_eq, ← r.out_eq, QuotientGroup.eq]
    change N.conj _ j = j
    rw [conj_mul]
    change N.conj q.out⁻¹ j = N.conj r.out⁻¹ j at hqr
    rw [hqr, ← conj_mul, inv_mul_cancel, conj_one]
  rw [N.deg_eq_sum i, Subgroup.index, Nat.card_eq_fintype_card]
  calc Fintype.card (G ⧸ N.stab j) = ∑ _q : G ⧸ N.stab j, 1 := by simp
    _ ≤ ∑ q, mult N.φ i (f q) := sum_le_sum fun q _ => by
        simp only [f, mult_conj]; omega
    _ = ∑ k ∈ univ.image f, mult N.φ i k := (sum_image fun _ _ _ _ h => hf h).symm
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

/-- A family of elements in distinct cosets of the stabilizer bounds the degree from below. -/
theorem card_le_deg {i : Irr G} {j : Irr A} (hj : mult N.φ i j ≠ 0) {κ : Type*} [Fintype κ]
    (h : κ → G) (hh : ∀ c d, c ≠ d → (h d)⁻¹ * h c ∉ N.stab j) : Fintype.card κ ≤ deg i := by
  refine le_trans ?_ (N.index_stab_le hj)
  rw [Subgroup.index, ← Nat.card_eq_fintype_card]
  refine Nat.card_le_card_of_injective (fun c => (h c : G ⧸ N.stab j)) fun c d e => ?_
  by_contra hne
  exact hh c d hne (QuotientGroup.eq.1 e.symm)

end AbNormal

end

end LevelTheory
