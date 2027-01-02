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

import all TauCeti.RepresentationTheory.CharacterTable.ClassFunction
public import Mathlib
public import TauCeti.RepresentationTheory.CharacterTable.Multiplicity
public import TauCeti.RepresentationTheory.CharacterTable.VirtualCharacter
public import TauCeti.RepresentationTheory.CharacterTable.Values
public import TauCeti.RepresentationTheory.CharacterTable.Kernel

@[expose] public section

set_option linter.all false

/-!
# Complex characters of finite groups

A thin interface over the character table of TauCeti, and the expansion of the averaged
indicator of a subgroup used in Proposition 6.4.
-/

namespace LevelTheory

open Finset TauCeti

noncomputable section

instance invCard {G : Type*} [Group G] [Finite G] : Invertible (Nat.card G : ℂ) :=
  invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

/-- Index set of the irreducible complex characters of `G`. -/
abbrev Irr (G : Type*) [Group G] : Type := Fin (Nat.card (ConjClasses G))

variable {G : Type*} [Group G] [Fintype G]

/-- The irreducible character with index `i`. -/
def chi (i : Irr G) : G → ℂ := irreducibleCharacter ℂ i

/-- Its degree. -/
def deg (i : Irr G) : ℕ := characterDegree ℂ i

/-- A representation affording `chi i`. -/
def rep (i : Irr G) : Representation ℂ G (Fin (deg i) → ℂ) := irreducibleRepresentation ℂ i

instance (i : Irr G) : (rep i).IsIrreducible :=
  inferInstanceAs (irreducibleRepresentation ℂ i).IsIrreducible

@[simp] theorem character_rep (i : Irr G) : (rep i).character = chi i :=
  character_irreducibleRepresentation ℂ i

@[simp] theorem chi_one (i : Irr G) : chi i 1 = deg i := irreducibleCharacter_one ℂ i

theorem deg_pos (i : Irr G) : 0 < deg i := characterDegree_pos ℂ i

theorem one_le_deg (i : Irr G) : (1 : ℝ) ≤ deg i := by exact_mod_cast deg_pos i

theorem chi_inv (i : Irr G) (g : G) : chi i g⁻¹ = starRingEnd ℂ (chi i g) := by
  rw [← character_rep, Representation.conj_char]

theorem chi_conj (i : Irr G) (g h : G) : chi i (h * g * h⁻¹) = chi i g := by
  rw [← character_rep, Representation.char_conj]

theorem norm_chi_le (i : Irr G) (g : G) : ‖chi i g‖ ≤ deg i := by
  rw [← character_rep]
  simpa using (rep i).norm_char_le_finrank (orderOf_pos g).ne' (pow_orderOf_eq_one g)

/-- Normalized inner product on `G → ℂ`. -/
def ip (f h : G → ℂ) : ℂ := (Nat.card G : ℂ)⁻¹ * ∑ g, f g * h g⁻¹

theorem ip_chi (i j : Irr G) : ip (chi i) (chi j) = if i = j then 1 else 0 := by
  simpa [ip, chi] using card_inv_mul_sum_characterTable_mul_characterTable_inv (k := ℂ) i j

theorem ip_expand (c : Irr G → ℂ) (j : Irr G) : ip (fun g => ∑ i, c i * chi i g) (chi j) = c j := by
  have : ip (fun g => ∑ i, c i * chi i g) (chi j) = ∑ i, c i * ip (chi i) (chi j) := by
    simp only [ip, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun g _ => by ring
  simp [this, ip_chi]

theorem ip_self_expand (c d : Irr G → ℂ) :
    ip (fun g => ∑ i, c i * chi i g) (fun g => ∑ i, d i * chi i g) = ∑ i, c i * d i := by
  have : ip (fun g => ∑ i, c i * chi i g) (fun g => ∑ i, d i * chi i g) =
      ∑ j, d j * ip (fun g => ∑ i, c i * chi i g) (chi j) := by
    simp only [ip, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun g _ => by ring
  simp only [this, ip_expand, mul_comm]

/-- Expansion of a class function. -/
theorem expand {f : G → ℂ} (hf : ∀ g h, f (h * g * h⁻¹) = f g) (g : G) :
    f g = ∑ i, ip (chi i) f * chi i g := by
  have := ClassFunction.apply_eq_sum_characterPairing_mul_character
    (irreducibleRepresentation ℂ) (pairwise_isEmpty_equiv_irreducibleRepresentation ℂ)
    (by simp) (⟨f, hf⟩ : ClassFunction ℂ G) g
  simpa [ip, chi, ClassFunction.characterPairing_apply] using this

theorem ip_comm (f h : G → ℂ) : ip f h = ip h f := by
  unfold ip; congr 1
  exact Fintype.sum_equiv (Equiv.inv G) _ _ fun g => by simp [mul_comm]

/-- Every character is a nonnegative integer combination of irreducible ones. -/
theorem exists_expand_char {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) : ∃ m : Irr G → ℕ, ∀ g, ρ.character g = ∑ i, (m i : ℂ) * chi i g :=
  ⟨ρ.intrinsicMultiplicity, fun g => by
    simp [ρ.character_eq_sum_intrinsicMultiplicity_nsmul, chi]⟩

theorem exists_expand_virtual {f : G → ℂ} (hf : f ∈ virtualCharacters ℂ G) :
    ∃ c : Irr G → ℤ, ∀ g, f g = ∑ i, (c i : ℂ) * chi i g := by
  obtain ⟨c, rfl⟩ := mem_virtualCharacters_iff.1 hf
  exact ⟨c, fun g => by simp [chi]⟩

theorem ip_self_eq {f : G → ℂ} (hf : ∀ g, f g⁻¹ = starRingEnd ℂ (f g)) :
    ip f f = (((Nat.card G : ℝ)⁻¹ * ∑ g, ‖f g‖ ^ 2 : ℝ) : ℂ) := by
  simp [ip, hf, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem sum_normSq_chi (i : Irr G) : (Nat.card G : ℝ)⁻¹ * ∑ g, ‖chi i g‖ ^ 2 = 1 := by
  have := ip_chi i i
  rw [ip_self_eq (chi_inv i), ite_eq_left rfl] at this
  exact_mod_cast this

theorem sum_deg_sq : ∑ i : Irr G, deg i ^ 2 = Nat.card G := sum_characterDegree_sq_eq_card ℂ

open scoped Classical in
/-- `1` if `P` holds and `0` otherwise. -/
def ind (P : Prop) : ℂ := if P then 1 else 0

theorem ind_pos {P : Prop} (h : P) : ind P = 1 := by simp [ind, h]

theorem ind_neg {P : Prop} (h : ¬P) : ind P = 0 := by simp [ind, h]

theorem ind_congr {P Q : Prop} (h : P ↔ Q) : ind P = ind Q := by rw [propext h]

theorem sum_ind_eq {α : Type*} [Fintype α] (a : α) : ∑ x, ind (x = a) = 1 := by
  classical simp [ind]

theorem sum_mul_ind_eq {α : Type*} [Fintype α] (f : α → ℂ) (a : α) :
    ∑ x, f x * ind (x = a) = f a := by
  classical simp [ind]

theorem card_ne_zero' : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'

/-- Sum of `f` over the conjugates of `g`. -/
def conjSum (f : G → ℂ) (g : G) : ℂ := ∑ u : G, f (u * g * u⁻¹)

theorem conjSum_conj (f : G → ℂ) (x y : G) : conjSum f (y * x * y⁻¹) = conjSum f x :=
  Fintype.sum_equiv (Equiv.mulRight y) _ _ fun u => by simp [mul_assoc]

theorem sum_chi_mul_conj (i : Irr G) (f : G → ℂ) (u : G) :
    ∑ x : G, chi i x * f (u * x⁻¹ * u⁻¹) = ∑ x : G, chi i x * f x⁻¹ :=
  Fintype.sum_equiv (MulAut.conj u).toEquiv _ _ fun x => by
    simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, MulAut.conj_apply, chi_conj]
    congr 2; group

theorem ip_conjSum (i : Irr G) (f : G → ℂ) : ip (chi i) (conjSum f) = ∑ x : G, chi i x * f x⁻¹ := by
  have hG : (Nat.card G : ℂ) ≠ 0 := card_ne_zero'
  have : ∑ x : G, chi i x * conjSum f x⁻¹ = ∑ u : G, ∑ x : G, chi i x * f (u * x⁻¹ * u⁻¹) := by
    simp only [conjSum, mul_sum]; exact sum_comm
  rw [ip, this]
  simp only [sum_chi_mul_conj, sum_const, card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  field_simp

/-- Expansion of a sum over conjugates. -/
theorem conjSum_eq (f : G → ℂ) (g : G) :
    conjSum f g = ∑ i : Irr G, (∑ x : G, chi i x * f x⁻¹) * chi i g := by
  rw [expand (conjSum_conj f) g]
  simp only [ip_conjSum]

/-- Second orthogonality: `∑ i, chi i g * chi i h⁻¹` counts the `u` with `u * g * u⁻¹ = h`. -/
theorem sum_chi_mul_chi_inv (g h : G) :
    ∑ i : Irr G, chi i g * chi i h⁻¹ = ∑ u : G, ind (u * g * u⁻¹ = h) := by
  have := conjSum_eq (fun x => ind (x = h)) g
  simp only [inv_eq_iff_eq_inv, sum_mul_ind_eq] at this
  rw [show (∑ u : G, ind (u * g * u⁻¹ = h)) = conjSum (fun x => ind (x = h)) g from rfl, this]
  exact sum_congr rfl fun i _ => mul_comm _ _

/-- The regular character. -/
theorem sum_deg_mul_chi (g : G) :
    ∑ i : Irr G, (deg i : ℂ) * chi i g = Nat.card G * ind (g = 1) := by
  have := sum_chi_mul_chi_inv g 1
  simp only [inv_one, chi_one, mul_inv_eq_one, mul_eq_left, sum_const, card_univ,
    nsmul_eq_mul, ← Nat.card_eq_fintype_card] at this
  rw [← this]
  exact sum_congr rfl fun i _ => mul_comm _ _

/-- The trivial character. -/
def triv (G : Type*) [Group G] [Fintype G] : Irr G :=
  (exists_irreducibleCharacter_eq_one ℂ G).choose

@[simp] theorem chi_triv (g : G) : chi (triv G) g = 1 :=
  congrFun (exists_irreducibleCharacter_eq_one ℂ G).choose_spec g

theorem deg_eq_of_chi_one {i : Irr G} {n : ℕ} (h : chi i 1 = n) : deg i = n := by
  rw [chi_one] at h; exact_mod_cast h

@[simp] theorem deg_triv : deg (triv G) = 1 := deg_eq_of_chi_one (by rw [chi_triv, Nat.cast_one])

theorem chi_injective : Function.Injective (chi (G := G)) := irreducibleCharacter_injective ℂ

theorem chi_eq_deg_iff (i : Irr G) (g : G) : chi i g = deg i ↔ rep i g = 1 := by
  rw [← character_rep]
  simpa using Representation.char_eq_finrank_iff (rep i) (isOfFinOrder_of_finite g)

/-- `chi i` is trivial on the subgroup `N`. -/
def TrivOn (i : Irr G) (N : Subgroup G) : Prop := ∀ g ∈ N, chi i g = deg i

theorem trivOn_top_iff (i : Irr G) : TrivOn i ⊤ ↔ i = triv G := by
  constructor
  · intro h
    have h1 := ip_chi i (triv G)
    have h2 : ip (chi i) (chi (triv G)) = deg i := by
      have hG : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
      simp only [ip, chi_triv, mul_one, h _ (Subgroup.mem_top _), sum_const, card_univ,
        nsmul_eq_mul, ← Nat.card_eq_fintype_card]
      field_simp
    rw [h2] at h1
    by_contra hne
    rw [ite_eq_right hne] at h1
    exact (deg_pos i).ne' (by exact_mod_cast h1)
  · rintro rfl g _; simp

/-- Multiplicity of `chi j` in the pullback of `chi i` along `φ`. -/
def mult {H : Type*} [Group H] [Fintype H] (φ : H →* G) (i : Irr G) (j : Irr H) : ℕ :=
  Representation.intrinsicMultiplicity ((rep i).comp φ) j

theorem chi_comp {H : Type*} [Group H] [Fintype H] (φ : H →* G) (i : Irr G) (h : H) :
    chi i (φ h) = ∑ j, (mult φ i j : ℂ) * chi j h := by
  have := congrFun
    (Representation.character_eq_sum_intrinsicMultiplicity_nsmul ((rep i).comp φ)) h
  rw [← character_rep]
  exact this.trans (by simp [mult, chi])

theorem ip_comp {H : Type*} [Group H] [Fintype H] (φ : H →* G) (i : Irr G) (j : Irr H) :
    ip (fun h => chi i (φ h)) (chi j) = mult φ i j := by
  simp only [chi_comp, ip_expand]

theorem deg_eq_sum_mult {H : Type*} [Group H] [Fintype H] (φ : H →* G) (i : Irr G) :
    deg i = ∑ j, mult φ i j * deg j := by
  have := chi_comp φ i 1
  simp only [map_one, chi_one] at this
  exact_mod_cast this

theorem exists_chi_eq_of_virtual {f : G → ℂ} (hf : f ∈ virtualCharacters ℂ G)
    (hn : ip f f = 1) {n : ℕ} (h1 : f 1 = n) : ∃ i : Irr G, chi i = f := by
  obtain ⟨c, hc⟩ := exists_expand_virtual hf
  have hcl : ∀ g h, f (h * g * h⁻¹) = f g := fun g h => by simp [hc, chi_conj]
  refine exists_irreducibleCharacter_eq ℂ
    (mem_irreducibleCharacters_of_characterPairing_self_eq_one (f := ⟨f, hcl⟩) hf ?_ h1)
  rw [ClassFunction.characterPairing_apply]; exact hn

theorem deg_eq_one_of_comm {T : Type*} [CommGroup T] [Fintype T] (i : Irr T) : deg i = 1 := by
  have hc : Nat.card (ConjClasses T) = Nat.card T :=
    Nat.card_congr ⟨fun c => (ConjClasses.exists_rep c).choose, ConjClasses.mk,
      fun c => (ConjClasses.exists_rep c).choose_spec,
      fun t => isConj_iff_eq.1 (ConjClasses.mk_eq_mk_iff_isConj.1
        (ConjClasses.exists_rep (ConjClasses.mk t)).choose_spec)⟩
  have h : ∑ j : Irr T, 1 = ∑ j : Irr T, deg j ^ 2 := by rw [sum_deg_sq]; simp [hc]
  have := (sum_eq_sum_iff_of_le fun j _ => Nat.one_le_pow _ _ (deg_pos j)).1 h i (mem_univ i)
  exact (Nat.pow_eq_one.1 this.symm).resolve_right (by norm_num)

/-- A virtual character of an abelian group is bounded pointwise by its squared `L²` norm. -/
theorem norm_le_of_virtual {T : Type*} [CommGroup T] [Fintype T] {f : T → ℂ}
    (hf : f ∈ virtualCharacters ℂ T) (t : T) :
    ‖f t‖ ≤ (Nat.card T : ℝ)⁻¹ * ∑ g, ‖f g‖ ^ 2 := by
  obtain ⟨c, hc⟩ := exists_expand_virtual hf
  have hfe : f = fun g => ∑ i, (c i : ℂ) * chi i g := funext hc
  have hinv : ∀ g, f g⁻¹ = starRingEnd ℂ (f g) := fun g => by simp [hc, chi_inv]
  have h1 := ip_self_expand (fun i => (c i : ℂ)) (fun i => (c i : ℂ))
  rw [← hfe, ip_self_eq hinv] at h1
  have h2 : (Nat.card T : ℝ)⁻¹ * ∑ g, ‖f g‖ ^ 2 = ∑ i, (c i : ℝ) * c i := by
    apply Complex.ofReal_injective; rw [h1]; simp
  rw [h2, hc]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  have hd : deg i = 1 := deg_eq_one_of_comm i
  rw [norm_mul, Complex.norm_intCast]
  have h3 : ‖chi i t‖ ≤ 1 := by simpa [hd] using norm_chi_le i t
  have h4 : |(c i : ℝ)| ≤ c i * c i := by
    have : |c i| ≤ c i * c i := by
      rcases lt_trichotomy (c i) 0 with h | h | h
      · rw [abs_of_neg h]; nlinarith
      · simp [h]
      · rw [abs_of_pos h]; nlinarith
    exact_mod_cast this
  calc |(c i : ℝ)| * ‖chi i t‖ ≤ |(c i : ℝ)| * 1 := by gcongr
    _ ≤ _ := by rwa [mul_one]

/-! ### Restriction along an injective homomorphism -/

section Restrict

variable {H : Type*} [Group H] [Fintype H] {φ : H →* G}

open scoped Classical in
/-- Extension by zero along `φ`. -/
def ext0 (φ : H →* G) (f : H → ℂ) (g : G) : ℂ := ∑ h : H, ind (φ h = g) * f h

omit [Fintype G] in
theorem ext0_apply (hφ : Function.Injective φ) (f : H → ℂ) (h : H) : ext0 φ f (φ h) = f h := by
  simp only [ext0, hφ.eq_iff, mul_comm _ (f _)]
  exact sum_mul_ind_eq f h

omit [Fintype G] in
theorem ext0_of_notMem {f : H → ℂ} {g : G} (hg : g ∉ Set.range φ) : ext0 φ f g = 0 :=
  sum_eq_zero fun h _ => by rw [ind_neg fun e => hg ⟨h, e⟩, zero_mul]

theorem sum_mul_ext0 (c : G → ℂ) (f : H → ℂ) :
    ∑ g : G, c g * ext0 φ f g = ∑ h : H, c (φ h) * f h := by
  simp only [ext0, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  simp only [← mul_assoc, ← sum_mul, eq_comm (a := φ h), sum_mul_ind_eq]

/-- The class function induced from `f`. -/
def induce (φ : H →* G) (f : H → ℂ) (g : G) : ℂ := (Nat.card H : ℂ)⁻¹ * conjSum (ext0 φ f) g

theorem induce_chi (j : Irr H) (g : G) :
    induce φ (chi j) g = ∑ i : Irr G, (mult φ i j : ℂ) * chi i g := by
  rw [induce, conjSum_eq, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, ← ip_comp, ip]
  congr 2
  have e1 : ∑ x : G, chi i x * ext0 φ (chi j) x⁻¹ = ∑ x : G, chi i x⁻¹ * ext0 φ (chi j) x :=
    Fintype.sum_equiv (Equiv.inv G) _ _ fun x => by simp
  rw [e1, sum_mul_ext0]
  exact Fintype.sum_equiv (Equiv.inv H) _ _ fun x => by simp

theorem induce_one (hφ : Function.Injective φ) (f : H → ℂ) :
    induce φ f 1 = (Nat.card H : ℂ)⁻¹ * (Nat.card G * f 1) := by
  have : ext0 φ f 1 = f 1 := by simpa using ext0_apply hφ f 1
  simp [induce, conjSum, this]

/-- Frobenius reciprocity for the regular character. -/
theorem sum_mult_mul_deg (hφ : Function.Injective φ) (j : Irr H) :
    (∑ i : Irr G, mult φ i j * deg i) * Nat.card H = Nat.card G * deg j := by
  have h := induce_chi (φ := φ) j 1
  rw [induce_one hφ] at h
  simp only [chi_one] at h
  have hH : (Nat.card H : ℂ) ≠ 0 := card_ne_zero'
  have : ((∑ i : Irr G, mult φ i j * deg i) * Nat.card H : ℕ) = ((Nat.card G * deg j : ℕ) : ℂ) := by
    push_cast; rw [← h]; field_simp
  exact_mod_cast this

theorem ip_comp_self (i : Irr G) :
    ip (fun h => chi i (φ h)) (fun h => chi i (φ h)) = ∑ j, (mult φ i j : ℂ) * mult φ i j := by
  simp only [chi_comp, ip_self_expand]

/-- The squared norm of a restriction is at most the index. -/
theorem sum_mult_sq_le (hφ : Function.Injective φ) (i : Irr G) :
    (∑ j, mult φ i j * mult φ i j) * Nat.card H ≤ Nat.card G := by
  have h := ip_comp_self (φ := φ) i
  rw [ip_self_eq (fun g => by simp [chi_inv])] at h
  have h2 : (Nat.card H : ℝ)⁻¹ * ∑ g, ‖chi i (φ g)‖ ^ 2 = ∑ j, (mult φ i j : ℝ) * mult φ i j := by
    apply Complex.ofReal_injective; rw [h]; simp
  have hH : (0 : ℝ) < Nat.card H := by exact_mod_cast Nat.card_pos
  have hG : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  have h3 : ∑ g, ‖chi i (φ g)‖ ^ 2 ≤ ∑ g : G, ‖chi i g‖ ^ 2 := by
    classical
    rw [← sum_image (f := fun g => ‖chi i g‖ ^ 2) fun _ _ _ _ e => hφ e]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
  have h4 := sum_normSq_chi i
  rw [inv_mul_eq_div, div_eq_one_iff_eq hG.ne'] at h4
  rw [inv_mul_eq_div, div_eq_iff hH.ne'] at h2
  have : ((∑ j, mult φ i j * mult φ i j) * Nat.card H : ℕ) ≤ (Nat.card G : ℝ) := by
    push_cast; rw [← h2, ← h4]; exact h3
  exact_mod_cast this

end Restrict

end

end LevelTheory
