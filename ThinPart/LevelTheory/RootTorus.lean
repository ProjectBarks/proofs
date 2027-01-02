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

public import ThinPart.LevelTheory.GoodPlace

@[expose] public section

set_option linter.all false

/-!
# A weak Landazuri–Seitz bound from one root group

Let `u : k → G` be an additive map from a finite field and let a torus act on its image through
`m`-th powers. Every irreducible character of `G` that is nontrivial on the image of `u` has
degree at least `(|k| - 1) / m`.
-/

namespace LevelTheory

open Finset

noncomputable section

variable {G : Type*} [Group G] [Fintype G]

/-- The kernel of an irreducible character. -/
def chiKer (i : Irr G) : Subgroup G := (rep i).ker

instance (i : Irr G) : (chiKer i).Normal := MonoidHom.normal_ker _

theorem mem_chiKer {i : Irr G} {g : G} : g ∈ chiKer i ↔ chi i g = deg i :=
  (chi_eq_deg_iff i g).symm

section General
variable {A : Type*} [CommGroup A] [Fintype A] (φ : A →* G)

theorem mult_irrEquiv (i : Irr G) (j : Irr A) (e : A ≃* A) (g : G)
    (he : ∀ a, φ (e a) = g * φ a * g⁻¹) : mult φ i (irrEquiv e j) = mult φ i j := by
  have : (mult φ i (irrEquiv e j) : ℂ) = mult φ i j := by
    rw [← ip_comp, ← ip_comp]
    unfold ip; congr 1
    refine Fintype.sum_equiv e.toEquiv _ _ fun a => ?_
    simp only [chi_irrEquiv, MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, map_inv, he,
      chi_conj]
  exact_mod_cast this

theorem exists_mult_ne_triv {i : Irr G} {a : A} (ha : chi i (φ a) ≠ deg i) :
    ∃ j : Irr A, j ≠ triv A ∧ mult φ i j ≠ 0 := by
  classical
  by_contra h
  push Not at h
  have key : ∀ b : A, chi i (φ b) = mult φ i (triv A) := fun b => by
    rw [chi_comp, sum_eq_single (triv A) (fun j _ hj => by simp [h j hj]) (by simp)]
    simp
  rw [key, ← key 1, map_one, chi_one] at ha
  exact ha rfl

/-- If the normalizer of an abelian subgroup moves every nontrivial character of it into at
least `|κ|` distinct characters, characters nontrivial on the subgroup have degree ≥ `|κ|`. -/
theorem card_le_deg_of_orbit {i : Irr G} {a : A} (ha : chi i (φ a) ≠ deg i) {κ : Type*}
    [Fintype κ] (e : κ → A ≃* A) (g : κ → G) (he : ∀ c b, φ (e c b) = g c * φ b * (g c)⁻¹)
    (hfree : ∀ j : Irr A, j ≠ triv A → Function.Injective fun c => irrEquiv (e c) j) :
    Fintype.card κ ≤ deg i := by
  classical
  obtain ⟨j, hj, hm⟩ := exists_mult_ne_triv φ ha
  rw [deg_eq_sum_mult φ i]
  calc Fintype.card κ = ∑ _c : κ, 1 := by simp
    _ ≤ ∑ c, mult φ i (irrEquiv (e c) j) * deg (irrEquiv (e c) j) := sum_le_sum fun c _ => by
        rw [mult_irrEquiv φ i j (e c) (g c) (he c), deg_eq_one_of_comm]; omega
    _ = ∑ l ∈ univ.image fun c => irrEquiv (e c) j, mult φ i l * deg l :=
        (sum_image (f := fun l => mult φ i l * deg l) fun _ _ _ _ h => hfree j hj h).symm
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

end General

/-- A root group `u : k → G` normalized by a torus acting through `m`-th powers. -/
structure RootTorus (k G : Type*) [Field k] [Group G] (m : ℕ) where
  u : k →+ Additive G
  t : kˣ → G
  conj : ∀ (c : kˣ) (x : k), t c * (u x).toMul * (t c)⁻¹ = (u ((c : k) ^ m * x)).toMul

namespace RootTorus
variable {k : Type*} [Field k] [Fintype k] {m : ℕ} (R : RootTorus k G m)

/-- Multiplication by a unit. -/
def scale (c : kˣ) : Multiplicative k ≃* Multiplicative k :=
  AddEquiv.toMultiplicative (DistribMulAction.toAddEquiv k c)

omit [Fintype k] in
theorem scale_apply (c : kˣ) (x : Multiplicative k) :
    (scale c x).toAdd = (c : k) * x.toAdd := rfl

/-- The `m`-th powers in `kˣ`. -/
abbrev Pows (k : Type*) [Field k] (m : ℕ) : Subgroup kˣ := (powMonoidHom m : kˣ →* kˣ).range

theorem card_sub_one_le (hm : 0 < m) : Fintype.card k - 1 ≤ m * Nat.card (Pows k m) := by
  have h1 := (Pows k m).card_mul_index
  rw [IsCyclic.index_powMonoidHom_range, Nat.card_units, Nat.card_eq_fintype_card (α := k),
    mul_comm] at h1
  rw [← h1]
  exact Nat.mul_le_mul_right _ (Nat.gcd_le_right _ hm)

/-- The root group as a homomorphism of multiplicative groups. -/
def hom : Multiplicative k →* G := AddMonoidHom.toMultiplicativeLeft R.u

omit [Fintype G] [Fintype k] in
theorem hom_apply (x : Multiplicative k) : R.hom x = (R.u x.toAdd).toMul := rfl

theorem scale_free (j : Irr (Multiplicative k)) (hj : j ≠ triv _) :
    Function.Injective fun c : kˣ => irrEquiv (scale c) j := by
  intro c d hcd
  by_contra hne
  have hcd' : (c : k) - d ≠ 0 := sub_ne_zero.2 fun h => hne (Units.ext h)
  refine hj (chi_injective (funext fun y => ?_))
  set x : k := y.toAdd / ((c : k) - d)
  have h := congrArg (fun l => chi l (Multiplicative.ofAdd x)) hcd
  simp only [chi_irrEquiv] at h
  have hy : scale c (Multiplicative.ofAdd x) = y * scale d (Multiplicative.ofAdd x) := by
    apply Multiplicative.toAdd.injective
    change (c : k) * x = y.toAdd + d * x
    rw [← sub_eq_iff_eq_add, ← sub_mul, mul_div_cancel₀ _ hcd']
  rw [hy, chi_mul_of_comm] at h
  have h0 : chi j (scale d (Multiplicative.ofAdd x)) ≠ 0 := fun h => by
    simpa [h] using norm_chi_of_comm j (scale d (Multiplicative.ofAdd x))
  rw [chi_triv]
  exact (mul_eq_right₀ h0).1 h

/-- A character nontrivial on the root group has degree at least `(|k| - 1) / m`. -/
theorem le_deg (hm : 0 < m) {i : Irr G} {x : k} (hx : chi i (R.u x).toMul ≠ deg i) :
    Fintype.card k - 1 ≤ m * deg i := by
  classical
  have := Fintype.ofFinite (Pows k m)
  refine (card_sub_one_le (k := k) hm).trans (Nat.mul_le_mul_left _ ?_)
  rw [Nat.card_eq_fintype_card]
  choose c hc using fun d : Pows k m => d.2
  refine card_le_deg_of_orbit R.hom (a := Multiplicative.ofAdd x) hx (fun d => scale d.1)
    (fun d => R.t (c d)) (fun d b => ?_) fun j hj => (scale_free j hj).comp Subtype.val_injective
  rw [hom_apply, hom_apply, scale_apply, R.conj, ← hc d]; rfl

/-- **Weak Landazuri–Seitz bound.** If the conjugates of the root group generate `G` modulo a
normal subgroup `N`, every nontrivial character of `G` trivial on `N` has degree at least
`(|k| - 1) / m`. This is the hypothesis `ls` of `FiltGroup.Good`. -/
theorem ls (hm : 0 < m) (N : Subgroup G)
    (hgen : Subgroup.normalClosure ((N : Set G) ∪ Set.range fun x => (R.u x).toMul) = ⊤)
    (i : Irr G) (hi : i ≠ triv G) (hN : TrivOn i N) :
    ((Fintype.card k : ℝ) - 1) / m ≤ deg i := by
  obtain ⟨x, hx⟩ : ∃ x, chi i (R.u x).toMul ≠ deg i := by
    by_contra h
    push Not at h
    have : Subgroup.normalClosure ((N : Set G) ∪ Set.range fun x => (R.u x).toMul) ≤ chiKer i :=
      Subgroup.normalClosure_le_normal (by
        rintro _ (hg | ⟨x, rfl⟩)
        exacts [mem_chiKer.2 (hN _ hg), mem_chiKer.2 (h x)])
    rw [hgen] at this
    exact hi ((trivOn_top_iff i).1 fun g hg => mem_chiKer.1 (this hg))
  have h := R.le_deg hm hx
  have hk : 1 ≤ Fintype.card k := Fintype.card_pos
  rw [div_le_iff₀ (by exact_mod_cast hm), mul_comm]
  have : ((Fintype.card k - 1 : ℕ) : ℝ) ≤ m * deg i := by exact_mod_cast h
  rwa [Nat.cast_sub hk, Nat.cast_one] at this

end RootTorus

end

end LevelTheory
