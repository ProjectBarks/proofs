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

public import ThinPart.LevelTheory.PermChar

@[expose] public section

set_option linter.all false

/-!
# Characters of finite products and transport along isomorphisms
-/

namespace LevelTheory

open Finset Real TauCeti

noncomputable section

theorem chi_mem_virtual {G : Type*} [Group G] [Fintype G] (i : Irr G) :
    chi i ∈ virtualCharacters ℂ G := irreducibleCharacter_mem_virtualCharacters i

theorem prod_mem_virtual {G : Type*} [Group G] {ι : Type*} (s : Finset ι) (f : ι → G → ℂ)
    (hf : ∀ v ∈ s, f v ∈ virtualCharacters ℂ G) : ∏ v ∈ s, f v ∈ virtualCharacters ℂ G := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha]
    exact mul_mem_virtualCharacters (hf a (mem_insert_self _ _))
      (ih fun v hv => hf v (mem_insert_of_mem hv))

/-- An injective family of irreducible characters whose squared degrees add up to `|G|` is
complete. -/
theorem bijective_of_sum_deg_sq {G : Type*} [Group G] [Fintype G] {κ : Type*} [Fintype κ]
    (e : κ → Irr G) (he : Function.Injective e) (hs : ∑ k, deg (e k) ^ 2 = Nat.card G) :
    Function.Bijective e := by
  classical
  refine ⟨he, fun i => ?_⟩
  by_contra hi
  have h1 : ∑ j ∈ univ.image e, deg j ^ 2 = Nat.card G := by
    rw [sum_image fun _ _ _ _ h => he h, hs]
  have h2 : ∑ j ∈ insert i (univ.image e), deg j ^ 2 ≤ ∑ j : Irr G, deg j ^ 2 :=
    sum_le_sum_of_subset (subset_univ _)
  rw [sum_insert (by simpa using hi), h1, sum_deg_sq] at h2
  have := deg_pos i
  have : 0 < deg i ^ 2 := by positivity
  omega

section Equiv

variable {G H : Type*} [Group G] [Fintype G] [Group H] [Fintype H]

theorem ip_equiv (e : H ≃* G) (f g : G → ℂ) : ip (f ∘ e) (g ∘ e) = ip f g := by
  unfold ip
  rw [Nat.card_congr e.toEquiv]
  congr 1
  exact Fintype.sum_equiv e.toEquiv _ _ fun x => by simp

theorem exists_chi_equiv (e : H ≃* G) (i : Irr G) : ∃ j : Irr H, chi j = chi i ∘ e :=
  exists_chi_eq_of_virtual (comp_mem_virtualCharacters e.toMonoidHom (chi_mem_virtual i))
    (by rw [ip_equiv, ip_chi, ite_eq_left rfl]) (n := deg i) (by simp)

/-- Transport of irreducible characters along an isomorphism. -/
def irrEquiv (e : H ≃* G) : Irr G ≃ Irr H :=
  Equiv.ofBijective (fun i => (exists_chi_equiv e i).choose) <| by
    have hc : ∀ i, chi (exists_chi_equiv e i).choose = chi i ∘ e :=
      fun i => (exists_chi_equiv e i).choose_spec
    refine bijective_of_sum_deg_sq _ (fun i j h => chi_injective ?_) ?_
    · have h' := congrArg chi h
      simp only [hc] at h'
      funext g; simpa using congrFun h' (e.symm g)
    · rw [← Nat.card_congr e.symm.toEquiv, ← sum_deg_sq (G := G)]
      exact sum_congr rfl fun i _ => by
        rw [deg_eq_of_chi_one (n := deg i) (by rw [hc]; simp)]

theorem chi_irrEquiv (e : H ≃* G) (i : Irr G) (h : H) : chi (irrEquiv e i) h = chi i (e h) :=
  congrFun (exists_chi_equiv e i).choose_spec h

theorem deg_irrEquiv (e : H ≃* G) (i : Irr G) : deg (irrEquiv e i) = deg i :=
  deg_eq_of_chi_one (by rw [chi_irrEquiv]; simp)

theorem zeta_equiv (e : H ≃* G) (σ : ℝ) : zeta H σ = zeta G σ :=
  (Fintype.sum_equiv (irrEquiv e) _ _ fun i => by rw [deg_irrEquiv]).symm

end Equiv

section Pi

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : ι → Type*} [∀ v, Group (G v)]
  [∀ v, Fintype (G v)]

/-- The product of a family of irreducible characters. -/
def piChar (c : ∀ v, Irr (G v)) (g : ∀ v, G v) : ℂ := ∏ v, chi (c v) (g v)

theorem ip_piChar (c d : ∀ v, Irr (G v)) : ip (piChar c) (piChar d) = if c = d then 1 else 0 := by
  have h : ip (piChar c) (piChar d) = ∏ v, ip (chi (c v)) (chi (d v)) := by
    simp only [ip, piChar, ← prod_mul_distrib, Pi.inv_apply, Nat.card_pi, Nat.cast_prod,
      ← prod_inv_distrib]
    rw [prod_mul_distrib, Fintype.prod_sum fun v x => chi (c v) x * chi (d v) x⁻¹]
  rw [h]
  simp only [ip_chi, prod_boole, mem_univ, true_implies]
  simp only [← funext_iff]

theorem exists_chi_piChar (c : ∀ v, Irr (G v)) : ∃ i : Irr (∀ v, G v), chi i = piChar c := by
  refine exists_chi_eq_of_virtual ?_ (by rw [ip_piChar, ite_eq_left rfl])
    (n := ∏ v, deg (c v)) (by simp [piChar])
  have : piChar c = ∏ v, chi (c v) ∘ Pi.evalMonoidHom G v := by
    funext g; simp [piChar]
  rw [this]
  exact prod_mem_virtual _ _ fun v _ => comp_mem_virtualCharacters _ (chi_mem_virtual _)

/-- Irreducible characters of a finite product are products of irreducible characters. -/
def irrPi : (∀ v, Irr (G v)) ≃ Irr (∀ v, G v) :=
  Equiv.ofBijective (fun c => (exists_chi_piChar c).choose) <| by
    have hc : ∀ c : ∀ v, Irr (G v), chi (exists_chi_piChar c).choose = piChar c :=
      fun c => (exists_chi_piChar c).choose_spec
    refine bijective_of_sum_deg_sq _ (fun c d h => ?_) ?_
    · have h' := congrArg chi h
      simp only [hc] at h'
      have := ip_piChar c d
      rw [h', ip_piChar, ite_eq_left rfl] at this
      by_contra hne
      rw [ite_eq_right hne] at this
      exact one_ne_zero this
    · rw [Nat.card_pi, prod_congr rfl fun v _ => (sum_deg_sq (G := G v)).symm, Fintype.prod_sum]
      exact sum_congr rfl fun c _ => by
        rw [deg_eq_of_chi_one (n := ∏ v, deg (c v)) (by rw [hc]; simp [piChar]), prod_pow]

theorem chi_irrPi (c : ∀ v, Irr (G v)) (g : ∀ v, G v) :
    chi (irrPi c) g = ∏ v, chi (c v) (g v) :=
  congrFun (exists_chi_piChar c).choose_spec g

theorem deg_irrPi (c : ∀ v, Irr (G v)) : deg (irrPi c) = ∏ v, deg (c v) :=
  deg_eq_of_chi_one (by rw [chi_irrPi]; simp)

/-- Multiplicativity of the representation zeta function. -/
theorem zeta_pi (σ : ℝ) : zeta (∀ v, G v) σ = ∏ v, zeta (G v) σ := by
  simp only [zeta]
  rw [Fintype.prod_sum]
  refine (Fintype.sum_equiv irrPi _ _ fun c => ?_).symm
  rw [deg_irrPi, Nat.cast_prod, finsetProd_rpow _ _ fun _ _ => by positivity]

end Pi

end

end LevelTheory
