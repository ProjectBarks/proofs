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

public import FunctionFieldKernel.Crit.Walk.Tree
public import FunctionFieldKernel.Crit.Walk.Model

/-!
# The walk on a product of regular trees

Identifies the definitions of `Crit.Defs` with the walk developed in `Radial` and `Tree`,
and proves `TreeWalk` and `FarWeight`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace Crit.Walk

open Finset

theorem shellSize_eq (q l : ℕ) : Crit.sphereSize q l = shellSize q l := by
  cases l with
  | zero => simp [Crit.sphereSize, shellSize]
  | succ l =>
    rw [Crit.sphereSize, ite_eq_right (Nat.succ_ne_zero l), shellSize,
      show 2 * (l + 1) - 1 = 2 * l + 1 by omega]

/-- The lazy radial transition of `Crit.Defs`. -/
noncomputable def lazyRadial (q l m : ℕ) : ℝ := ((if l = m then 1 else 0) + Crit.radial q l m) / 2

theorem lazyRadial_up (q l : ℕ) : lazyRadial q l (l + 1) = up q l := by
  cases l with
  | zero => simp [lazyRadial, Crit.radial, up]
  | succ l => simp [lazyRadial, Crit.radial, up, div_div, mul_comm]

theorem lazyRadial_stay (q l : ℕ) : lazyRadial q l l = stay q l := by
  cases l with
  | zero => simp [lazyRadial, Crit.radial, stay]
  | succ l =>
    simp only [lazyRadial, Crit.radial, stay]
    simp [div_div, mul_comm (2 : ℝ), add_div]

theorem lazyRadial_down (q l : ℕ) : lazyRadial q (l + 1) l = down q (l + 1) := by
  simp [lazyRadial, Crit.radial, down, show l ≠ l + 1 + 1 by omega]; ring

theorem lazyRadial_eq_zero {q l m : ℕ} (h : l + 1 < m ∨ m + 1 < l) : lazyRadial q l m = 0 := by
  have h1 : l ≠ m := by omega
  have h2 : m ≠ l + 1 := by omega
  have h3 : m ≠ l := by omega
  have h4 : m + 1 ≠ l := by omega
  unfold lazyRadial Crit.radial
  by_cases hl : l = 0
  · subst hl; simp [h1, h2]
  · simp [h1, h2, h3, h4, hl]

theorem sum_law_mul (q t N : ℕ) (hN : t ≤ N) (f : ℕ → ℝ) :
    ∑ l ∈ range (N + 1), law q t l * f l = ∑ l ∈ range (t + 1), law q t l * f l :=
  (sum_subset (range_subset_range.mpr (by omega)) fun l _ hl => by
    rw [law_eq_zero (by simpa using hl), zero_mul]).symm

theorem law_succ_eq_sum (q t m : ℕ) :
    law q (t + 1) m = ∑ l ∈ range (t + 1), law q t l * lazyRadial q l m := by
  rw [← sum_law_mul q t (t + m + 1) (by omega)]
  have hsub : ∀ s : Finset ℕ, s ⊆ range (t + m + 1 + 1) → (∀ l, l ∉ s → lazyRadial q l m = 0) →
      ∑ l ∈ range (t + m + 1 + 1), law q t l * lazyRadial q l m =
        ∑ l ∈ s, law q t l * lazyRadial q l m := fun s hs h0 =>
    (sum_subset hs fun l _ hl => by rw [h0 l hl, mul_zero]).symm
  cases m with
  | zero =>
    rw [hsub {0, 1} (by intro l; simp; omega) fun l hl => lazyRadial_eq_zero (by simp at hl; omega)]
    simp only [law]
    rw [sum_pair (by norm_num), lazyRadial_stay, lazyRadial_down]; ring
  | succ m =>
    rw [hsub {m, m + 1, m + 2} (by intro l; simp; omega)
      fun l hl => lazyRadial_eq_zero (by simp at hl; omega)]
    simp only [law]
    rw [sum_insert (by simp), sum_pair (by omega), lazyRadial_up, lazyRadial_stay,
      lazyRadial_down]
    ring

theorem radialLaw_eq (q t m : ℕ) : radialLaw q t m = law q t m := by
  induction t generalizing m with
  | zero => rfl
  | succ t ih =>
    rw [law_succ_eq_sum, radialLaw]
    exact sum_congr rfl fun l _ => by rw [ih]; rfl

theorem prodLaw_eq {ι : Type} [Fintype ι] (q : ι → ℕ) (T : ℕ) (j : ι → ℕ) :
    prodLaw q T j = weight q T j :=
  prod_congr rfl fun _ _ => radialLaw_eq _ _ _

/-- **Lemma 11.** -/
theorem farWeight : FarWeight := by
  intro ι _ q hq h hh a
  refine ⟨(1 / (2 * 3 ^ h)) ^ Fintype.card ι, h, by positivity, fun T hT => ?_⟩
  obtain ⟨j, hj, hji⟩ := lemma11 q hq hh a hT
  refine ⟨j, by rwa [prodLaw_eq], fun i => ⟨(hji i).1, ?_, (hji i).2.2⟩⟩
  have := (hji i).2.1
  rwa [pow_sub₀ _ (by norm_num) hT, ← div_eq_mul_inv] at this

/-! ### One tree -/

section One
variable {V : Type} {G : SimpleGraph V} {q : ℕ}

/-- The bundled tree attached to `IsRegularTree G q`. -/
noncomputable def treeOf (h : IsRegularTree G q) : RegTree V q :=
  RegTree.ofIsTree G h.2.1 h.1 fun x => (h.2.2 x).2

theorem sphere_eq_set (h : IsRegularTree G q) (x : V) (l : ℕ) :
    {y | G.dist x y = 2 * l} = ((treeOf h).sphere x (2 * l) : Set V) := by
  ext y; exact ((treeOf h).mem_sphere).symm

theorem treeStep_eq (h : IsRegularTree G q) (x y : V) :
    treeStep G q x y = (treeOf h).ker 1 x y := by
  classical
  have hd : (treeOf h).dist x y = G.dist x y := rfl
  unfold treeStep sphereAvg
  by_cases hxy : x = y
  · subst hxy
    rw [ind_pos' rfl, ind_neg' (by simp), (treeOf h).ker_even (l := 0) (by rw [hd]; simp)]
    simp [law, stay, down, shellSize]
  · rw [ind_neg' hxy]
    by_cases h2 : G.dist x y = 2 * 1
    · rw [ind_pos' h2, (treeOf h).ker_even h2, shellSize_eq]
      simp [law, up, stay, down]; ring
    · rw [ind_neg' h2, (treeOf h).ker_eq_zero]
      · norm_num
      · rw [RegTree.mem_supp]
        rintro ⟨l, hl, hl'⟩
        interval_cases l
        · exact hxy ((treeOf h).dist_eq_zero.mp hl')
        · exact h2 hl'

end One

/-! ### Products -/

section
variable {ι : Type} [Fintype ι] {V : ι → Type} {G : ∀ i, SimpleGraph (V i)} {q : ι → ℕ}
  (h : ∀ i, IsRegularTree (G i) (q i))

open Classical in
/-- The support of the `t`-step kernel on the product. -/
noncomputable def prodSupp (t : ℕ) (x : ∀ i, V i) : Finset (∀ i, V i) :=
  Fintype.piFinset fun i => (treeOf (h i)).supp t (x i)

theorem mem_prodSupp {t : ℕ} {x y : ∀ i, V i} :
    y ∈ prodSupp h t x ↔ ∀ i, y i ∈ (treeOf (h i)).supp t (x i) := by
  classical
  exact Fintype.mem_piFinset

/-- The product of the `t`-step kernels. -/
noncomputable def prodKer (t : ℕ) (x y : ∀ i, V i) : ℝ :=
  ∏ i, (treeOf (h i)).ker t (x i) (y i)

theorem prodStep_eq : prodStep G q = prodKer h 1 := by
  funext x y
  exact prod_congr rfl fun i _ => treeStep_eq (h i) _ _

theorem mem_prodSupp_of_ne {t : ℕ} {x y : ∀ i, V i} (hne : prodKer h t x y ≠ 0) :
    y ∈ prodSupp h t x :=
  (mem_prodSupp h).mpr fun i => by
    by_contra hi
    exact hne (prod_eq_zero (mem_univ i) ((treeOf (h i)).ker_eq_zero hi))

theorem kpow_prodStep (t : ℕ) (x y : ∀ i, V i) : kpow (prodStep G q) t x y = prodKer h t x y := by
  classical
  induction t generalizing x with
  | zero =>
    unfold prodKer
    by_cases hxy : x = y
    · subst hxy
      rw [kpow_zero_self]
      exact (prod_eq_one fun i _ => by rw [RegTree.ker_zero_left, ite_eq_left rfl]).symm
    · rw [kpow_zero_ne _ hxy]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
      exact (prod_eq_zero (mem_univ i) (by rw [RegTree.ker_zero_left, ite_eq_right hi])).symm
  | succ t ih =>
    rw [kpow_succ_eq (s := prodSupp h 1) (fun x y hne =>
      mem_prodSupp_of_ne h (by rwa [← prodStep_eq h]))]
    simp only [ih, show ∀ z, prodStep G q x z = prodKer h 1 x z from fun z => by rw [prodStep_eq h]]
    unfold prodKer prodSupp
    simp_rw [← prod_mul_distrib]
    rw [← prod_univ_sum (fun i => (treeOf (h i)).supp 1 (x i))
      fun i z => (treeOf (h i)).ker 1 (x i) z * (treeOf (h i)).ker t z (y i)]
    refine prod_congr rfl fun i _ => ?_
    rw [RegTree.ker_succ, RegTree.step_eq_sum]

theorem prodKer_nonneg (t : ℕ) (x y : ∀ i, V i) : 0 ≤ prodKer h t x y :=
  prod_nonneg fun i _ => (treeOf (h i)).ker_nonneg _ _ _

theorem prodKer_ge {t : ℕ} {x y : ∀ i, V i}
    (hxy : ∀ i, Even ((G i).dist (x i) (y i)) ∧ (G i).dist (x i) (y i) ≤ 2 * t) :
    ∏ i, (1 / (2 * (q i * (q i + 1))) : ℝ) ^ t ≤ prodKer h t x y := by
  refine prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
  obtain ⟨⟨l, hl⟩, hle⟩ := hxy i
  exact (treeOf (h i)).ker_ge (l := l) (by omega) (show (G i).dist (x i) (y i) = 2 * l by omega)

include h in
theorem prodBound_pos (t : ℕ) : 0 < ∏ i, (1 / (2 * (q i * (q i + 1))) : ℝ) ^ t := by
  refine prod_pos fun i _ => ?_
  have := two_le_cast (h i).1
  positivity

include h in
/-- `W_T = ∑_j w_T(j) R_j`. -/
theorem kpow_prodStep_eq_finsum (T : ℕ) (x y : ∀ i, V i) :
    kpow (prodStep G q) T x y = ∑ᶠ j : ι → ℕ, prodLaw q T j * prodAvg G q j x y := by
  rw [kpow_prodStep h]
  let j₀ : ι → ℕ := fun i => (G i).dist (x i) (y i) / 2
  rw [finsum_eq_single _ j₀]
  · rw [prodLaw_eq, weight, prodAvg, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    have hd : (treeOf (h i)).dist (x i) (y i) = (G i).dist (x i) (y i) := rfl
    rcases Nat.mod_two_eq_zero_or_one ((G i).dist (x i) (y i)) with he | ho
    · have he' : (G i).dist (x i) (y i) = 2 * j₀ i := by simp only [j₀]; omega
      rw [(treeOf (h i)).ker_even he', sphereAvg, ind_pos' he', shellSize_eq]; ring
    · rw [(treeOf (h i)).ker_odd ho, sphereAvg, ind_neg' (by omega), mul_zero]
  · intro j hj
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hj
    rw [prodAvg, prod_eq_zero (mem_univ i), mul_zero]
    exact ind_neg' (fun he => hi (by simp only [j₀]; omega)) _

include h in
theorem exists_prod_lower_bound (R : ℕ) : ∃ (t₀ : ℕ) (c₀ : ℝ), 1 ≤ t₀ ∧ 0 < c₀ ∧
    ∀ x y : ∀ i, V i,
      (∀ i, Even ((G i).dist (x i) (y i)) ∧ (G i).dist (x i) (y i) ≤ 2 * R) →
        c₀ ≤ kpow (prodStep G q) t₀ x y :=
  ⟨R + 1, _, Nat.le_add_left _ _, prodBound_pos h (R + 1), fun x y hxy => by
    rw [kpow_prodStep h]
    exact prodKer_ge h fun i => ⟨(hxy i).1, (hxy i).2.trans (by omega)⟩⟩

theorem reflTransGen_of_prodKer_pos {t : ℕ} {x y : ∀ i, V i} (hp : 0 < prodKer h t x y) :
    Relation.ReflTransGen (fun a b => 0 < prodStep G q a b) x y := by
  rw [← kpow_prodStep h] at hp
  induction t generalizing x with
  | zero =>
    by_cases hxy : x = y
    · subst hxy; exact .refl
    · rw [kpow_zero_ne _ hxy] at hp; exact absurd hp (lt_irrefl _)
  | succ t ih =>
    rw [kpow_succ_eq (s := prodSupp h 1) (fun x y hne =>
      mem_prodSupp_of_ne h (by rwa [← prodStep_eq h]))] at hp
    obtain ⟨z, -, hz⟩ := exists_lt_of_sum_lt (f := fun _ => (0 : ℝ)) (by simpa using hp)
    have h1 : 0 ≤ prodStep G q x z := by rw [prodStep_eq h]; exact prodKer_nonneg h _ _ _
    have h2 : 0 ≤ kpow (prodStep G q) t z y := by
      rw [kpow_prodStep h]; exact prodKer_nonneg h _ _ _
    exact .head (lt_of_le_of_ne h1 (left_ne_zero_of_mul hz.ne').symm)
      (ih (lt_of_le_of_ne h2 (right_ne_zero_of_mul hz.ne').symm))

/-- The model carried by a proper cocompact action on a product of regular trees. -/
noncomputable def prodModel (Γ : Type) [Group Γ] [MulAction Γ (∀ i, V i)]
    (hiso : ∀ (g : Γ) (x y : ∀ i, V i) i,
      (G i).dist ((g • x) i) ((g • y) i) = (G i).dist (x i) (y i))
    (heven : ∀ (g : Γ) (x : ∀ i, V i) i, Even ((G i).dist (x i) ((g • x) i)))
    (hfin : ∀ x : ∀ i, V i, Finite (MulAction.stabilizer Γ x))
    (hco : Finite (MulAction.orbitRel.Quotient Γ (∀ i, V i))) : Model Γ (∀ i, V i) := by
  classical
  have : Nonempty (MulAction.orbitRel.Quotient Γ (∀ i, V i)) :=
    ⟨Quotient.mk'' fun i => (h i).2.1.connected.nonempty.some⟩
  letI := Fintype.ofFinite (MulAction.orbitRel.Quotient Γ (∀ i, V i))
  exact
  { kernel := prodStep G q
    supp := prodSupp h 1
    base := univ.image fun c : MulAction.orbitRel.Quotient Γ (∀ i, V i) => c.out
    kernel_nonneg := fun x y => by rw [prodStep_eq h]; exact prodKer_nonneg h _ _ _
    mem_supp := fun x y hne => mem_prodSupp_of_ne h (by rwa [← prodStep_eq h])
    kernel_symm := fun x y => by
      rw [prodStep_eq h]; exact prod_congr rfl fun i _ => (treeOf (h i)).ker_comm _ _ _
    kernel_sum := fun x => by
      rw [prodStep_eq h]
      unfold prodSupp prodKer
      rw [← prod_univ_sum (fun i => (treeOf (h i)).supp 1 (x i))
        fun i y => (treeOf (h i)).ker 1 (x i) y]
      exact prod_eq_one fun i _ => (treeOf (h i)).sum_ker 1 (x i)
    kernel_self_pos := fun x => by
      rw [prodStep_eq h]
      exact (prodBound_pos h 1).trans_le (prodKer_ge h fun i => by simp)
    kernel_smul := fun g x y => by
      rw [prodStep_eq h]
      refine prod_congr rfl fun i _ => ?_
      change RegTree.kerAt (q i) 1 ((G i).dist _ _) = RegTree.kerAt (q i) 1 ((G i).dist _ _)
      rw [hiso]
    finite_stab := hfin
    base_nonempty := univ_nonempty.image _
    exists_mem_base := fun x => by
      let c : MulAction.orbitRel.Quotient Γ (∀ i, V i) := Quotient.mk'' x
      obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp (Quotient.mk_out (s := MulAction.orbitRel Γ _) x)
      exact ⟨c.out, mem_image_of_mem _ (mem_univ c), g⁻¹, by
        rw [← hg]; exact inv_smul_smul g x⟩
    base_unique := by
      intro b hb b' hb' g hg
      obtain ⟨c, -, rfl⟩ := mem_image.mp hb
      obtain ⟨c', -, rfl⟩ := mem_image.mp hb'
      congr 1
      rw [← Quotient.out_eq c, ← Quotient.out_eq c']
      exact Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g⁻¹, by rw [← hg]; simp⟩)
    reachable := fun x g => by
      let t := univ.sup fun i => (G i).dist (x i) ((g • x) i)
      refine reflTransGen_of_prodKer_pos h (t := t)
        ((prodBound_pos h t).trans_le (prodKer_ge h fun i => ⟨heven g x i, ?_⟩))
      have : (G i).dist (x i) ((g • x) i) ≤ t :=
        le_sup (f := fun i => (G i).dist (x i) ((g • x) i)) (mem_univ i)
      omega }

end

/-- The walk on a product of regular trees. -/
theorem treeWalk : TreeWalk := by
  refine ⟨fun V G q h x l => ?_, fun ι _ V G q h => ⟨kpow_prodStep_eq_finsum h,
    exists_prod_lower_bound h, fun Γ _ _ hiso heven hfin hco =>
      ⟨prodModel h Γ hiso heven hfin hco, rfl⟩⟩⟩
  rw [sphere_eq_set h, Set.ncard_coe_finset, RegTree.card_sphere_even, shellSize_eq]
  exact ⟨finite_toSet _, rfl⟩

end Crit.Walk
