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

public import FunctionFieldKernel.Crit.Defs

/-!
# Basic properties of a model

Powers of the kernel, finiteness and bounded total mass of `μ_T`, and a uniform lower
bound for some power of the kernel on finitely many pairs of points.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace Crit.Walk

open Finset

theorem ind_pos' {p : Prop} (h : p) (a : ℝ) : ind p a = a := by simp [ind, h]

theorem ind_neg' {p : Prop} (h : ¬ p) (a : ℝ) : ind p a = 0 := by simp [ind, h]

theorem finsum_eq_sum' {α : Type*} (f : α → ℝ) (s : Finset α) (h : ∀ x, f x ≠ 0 → x ∈ s) :
    ∑ᶠ x, f x = ∑ x ∈ s, f x :=
  finsum_eq_sum_of_support_subset f fun x hx => h x hx

theorem kpow_zero_self {V : Type} (k : V → V → ℝ) (x : V) : kpow k 0 x x = 1 :=
  ind_pos' rfl 1

theorem kpow_zero_ne {V : Type} (k : V → V → ℝ) {x y : V} (h : x ≠ y) : kpow k 0 x y = 0 :=
  ind_neg' h 1

theorem kpow_succ_eq {V : Type} {k : V → V → ℝ} {s : V → Finset V}
    (hs : ∀ x y, k x y ≠ 0 → y ∈ s x) (t : ℕ) (x y : V) :
    kpow k (t + 1) x y = ∑ z ∈ s x, k x z * kpow k t z y :=
  finsum_eq_sum' _ _ fun z hz => hs x z (left_ne_zero_of_mul hz)

section
variable {Γ V : Type} [Group Γ] [MulAction Γ V] (M : Model Γ V)

open Classical in
/-- The points reachable in at most `t` steps. -/
noncomputable def reach : ℕ → V → Finset V
  | 0, x => {x}
  | t + 1, x => (M.supp x).biUnion (reach t)

theorem kpow_succ (t : ℕ) (x y : V) :
    kpow M.kernel (t + 1) x y = ∑ z ∈ M.supp x, M.kernel x z * kpow M.kernel t z y :=
  kpow_succ_eq M.mem_supp t x y

theorem mem_reach_of_kpow_ne {t : ℕ} {x y : V} (h : kpow M.kernel t x y ≠ 0) :
    y ∈ reach M t x := by
  classical
  induction t generalizing x with
  | zero =>
    rw [reach, mem_singleton]
    by_contra hne
    exact h (kpow_zero_ne _ (Ne.symm hne))
  | succ t ih =>
    rw [kpow_succ] at h
    obtain ⟨z, hz, hne⟩ := exists_ne_zero_of_sum_ne_zero h
    rw [reach, mem_biUnion]
    exact ⟨z, hz, ih (right_ne_zero_of_mul hne)⟩

theorem kpow_nonneg (t : ℕ) (x y : V) : 0 ≤ kpow M.kernel t x y := by
  induction t generalizing x with
  | zero =>
    by_cases h : x = y
    · subst h; rw [kpow_zero_self]; norm_num
    · rw [kpow_zero_ne _ h]
  | succ t ih =>
    rw [kpow_succ]
    exact sum_nonneg fun z _ => mul_nonneg (M.kernel_nonneg _ _) (ih z)

theorem sum_kpow_of_subset {t : ℕ} {x : V} {s : Finset V} (hs : reach M t x ⊆ s) :
    ∑ y ∈ s, kpow M.kernel t x y = 1 := by
  classical
  induction t generalizing x with
  | zero =>
    rw [sum_eq_single_of_mem x (hs (by simp [reach])) fun y _ hy => kpow_zero_ne _ hy.symm,
      kpow_zero_self]
  | succ t ih =>
    simp_rw [kpow_succ]
    rw [sum_comm, ← M.kernel_sum x]
    refine sum_congr rfl fun z hz => ?_
    rw [← mul_sum, ih (x := z) fun y hy => hs (by
      rw [reach, mem_biUnion]; exact ⟨z, hz, hy⟩), mul_one]

theorem finite_support_kpow (t : ℕ) (x : V) : (Function.support (kpow M.kernel t x)).Finite :=
  (reach M t x).finite_toSet.subset fun _ hy => mem_reach_of_kpow_ne M hy

theorem finsum_kpow (t : ℕ) (x : V) : ∑ᶠ y, kpow M.kernel t x y = 1 := by
  rw [finsum_eq_sum' _ (reach M t x) fun _ => mem_reach_of_kpow_ne M]
  exact sum_kpow_of_subset M subset_rfl

theorem mu_nonneg (T : ℕ) (g : Γ) : 0 ≤ M.mu T g :=
  div_nonneg (sum_nonneg fun _ _ => div_nonneg (kpow_nonneg M _ _ _) (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)

include M in
theorem finite_stab_set (b : V) : {g : Γ | g • b = b}.Finite :=
  Set.finite_coe_iff.mp (M.finite_stab b)

include M in
theorem finite_preimage (b : V) (s : Finset V) : {g : Γ | g • b ∈ s}.Finite := by
  have : {g : Γ | g • b ∈ s} = ⋃ y ∈ (s : Set V), {g : Γ | g • b = y} := by ext; simp
  rw [this]
  refine s.finite_toSet.biUnion fun y _ => ?_
  by_cases hy : ∃ g : Γ, g • b = y
  · obtain ⟨g₀, rfl⟩ := hy
    refine ((finite_stab_set M b).image (g₀ * ·)).subset fun g hg => ⟨g₀⁻¹ * g, ?_, by simp⟩
    have hg' : g • b = g₀ • b := hg
    change (g₀⁻¹ * g) • b = b
    rw [mul_smul, hg', inv_smul_smul]
  · exact Set.finite_empty.subset fun g hg => hy ⟨g, hg⟩

/-- A finite set containing the support of `μ_T`. -/
noncomputable def muSupp (T : ℕ) : Finset Γ :=
  (M.base.finite_toSet.biUnion fun b _ => finite_preimage M b (reach M T b)).toFinset

theorem mem_muSupp {T : ℕ} {g : Γ} : g ∈ muSupp M T ↔ ∃ b ∈ M.base, g • b ∈ reach M T b := by
  simp [muSupp]

theorem mem_muSupp_of_ne {T : ℕ} {g : Γ} (h : M.mu T g ≠ 0) : g ∈ muSupp M T := by
  obtain ⟨b, hb, hne⟩ := exists_ne_zero_of_sum_ne_zero (fun h0 => h (by rw [Model.mu, h0, zero_div]))
  exact (mem_muSupp M).mpr ⟨b, hb, mem_reach_of_kpow_ne M (fun h0 => hne (by rw [h0, zero_div]))⟩

theorem finite_support_mu (T : ℕ) : (Function.support (M.mu T)).Finite :=
  (muSupp M T).finite_toSet.subset fun _ hg => mem_muSupp_of_ne M hg

theorem mass_univ (T : ℕ) : M.mass T Set.univ = ∑ g ∈ muSupp M T, M.mu T g := by
  rw [Model.mass, finsum_mem_univ]
  exact finsum_eq_sum' _ _ fun _ => mem_muSupp_of_ne M

include M in
theorem card_fiber_le [DecidableEq V] (s : Finset Γ) (b y : V) :
    (s.filter fun g => g • b = y).card ≤ stabCard Γ b := by
  rcases (s.filter fun g => g • b = y).eq_empty_or_nonempty with h | ⟨g₀, hg₀⟩
  · rw [h]; exact Nat.zero_le _
  have hg₀' := (mem_filter.mp hg₀).2
  have := M.finite_stab b
  have hc : stabCard Γ b = (finite_stab_set M b).toFinset.card :=
    Nat.card_eq_card_finite_toFinset (finite_stab_set M b)
  rw [hc]
  refine card_le_card_of_injOn (g₀⁻¹ * ·) (fun g hg => ?_) (mul_right_injective _).injOn
  have hg' := (mem_filter.mp hg).2
  rw [mem_coe, Set.Finite.mem_toFinset]
  change (g₀⁻¹ * g) • b = b
  rw [mul_smul, hg', ← hg₀', inv_smul_smul]

theorem sum_orbit_le (T : ℕ) (s : Finset Γ) (b : V) :
    ∑ g ∈ s, kpow M.kernel T b (g • b) / stabCard Γ b ≤ 1 := by
  classical
  have := M.finite_stab b
  have hpos : (0 : ℝ) < stabCard Γ b := by
    have : 0 < stabCard Γ b := Nat.card_pos
    exact_mod_cast this
  rw [← sum_div, div_le_one hpos]
  rw [← sum_fiberwise_of_maps_to' (t := s.image (· • b)) (g := (· • b))
    (fun g hg => mem_image_of_mem _ hg) (kpow M.kernel T b)]
  calc ∑ y ∈ s.image (· • b), ∑ _g ∈ s with _g • b = y, kpow M.kernel T b y
      ≤ ∑ y ∈ s.image (· • b), stabCard Γ b * kpow M.kernel T b y := by
        refine sum_le_sum fun y _ => ?_
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_fiber_le M s b y)
          (kpow_nonneg M _ _ _)
    _ = stabCard Γ b * ∑ y ∈ s.image (· • b), kpow M.kernel T b y := by rw [mul_sum]
    _ ≤ stabCard Γ b * ∑ y ∈ s.image (· • b) ∪ reach M T b, kpow M.kernel T b y := by
        exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg subset_union_left
          fun y _ _ => kpow_nonneg M _ _ _) hpos.le
    _ = stabCard Γ b := by rw [sum_kpow_of_subset M subset_union_right, mul_one]

/-- The total mass of `μ_T` is at most one. -/
theorem mass_univ_le_one (T : ℕ) : M.mass T Set.univ ≤ 1 := by
  have hpos : (0 : ℝ) < M.base.card := by exact_mod_cast M.base_nonempty.card_pos
  rw [mass_univ]
  unfold Model.mu
  rw [← sum_div, div_le_one hpos, sum_comm]
  calc _ ≤ ∑ _b ∈ M.base, (1 : ℝ) := sum_le_sum fun b _ => sum_orbit_le M T _ b
    _ = M.base.card := by simp

theorem le_kpow_succ {t : ℕ} {x z y : V} (hz : 0 < M.kernel x z) :
    M.kernel x z * kpow M.kernel t z y ≤ kpow M.kernel (t + 1) x y := by
  rw [kpow_succ]
  exact single_le_sum (f := fun z => M.kernel x z * kpow M.kernel t z y)
    (fun z _ => mul_nonneg (M.kernel_nonneg _ _) (kpow_nonneg M _ _ _)) (M.mem_supp _ _ hz.ne')

theorem kpow_pos_of_le {s t : ℕ} {x y : V} (hst : s ≤ t) (h : 0 < kpow M.kernel s x y) :
    0 < kpow M.kernel t x y := by
  induction hst with
  | refl => exact h
  | step _ ih => exact (mul_pos (M.kernel_self_pos x) ih).trans_le (le_kpow_succ M (M.kernel_self_pos x))

theorem exists_kpow_pos {x y : V}
    (h : Relation.ReflTransGen (fun x y => 0 < M.kernel x y) x y) :
    ∃ t, 0 < kpow M.kernel t x y := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, by rw [kpow_zero_self]; norm_num⟩
  | head hxz _ ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨t + 1, (mul_pos hxz ht).trans_le (le_kpow_succ M hxz)⟩

/-- A uniform lower bound for some power of the kernel on a finite set of pairs. -/
theorem exists_lower_bound (P : Finset (V × V)) :
    ∃ (t₀ : ℕ) (c₀ : ℝ), 1 ≤ t₀ ∧ 0 < c₀ ∧ ∀ p ∈ P,
      Relation.ReflTransGen (fun x y => 0 < M.kernel x y) p.1 p.2 →
        c₀ ≤ kpow M.kernel t₀ p.1 p.2 := by
  classical
  let R := Relation.ReflTransGen (fun x y => 0 < M.kernel x y)
  let τ : V × V → ℕ := fun p => if h : R p.1 p.2 then (exists_kpow_pos M h).choose else 0
  let t₀ := P.sup τ + 1
  let w : V × V → ℝ := fun p => if R p.1 p.2 then kpow M.kernel t₀ p.1 p.2 else 1
  have hw : ∀ p ∈ P, 0 < w p := by
    intro p hp
    simp only [w]
    split_ifs with h
    · have hle : τ p ≤ t₀ := (le_sup (f := τ) hp).trans (Nat.le_succ _)
      simp only [τ, dite_eq_left h] at hle
      exact kpow_pos_of_le M hle (exists_kpow_pos M h).choose_spec
    · exact one_pos
  have hw1 : ∀ p ∈ P, w p ≤ 1 := by
    intro p hp
    simp only [w]
    split_ifs with h
    · have hpos : 0 < w p := hw p hp
      simp only [w, ite_eq_left h] at hpos
      rw [← sum_kpow_of_subset M (subset_refl (reach M t₀ p.1))]
      exact single_le_sum (fun y _ => kpow_nonneg M t₀ p.1 y) (mem_reach_of_kpow_ne M hpos.ne')
    · exact le_rfl
  refine ⟨t₀, ∏ p ∈ P, w p, Nat.le_add_left _ _, prod_pos hw, fun p hp h => ?_⟩
  have hwp : w p = kpow M.kernel t₀ p.1 p.2 := ite_eq_left h
  rw [← hwp, ← mul_prod_erase P w hp]
  exact mul_le_of_le_one_right (hw p hp).le
    (prod_le_one₀ (fun r hr => (hw r (mem_of_mem_erase hr)).le)
      fun r hr => hw1 r (mem_of_mem_erase hr))

end

/-- Basic properties of every model. -/
theorem modelBasics : ModelBasics := by
  intro Γ V _ _ M
  classical
  refine ⟨fun T x => ⟨finite_support_kpow M T x, kpow_nonneg M T x, finsum_kpow M T x⟩,
    fun T => ⟨finite_support_mu M T, mu_nonneg M T⟩, ⟨1, one_pos, mass_univ_le_one M⟩,
    fun S => ?_⟩
  let D : Finset V := (S ×ˢ M.base).image fun p => p.1 • p.2
  obtain ⟨t₀, c₀, ht, hc, h⟩ := exists_lower_bound M (D ×ˢ D)
  refine ⟨t₀, c₀, ht, hc, fun b hb b' hb' g hg g' hg' => h (g • b, g' • b') ?_⟩
  exact mem_product.mpr ⟨mem_image.mpr ⟨(g, b), mem_product.mpr ⟨hg, hb⟩, rfl⟩,
    mem_image.mpr ⟨(g', b'), mem_product.mpr ⟨hg', hb'⟩, rfl⟩⟩

end Crit.Walk
