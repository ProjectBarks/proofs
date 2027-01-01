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
public import FunctionFieldKernel.Crit.Tests.Orbit

/-!
# Powers of the kernel and the measure `μ_T`

The elementary facts about `kpow`, `Model.act`, `Model.mu` and `Model.mass` used in the proof
of Lemma 14.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace Crit.Tests

set_option linter.style.openClassical false
open Classical

noncomputable section

variable {Γ V : Type} [Group Γ] [MulAction Γ V] (M : Model Γ V)

theorem kernel_eq_zero {x y : V} (h : y ∉ M.supp x) : M.kernel x y = 0 :=
  not_not.mp fun h' => h (M.mem_supp x y h')

/-- A finite set containing the support of the row `kpow M.kernel T x`. -/
def powSupp : ℕ → V → Finset V
  | 0, x => {x}
  | t + 1, x => (M.supp x).biUnion (powSupp t)

theorem kpow_succ (t : ℕ) (x y : V) :
    kpow M.kernel (t + 1) x y = ∑ z ∈ M.supp x, M.kernel x z * kpow M.kernel t z y := by
  rw [kpow]
  refine finsum_eq_sum_of_support_subset _ fun z hz => M.mem_supp x z fun h => hz ?_
  simp [h]

theorem mem_powSupp {t : ℕ} {x y : V} (h : kpow M.kernel t x y ≠ 0) : y ∈ powSupp M t x := by
  induction t generalizing x with
  | zero =>
    simp only [kpow, ind] at h
    split_ifs at h with hxy
    · simp [powSupp, hxy]
    · exact absurd rfl h
  | succ t ih =>
    rw [kpow_succ] at h
    obtain ⟨z, hz, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact Finset.mem_biUnion.mpr ⟨z, hz, ih (right_ne_zero_of_mul hne)⟩

theorem kpow_nonneg (t : ℕ) (x y : V) : 0 ≤ kpow M.kernel t x y := by
  induction t generalizing x with
  | zero => simp only [kpow, ind]; split_ifs <;> norm_num
  | succ t ih =>
    rw [kpow_succ]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (M.kernel_nonneg x z) (ih z)

/-- Sums against a row of `kpow` do not depend on the finite superset of the support. -/
theorem sum_kpow_eq {E : Type} [AddCommMonoid E] [Module ℂ E] {t : ℕ} {x : V} {s : Finset V}
    (hs : powSupp M t x ⊆ s) (Ψ : V → E) :
    ∑ y ∈ s, (kpow M.kernel t x y : ℂ) • Ψ y =
      ∑ y ∈ powSupp M t x, (kpow M.kernel t x y : ℂ) • Ψ y := by
  refine (Finset.sum_subset hs fun y _ hy => ?_).symm
  rw [not_not.mp fun h => hy (mem_powSupp M h)]
  simp

theorem sum_kpow_succ {E : Type} [AddCommMonoid E] [Module ℂ E] (t : ℕ) (x : V) (Ψ : V → E) :
    ∑ y ∈ powSupp M (t + 1) x, (kpow M.kernel (t + 1) x y : ℂ) • Ψ y =
      ∑ z ∈ M.supp x, (M.kernel x z : ℂ) • ∑ y ∈ powSupp M t z, (kpow M.kernel t z y : ℂ) • Ψ y := by
  simp_rw [kpow_succ, Complex.ofReal_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [← sum_kpow_eq M (s := powSupp M (t + 1) x) (Finset.subset_biUnion_of_mem _ hz),
    Finset.smul_sum]
  simp [mul_smul]

theorem sum_kpow_zero {E : Type} [AddCommMonoid E] [Module ℂ E] (x : V) (Ψ : V → E) :
    ∑ y ∈ powSupp M 0 x, (kpow M.kernel 0 x y : ℂ) • Ψ y = Ψ x := by
  simp [powSupp, kpow, ind]

theorem sum_kpow (t : ℕ) (x : V) : ∑ y ∈ powSupp M t x, kpow M.kernel t x y = 1 := by
  have : ((∑ y ∈ powSupp M t x, kpow M.kernel t x y : ℝ) : ℂ) = 1 := by
    have key : ∀ t x, ∑ y ∈ powSupp M t x, (kpow M.kernel t x y : ℂ) • (1 : ℂ) = 1 := by
      intro t
      induction t with
      | zero => exact fun x => sum_kpow_zero M x _
      | succ t ih =>
        intro x
        rw [sum_kpow_succ]
        simp_rw [ih]
        simp only [smul_eq_mul, mul_one]
        exact_mod_cast M.kernel_sum x
    simpa using key t x
  exact_mod_cast this

section Act

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem iterate_act (t : ℕ) (Ψ : V → E) (x : V) :
    M.act^[t] Ψ x = ∑ y ∈ powSupp M t x, (kpow M.kernel t x y : ℂ) • Ψ y := by
  induction t generalizing x with
  | zero => rw [sum_kpow_zero]; rfl
  | succ t ih =>
    rw [sum_kpow_succ, Function.iterate_succ_apply']
    exact Finset.sum_congr rfl fun z _ => by rw [ih]

theorem equivariant_act {H : Subgroup Γ} {σ : URep H E} {Ψ : V → E} (hΨ : Equivariant σ Ψ) :
    Equivariant σ (M.act Ψ) := by
  intro h x
  rw [Model.act, Model.act, map_sum]
  have e₁ : ∑ y ∈ M.supp ((h : Γ) • x), (M.kernel ((h : Γ) • x) y : ℂ) • Ψ y =
      ∑ y ∈ M.supp ((h : Γ) • x) ∪ (M.supp x).image ((h : Γ) • ·),
        (M.kernel ((h : Γ) • x) y : ℂ) • Ψ y :=
    Finset.sum_subset Finset.subset_union_left fun y _ hy => by simp [kernel_eq_zero M hy]
  rw [e₁, ← Finset.sum_subset (Finset.subset_union_right)]
  · rw [Finset.sum_image fun a _ b _ hab => smul_left_cancel _ hab]
    exact Finset.sum_congr rfl fun y _ => by rw [M.kernel_smul, hΨ, map_smul]
  · intro y _ hy
    have : (h : Γ)⁻¹ • y ∉ M.supp x := fun hm => hy (Finset.mem_image.mpr ⟨_, hm, by simp⟩)
    have := kernel_eq_zero M this
    rw [← M.kernel_smul (h : Γ), smul_inv_smul] at this
    simp [this]

end Act

include M in
theorem finite_stab_set (x : V) : {g : Γ | g • x = x}.Finite :=
  Set.finite_coe_iff.mp (M.finite_stab x)

include M in
theorem finite_stab_sub (H : Subgroup Γ) (x : V) : {h : H | h • x = x}.Finite :=
  (finite_stab_set M x).preimage Subtype.val_injective.injOn

include M in
theorem card_transporter_eq (x : V) :
    (transporter (finite_stab_set M x) x).card = stabCard Γ x := by
  rw [stabCard, ← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun g => by simp [MulAction.mem_stabilizer_iff])

include M in
theorem card_transporter_sub_le (H : Subgroup Γ) (x : V) :
    (transporter (finite_stab_sub M H x) x).card ≤ stabCard Γ x := by
  rw [← card_transporter_eq M]
  exact Finset.card_le_card_of_injOn Subtype.val (fun h hh => by
    simp only [Finset.mem_coe, mem_transporter] at hh ⊢; exact hh)
    Subtype.val_injective.injOn

include M in
theorem stabCard_pos (x : V) : (0 : ℝ) < stabCard Γ x := by
  have := M.finite_stab x
  exact_mod_cast Nat.card_pos

theorem base_card_pos : (0 : ℝ) < M.base.card := by exact_mod_cast M.base_nonempty.card_pos

/-- The weight of the term of `b` in `μ_T`. -/
def wt (b : V) : ℝ := 1 / (stabCard Γ b * M.base.card)

theorem wt_nonneg (b : V) : 0 ≤ wt M b := by unfold wt; positivity

theorem mu_eq (T : ℕ) (g : Γ) :
    M.mu T g = ∑ b ∈ M.base, wt M b * kpow M.kernel T b (g • b) := by
  rw [Model.mu, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold wt; ring

/-- A finite set containing the support of `μ_T`. -/
def muSupp (T : ℕ) : Finset Γ :=
  M.base.biUnion fun b => preimageFinset (finite_stab_set M b) (powSupp M T b)

theorem mu_nonneg (T : ℕ) (g : Γ) : 0 ≤ M.mu T g := by
  rw [mu_eq]
  exact Finset.sum_nonneg fun b _ => mul_nonneg (wt_nonneg M b) (kpow_nonneg M T _ _)

theorem mem_muSupp {T : ℕ} {g : Γ} (h : M.mu T g ≠ 0) : g ∈ muSupp M T := by
  rw [mu_eq] at h
  obtain ⟨b, hb, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact Finset.mem_biUnion.mpr
    ⟨b, hb, mem_preimageFinset.mpr (mem_powSupp M (right_ne_zero_of_mul hne))⟩

theorem mass_eq (T : ℕ) (A : Set Γ) : M.mass T A = ∑ g ∈ muSupp M T with g ∈ A, M.mu T g := by
  refine finsum_mem_eq_sum_of_inter_support_eq _ ?_
  ext g
  simp only [Set.mem_inter_iff, Finset.coe_filter, Set.mem_ofPred_eq, Function.mem_support]
  exact ⟨fun h => ⟨⟨mem_muSupp M h.2, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩

/-- Regrouping a weighted sum against `μ_T` over a finite set of group elements. -/
theorem sum_mu_mul {A : Type} [Group A] [MulAction A V] (f : A → Γ)
    (hf : ∀ (a : A) (x : V), a • x = f a • x) (hfin : ∀ x, {a : A | a • x = x}.Finite)
    (T : ℕ) (s : Finset A) (hs : ∀ a, M.mu T (f a) ≠ 0 → a ∈ s) (u : A → ℝ) :
    ∑ a ∈ s, M.mu T (f a) * u a = ∑ b ∈ M.base, wt M b *
      ∑ a ∈ preimageFinset (hfin b) (powSupp M T b), kpow M.kernel T b (a • b) * u a := by
  simp_rw [mu_eq, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [Finset.mul_sum]
  simp_rw [hf]
  let F := fun a : A => wt M b * (kpow M.kernel T b (f a • b) * u a)
  let s' := preimageFinset (hfin b) (powSupp M T b)
  have z : ∀ a, F a ≠ 0 → kpow M.kernel T b (f a • b) ≠ 0 := fun a h =>
    left_ne_zero_of_mul (right_ne_zero_of_mul h)
  have e₁ : ∑ a ∈ s, F a = ∑ a ∈ s ∩ s', F a := (Finset.sum_subset Finset.inter_subset_left
    fun a ha hn => not_not.mp fun h => hn (Finset.mem_inter.mpr
      ⟨ha, mem_preimageFinset.mpr (by rw [hf]; exact mem_powSupp M (z a h))⟩)).symm
  have e₂ : ∑ a ∈ s', F a = ∑ a ∈ s ∩ s', F a := (Finset.sum_subset Finset.inter_subset_right
    fun a ha hn => not_not.mp fun h => hn (Finset.mem_inter.mpr ⟨hs a ?_, ha⟩)).symm
  · exact e₁.trans e₂.symm
  · rw [mu_eq]
    have hw : 0 < wt M b := lt_of_le_of_ne (wt_nonneg M b) (left_ne_zero_of_mul h).symm
    have hk : 0 < kpow M.kernel T b (f a • b) :=
      lt_of_le_of_ne (kpow_nonneg M T _ _) (z a h).symm
    exact (Finset.sum_pos' (s := M.base) (f := fun b => wt M b * kpow M.kernel T b (f a • b))
      (fun b _ => mul_nonneg (wt_nonneg M b) (kpow_nonneg M T _ _))
      ⟨b, hb, mul_pos hw hk⟩).ne'

theorem sum_wt : ∑ b ∈ M.base, wt M b * stabCard Γ b = 1 := by
  have : ∀ b ∈ M.base, wt M b * stabCard Γ b = 1 / M.base.card := fun b _ => by
    have := (stabCard_pos M b).ne'
    unfold wt; field_simp
  rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
  have := (base_card_pos M).ne'
  field_simp

theorem mass_univ_le_one (T : ℕ) : M.mass T Set.univ ≤ 1 := by
  have := sum_mu_mul M (A := Γ) id (fun _ _ => rfl) (finite_stab_set M) T (muSupp M T)
    (fun a => mem_muSupp M) (fun _ => 1)
  simp only [mul_one, id] at this
  rw [mass_eq]
  simp only [Set.mem_univ, Finset.filter_true]
  rw [this, ← sum_wt M]
  refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (wt_nonneg M b)
  have := sum_weight_le (finite_stab_set M b) (powSupp M T b) (kpow M.kernel T b)
    fun y _ => kpow_nonneg M T b y
  rwa [sum_kpow, mul_one, card_transporter_eq M] at this

end

end Crit.Tests
