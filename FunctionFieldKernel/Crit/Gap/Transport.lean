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
# Integration over `H \ V` and mass transport

`integ M H φ` is the sum of an `H`-invariant function `φ` over the `H`-orbits in `V`, each
weighted by the inverse order of its stabilizer. The main result is `integ_row`: averaging
against the kernel preserves this integral.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace Crit.Gap

noncomputable section

variable {Γ V : Type} [Group Γ] [MulAction Γ V]

/-! ### Sums over right cosets -/

/-- `f` is invariant under left multiplication by `H`. -/
def LeftInv (H : Subgroup Γ) (f : Γ → ℝ) : Prop := ∀ h ∈ H, ∀ g, f (h * g) = f g

/-- The sum of `f` over the right cosets of `H`. -/
def csum (H : Subgroup Γ) (f : Γ → ℝ) : ℝ := ∑ᶠ c : Γ ⧸ H, f c.out⁻¹

theorem LeftInv.out {H : Subgroup Γ} {f : Γ → ℝ} (hf : LeftInv H f) (g : Γ) :
    f (((g⁻¹ : Γ) : Γ ⧸ H).out)⁻¹ = f g := by
  have h := QuotientGroup.eq.1 (QuotientGroup.out_eq' ((g⁻¹ : Γ) : Γ ⧸ H))
  have := hf _ h g
  rwa [inv_mul_cancel_right] at this

theorem csum_eq_sum (H : Subgroup Γ) [Fintype (Γ ⧸ H)] (f : Γ → ℝ) :
    csum H f = ∑ c : Γ ⧸ H, f c.out⁻¹ := finsum_eq_sum_of_fintype _

theorem csum_mul_right {H : Subgroup Γ} [H.FiniteIndex] {f : Γ → ℝ} (hf : LeftInv H f)
    (a : Γ) : csum H (fun g => f (g * a)) = csum H f := by
  let := H.fintypeQuotientOfFiniteIndex
  rw [csum_eq_sum, csum_eq_sum]
  refine Fintype.sum_equiv (MulAction.toPerm a⁻¹) _ _ fun c => ?_
  change f (c.out⁻¹ * a) = f ((a⁻¹ • c).out)⁻¹
  have e : a⁻¹ • c = (((c.out⁻¹ * a)⁻¹ : Γ) : Γ ⧸ H) := by
    rw [mul_inv_rev, inv_inv, ← smul_eq_mul, MulAction.Quotient.mk_smul_out]
  rw [e, hf.out]

theorem le_csum {H : Subgroup Γ} [H.FiniteIndex] {f : Γ → ℝ} (hf : LeftInv H f)
    (h0 : ∀ g, 0 ≤ f g) (g : Γ) : f g ≤ csum H f := by
  let := H.fintypeQuotientOfFiniteIndex
  rw [csum_eq_sum, ← hf.out g]
  exact Finset.single_le_sum (f := fun c : Γ ⧸ H => f c.out⁻¹) (fun _ _ => h0 _)
    (Finset.mem_univ _)

theorem csum_le {H : Subgroup Γ} [H.FiniteIndex] {f : Γ → ℝ} {B : ℝ} (hf : ∀ g, f g ≤ B) :
    csum H f ≤ H.index * B := by
  let := H.fintypeQuotientOfFiniteIndex
  rw [csum_eq_sum, Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  calc ∑ c : Γ ⧸ H, f c.out⁻¹ ≤ ∑ _c : Γ ⧸ H, B := Finset.sum_le_sum fun _ _ => hf _
    _ = _ := by simp

theorem csum_nonneg {H : Subgroup Γ} [H.FiniteIndex] {f : Γ → ℝ} (hf : ∀ g, 0 ≤ f g) :
    0 ≤ csum H f := by
  let := H.fintypeQuotientOfFiniteIndex
  rw [csum_eq_sum]; exact Finset.sum_nonneg fun _ _ => hf _

theorem csum_mono {H : Subgroup Γ} [H.FiniteIndex] {f f' : Γ → ℝ} (hf : ∀ g, f g ≤ f' g) :
    csum H f ≤ csum H f' := by
  let := H.fintypeQuotientOfFiniteIndex
  rw [csum_eq_sum, csum_eq_sum]; exact Finset.sum_le_sum fun _ _ => hf _

theorem csum_add {H : Subgroup Γ} [H.FiniteIndex] (f f' : Γ → ℝ) :
    csum H (fun g => f g + f' g) = csum H f + csum H f' := by
  let := H.fintypeQuotientOfFiniteIndex
  simp only [csum_eq_sum, Finset.sum_add_distrib]

theorem csum_mul_left {H : Subgroup Γ} [H.FiniteIndex] (r : ℝ) (f : Γ → ℝ) :
    csum H (fun g => r * f g) = r * csum H f := by
  let := H.fintypeQuotientOfFiniteIndex
  simp only [csum_eq_sum, Finset.mul_sum]

theorem csum_sum {ι : Type} {H : Subgroup Γ} [H.FiniteIndex] (s : Finset ι) (f : ι → Γ → ℝ) :
    csum H (fun g => ∑ i ∈ s, f i g) = ∑ i ∈ s, csum H (f i) := by
  let := H.fintypeQuotientOfFiniteIndex
  simp only [csum_eq_sum]; exact Finset.sum_comm

/-! ### The integral over `H \ V` -/

variable (M : Model Γ V)

/-- The integral of an `H`-invariant function over `H \ V`. -/
def integ (H : Subgroup Γ) (φ : V → ℝ) : ℝ :=
  ∑ b ∈ M.base, csum H (fun g => φ (g • b)) / stabCard Γ b

theorem indNormSq_eq {E : Type} [NormedAddCommGroup E] (H : Subgroup Γ) (Ψ : V → E) :
    M.indNormSq H Ψ = integ M H (fun x => ‖Ψ x‖ ^ 2) := rfl

/-- `φ` is invariant under `H`. -/
def Inv (H : Subgroup Γ) (φ : V → ℝ) : Prop := ∀ h ∈ H, ∀ x, φ (h • x) = φ x

theorem Inv.leftInv {H : Subgroup Γ} {φ : V → ℝ} (hφ : Inv H φ) (b : V) :
    LeftInv H (fun g => φ (g • b)) := fun h hh g => by simp only [mul_smul, hφ h hh]

theorem finite_stab (M : Model Γ V) (x : V) : {g : Γ | g • x = x}.Finite := by
  have := M.finite_stab x
  exact Set.toFinite (MulAction.stabilizer Γ x : Set Γ)

theorem finite_trans (M : Model Γ V) (x y : V) : {g : Γ | g • x = y}.Finite := by
  by_cases hx : ∃ g : Γ, g • x = y
  · obtain ⟨g₀, rfl⟩ := hx
    refine ((finite_stab M x).image (g₀ * ·)).subset fun g hg => ⟨g₀⁻¹ * g, ?_, by simp⟩
    simp only [Set.mem_ofPred_eq] at hg ⊢
    rw [mul_smul, hg, inv_smul_smul]
  · exact Set.finite_empty.subset fun g hg => hx ⟨g, hg⟩

/-- The finite set of `g` with `g • x = y`. -/
def trans (M : Model Γ V) (x y : V) : Finset Γ := (finite_trans M x y).toFinset

@[simp] theorem mem_trans (M : Model Γ V) {x y : V} {g : Γ} : g ∈ trans M x y ↔ g • x = y := by simp [trans]

theorem card_trans_self (M : Model Γ V) (x : V) : (trans M x x).card = stabCard Γ x := by
  rw [stabCard, ← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun g => by simp [MulAction.mem_stabilizer_iff])

theorem card_trans (M : Model Γ V) (g₀ : Γ) (x : V) : (trans M x (g₀ • x)).card = stabCard Γ x := by
  rw [← card_trans_self M]
  refine Finset.card_nbij' (g₀⁻¹ * ·) (g₀ * ·) ?_ ?_ (fun _ _ => by simp) (fun _ _ => by simp)
  · intro g hg; simp only [Finset.mem_coe, mem_trans] at hg ⊢; rw [mul_smul, hg, inv_smul_smul]
  · intro g hg; simp only [Finset.mem_coe, mem_trans] at hg ⊢; rw [mul_smul, hg]

theorem stabCard_pos (M : Model Γ V) (x : V) : 0 < stabCard Γ x := by
  rw [← card_trans_self M]; exact Finset.card_pos.2 ⟨1, by simp⟩

theorem one_le_stabCard (M : Model Γ V) (x : V) : (1 : ℝ) ≤ stabCard Γ x := by
  exact_mod_cast stabCard_pos M x

variable {M}
variable {H : Subgroup Γ} [H.FiniteIndex]

theorem integ_nonneg {φ : V → ℝ} (hφ : ∀ x, 0 ≤ φ x) : 0 ≤ integ M H φ :=
  Finset.sum_nonneg fun _ _ => div_nonneg (csum_nonneg fun _ => hφ _) (Nat.cast_nonneg _)

theorem integ_mono {φ ψ : V → ℝ} (h : ∀ x, φ x ≤ ψ x) : integ M H φ ≤ integ M H ψ :=
  Finset.sum_le_sum fun _ _ =>
    div_le_div_of_nonneg_right (csum_mono fun _ => h _) (Nat.cast_nonneg _)

theorem integ_add (φ ψ : V → ℝ) : integ M H (fun x => φ x + ψ x) = integ M H φ + integ M H ψ := by
  simp only [integ, csum_add, add_div, Finset.sum_add_distrib]

theorem integ_mul_left (r : ℝ) (φ : V → ℝ) : integ M H (fun x => r * φ x) = r * integ M H φ := by
  simp only [integ, csum_mul_left, mul_div_assoc, Finset.mul_sum]

theorem integ_le {φ : V → ℝ} {B : ℝ} (hB : 0 ≤ B) (h : ∀ x, φ x ≤ B) :
    integ M H φ ≤ M.base.card * (H.index * B) := by
  calc integ M H φ ≤ ∑ _b ∈ M.base, (H.index * B : ℝ) := Finset.sum_le_sum fun b _ =>
        (div_le_iff₀ (by linarith [one_le_stabCard M b])).2 <| (csum_le fun g => h _).trans
          (le_mul_of_one_le_right (by positivity) (one_le_stabCard M b))
    _ = _ := by simp

/-- A nonnegative invariant function is bounded pointwise by its integral. -/
theorem le_integ {φ : V → ℝ} (hφ : Inv H φ) (h0 : ∀ x, 0 ≤ φ x) (x : V) :
    φ x ≤ (∑ b ∈ M.base, (stabCard Γ b : ℝ)) * integ M H φ := by
  obtain ⟨b, hb, g, rfl⟩ := M.exists_mem_base x
  have hpos : (0 : ℝ) < stabCard Γ b := by linarith [one_le_stabCard M b]
  have h1 : φ (g • b) ≤ csum H (fun g => φ (g • b)) := le_csum (hφ.leftInv b) (fun _ => h0 _) g
  have h2 : csum H (fun g => φ (g • b)) / stabCard Γ b ≤ integ M H φ :=
    Finset.single_le_sum (f := fun b => csum H (fun g => φ (g • b)) / stabCard Γ b)
      (fun _ _ => div_nonneg (csum_nonneg fun _ => h0 _) (Nat.cast_nonneg _)) hb
  have h3 : (stabCard Γ b : ℝ) ≤ ∑ b ∈ M.base, (stabCard Γ b : ℝ) :=
    Finset.single_le_sum (f := fun b => (stabCard Γ b : ℝ)) (fun _ _ => Nat.cast_nonneg _) hb
  rw [div_le_iff₀ hpos] at h2
  calc φ (g • b) ≤ integ M H φ * stabCard Γ b := h1.trans h2
    _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right h3 (integ_nonneg h0)

/-! ### Row averages -/

variable (M)

/-- The average of `f` against the row of the kernel at `x`. -/
def row (x : V) (f : V → ℝ) : ℝ := ∑ y ∈ M.supp x, M.kernel x y * f y

theorem sum_kernel_eq {x : V} {s t : Finset V} (hst : s ⊆ t)
    (hs : ∀ y, M.kernel x y ≠ 0 → y ∈ s) (f : V → ℝ) :
    ∑ y ∈ s, M.kernel x y * f y = ∑ y ∈ t, M.kernel x y * f y := by
  refine Finset.sum_subset hst fun y _ hy => ?_
  have : M.kernel x y = 0 := by by_contra h; exact hy (hs y h)
  simp [this]

theorem row_eq_sum {x : V} {s : Finset V} (hs : ∀ y, M.kernel x y ≠ 0 → y ∈ s) (f : V → ℝ) :
    row M x f = ∑ y ∈ s, M.kernel x y * f y := by
  classical
  rw [row, sum_kernel_eq M Finset.subset_union_left (M.mem_supp x),
    sum_kernel_eq M (Finset.subset_union_right (s₁ := M.supp x)) hs]

theorem row_smul (g : Γ) (x : V) (f : V → ℝ) : row M (g • x) f = row M x (fun y => f (g • y)) := by
  classical
  rw [row_eq_sum M (s := (M.supp x).image (g • ·)), Finset.sum_image (MulAction.injective g).injOn]
  · simp only [row, M.kernel_smul]
  · intro y hy
    refine Finset.mem_image.2 ⟨g⁻¹ • y, M.mem_supp _ _ ?_, smul_inv_smul _ _⟩
    rwa [← M.kernel_smul g, smul_inv_smul]

theorem row_const (x : V) (r : ℝ) : row M x (fun _ => r) = r := by
  rw [row, ← Finset.sum_mul, M.kernel_sum, one_mul]

theorem row_nonneg {x : V} {f : V → ℝ} (hf : ∀ y, 0 ≤ f y) : 0 ≤ row M x f :=
  Finset.sum_nonneg fun y _ => mul_nonneg (M.kernel_nonneg x y) (hf y)

theorem row_mono {x : V} {f f' : V → ℝ} (hf : ∀ y, f y ≤ f' y) : row M x f ≤ row M x f' :=
  Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hf y) (M.kernel_nonneg x y)

theorem row_add (x : V) (f f' : V → ℝ) : row M x (fun y => f y + f' y) = row M x f + row M x f' := by
  simp only [row, mul_add, Finset.sum_add_distrib]

theorem row_sub (x : V) (f f' : V → ℝ) : row M x (fun y => f y - f' y) = row M x f - row M x f' := by
  simp only [row, mul_sub, Finset.sum_sub_distrib]

theorem row_mul_left (x : V) (r : ℝ) (f : V → ℝ) : row M x (fun y => r * f y) = r * row M x f := by
  simp only [row, Finset.mul_sum, mul_left_comm]

theorem le_row {x y : V} {f : V → ℝ} (hf : ∀ y, 0 ≤ f y) : M.kernel x y * f y ≤ row M x f := by
  by_cases h : M.kernel x y = 0
  · rw [h, zero_mul]; exact row_nonneg M hf
  · exact Finset.single_le_sum (f := fun y => M.kernel x y * f y)
      (fun y _ => mul_nonneg (M.kernel_nonneg x y) (hf y)) (M.mem_supp x y h)

/-! ### Lifting rows to the group -/

open Classical in
/-- The group elements carrying one base point into the support of the row of another. -/
def lifts : Finset Γ :=
  M.base.biUnion fun b => M.base.biUnion fun b' => (M.supp b).biUnion fun y => trans M b' y

open Classical in
/-- A symmetric finite set of group elements covering every step between base orbits. -/
def dom : Finset Γ := lifts M ∪ (lifts M).image (·⁻¹)

theorem inv_mem_dom {a : Γ} (ha : a ∈ dom M) : a⁻¹ ∈ dom M := by
  classical
  simp only [dom, Finset.mem_union, Finset.mem_image] at ha ⊢
  rcases ha with ha | ⟨c, hc, rfl⟩
  · exact Or.inr ⟨a, ha, rfl⟩
  · exact Or.inl (by simpa using hc)

theorem mem_dom {b b' : V} (hb : b ∈ M.base) (hb' : b' ∈ M.base) {a : Γ}
    (ha : M.kernel b (a • b') ≠ 0) : a ∈ dom M := by
  classical
  refine Finset.mem_union_left _ ?_
  simp only [lifts, Finset.mem_biUnion, mem_trans]
  exact ⟨b, hb, b', hb', a • b', M.mem_supp _ _ ha, rfl⟩

/-- Summing `F (a • b')` over `a ∈ dom M` counts each point `stabCard Γ b'` times. -/
theorem sum_dom_smul [DecidableEq V] {b b' : V} (hb : b ∈ M.base) (hb' : b' ∈ M.base) (f : V → ℝ) :
    ∑ a ∈ dom M, M.kernel b (a • b') * f (a • b') =
      stabCard Γ b' * ∑ y ∈ (dom M).image (· • b'), M.kernel b y * f y := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := (· • b')) (t := (dom M).image (· • b'))
    (fun a ha => Finset.mem_image_of_mem _ ha), Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  obtain ⟨a₀, -, rfl⟩ := Finset.mem_image.1 hy
  rw [Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.1 ha).2], Finset.sum_const,
    nsmul_eq_mul]
  by_cases h : M.kernel b (a₀ • b') = 0
  · simp [h]
  · rw [← card_trans M a₀ b']
    congr 3
    ext a
    simp only [Finset.mem_filter, mem_trans, and_iff_right_iff_imp]
    intro e; exact mem_dom M hb hb' (e ▸ h)

/-- A row at a base point, written as a sum over base points and group elements. -/
theorem row_lift {b : V} (hb : b ∈ M.base) (f : V → ℝ) :
    row M b f = ∑ b' ∈ M.base, ∑ a ∈ dom M, M.kernel b (a • b') / stabCard Γ b' * f (a • b') := by
  classical
  have hterm : ∀ b' ∈ M.base, ∑ a ∈ dom M, M.kernel b (a • b') / stabCard Γ b' * f (a • b') =
      ∑ y ∈ (dom M).image (· • b'), M.kernel b y * f y := by
    intro b' hb'
    have hpos : (stabCard Γ b' : ℝ) ≠ 0 := by exact_mod_cast (stabCard_pos M b').ne'
    have : ∑ a ∈ dom M, M.kernel b (a • b') / stabCard Γ b' * f (a • b') =
        (∑ a ∈ dom M, M.kernel b (a • b') * f (a • b')) / stabCard Γ b' := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [this, sum_dom_smul M hb hb', mul_div_cancel_left₀ _ hpos]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_biUnion]
  · refine row_eq_sum M (fun y hy => ?_) f
    obtain ⟨b', hb', a, rfl⟩ := M.exists_mem_base y
    exact Finset.mem_biUnion.2 ⟨b', hb', Finset.mem_image_of_mem _ (mem_dom M hb hb' hy)⟩
  · intro b₁ h₁ b₂ h₂ hne
    refine Finset.disjoint_left.2 fun y hy₁ hy₂ => hne ?_
    obtain ⟨a₁, -, rfl⟩ := Finset.mem_image.1 hy₁
    obtain ⟨a₂, -, e⟩ := Finset.mem_image.1 hy₂
    exact M.base_unique b₁ h₁ b₂ h₂ (a₂⁻¹ * a₁) (by rw [mul_smul, ← e, inv_smul_smul])

/-- **Mass transport.** Averaging an `H`-invariant function against the kernel preserves its
integral over `H \ V`. -/
theorem integ_row {H : Subgroup Γ} [H.FiniteIndex] {φ : V → ℝ} (hφ : Inv H φ) :
    integ M H (fun x => row M x φ) = integ M H φ := by
  -- The contribution of each ordered pair of base points and each lift.
  let w : V → V → Γ → ℝ := fun b b' a => M.kernel b (a • b') / (stabCard Γ b * stabCard Γ b')
  let c : V → ℝ := fun b => csum H (fun g => φ (g • b))
  have h1 : integ M H (fun x => row M x φ) =
      ∑ b ∈ M.base, ∑ b' ∈ M.base, ∑ a ∈ dom M, w b b' a * c b' := by
    refine Finset.sum_congr rfl fun b hb => ?_
    have : (fun g : Γ => row M (g • b) φ) = fun g => ∑ b' ∈ M.base, ∑ a ∈ dom M,
        M.kernel b (a • b') / stabCard Γ b' * φ ((g * a) • b') := by
      funext g; simp only [row_smul, row_lift M hb, mul_smul]
    rw [this, csum_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [csum_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [csum_mul_left, csum_mul_right (hφ.leftInv b') a]
    simp only [w, c]; ring
  have h2 : integ M H φ = ∑ b' ∈ M.base, ∑ b ∈ M.base, ∑ a ∈ dom M, w b b' a * c b' := by
    refine Finset.sum_congr rfl fun b' hb' => ?_
    have hcol : ∑ b ∈ M.base, ∑ a ∈ dom M, w b b' a = 1 / stabCard Γ b' := by
      have := row_lift M hb' (fun _ => 1)
      rw [row_const] at this
      rw [this, Finset.sum_div]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_nbij' (·⁻¹) (·⁻¹) (fun a ha => inv_mem_dom M ha)
        (fun a ha => inv_mem_dom M ha) (by simp) (by simp) fun a _ => ?_
      have : M.kernel b' (a⁻¹ • b) = M.kernel b (a • b') := by
        rw [← M.kernel_smul a, smul_inv_smul, M.kernel_symm]
      simp only [w, this]; ring
    simp only [← Finset.sum_mul, hcol, c]; ring
  rw [h1, h2, Finset.sum_comm]

end

end Crit.Gap
