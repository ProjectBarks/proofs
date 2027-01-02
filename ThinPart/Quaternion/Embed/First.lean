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

-- Copied from an earlier Lean development on quaternion groups from the same proof search.

public import ThinPart.Quaternion.Embed.Sel
public import ThinPart.Quaternion.Squares.Fresh

@[expose] public section

set_option linter.all false

/-!
# The first inequality for quadratic extensions

If `q` places of `S ∪ Inf` split in `K(√F)`, the norms of good elements of `K(√F)` fill at
least `2 ^ (q + 1)` square classes. This is the first inequality of class field theory for
quadratic extensions (J. S. Milne, *Class Field Theory*, v4.03, Chapter VII, §4), proved with
the good elements and the logarithmic map of `ThinPart.Quaternion.Squares`. The lemmas `even_ord_nm'`,
`trq_of_ker` and `finite_dif_ker` adapt arguments of `ThinPart.Quaternion.Squares.Quad` and
`ThinPart.Quaternion.Squares.Fresh`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace GapTheory.QF.Embed

open Subgroup NumberField GapTheory.QF.Squares InfinitePlace

variable {K : Type} [Field K] [NumberField K]

/-- The place `i` splits in `K(√F)`. -/
def Spl {S : Finset (Pl K)} (F : K) : Idx S → Prop
  | .inl p => SplitAt p.1 F
  | .inr w => SplitInf w F

/-- The number of places of `S ∪ Inf` that do not split in `K(√F)`. -/
def nns (S : Finset (Pl K)) (F : K) : ℕ := Nat.card {i : Idx S // ¬ Spl F i}

theorem card_idx (S : Finset (Pl K)) : Nat.card (Idx S) = npl S := by
  simp [npl, Nat.card_eq_fintype_card]

theorem card_spl_add (S : Finset (Pl K)) (F : K) :
    Nat.card {i : Idx S // Spl F i} + nns S F = npl S := by
  classical
  rw [← card_idx, nns, ← Nat.card_sum, Nat.card_congr (Equiv.sumCompl _)]

/-- Hypotheses on the set of places. -/
structure Base (S : Finset (Pl K)) : Prop where
  gen : GenCl S
  odd : ∀ v ∉ S, (2 : 𝓞 K) ∉ v.asIdeal

theorem Base.mono {S T : Finset (Pl K)} (h : Base S) (hT : S ⊆ T) : Base T :=
  ⟨h.gen.mono hT, fun v hv => h.odd v fun h' => hv (hT h')⟩

theorem even_ord_nm' {F : K} {v : Pl K} {α : QF F} (h2 : (2 : 𝓞 K) ∉ v.asIdeal)
    (hα : nm α ≠ 0) (h : IntAt v (trq α)) (hF : Even (ord v F)) : Even (ord v (nm α)) := by
  obtain ⟨k, hk⟩ := hF
  rcases exists_unit_part h2 hα h with ⟨-, h⟩ | ⟨-, -, h⟩
  · exact ⟨ord v α.re, by omega⟩
  · exact ⟨k + ord v α.im, by omega⟩

variable {F : K} [Fact (¬ IsSquare F)] {S : Finset (Pl K)}

variable (F) in
/-- The norm on `K(√F)ˣ`. -/
def nmU : (QE F)ˣ →* Kˣ where
  toFun α := Units.mk0 (nm (toQ (α : QE F))) (nmE_ne_zero α.ne_zero)
  map_one' := Units.ext (by simp)
  map_mul' α β := Units.ext (by simp [nm_mul])

@[simp] theorem val_nmU (α : (QE F)ˣ) : (nmU F α : K) = nm (toQ (α : QE F)) := rfl

variable (F) in
/-- Conjugation on `K(√F)ˣ`. -/
def cjU : (QE F)ˣ →* (QE F)ˣ := Units.map ((cjE (F := F) : QE F ≃ₐ[K] QE F) : QE F →* QE F)

@[simp] theorem val_cjU (α : (QE F)ˣ) : (cjU F α : QE F) = cjE (α : QE F) := rfl

theorem val_dif (α : (QE F)ˣ) : (dif (cjU F) α : QE F) = quoE (α : QE F) := by
  rw [dif_apply, Units.val_div_eq_div_val, val_cjU, div_eq_iff (cjE_ne_zero α.ne_zero),
    quoE_mul _ α.ne_zero]

variable (F S) in
/-- Good elements. -/
def gd : Subgroup (QE F)ˣ where
  carrier := {α | Good S (toQ (α : QE F))}
  one_mem' := by
    show Good S (toQ ((1 : (QE F)ˣ) : QE F)); rw [Units.val_one, map_one]; exact good_one
  mul_mem' {α β} hα hβ := by
    show Good S (toQ ((α * β : (QE F)ˣ) : QE F)); rw [Units.val_mul, map_mul]; exact Good.mul hα hβ
  inv_mem' {α} hα := by
    show Good S (toQ ((α⁻¹ : (QE F)ˣ) : QE F))
    have h0 := nmE_ne_zero α.ne_zero
    have : (α⁻¹ : (QE F)ˣ).val = scE (nm (toQ (α : QE F)))⁻¹ * cjE (α : QE F) := by
      rw [Units.val_inv_eq_inv_val, show (scE (nm (toQ (α : QE F)))⁻¹ : QE F) =
        (scE (nm (toQ (α : QE F))))⁻¹ from map_inv₀ _ _, inv_mul_eq_div,
        eq_div_iff (scE_ne_zero h0), ← mul_cjE, inv_mul_cancel_left₀ α.ne_zero]
    rw [this, map_mul]
    exact (good_sc (inv_ne_zero h0)).mul (Good.conj hα)

theorem mem_gd {α : (QE F)ˣ} : α ∈ gd F S ↔ Good S (toQ (α : QE F)) := Iff.rfl

/-- A good element as a unit. -/
def mkU {α : QE F} (h : Good S (toQ α)) : (QE F)ˣ := Units.mk0 α (ne_zero_of_good h)

variable (F S) in
/-- The logarithmic map on `K(√F)ˣ`. -/
def lamU : (QE F)ˣ →* Multiplicative (Idx S → ℝ) where
  toFun α := Multiplicative.ofAdd (lam S (α : QE F))
  map_one' := congrArg Multiplicative.ofAdd lam_one
  map_mul' α β := congrArg Multiplicative.ofAdd (lam_mul α.ne_zero β.ne_zero)

theorem img_lamU : img (lamU F S) (gd F S) = lamG S F := by
  ext l
  constructor
  · rintro ⟨α, hα, rfl⟩; exact ⟨α, hα, rfl⟩
  · rintro ⟨α, hα, rfl⟩; exact ⟨mkU hα, hα, rfl⟩

theorem mem_lamU_ker {α : (QE F)ˣ} : α ∈ (lamU F S).ker ↔ lam S (α : QE F) = 0 :=
  ⟨fun h => congrArg Multiplicative.toAdd h, fun h => congrArg Multiplicative.ofAdd h⟩

theorem half_gd {α : (QE F)ˣ} (hα : α ∈ gd F S) (h : nmU F α ∈ sqs Kˣ) :
    ∃ δ ∈ gd F S, lamU F S α = lamU F S δ ^ 2 ∧ dif (cjU F) α = dif (cjU F) δ ^ 2 := by
  obtain ⟨n, hn⟩ := mem_sqs_units.1 h
  obtain ⟨δ, c, hδ, hc, h'⟩ := Good.half (mem_gd.1 hα) hn
  let δ' : (QE F)ˣ := mkU (α := ⟨δ⟩) hδ
  let c' : (QE F)ˣ := Units.mk0 (scE c) (scE_ne_zero hc)
  have heq : δ' ^ 2 = c' * α := Units.ext (by rw [sq]; exact toQ.injective h')
  refine ⟨δ', hδ, ?_, ?_⟩
  · rw [← map_pow, heq, map_mul, show lamU F S c' = 1 from mem_lamU_ker.2 (lam_sc c), one_mul]
  · rw [← map_pow, heq, map_mul, show dif (cjU F) c' = 1 from ?_, one_mul]
    rw [dif_apply, div_eq_one]; exact Units.ext (cjE_sc c).symm

/-! ### The torsion part -/

theorem trq_of_ker {α : (QE F)ˣ} (hα : α ∈ gd F S) (h0 : lam S (α : QE F) = 0) :
    IsIntegral ℤ (trq (toQ (α : QE F))) ∧ ∀ w : InfinitePlace K, w (trq (toQ (α : QE F))) ≤ 2 := by
  have hα0 := α.ne_zero
  have c3 : ∀ i, lv i (quoE (α : QE F)) = 0 := fun i => by rw [← lam_eq i hα0, h0]; rfl
  have c2 : ∀ i : Idx S, lv i (cjE (quoE (α : QE F))) = 0 := fun i => by
    rw [lv_cj_quoE i hα0, h0]; simp
  constructor
  · apply isIntegral_iff_up.2
    apply exists_coe_of_intAt
    intro p
    by_cases hp : p ∈ S
    · rw [← (abv_above (F := F) p).intAt_iff, ← quoE_add]
      have d3 := c3 (.inl ⟨p, hp⟩)
      have d2 := c2 (.inl ⟨p, hp⟩)
      simp only [lv, Int.cast_eq_zero] at d2 d3
      exact IntAt.add _ (intAt_of_nonneg _ d3.ge) (intAt_of_nonneg _ d2.ge)
    · exact hα.2 p hp
  · intro w
    have key : ∀ {x : QE F}, x ≠ 0 → wlog (abvI F w) x = 0 → abvI F w x = 1 := fun {x} hx h => by
      rw [wlog, mul_eq_zero, Real.log_eq_zero] at h
      rcases h with h | h | h | h
      · exact absurd h (mult_pos' _).ne'
      · exact absurd h (pos_iff.2 hx).ne'
      · exact h
      · linarith [apply_nonneg (abvI F w) x]
    rw [← abvI_sc (F := F) w, ← quoE_add]
    have := (abvI F w).1.add_le (quoE (α : QE F)) (cjE (quoE (α : QE F)))
    change abvI F w _ ≤ abvI F w _ + abvI F w _ at this
    rw [key (quoE_ne_zero hα0) (c3 (.inr w)),
      key (cjE_ne_zero (quoE_ne_zero hα0)) (c2 (.inr w))] at this
    linarith

theorem finite_dif_ker : Finite ((gd F S ⊓ (lamU F S).ker).map (dif (cjU F))) := by
  let T : Set K := {x | IsIntegral ℤ x ∧ ∀ φ : K →+* ℂ, ‖φ x‖ ≤ 2}
  have hT : T.Finite := Embeddings.finite_of_norm_le K ℂ 2
  have hfib : ∀ t : K, {γ : QE F | ∃ α : QE F, α ≠ 0 ∧ trq (toQ α) = t ∧ quoE α = γ}.Finite := by
    intro t
    by_cases h : ∃ α : QE F, α ≠ 0 ∧ trq (toQ α) = t
    · obtain ⟨α, hα, rfl⟩ := h
      refine ((Set.finite_singleton (cjE (quoE α))).insert (quoE α)).subset ?_
      rintro _ ⟨β, hβ, h', rfl⟩
      exact quoE_cases hα hβ h'.symm
    · exact Set.finite_empty.subset fun _ ⟨α, hα, h', _⟩ => h ⟨α, hα, h'⟩
  refine Set.Finite.of_finite_image (f := fun γ : (QE F)ˣ => (γ : QE F))
    ((hT.biUnion fun t _ => hfib t).subset ?_) Units.val_injective.injOn
  rintro _ ⟨_, ⟨α, ⟨hα, hk⟩, rfl⟩, rfl⟩
  obtain ⟨h1, h2⟩ := trq_of_ker hα (mem_lamU_ker.1 hk)
  exact Set.mem_biUnion (x := trq (toQ (α : QE F))) ⟨h1, fun φ => h2 (mk φ)⟩
    ⟨α, α.ne_zero, rfl, (val_dif α).symm⟩

/-- Some good element in the kernel of the logarithmic map has nonsquare norm. -/
theorem exists_ker_nonsq : ∃ α ∈ gd F S ⊓ (lamU F S).ker, nmU F α ∉ sqs Kˣ := by
  by_contra! H
  have := finite_dif_ker (S := S) (F := F)
  set Γ := (gd F S ⊓ (lamU F S).ker).map (dif (cjU F))
  have hΓ : dbl Γ = Γ := by
    refine le_antisymm (dbl_le _) ?_
    rintro _ ⟨α, hα, rfl⟩
    obtain ⟨δ, hδ, h1, h2⟩ := half_gd hα.1 (H α hα)
    exact ⟨_, ⟨δ, ⟨hδ, mem_ker_of_sq (by rw [MonoidHom.mem_ker, map_pow, ← h1]; exact hα.2)⟩, rfl⟩, h2.symm⟩
  have h1 := relIndex_dbl_of_finite (Z := Γ)
  rw [hΓ, relIndex_self] at h1
  let r : (QE F)ˣ := mkU (good_rtE (S := S) (F := F))
  have hr : (-1 : (QE F)ˣ) ∈ Γ := by
    refine ⟨r, ⟨good_rtE, mem_lamU_ker.2 lam_rt⟩, ?_⟩
    rw [dif_apply, div_eq_iff_eq_mul]
    apply Units.ext
    change rtE F = -1 * cjE (rtE F)
    rw [cjE_rtE]; ring
  rw [card_ker_sq Γ hr] at h1
  omega

/-! ### The rank part -/

/-- The split places. -/
abbrev SplIdx (S : Finset (Pl K)) (F : K) :=
  {p : S // SplitAt p.1 F} ⊕ {w : InfinitePlace K // SplitInf w F}

theorem card_splIdx : Nat.card (SplIdx S F) = Nat.card {i : Idx S // Spl F i} :=
  Nat.card_congr (Equiv.subtypeSum (p := Spl (S := S) F)).symm

variable (F S) in
/-- Restriction to the split places. -/
def restr : (Idx S → ℝ) →ₗ[ℝ] (SplIdx S F → ℝ) :=
  LinearMap.funLeft ℝ ℝ (Sum.map Subtype.val Subtype.val)

open NumberField.Units NumberField.Units.dirichletUnitTheorem in
theorem exists_inf_span (y : {w : InfinitePlace K // SplitInf w F} → ℝ) :
    ∃ x ∈ (Submodule.span ℝ (lamG S F : Set (Idx S → ℝ))).map (restr F S),
      (∀ a, x (.inl a) = 0) ∧ ∀ b, x (.inr b) = y b := by
  classical
  let W := (Submodule.span ℝ (lamG S F : Set (Idx S → ℝ))).map (restr F S)
  let φ : logSpace (QE F) →ₗ[ℝ] (SplIdx S F → ℝ) := LinearMap.pi fun i => match i with
    | .inl _ => 0
    | .inr w => coord (abvI F w.1) - coord (cjW (abvI F w.1))
  have hφ : ∀ x, φ x ∈ W := by
    have : Submodule.span ℝ (unitLattice (QE F) : Set (logSpace (QE F))) ≤ W.comap φ := by
      rw [Submodule.span_le]
      rintro _ ⟨u, -, rfl⟩
      obtain ⟨hg, h0⟩ := unit_good (S := S) u.toMul
      refine ⟨_, Submodule.subset_span (lam_mem hg), ?_⟩
      ext (p | w)
      · exact h0 p.1
      · change lam S _ (.inr w.1) = (coord (abvI F w.1) - coord (cjW (abvI F w.1))) _
        rw [lam_inr, LinearMap.sub_apply]
        erw [coord_unit, coord_unit]
        rfl
    rw [unitLattice_span_eq_top] at this
    exact fun x => this Submodule.mem_top
  let g : InfinitePlace (QE F) → ℝ := fun V => ∑ w : {w : InfinitePlace K // SplitInf w F},
    ((if V = abvI F w.1 then y w / 2 else 0) - (if V = cjW (abvI F w.1) then y w / 2 else 0))
  have hg : ∑ V, g V = 0 := by
    simp only [g]
    rw [Finset.sum_comm]
    simp [Finset.sum_sub_distrib]
  have hne : ∀ w : {w : InfinitePlace K // SplitInf w F}, cjW (abvI F w.1) ≠ abvI F w.1 :=
    fun w => cjW_ne (abvI_comap w.1) w.2
  refine ⟨_, hφ fun V => g V.1, fun a => rfl, fun w => ?_⟩
  change (coord (abvI F w.1) - coord (cjW (abvI F w.1))) _ = _
  rw [LinearMap.sub_apply, coord_restrict g hg, coord_restrict g hg]
  simp only [g]
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single w]
  · simp [hne w, (hne w).symm]
  · intro w' _ hw'
    have key : ∀ V V' : InfinitePlace (QE F), V.comap (algebraMap K (QE F)) = w.1 →
        V'.comap (algebraMap K (QE F)) = w'.1 → V ≠ V' := fun V V' h h' h2 =>
      hw' (Subtype.ext (h'.symm.trans (h2 ▸ h)))
    have c1 := abvI_comap (F := F) w.1
    have c2 := abvI_comap (F := F) w'.1
    have d1 := (cjW_comap _).trans c1
    have d2 := (cjW_comap _).trans c2
    simp [key _ _ c1 c2, key _ _ c1 d2, key _ _ d1 c2, key _ _ d1 d2]
  · simp

theorem restr_span : (Submodule.span ℝ (lamG S F : Set (Idx S → ℝ))).map (restr F S) = ⊤ := by
  refine span_sum_eq_top _ (fun p => ?_) exists_inf_span
  obtain ⟨α, hα, h1, h2⟩ := exists_gen_fin p.1 p.2
  exact ⟨_, ⟨_, Submodule.subset_span (lam_mem hα), rfl⟩, h1,
    fun q hq => h2 q.1 fun h => hq (Subtype.ext h)⟩

/-! ### Conclusion -/

/-- Norms of good elements, modulo squares. -/
def gn (F : K) [Fact (¬ IsSquare F)] (S : Finset (Pl K)) : Subgroup Kˣ := (gd F S).map (nmU F) ⊔ sqs Kˣ

theorem sqs_le_gn (F : K) [Fact (¬ IsSquare F)] (S : Finset (Pl K)) : sqs Kˣ ≤ gn F S :=
  le_sup_right

theorem gn_le_sel (F : K) [Fact (¬ IsSquare F)] (hS : Base S) (hF : InB S F) : gn F S ≤ sel S := by
  refine sup_le ?_ (sqs_le_sel S)
  rintro _ ⟨α, hα, rfl⟩ v hv
  exact even_ord_nm' (hS.odd v hv) hα.1 (hα.2 v hv) (hF.2 v hv)

theorem isNorm_of_mem_gn {F : K} [Fact (¬ IsSquare F)] {x : Kˣ} (hx : x ∈ gn F S) : IsNorm F x := by
  obtain ⟨_, ⟨α, -, rfl⟩, _, ⟨c, rfl⟩, rfl⟩ := mem_sup.1 hx
  have h1 : IsNorm F (nmU F α) := ⟨(toQ (α : QE F)).re, (toQ (α : QE F)).im, by
    rw [val_nmU, nm]; ring⟩
  exact h1.mul (isNorm_sq F c)

/-- **The first inequality.** -/
theorem first_ineq (F : K) [Fact (¬ IsSquare F)] (hS : Base S) (hF : InB S F) :
    2 * (gn F S).relIndex (sel S) ≤ 2 ^ nns S F := by
  have hle := gn_le_sel F hS hF
  have hmul := relIndex_mul_relIndex _ _ _ (sqs_le_gn F S) hle
  rw [relIndex_sel hS.gen] at hmul
  have hfin : (sqs Kˣ).relIndex (gn F S) ≠ 0 := left_ne_zero_of_mul (hmul ▸ pow_ne_zero _ two_ne_zero : _ ≠ 0)
  have hidx : (sqs Kˣ).relIndex (gn F S) =
      (gd F S ⊓ (sqs Kˣ).comap (nmU F)).relIndex (gd F S) := by
    rw [gn, relIndex_sup_right, ← relIndex_comap, inf_comm, inf_relIndex_right]
  rw [hidx] at hfin hmul
  have hlow := le_relIndex_of_img (lamU F S) (U := gd F S)
    (C := gd F S ⊓ (sqs Kˣ).comap (nmU F)) (by rw [img_lamU]; exact finite_lamG) inf_le_left hfin
    (by
      rintro _ ⟨α, ⟨hα, h⟩, rfl⟩
      obtain ⟨δ, hδ, h1, -⟩ := half_gd hα h
      exact ⟨_, ⟨δ, hδ, rfl⟩, h1.symm⟩)
    (restr F S) (by rw [img_lamU]; exact restr_span)
  obtain ⟨α, hα, hn⟩ := exists_ker_nonsq (S := S) (F := F)
  have h2 := two_le_relIndex (A := gd F S ⊓ (sqs Kˣ).comap (nmU F)) (B := gd F S ⊓ (lamU F S).ker)
    (fun h => hfin (relIndex_eq_zero_of_le_right inf_le_left h)) hα fun h => hn h.2
  rw [card_splIdx] at hlow
  have h3 := (Nat.mul_le_mul_left _ h2).trans hlow
  have hpos : 0 < 2 ^ Nat.card {i : Idx S // Spl F i} := by positivity
  apply Nat.le_of_mul_le_mul_left _ hpos
  rw [← pow_add, card_spl_add, ← hmul]
  calc _ = 2 ^ Nat.card {i : Idx S // Spl F i} * 2 * (gn F S).relIndex (sel S) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ h3

end GapTheory.QF.Embed

end
