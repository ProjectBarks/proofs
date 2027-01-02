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

public import Mathlib

@[expose] public section

/-!
# The torsion bound for cokernels of integer matrices

If `I ≤ ℤ^α` is spanned by vectors whose `ℓ¹` norms are at most `M ≥ 1`, then the saturation
of `I` meets at most `M ^ |α|` cosets of `I`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace CheapRebuilding

open Matrix Submodule

variable {ι α β : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]

/-- The absolute value of a determinant is at most the product of the `ℓ¹` norms of the columns. -/
theorem abs_det_le_prod_col (A : Matrix ι ι ℤ) : |A.det| ≤ ∏ j, ∑ i, |A i j| := by
  calc |A.det| ≤ ∑ σ : Equiv.Perm ι, |Equiv.Perm.sign σ • ∏ i, A (σ i) i| := by
        rw [det_apply]; exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ σ : Equiv.Perm ι, ∏ i, |A (σ i) i| := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [← Finset.abs_prod]
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    _ ≤ ∑ f : ι → ι, ∏ i, |A (f i) i| :=
        Finset.sum_le_sum_of_injOn (⇑) DFunLike.coe_injective.injOn (Finset.subset_univ _)
          (fun _ _ => le_rfl) fun _ _ _ => Finset.prod_nonneg fun _ _ => abs_nonneg _
    _ = ∏ j, ∑ i, |A i j| := (Fintype.prod_sum fun j i => |A i j|).symm

/-- The cokernel of a nonsingular integer matrix has `|det|` elements. -/
theorem card_coker_mulVec (A : Matrix ι ι ℤ) (hA : A.det ≠ 0) :
    Nat.card ((ι → ℤ) ⧸ LinearMap.range A.mulVecLin) = A.det.natAbs := by
  have hinj : Function.Injective A.mulVecLin := mulVec_injective_of_det_ne_zero hA
  rw [← Submodule.natAbs_det_equiv _ (LinearEquiv.ofInjective _ hinj)]
  congr 1
  have : (LinearMap.range A.mulVecLin).subtype ∘ₗ
      AddMonoidHom.toIntLinearMap ((LinearEquiv.ofInjective _ hinj : _ ≃ₗ[ℤ] _) : _ →+ _) =
      Matrix.toLin' A := by
    ext x i; rfl
  rw [this, LinearMap.det_toLin']

/-- The saturation of a submodule of an abelian group. -/
def sat {E : Type*} [AddCommGroup E] (L : Submodule ℤ E) : Submodule ℤ E where
  carrier := {x | ∃ k : ℤ, k ≠ 0 ∧ k • x ∈ L}
  add_mem' := by
    rintro x y ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
    refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
    rw [smul_add]
    refine L.add_mem ?_ ?_
    · rw [mul_comm, mul_smul]; exact L.smul_mem _ hx
    · rw [mul_smul]; exact L.smul_mem _ hy
  zero_mem' := ⟨1, one_ne_zero, by simp⟩
  smul_mem' := by
    rintro c x ⟨a, ha, hx⟩
    exact ⟨a, ha, by rw [smul_comm]; exact L.smul_mem _ hx⟩

theorem le_sat {E : Type*} [AddCommGroup E] (L : Submodule ℤ E) : L ≤ sat L :=
  fun x hx => ⟨1, one_ne_zero, by simpa using hx⟩

theorem sat_le_sat {E : Type*} [AddCommGroup E] {L L' : Submodule ℤ E} (h : L ≤ sat L') :
    sat L ≤ sat L' := by
  rintro x ⟨a, ha, hx⟩
  obtain ⟨b, hb, hx⟩ := h hx
  exact ⟨b * a, mul_ne_zero hb ha, by rwa [mul_smul]⟩

theorem span_le_sat_of_maximal {E : Type*} [AddCommGroup E] {v : β → E} {s : Set β}
    (hs : ∀ i ∉ s, ∃ a : ℤ, a ≠ 0 ∧ a • v i ∈ span ℤ (v '' s)) :
    span ℤ (Set.range v) ≤ sat (span ℤ (v '' s)) := by
  rw [span_le]
  rintro _ ⟨i, rfl⟩
  by_cases hi : i ∈ s
  · exact le_sat _ (subset_span ⟨i, hi, rfl⟩)
  · exact hs i hi

/-- Integer combinations of a finite family. -/
def comb {E : Type*} [AddCommGroup E] (w : ι → E) : (ι → ℤ) →ₗ[ℤ] E :=
  Fintype.linearCombination ℤ w

theorem comb_apply {E : Type*} [AddCommGroup E] (w : ι → E) (c : ι → ℤ) :
    comb w c = ∑ j, c j • w j := Fintype.linearCombination_apply _ _ _

theorem mem_span_iff_comb {E : Type*} [AddCommGroup E] (w : ι → E) (x : E) :
    x ∈ span ℤ (Set.range w) ↔ ∃ c, comb w c = x := by
  simp only [mem_span_range_iff_exists_fun, comb_apply]

theorem comb_injective {E : Type*} [AddCommGroup E] {w : ι → E}
    (hw : LinearIndependent ℤ w) : Function.Injective (comb w) :=
  linearIndependent_iff_injective_fintypeLinearCombination.mp hw

theorem comb_pi_apply (w : ι → α → ℤ) (c : ι → ℤ) (i : α) :
    comb w c i = ∑ j, w j i * c j := by
  simp [comb_apply, mul_comm]

/-- A maximal independent subfamily of the rows gives a nonsingular square minor. -/
theorem exists_minor {w : ι → α → ℤ} (hw : LinearIndependent ℤ w) :
    ∃ r : ι → α, (Matrix.of fun i j => w j (r i)).det ≠ 0 := by
  classical
  let ρ : α → ι → ℤ := fun i j => w j i
  obtain ⟨t, ht, hmax⟩ := exists_maximal_linearIndepOn ℤ ρ
  have hsat := span_le_sat_of_maximal hmax
  let col : ι → t → ℤ := fun j i => w j i
  have key : ∀ c : ι → ℤ, (∀ i : t, comb w c i = 0) → c = 0 := by
    intro c hc
    apply comb_injective hw
    rw [map_zero]
    funext i
    let φ : (ι → ℤ) →ₗ[ℤ] ℤ := Fintype.linearCombination ℤ c
    have hφ : ∀ i, φ (ρ i) = comb w c i := by
      intro i; simp [φ, ρ, Fintype.linearCombination_apply, comb_pi_apply]
    have hle : span ℤ (ρ '' t) ≤ LinearMap.ker φ := by
      rw [span_le]; rintro _ ⟨i, hi, rfl⟩
      exact (hφ i).trans (hc ⟨i, hi⟩)
    obtain ⟨a, ha, hmem⟩ := hsat (subset_span ⟨i, rfl⟩)
    have := hle hmem
    rw [LinearMap.mem_ker, map_smul, hφ, smul_eq_mul] at this
    exact (mul_eq_zero.mp this).resolve_left ha
  have hcol : ∀ c (i : t), comb col c i = comb w c i := by
    intro c i; simp [comb_pi_apply, col]
  have h1 : Fintype.card t ≤ Fintype.card ι := by
    simpa using ht.linearIndependent.fintype_card_le_finrank
  have hci : LinearIndependent ℤ col := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have : c = 0 := key c fun i => by
      rw [← hcol, comb_apply, hc]; rfl
    simp [this]
  have h2 : Fintype.card ι ≤ Fintype.card t := by
    simpa using hci.fintype_card_le_finrank
  let e : ι ≃ t := Fintype.equivOfCardEq (le_antisymm h2 h1)
  refine ⟨fun i => e i, fun h0 => ?_⟩
  obtain ⟨c, hc, hA⟩ := exists_mulVec_eq_zero_iff.mpr h0
  apply hc (key c fun i => ?_)
  have := congrFun hA (e.symm i)
  rw [comb_pi_apply]
  simpa [mulVec, dotProduct] using this

/-- Torsion bound for an independent family. -/
theorem exists_reps_of_indep {w : ι → α → ℤ} (hw : LinearIndependent ℤ w) (M : ℕ)
    (hM : 1 ≤ M) (hwM : ∀ j, ∑ i, (w j i).natAbs ≤ M) :
    ∃ R : Finset (α → ℤ), R.card ≤ M ^ Fintype.card α ∧
      ∀ x ∈ sat (span ℤ (Set.range w)), ∃ y ∈ R, x - y ∈ span ℤ (Set.range w) := by
  classical
  obtain ⟨r, hr⟩ := exists_minor hw
  set A : Matrix ι ι ℤ := Matrix.of fun i j => w j (r i) with hAdef
  let π : (α → ℤ) →ₗ[ℤ] (ι → ℤ) := LinearMap.funLeft ℤ ℤ r
  have hπ : ∀ c, π (comb w c) = A.mulVecLin c := by
    intro c; funext i
    change comb w c (r i) = _
    rw [comb_pi_apply]; rfl
  have hcard := card_coker_mulVec A hr
  have : Finite ((ι → ℤ) ⧸ LinearMap.range A.mulVecLin) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; simpa using hr)
  have := Fintype.ofFinite ((ι → ℤ) ⧸ LinearMap.range A.mulVecLin)
  let cls : (α → ℤ) → (ι → ℤ) ⧸ LinearMap.range A.mulVecLin := fun x => Submodule.Quotient.mk (π x)
  let rep : (ι → ℤ) ⧸ LinearMap.range A.mulVecLin → (α → ℤ) := fun q =>
    Classical.epsilon fun x => x ∈ sat (span ℤ (Set.range w)) ∧ cls x = q
  refine ⟨Finset.univ.image rep, ?_, ?_⟩
  · calc _ ≤ Fintype.card ((ι → ℤ) ⧸ LinearMap.range A.mulVecLin) := Finset.card_image_le
      _ = A.det.natAbs := by rw [← Nat.card_eq_fintype_card, hcard]
      _ ≤ M ^ Fintype.card ι := by
        have h1 : |A.det| ≤ (M : ℤ) ^ Fintype.card ι := by
          refine (abs_det_le_prod_col A).trans ?_
          calc ∏ j, ∑ i, |A i j| ≤ ∏ _j : ι, (M : ℤ) := by
                refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => ?_
                have hrinj : Function.Injective r := by
                  intro a b hab
                  by_contra hne
                  exact hr (det_zero_of_row_eq hne (by funext j; simp [A, hab]))
                calc ∑ i, |A i j| = ∑ i ∈ Finset.univ.image r, |w j i| := by
                      rw [Finset.sum_image fun a _ b _ h => hrinj h]; rfl
                  _ ≤ ∑ i, |w j i| :=
                      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                        fun _ _ _ => abs_nonneg _
                  _ ≤ M := by
                      have := hwM j
                      have h' : ((∑ i, (w j i).natAbs : ℕ) : ℤ) ≤ M := by exact_mod_cast this
                      simpa using h'
            _ = _ := by simp
        rw [Int.abs_eq_natAbs] at h1
        exact_mod_cast h1
      _ ≤ M ^ Fintype.card α :=
        Nat.pow_le_pow_right hM (by simpa using hw.fintype_card_le_finrank)
  · intro x hx
    refine ⟨rep (cls x), Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    obtain ⟨hy, hxy⟩ : rep (cls x) ∈ sat (span ℤ (Set.range w)) ∧ cls (rep (cls x)) = cls x :=
      Classical.epsilon_spec (p := fun y => y ∈ sat (span ℤ (Set.range w)) ∧ cls y = cls x)
        ⟨x, hx, rfl⟩
    obtain ⟨c, hc⟩ := (Submodule.Quotient.eq _).mp hxy.symm
    obtain ⟨k, hk, hmem⟩ := sub_mem hx hy
    obtain ⟨d, hd⟩ := (mem_span_iff_comb w _).mp hmem
    have hAinj : Function.Injective A.mulVecLin := mulVec_injective_of_det_ne_zero hr
    have hdk : d = k • c := by
      apply hAinj
      rw [← hπ, hd, map_smul, map_smul, hc, map_sub]
    rw [mem_span_iff_comb]
    refine ⟨c, ?_⟩
    rw [hdk, map_smul] at hd
    exact smul_right_injective _ hk hd

/-- **Torsion bound.** If `I` is spanned by integer vectors of `ℓ¹` norm at most `M ≥ 1`,
the saturation of `I` meets at most `M ^ |α|` cosets of `I`. -/
theorem exists_torsion_reps (v : β → α → ℤ) (M : ℕ) (hM : 1 ≤ M)
    (hv : ∀ b, ∑ i, (v b i).natAbs ≤ M) :
    ∃ R : Finset (α → ℤ), R.card ≤ M ^ Fintype.card α ∧
      ∀ x ∈ sat (span ℤ (Set.range v)), ∃ y ∈ R, x - y ∈ span ℤ (Set.range v) := by
  classical
  obtain ⟨s, hs, hmax⟩ := exists_maximal_linearIndepOn ℤ v
  have := hs.linearIndependent.finite
  have := Fintype.ofFinite s
  have hrange : Set.range (fun i : s => v i) = v '' s := (Set.image_eq_range _ _).symm
  obtain ⟨R, hR, h⟩ := exists_reps_of_indep hs.linearIndependent M hM fun j => hv j
  rw [hrange] at h
  refine ⟨R, hR, fun x hx => ?_⟩
  obtain ⟨y, hy, hxy⟩ := h x (sat_le_sat (span_le_sat_of_maximal hmax) hx)
  exact ⟨y, hy, span_mono (Set.image_subset_range _ _) hxy⟩

end CheapRebuilding
