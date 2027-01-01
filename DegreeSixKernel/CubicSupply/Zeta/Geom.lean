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

public import DegreeSixKernel.Imports
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-!
# Geometry of numbers: absolute values, short elements of ideals, packing bounds
-/

set_option autoImplicit false
set_option linter.all false

namespace CubicSupply.Zeta

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Module Finset
open scoped nonZeroDivisors ENNReal NNReal

/-- A packing bound: if points of `F` are mapped into `[0, M)^ι` so that distinct points differ
by at least `1` in some coordinate, then `#F ≤ M ^ #ι`. -/
theorem card_le_grid {α ι : Type*} [Fintype ι] (F : Finset α) (f : α → ι → ℝ) (M : ℕ)
    (hM : ∀ a ∈ F, ∀ i, 0 ≤ f a i ∧ f a i < M)
    (hinj : ∀ a ∈ F, ∀ b ∈ F, (∀ i, |f a i - f b i| < 1) → a = b) :
    F.card ≤ M ^ Fintype.card ι := by
  classical
  have h := card_le_card_of_injOn (s := F) (t := Fintype.piFinset fun _ : ι => range M)
    (fun a i => ⌊f a i⌋₊) (fun a ha => Fintype.mem_piFinset.2 fun i =>
      mem_range.2 ((Nat.floor_lt (hM a ha i).1).2 (hM a ha i).2)) ?_
  · simpa using h
  · intro a ha b hb hab
    refine hinj a ha b hb fun i => ?_
    have e : ⌊f a i⌋₊ = ⌊f b i⌋₊ := congrFun hab i
    have a1 := Nat.floor_le (hM a ha i).1
    have a2 := Nat.lt_floor_add_one (f a i)
    have b1 := Nat.floor_le (hM b hb i).1
    have b2 := Nat.lt_floor_add_one (f b i)
    rw [e] at a1 a2
    rw [abs_lt]; constructor <;> linarith

/-- A maximal subset of `G` of pairwise unrelated elements, for a reflexive symmetric relation. -/
theorem exists_maximal_sep {α : Type*} (G : Finset α) (r : α → α → Prop)
    (hrefl : ∀ a, r a a) (hsymm : ∀ a b, r a b → r b a) :
    ∃ P ⊆ G, (∀ p ∈ P, ∀ q ∈ P, r p q → p = q) ∧ ∀ g ∈ G, ∃ p ∈ P, r g p := by
  classical
  induction G using Finset.induction_on with
  | empty => exact ⟨∅, by simp⟩
  | insert a G ha ih =>
    obtain ⟨P, hP, hsep, hcov⟩ := ih
    by_cases h : ∃ p ∈ P, r a p
    · refine ⟨P, hP.trans (subset_insert _ _), hsep, fun g hg => ?_⟩
      rcases mem_insert.1 hg with rfl | hg
      exacts [h, hcov g hg]
    · push Not at h
      refine ⟨insert a P, insert_subset_insert _ hP, fun p hp q hq hpq => ?_, fun g hg => ?_⟩
      · rcases mem_insert.1 hp with rfl | hp' <;> rcases mem_insert.1 hq with rfl | hq'
        · rfl
        · exact absurd hpq (h q hq')
        · exact absurd (hsymm _ _ hpq) (h p hp')
        · exact hsep p hp' q hq' hpq
      · rcases mem_insert.1 hg with rfl | hg
        · exact ⟨g, mem_insert_self _ _, hrefl g⟩
        · obtain ⟨p, hp, hgp⟩ := hcov g hg
          exact ⟨p, mem_insert_of_mem hp, hgp⟩

variable {L : Type*} [Field L] [NumberField L]

/-- The absolute value of an algebraic integer at an infinite place. -/
noncomputable def ab (w : InfinitePlace L) (x : 𝓞 L) : ℝ := w (algebraMap (𝓞 L) L x)

/-- The absolute norm of an algebraic integer. -/
noncomputable def nm (x : 𝓞 L) : ℝ := Ideal.absNorm (Ideal.span {x})

/-- The absolute value of the discriminant. -/
noncomputable def dsc (L : Type*) [Field L] [NumberField L] : ℝ := |(discr L : ℝ)|

theorem one_le_dsc : 1 ≤ dsc L := by
  rw [dsc, ← Int.cast_abs]; exact_mod_cast Int.one_le_abs (discr_ne_zero L)

theorem ab_nonneg (w : InfinitePlace L) (x : 𝓞 L) : 0 ≤ ab w x := apply_nonneg w _

theorem ab_pos (w : InfinitePlace L) {x : 𝓞 L} (hx : x ≠ 0) : 0 < ab w x :=
  pos_iff.2 (RingOfIntegers.coe_ne_zero_iff.2 hx)

theorem ab_mul (w : InfinitePlace L) (x y : 𝓞 L) : ab w (x * y) = ab w x * ab w y := by
  simp [ab]

theorem ab_add_le (w : InfinitePlace L) (x y : 𝓞 L) : ab w (x + y) ≤ ab w x + ab w y := by
  unfold ab; rw [map_add]; exact w.1.add_le _ _

theorem ab_neg (w : InfinitePlace L) (x : 𝓞 L) : ab w (-x) = ab w x := by
  unfold ab; rw [map_neg]; exact w.1.map_neg _

theorem ab_sub_le (w : InfinitePlace L) (x y : 𝓞 L) : ab w (x - y) ≤ ab w x + ab w y := by
  rw [sub_eq_add_neg, ← ab_neg w y]; exact ab_add_le w _ _

theorem le_ab_add (w : InfinitePlace L) (x y : 𝓞 L) : ab w x - ab w y ≤ ab w (x + y) := by
  have := ab_sub_le w (x + y) y
  rw [add_sub_cancel_right] at this; linarith

theorem ab_natCast (w : InfinitePlace L) (n : ℕ) : ab w (n : 𝓞 L) = n := by simp [ab]

theorem ab_pow (w : InfinitePlace L) (x : 𝓞 L) (n : ℕ) : ab w (x ^ n) = ab w x ^ n := by
  simp [ab]

theorem ab_sum_le {ι : Type*} (w : InfinitePlace L) (s : Finset ι) (f : ι → 𝓞 L) :
    ab w (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ab w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ab]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (ab_add_le w _ _).trans (by linarith)

theorem nm_eq_prod (x : 𝓞 L) : nm x = ∏ w : InfinitePlace L, ab w x ^ mult w := by
  unfold ab
  rw [prod_eq_abs_norm, nm, Ideal.absNorm_span_singleton, ← _root_.Algebra.coe_norm_int,
    Nat.cast_natAbs]
  push_cast; rfl

theorem prod_const_mult (c : ℝ) : ∏ w : InfinitePlace L, c ^ mult w = c ^ finrank ℚ L := by
  rw [prod_pow_eq_pow_sum, sum_mult_eq]

theorem nm_nonneg (x : 𝓞 L) : 0 ≤ nm x := Nat.cast_nonneg _

theorem one_le_nm {x : 𝓞 L} (hx : x ≠ 0) : 1 ≤ nm x := by
  unfold nm
  exact_mod_cast Nat.one_le_iff_ne_zero.2 (by simpa using hx)

theorem nm_le_pow {x : 𝓞 L} {c : ℝ} (h : ∀ w, ab w x ≤ c) : nm x ≤ c ^ finrank ℚ L := by
  rw [nm_eq_prod, ← prod_const_mult (L := L)]
  exact prod_le_prod₀ (fun w _ => pow_nonneg (ab_nonneg w x) _)
    fun w _ => pow_le_pow_left₀ (ab_nonneg w x) (h w) _

theorem nm_le_mul {x y : 𝓞 L} {c : ℝ} (h : ∀ w, ab w x ≤ c * ab w y) :
    nm x ≤ c ^ finrank ℚ L * nm y := by
  rw [nm_eq_prod, nm_eq_prod, ← prod_const_mult (L := L), ← prod_mul_distrib]
  refine prod_le_prod₀ (fun w _ => pow_nonneg (ab_nonneg w x) _) fun w _ => ?_
  rw [← mul_pow]; exact pow_le_pow_left₀ (ab_nonneg w x) (h w) _

theorem card_place_le : Fintype.card (InfinitePlace L) ≤ finrank ℚ L := by
  rw [← sum_mult_eq, Fintype.card, card_eq_sum_ones]
  exact sum_le_sum fun w _ => mult_pos

theorem eq_zero_of_ab_lt_one {x : 𝓞 L} (h : ∀ w, ab w x < 1) : x = 0 := by
  by_contra hne
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace L))
  exact (one_le_of_lt_one (w := w) hne fun v _ => h v).not_gt (h w)

/-- The complex embedding attached to a place. -/
noncomputable def emb (w : InfinitePlace L) : 𝓞 L →+* ℂ := w.embedding.comp (algebraMap (𝓞 L) L)

theorem norm_emb (w : InfinitePlace L) (x : 𝓞 L) : ‖emb w x‖ = ab w x := norm_embedding_eq w _

/-- Packing bound for points of `ℂ^(places)`. -/
theorem card_le_cgrid {α : Type*} (F : Finset α) (z : α → InfinitePlace L → ℂ) (B K : ℕ)
    (hz : ∀ a ∈ F, ∀ w, ‖z a w‖ ≤ B)
    (hinj : ∀ a ∈ F, ∀ b ∈ F, (∀ w, K * ‖z a w - z b w‖ < 2) → a = b) :
    F.card ≤ (2 * K * B + 1) ^ (2 * finrank ℚ L) := by
  have key := card_le_grid (ι := InfinitePlace L × Bool) F
    (fun a i => K * ((if i.2 then (z a i.1).re else (z a i.1).im) + B))
    (2 * K * B + 1) ?_ ?_
  · refine key.trans (Nat.pow_le_pow_right (by omega) ?_)
    rw [Fintype.card_prod, Fintype.card_bool, mul_comm]
    exact Nat.mul_le_mul_left _ card_place_le
  · rintro a ha ⟨w, b⟩
    have h1 := abs_le.1 ((Complex.abs_re_le_norm _).trans (hz a ha w))
    have h2 := abs_le.1 ((Complex.abs_im_le_norm _).trans (hz a ha w))
    have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> push_cast <;>
      constructor <;> nlinarith
  · intro a ha b hb hab
    refine hinj a ha b hb fun w => ?_
    have h1 := hab (w, true)
    have h2 := hab (w, false)
    simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
    have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    rw [← mul_sub, add_sub_add_right_eq_sub, abs_mul, abs_of_nonneg hK] at h1 h2
    have := mul_le_mul_of_nonneg_left (Complex.norm_le_abs_re_add_abs_im (z a w - z b w)) hK
    rw [Complex.sub_re, Complex.sub_im] at this
    linarith

/-- A crude upper bound for Mathlib's Minkowski threshold. -/
theorem minkowskiBound_lt (I : (FractionalIdeal (𝓞 L)⁰ L)ˣ) {N B : ℝ}
    (hN : ((FractionalIdeal.absNorm I.1 : ℚ) : ℝ) = N) (hN0 : 0 ≤ N)
    (hB : 2 ^ finrank ℚ L * N * dsc L < B) : minkowskiBound L I < ENNReal.ofReal B := by
  classical
  rw [← ENNReal.ofReal_toReal (minkowskiBound_lt_top L I).ne]
  refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).2 (lt_of_le_of_lt ?_ hB)
  simp_rw [minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis,
    volume_fundamentalDomain_latticeBasis, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_inv, ENNReal.coe_toReal, ENNReal.toReal_ofNat, mixedEmbedding.finrank]
  rw [hN, ENNReal.toReal_ofReal hN0, Real.coe_sqrt, coe_nnNorm, Int.norm_eq_abs]
  have hD := one_le_dsc (L := L)
  have h1 : Real.sqrt |(discr L : ℝ)| ≤ dsc L := by
    rw [Real.sqrt_le_left (by linarith)]; unfold dsc at *; nlinarith
  have h2 : (2 : ℝ)⁻¹ ^ nrComplexPlaces L ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  calc _ ≤ N * (1 * dsc L) * 2 ^ finrank ℚ L := by gcongr
    _ = _ := by ring

/-- Minkowski's theorem for an integral ideal, in a crude explicit form. -/
theorem exists_short (J : (Ideal (𝓞 L))⁰) (f : InfinitePlace L → ℝ) (hf : ∀ w, 0 ≤ f w)
    (h : 2 ^ finrank ℚ L * Ideal.absNorm (J : Ideal (𝓞 L)) * dsc L < ∏ w, f w ^ mult w) :
    ∃ β ∈ (J : Ideal (𝓞 L)), β ≠ 0 ∧ ∀ w, ab w β < f w := by
  classical
  let g : InfinitePlace L → ℝ≥0 := fun w => (f w).toNNReal
  have hgf : ∀ w, (g w : ℝ) = f w := fun w => Real.coe_toNNReal _ (hf w)
  have hvol : minkowskiBound L (FractionalIdeal.mk0 L J) <
      MeasureTheory.volume (convexBodyLT L g) := by
    rw [convexBodyLT_volume]
    have h1 : ENNReal.ofReal (∏ w, f w ^ mult w) = ((∏ w, g w ^ mult w : ℝ≥0) : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal]; congr 1; push_cast; simp [hgf]
    refine (minkowskiBound_lt _ (by simp [FractionalIdeal.coeIdeal_absNorm]) (Nat.cast_nonneg _) h).trans_le ?_
    rw [h1]
    exact le_mul_of_one_le_left' (by exact_mod_cast one_le_convexBodyLTFactor L)
  obtain ⟨a, ha, ha0, hlt⟩ := exists_ne_zero_mem_ideal_lt L _ hvol
  rw [FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeIdeal] at ha
  obtain ⟨β, hβ, rfl⟩ := ha
  exact ⟨β, hβ, RingOfIntegers.coe_ne_zero_iff.1 ha0, fun w => hgf w ▸ hlt w⟩

/-- A primitive element of house polynomial in the discriminant. -/
theorem exists_prim : ∃ θ : 𝓞 L, IntermediateField.adjoin ℚ {(θ : L)} = ⊤ ∧
    ∀ w, ab w θ ≤ 2 ^ (finrank ℚ L + 2) * dsc L := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace L))
  have hD := one_le_dsc (L := L)
  have h2 : (1 : ℝ) ≤ 2 ^ finrank ℚ L := one_le_pow₀ one_le_two
  set B : ℝ := 2 ^ finrank ℚ L * dsc L + 1 with hB
  have hB1 : 1 ≤ B := by nlinarith
  let b : ℝ≥0 := B.toNNReal
  have hb : (b : ℝ) = B := Real.coe_toNNReal _ (by linarith)
  have hlt : minkowskiBound L 1 < b := by
    rw [← ENNReal.ofReal_coe_nnreal, hb]
    exact minkowskiBound_lt 1 (N := 1) (by simp) zero_le_one (by rw [hB]; linarith)
  have hfin : B + 1 ≤ 2 ^ (finrank ℚ L + 2) * dsc L := by rw [hB, pow_add]; nlinarith
  by_cases hw : IsReal w
  · obtain ⟨θ, hθ, h⟩ := exists_primitive_element_lt_of_isReal L (B := b) (hw₀ := hw)
      (hlt.trans_le (le_mul_of_one_le_left' (by exact_mod_cast one_le_convexBodyLTFactor L)))
    refine ⟨θ, hθ, fun v => (h v).le.trans ?_⟩
    rw [NNReal.coe_max, hb, NNReal.coe_one, max_eq_left hB1]; linarith
  · obtain ⟨θ, hθ, h⟩ := exists_primitive_element_lt_of_isComplex L (B := b)
      (hw₀ := not_isReal_iff_isComplex.1 hw)
      (hlt.trans_le (le_mul_of_one_le_left' (by exact_mod_cast one_le_convexBodyLT'Factor L)))
    refine ⟨θ, hθ, fun v => (h v).le.trans ?_⟩
    rw [hb, Real.sqrt_le_left (by linarith)]; nlinarith

end CubicSupply.Zeta
end
