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

set_option linter.all false

/-!
# Archimedean absolute values of algebraic integers

Packing bounds for algebraic integers in polydisks (Lemma 3.3(3) of the written proof),
Minkowski's theorem for integral ideals, and the comparison of positive and negative parts
of logarithms through the product formula (Proposition 5.5).

The basic API is adapted from an earlier Lean development on quaternion groups from the same proof search.
-/

set_option autoImplicit false
set_option linter.all false

namespace LieArith

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Module Finset Real
open scoped nonZeroDivisors ENNReal NNReal

noncomputable section

variable {K : Type*} [Field K] [NumberField K]

/-- The absolute value of an algebraic integer at an infinite place. -/
def ab (w : InfinitePlace K) (x : 𝓞 K) : ℝ := w (algebraMap (𝓞 K) K x)

/-- The absolute norm of an algebraic integer. -/
def nm (x : 𝓞 K) : ℝ := Ideal.absNorm (Ideal.span {x})

/-- The absolute value of the discriminant. -/
def dsc (K : Type*) [Field K] [NumberField K] : ℝ := |(discr K : ℝ)|

theorem one_le_dsc : 1 ≤ dsc K := by
  rw [dsc, ← Int.cast_abs]; exact_mod_cast Int.one_le_abs (discr_ne_zero K)

theorem dsc_pos : 0 < dsc K := one_pos.trans_le one_le_dsc

theorem ab_nonneg (w : InfinitePlace K) (x : 𝓞 K) : 0 ≤ ab w x := apply_nonneg w _

theorem ab_pos (w : InfinitePlace K) {x : 𝓞 K} (hx : x ≠ 0) : 0 < ab w x :=
  pos_iff.2 (RingOfIntegers.coe_ne_zero_iff.2 hx)

theorem ab_mul (w : InfinitePlace K) (x y : 𝓞 K) : ab w (x * y) = ab w x * ab w y := by
  simp [ab]

theorem ab_add_le (w : InfinitePlace K) (x y : 𝓞 K) : ab w (x + y) ≤ ab w x + ab w y := by
  unfold ab; rw [map_add]; exact w.1.add_le _ _

theorem ab_neg (w : InfinitePlace K) (x : 𝓞 K) : ab w (-x) = ab w x := by
  unfold ab; rw [map_neg]; exact w.1.map_neg _

theorem ab_sub_le (w : InfinitePlace K) (x y : 𝓞 K) : ab w (x - y) ≤ ab w x + ab w y := by
  rw [sub_eq_add_neg, ← ab_neg w y]; exact ab_add_le w _ _

theorem ab_pow (w : InfinitePlace K) (x : 𝓞 K) (n : ℕ) : ab w (x ^ n) = ab w x ^ n := by
  simp [ab]

theorem ab_one (w : InfinitePlace K) : ab w 1 = 1 := by simp [ab]

theorem ab_prod {ι : Type*} (w : InfinitePlace K) (s : Finset ι) (f : ι → 𝓞 K) :
    ab w (∏ i ∈ s, f i) = ∏ i ∈ s, ab w (f i) := by simp [ab]

theorem nm_eq_prod (x : 𝓞 K) : nm x = ∏ w : InfinitePlace K, ab w x ^ mult w := by
  unfold ab
  rw [prod_eq_abs_norm, nm, Ideal.absNorm_span_singleton, ← _root_.Algebra.coe_norm_int,
    Nat.cast_natAbs]
  push_cast; rfl

theorem prod_const_mult (c : ℝ) : ∏ w : InfinitePlace K, c ^ mult w = c ^ finrank ℚ K := by
  rw [prod_pow_eq_pow_sum, sum_mult_eq]

theorem sum_const_mult (c : ℝ) : ∑ w : InfinitePlace K, (mult w : ℝ) * c = finrank ℚ K * c := by
  rw [← sum_mul, ← Nat.cast_sum, sum_mult_eq]

theorem nm_nonneg (x : 𝓞 K) : 0 ≤ nm x := Nat.cast_nonneg _

theorem one_le_nm {x : 𝓞 K} (hx : x ≠ 0) : 1 ≤ nm x := by
  unfold nm
  exact_mod_cast Nat.one_le_iff_ne_zero.2 (by simpa using hx)

theorem nm_pos {x : 𝓞 K} (hx : x ≠ 0) : 0 < nm x := one_pos.trans_le (one_le_nm hx)

theorem nm_mul (x y : 𝓞 K) : nm (x * y) = nm x * nm y := by
  simp [nm, ← Ideal.span_singleton_mul_span_singleton]

theorem nm_unit (u : (𝓞 K)ˣ) : nm (u : 𝓞 K) = 1 := by
  simp [nm, Ideal.span_singleton_eq_top.2 u.isUnit]

theorem log_nm {x : 𝓞 K} (hx : x ≠ 0) :
    log (nm x) = ∑ w : InfinitePlace K, mult w * log (ab w x) := by
  rw [nm_eq_prod, log_prod fun w _ => pow_ne_zero _ (ab_pos w hx).ne']
  simp [log_pow]

theorem log_nm_nonneg {x : 𝓞 K} (hx : x ≠ 0) : 0 ≤ log (nm x) := log_nonneg (one_le_nm hx)

theorem card_place_le : Fintype.card (InfinitePlace K) ≤ finrank ℚ K := by
  rw [← sum_mult_eq, Fintype.card, card_eq_sum_ones]
  exact sum_le_sum fun w _ => mult_pos

theorem eq_zero_of_ab_lt_one {x : 𝓞 K} (h : ∀ w, ab w x < 1) : x = 0 := by
  by_contra hne
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  exact (one_le_of_lt_one (w := w) hne fun v _ => h v).not_gt (h w)

/-- The complex embedding attached to a place. -/
def emb (w : InfinitePlace K) : 𝓞 K →+* ℂ := w.embedding.comp (algebraMap (𝓞 K) K)

theorem norm_emb (w : InfinitePlace K) (x : 𝓞 K) : ‖emb w x‖ = ab w x := norm_embedding_eq w _

/-! ### Packing -/

/-- A packing bound with coordinate-dependent ranges. -/
theorem card_le_grid {α ι : Type*} [Fintype ι] (F : Finset α) (f : α → ι → ℝ) (M : ι → ℕ)
    (hM : ∀ a ∈ F, ∀ i, 0 ≤ f a i ∧ f a i < M i)
    (hinj : ∀ a ∈ F, ∀ b ∈ F, (∀ i, |f a i - f b i| < 1) → a = b) :
    F.card ≤ ∏ i, M i := by
  classical
  have h := card_le_card_of_injOn (s := F) (t := Fintype.piFinset fun i : ι => range (M i))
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

/-- Packing bound for points of `ℂ^(places)` separated by `t w` at some place. -/
theorem card_le_cgrid {α : Type*} (F : Finset α) (z : α → InfinitePlace K → ℂ)
    (B t : InfinitePlace K → ℝ) (hB : ∀ w, 0 ≤ B w) (ht : ∀ w, 0 < t w)
    (hz : ∀ a ∈ F, ∀ w, ‖z a w‖ ≤ B w)
    (hinj : ∀ a ∈ F, ∀ b ∈ F, (∀ w, ‖z a w - z b w‖ < t w) → a = b) :
    (F.card : ℝ) ≤ ∏ w, (4 * B w / t w + 1) ^ 2 := by
  let M : InfinitePlace K → ℕ := fun w => ⌊4 * B w / t w⌋₊ + 1
  have key := card_le_grid (ι := InfinitePlace K × Bool) F
    (fun a i => 2 / t i.1 * ((if i.2 then (z a i.1).re else (z a i.1).im) + B i.1))
    (fun i => M i.1) ?_ ?_
  · have e : ∏ i : InfinitePlace K × Bool, M i.1 = ∏ w, M w ^ 2 := by
      rw [Fintype.prod_prod_type]; simp [sq]
    rw [e] at key
    refine (Nat.cast_le.2 key).trans ?_
    push_cast
    refine prod_le_prod₀ (fun _ _ => by positivity) fun w _ => ?_
    have := hB w; have := ht w
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    simp only [M]; push_cast
    linarith [Nat.floor_le (div_nonneg (by linarith [hB w] : 0 ≤ 4 * B w) (ht w).le)]
  · rintro a ha ⟨w, b⟩
    have h1 := abs_le.1 ((Complex.abs_re_le_norm _).trans (hz a ha w))
    have h2 := abs_le.1 ((Complex.abs_im_le_norm _).trans (hz a ha w))
    have htw := ht w
    have hBw := hB w
    have hc : 0 < 2 / t w := by positivity
    have aux : ∀ c : ℝ, -B w ≤ c ∧ c ≤ B w →
        0 ≤ 2 / t w * (c + B w) ∧ 2 / t w * (c + B w) < (M w : ℝ) := fun c hc' => by
      refine ⟨mul_nonneg hc.le (by linarith [hc'.1]), ?_⟩
      have := Nat.lt_floor_add_one (4 * B w / t w)
      simp only [M]; push_cast
      calc 2 / t w * (c + B w) ≤ 2 / t w * (2 * B w) :=
            mul_le_mul_of_nonneg_left (by linarith [hc'.2]) hc.le
        _ = 4 * B w / t w := by ring
        _ < _ := this
    cases b
    · exact aux _ h2
    · exact aux _ h1
  · intro a ha b hb hab
    refine hinj a ha b hb fun w => ?_
    have h1 := hab (w, true)
    have h2 := hab (w, false)
    simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
    have htw := ht w
    have hc : 0 < 2 / t w := by positivity
    rw [← mul_sub, add_sub_add_right_eq_sub, abs_mul, abs_of_pos hc] at h1 h2
    have := mul_le_mul_of_nonneg_left (Complex.norm_le_abs_re_add_abs_im (z a w - z b w)) hc.le
    rw [Complex.sub_re, Complex.sub_im] at this
    have h3 : 2 / t w * ‖z a w - z b w‖ < 2 := by linarith
    rw [div_mul_eq_mul_div, div_lt_iff₀ htw] at h3
    linarith

/-- The number of algebraic integers in the polydisk of radii `B`. -/
theorem card_polydisk_le (F : Finset (𝓞 K)) (B : InfinitePlace K → ℝ) (hB : ∀ w, 0 ≤ B w)
    (hF : ∀ x ∈ F, ∀ w, ab w x ≤ B w) : (F.card : ℝ) ≤ ∏ w, (4 * B w + 1) ^ 2 := by
  have := card_le_cgrid F (fun x w => emb w x) B (fun _ => 1) hB (fun _ => one_pos)
    (fun x hx w => (norm_emb w x).le.trans (hF x hx w)) fun x _ y _ h =>
      sub_eq_zero.1 (eq_zero_of_ab_lt_one fun w => by rw [← norm_emb, map_sub]; exact h w)
  simpa using this

/-- The set of algebraic integers in a polydisk is finite. -/
theorem finite_polydisk (B : InfinitePlace K → ℝ) :
    {x : 𝓞 K | ∀ w, ab w x ≤ B w}.Finite := by
  refine Set.Finite.of_finite_image (f := fun x : 𝓞 K => (x : K)) ?_
    RingOfIntegers.coe_injective.injOn
  refine (Embeddings.finite_of_norm_le K ℂ (∑ w, |B w|)).subset fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ := hx
  refine ⟨y.2, fun φ => ?_⟩
  rw [← InfinitePlace.apply]
  exact (hy _).trans ((le_abs_self _).trans
    (single_le_sum (f := fun w => |B w|) (fun _ _ => abs_nonneg _) (mem_univ _)))

/-- Logarithmic form: `log #F ≤ 2 ∑ log (4 B w + 1)`. -/
theorem log_card_polydisk_le (F : Finset (𝓞 K)) (B : InfinitePlace K → ℝ) (hB : ∀ w, 0 ≤ B w)
    (hF : ∀ x ∈ F, ∀ w, ab w x ≤ B w) : log F.card ≤ 2 * ∑ w, log (4 * B w + 1) := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · simp only [card_empty, Nat.cast_zero, log_zero]
    exact mul_nonneg zero_le_two (sum_nonneg fun w _ => log_nonneg (by linarith [hB w]))
  have hpos : ∀ w, 0 < 4 * B w + 1 := fun w => by linarith [hB w]
  refine (log_le_log (Nat.cast_pos.2 hne.card_pos) (card_polydisk_le F B hB hF)).trans
    (le_of_eq ?_)
  rw [log_prod fun w _ => pow_ne_zero _ (hpos w).ne', mul_sum]
  simp [log_pow]

/-! ### Positive and negative parts of logarithms -/

/-- The sum of the positive parts of `log |x|_w`, weighted by multiplicities. -/
def posLogSum (x : 𝓞 K) : ℝ := ∑ w : InfinitePlace K, mult w * max (log (ab w x)) 0

/-- The sum of the negative parts of `log |x|_w`, weighted by multiplicities. -/
def negLogSum (x : 𝓞 K) : ℝ := ∑ w : InfinitePlace K, mult w * max (-log (ab w x)) 0

theorem log_nm_eq_sub {x : 𝓞 K} (hx : x ≠ 0) : log (nm x) = posLogSum x - negLogSum x := by
  rw [log_nm hx, posLogSum, negLogSum, ← sum_sub_distrib]
  refine sum_congr rfl fun w _ => ?_
  rw [← mul_sub]; congr 1
  rcases le_total 0 (log (ab w x)) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

theorem log_nm_le_posLogSum {x : 𝓞 K} (hx : x ≠ 0) : log (nm x) ≤ posLogSum x := by
  rw [log_nm_eq_sub hx]
  have : 0 ≤ negLogSum x := sum_nonneg fun _ _ => by positivity
  linarith

/-- For a nonzero algebraic integer the negative parts are controlled by the positive parts. -/
theorem negLogSum_le {x : 𝓞 K} (hx : x ≠ 0) : negLogSum x ≤ posLogSum x := by
  linarith [log_nm_eq_sub hx, log_nm_nonneg hx]

/-- `log⁺ |1 - z| ≤ log 2 + log⁺ |z|`. -/
theorem posLog_norm_one_sub_le (z : ℂ) :
    max (log ‖1 - z‖) 0 ≤ log 2 + max (log ‖z‖) 0 := by
  have h2 : 0 ≤ log 2 := log_nonneg one_le_two
  refine max_le ?_ (by positivity)
  rcases (norm_nonneg (1 - z)).eq_or_lt with h | h
  · rw [← h, log_zero]; positivity
  have hm : (1 : ℝ) ≤ max ‖z‖ 1 := le_max_right _ _
  have hle : ‖1 - z‖ ≤ 2 * max ‖z‖ 1 := by
    have := norm_sub_le (1 : ℂ) z
    rw [norm_one] at this
    linarith [le_max_left ‖z‖ 1]
  refine (log_le_log h hle).trans ?_
  rw [log_mul two_ne_zero (by linarith)]
  gcongr
  rcases le_total ‖z‖ 1 with h' | h'
  · rw [max_eq_right h', log_one]; exact le_max_right _ _
  · rw [max_eq_left h']; exact le_max_left _ _

theorem posLogSum_one_sub_le (x : 𝓞 K) :
    posLogSum (1 - x) ≤ finrank ℚ K * log 2 + posLogSum x := by
  rw [posLogSum, posLogSum, ← sum_const_mult, ← sum_add_distrib]
  refine sum_le_sum fun w _ => ?_
  rw [← mul_add]
  gcongr
  have := posLog_norm_one_sub_le (emb w x)
  rwa [← map_one (emb w), ← map_sub, norm_emb, norm_emb] at this

theorem posLogSum_prod_le {ι : Type*} (s : Finset ι) (f : ι → 𝓞 K) (hf : ∀ i ∈ s, f i ≠ 0) :
    posLogSum (∏ i ∈ s, f i) ≤ ∑ i ∈ s, posLogSum (f i) := by
  unfold posLogSum
  rw [sum_comm]
  refine sum_le_sum fun w _ => ?_
  rw [← mul_sum]
  gcongr
  rw [ab_prod, log_prod fun i hi => (ab_pos w (hf i hi)).ne']
  exact max_le (sum_le_sum fun _ _ => le_max_left _ _) (sum_nonneg fun _ _ => le_max_right _ _)

/-- Lemma 3.3(1) and the first step of Proposition 5.5: for a finite family of algebraic
integers `x i ≠ 1`, both `log |N ∏ (1 - x i)|` and the total negative part are at most
`#s n log 2 + ∑ posLogSum (x i)`. -/
theorem prod_one_sub_bounds {ι : Type*} (s : Finset ι) (x : ι → 𝓞 K) (hx : ∀ i ∈ s, x i ≠ 1) :
    log (nm (∏ i ∈ s, (1 - x i))) ≤ s.card * (finrank ℚ K * log 2) + ∑ i ∈ s, posLogSum (x i) ∧
    negLogSum (∏ i ∈ s, (1 - x i)) ≤
      s.card * (finrank ℚ K * log 2) + ∑ i ∈ s, posLogSum (x i) := by
  have hne : ∀ i ∈ s, 1 - x i ≠ 0 := fun i hi => sub_ne_zero.2 (hx i hi).symm
  have hp : ∏ i ∈ s, (1 - x i) ≠ 0 := prod_ne_zero_iff.2 hne
  have h : posLogSum (∏ i ∈ s, (1 - x i)) ≤
      s.card * (finrank ℚ K * log 2) + ∑ i ∈ s, posLogSum (x i) := by
    refine (posLogSum_prod_le s _ hne).trans ?_
    refine (sum_le_sum fun i _ => posLogSum_one_sub_le (x i)).trans (le_of_eq ?_)
    rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  exact ⟨(log_nm_le_posLogSum hp).trans h, (negLogSum_le hp).trans h⟩

/-! ### Minkowski -/

theorem minkowskiBound_lt (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {N B : ℝ}
    (hN : ((FractionalIdeal.absNorm I.1 : ℚ) : ℝ) = N) (hN0 : 0 ≤ N)
    (hB : 2 ^ finrank ℚ K * N * √(dsc K) < B) : minkowskiBound K I < ENNReal.ofReal B := by
  classical
  rw [← ENNReal.ofReal_toReal (minkowskiBound_lt_top K I).ne]
  refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).2 (lt_of_le_of_lt ?_ hB)
  simp_rw [minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis,
    volume_fundamentalDomain_latticeBasis, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_inv, ENNReal.coe_toReal, ENNReal.toReal_ofNat, mixedEmbedding.finrank]
  rw [hN, ENNReal.toReal_ofReal hN0, Real.coe_sqrt, coe_nnNorm, Int.norm_eq_abs]
  have h2 : (2 : ℝ)⁻¹ ^ nrComplexPlaces K ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  calc _ ≤ N * (1 * √(dsc K)) * 2 ^ finrank ℚ K := by unfold dsc; gcongr
    _ = _ := by ring

/-- Minkowski's theorem for an integral ideal. -/
theorem exists_short (J : (Ideal (𝓞 K))⁰) (f : InfinitePlace K → ℝ) (hf : ∀ w, 0 ≤ f w)
    (h : 2 ^ finrank ℚ K * Ideal.absNorm (J : Ideal (𝓞 K)) * √(dsc K) < ∏ w, f w ^ mult w) :
    ∃ β ∈ (J : Ideal (𝓞 K)), β ≠ 0 ∧ ∀ w, ab w β < f w := by
  classical
  let g : InfinitePlace K → ℝ≥0 := fun w => (f w).toNNReal
  have hgf : ∀ w, (g w : ℝ) = f w := fun w => Real.coe_toNNReal _ (hf w)
  have hvol : minkowskiBound K (FractionalIdeal.mk0 K J) <
      MeasureTheory.volume (convexBodyLT K g) := by
    rw [convexBodyLT_volume]
    have h1 : ENNReal.ofReal (∏ w, f w ^ mult w) = ((∏ w, g w ^ mult w : ℝ≥0) : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal]; congr 1; push_cast; simp [hgf]
    refine (minkowskiBound_lt _ (by simp [FractionalIdeal.coeIdeal_absNorm])
      (Nat.cast_nonneg _) h).trans_le ?_
    rw [h1]
    exact le_mul_of_one_le_left' (by exact_mod_cast one_le_convexBodyLTFactor K)
  obtain ⟨a, ha, ha0, hlt⟩ := exists_ne_zero_mem_ideal_lt K _ hvol
  rw [FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeIdeal] at ha
  obtain ⟨β, hβ, rfl⟩ := ha
  exact ⟨β, hβ, RingOfIntegers.coe_ne_zero_iff.1 ha0, fun w => hgf w ▸ hlt w⟩

end

end LieArith
