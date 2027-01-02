/-
Original code: Peter W. Murphy, The Boundaries of Class (2026),
https://github.com/DrMurphyIsIn/boundaries-of-class, commit d7d82c36, Apache License 2.0.
Copyright 2026 Brandon Barker (modifications).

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

-- Adapted from modules of an earlier Lean development on quaternion groups from the same proof search
-- (after github.com/DrMurphyIsIn/boundaries-of-class, commit d7d82c36, Apache-2.0).
-- Changes: module and namespace names, adaptation to the setting of this proof.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.Shared.Res.Dt

@[expose] public section

set_option linter.all false

/-!
# Size and nonvanishing of minors of the derivative matrix over a number field
-/

set_option autoImplicit false
set_option linter.all false

namespace Shared.Res.Dt

section
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Module Finset
open scoped nonZeroDivisors ENNReal NNReal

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

end

section
open NumberField Module Finset Ideal Real

variable {L : Type*} [Field L] [NumberField L] {ι : Type*}

theorem isMaximal_of_prime {q : Ideal (𝓞 L)} (hq : Prime q) : q.IsMaximal :=
  (isPrime_of_prime hq).isMaximal hq.ne_zero

theorem charP_quot {Q : Ideal (𝓞 L)} [Q.IsMaximal] {p : ℕ} (hp : p.Prime) (h : (p : 𝓞 L) ∈ Q) :
    CharP (𝓞 L ⧸ Q) p :=
  (CharP.charP_iff_prime_eq_zero hp).2 (by rw [← map_natCast (Ideal.Quotient.mk Q), Ideal.Quotient.eq_zero_iff_mem]; exact h)

/-- The least `T` with `R ≤ T ^ n`. -/
theorem exists_side {n R : ℕ} (hn : 0 < n) (hR : 1 ≤ R) :
    ∃ T : ℕ, 1 ≤ T ∧ R ≤ T ^ n ∧ T ^ n ≤ 2 ^ n * R := by
  have hex : ∃ T : ℕ, R ≤ T ^ n := ⟨R, Nat.le_self_pow hn.ne' R⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex, ?_⟩
  · by_contra h
    have := Nat.find_spec hex
    rw [show Nat.find hex = 0 by omega, zero_pow hn.ne'] at this; omega
  · rcases Nat.lt_or_ge (Nat.find hex) 2 with h | h
    · exact (Nat.pow_le_pow_left (by omega) n).trans (Nat.le_mul_of_pos_right _ hR)
    · have h1 := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      calc _ ≤ (2 * (Nat.find hex - 1)) ^ n := Nat.pow_le_pow_left (by omega) n
        _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_left _ (not_le.1 h1).le

/-- A maximal minor of the derivative matrix. -/
def minor' (R S : ℕ) (x w : ι → 𝓞 L) (f : Fin R × Fin S → ι × Fin S) : 𝓞 L :=
  ((derivMatrix R S S x w).submatrix id f).det

/-- Several prime powers dividing one ideal. -/
theorem sum_log_le_of_pow_dvd {α : Type*} (P : Finset α) (Q : α → Ideal (𝓞 L)) (e : α → ℕ)
    {I : Ideal (𝓞 L)} (hI : I ≠ ⊥) (hinj : Set.InjOn Q P)
    (h : ∀ a ∈ P, Prime (Q a) ∧ Q a ^ e a ∣ I) :
    ∑ a ∈ P, (e a : ℝ) * log (absNorm (Q a)) ≤ log (absNorm I) := by
  classical
  have hd : ∏ a ∈ P, Q a ^ e a ∣ I := by
    refine Finset.prod_dvd_of_coprime (fun a ha b hb hab => ?_) fun a ha => (h a ha).2
    have := isMaximal_of_prime (h a ha).1
    have := isMaximal_of_prime (h b hb).1
    exact (isCoprime_of_isMaximal fun e => hab (hinj ha hb e)).pow
  have hd' := map_dvd absNorm hd
  have h0 : absNorm I ≠ 0 := mt absNorm_eq_zero_iff.1 hI
  have h1 : ∏ a ∈ P, absNorm (Q a) ^ e a ≠ 0 := by
    rw [map_prod] at hd'; simp only [map_pow] at hd'
    exact ne_zero_of_dvd_ne_zero h0 hd'
  rw [map_prod] at hd'; simp only [map_pow] at hd'
  have h2 := log_le_log (Nat.cast_pos.2 (Nat.pos_of_ne_zero h1)) (Nat.cast_le (α := ℝ).2 (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hd'))
  rw [Nat.cast_prod, log_prod fun a ha => by
    exact_mod_cast prod_ne_zero_iff.1 h1 a ha] at h2
  simpa using h2

/-! ### Size -/

theorem ab_entry_le {R S : ℕ} {x w : ι → 𝓞 L} {U : ℝ} (hU : 1 ≤ U) (v : InfinitePlace L)
    (hx : ∀ i, ab v (x i) ≤ U) (hw : ∀ i, ab v (w i) ≤ U) (i : Fin R × Fin S) (j : ι × Fin S) :
    ab v (derivMatrix R S S x w i j) ≤ (R : ℝ) ^ S * U ^ ((i.1 : ℕ) + i.2) := by
  obtain ⟨r, s⟩ := i
  obtain ⟨a, t⟩ := j
  have hR : (1 : ℝ) ≤ R := by exact_mod_cast r.pos
  unfold derivMatrix
  simp only [ab_mul, ab_pow, ab_natCast]
  rw [mul_assoc]
  have hd : (((r : ℕ).descFactorial t : ℕ) : ℝ) ≤ (R : ℝ) ^ S := by
    exact_mod_cast ((Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left r.isLt.le _)).trans
      (Nat.pow_le_pow_right r.pos t.isLt.le)
  refine mul_le_mul hd ?_ (mul_nonneg (pow_nonneg (ab_nonneg _ _) _)
    (pow_nonneg (ab_nonneg _ _) _)) (by positivity)
  calc _ ≤ U ^ ((r : ℕ) - t) * U ^ (s : ℕ) :=
        mul_le_mul (pow_le_pow_left₀ (ab_nonneg _ _) (hx a) _)
          (pow_le_pow_left₀ (ab_nonneg _ _) (hw a) _) (pow_nonneg (ab_nonneg _ _) _)
          (by positivity)
    _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ hU (by omega)

/-- The size of a minor at one place. -/
theorem ab_minor_le {R S : ℕ} (hSR : S ≤ R) {x w : ι → 𝓞 L} {U : ℝ} (hU : 1 ≤ U)
    (v : InfinitePlace L) (hx : ∀ i, ab v (x i) ≤ U) (hw : ∀ i, ab v (w i) ≤ U)
    (f : Fin R × Fin S → ι × Fin S) :
    ab v (minor' R S x w f) ≤ (R : ℝ) ^ ((S + 2) * (R * S)) *
      U ^ ∑ i : Fin R × Fin S, ((i.1 : ℕ) + (i.2 : ℕ)) := by
  have h := norm_det_le_factorial_mul_prod
    ((emb v).mapMatrix ((derivMatrix R S S x w).submatrix id f))
    (fun i => (R : ℝ) ^ S * U ^ ((i.1 : ℕ) + i.2)) fun i j => by
      change ‖emb v (derivMatrix R S S x w i (f j))‖ ≤ _
      rw [norm_emb]; exact ab_entry_le hU v hx hw i (f j)
  have hcard : Fintype.card (Fin R × Fin S) = R * S := by simp
  rw [hcard, ← RingHom.map_det, prod_mul_distrib, prod_const, prod_pow_eq_pow_sum, ← pow_mul,
    card_univ, hcard] at h
  change ‖emb v (minor' R S x w f)‖ ≤ _ at h
  rw [norm_emb] at h
  refine h.trans ?_
  rw [← mul_assoc, add_mul, pow_add, mul_comm ((R : ℝ) ^ (S * (R * S)))]
  gcongr
  have : (R * S).factorial ≤ R ^ (2 * (R * S)) := by
    rw [pow_mul]
    exact (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (by
      rw [sq]; exact Nat.mul_le_mul_left _ hSR) _)
  exact_mod_cast this

theorem log_nm_minor_le {R S : ℕ} (hR : 1 ≤ R) (hSR : S ≤ R) {x w : ι → 𝓞 L} {U : ℝ}
    (hU : 1 ≤ U) (hx : ∀ i v, ab v (x i) ≤ U) (hw : ∀ i v, ab v (w i) ≤ U)
    {f : Fin R × Fin S → ι × Fin S} (hf : minor' R S x w f ≠ 0) :
    log (nm (minor' R S x w f)) ≤ finrank ℚ L * ((R : ℝ) * S *
      ((S + 2) * log R + (R + S) / 2 * log U)) := by
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h1 := nm_le_pow fun v => ab_minor_le hSR hU v (fun i => hx i v) (fun i => hw i v) f
  have h2 := log_le_log (one_pos.trans_le (one_le_nm hf)) h1
  rw [log_pow, log_mul (by positivity) (by positivity), log_pow, log_pow] at h2
  refine h2.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have hE : 2 * ((∑ i : Fin R × Fin S, ((i.1 : ℕ) + (i.2 : ℕ)) : ℕ) : ℝ) ≤ R * S * (R + S) := by
    exact_mod_cast two_mul_sum_rows R S
  have := mul_le_mul_of_nonneg_right hE (log_nonneg hU)
  push_cast at this ⊢
  linarith

/-! ### Nonvanishing -/

theorem exists_minor_ne_zero [Fintype ι] {R S : ℕ} (hR : R.Prime) (hSR : S ≤ R)
    (hcard : R ≤ Fintype.card ι) {x w : ι → 𝓞 L} {Q : Ideal (𝓞 L)} (hQ : Prime Q)
    (hpQ : (R : 𝓞 L) ∈ Q) (hfrob : ∀ i, x i ^ R - w i ∈ Q)
    (hinj : ∀ i j, x i - x j ∈ Q → i = j) : ∃ f, minor' R S x w f ≠ 0 := by
  have := isMaximal_of_prime hQ
  have := charP_quot hR hpQ
  let _ : Field (𝓞 L ⧸ Q) := Ideal.Quotient.field Q
  let φ := Ideal.Quotient.mk Q
  have hmap : (derivMatrix R S S x w).map φ =
      derivMatrix R S S (fun i => φ (x i)) (fun i => φ (x i) ^ R) := by
    refine Matrix.ext fun rs zk => ?_
    have : φ (x zk.1) ^ R = φ (w zk.1) := by rw [← map_pow]; exact Ideal.Quotient.eq.2 (hfrob _)
    simp only [Matrix.map_apply, derivMatrix, map_mul, map_pow, map_natCast, this]
  have hLI : LinearIndependent (𝓞 L ⧸ Q) ((derivMatrix R S S x w).map φ).row := by
    rw [hmap]
    exact derivMatrix_rows_linearIndependent R hSR (Nat.mul_le_mul_right _ hcard) _
      fun i j h => hinj i j (Ideal.Quotient.eq.1 h)
  obtain ⟨f, -, hf⟩ := exists_det_submatrix_ne_zero_of_map φ _ hLI
  exact ⟨f, hf⟩

end

end Shared.Res.Dt
