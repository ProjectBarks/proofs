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
public import DegreeSixKernel.CubicSupply.Ar.Idx
public import DegreeSixKernel.CubicSupply.Box
public import DegreeSixKernel.CubicSupply.Zeta.Geom
import all DegreeSixKernel.Imports
import all Mathlib.Basic.Real.Basic
import all Mathlib.NumberTheory.NumberField.CanonicalEmbedding.ConvexBody

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Counting cubics of the box whose field has small discriminant -/

set_option autoImplicit false
set_option linter.all false

namespace CubicSupply.Ar

open NumberField Module Finset Filter
open NumberField.mixedEmbedding NumberField.InfinitePlace
open scoped NNReal

noncomputable section

/-! ### The two sign conventions -/

theorem cub_neg {R : Type*} [CommRing R] (A B C z : R) : cub (-A) B (-C) z = Box.cub A B C z := by
  unfold cub Box.cub; ring

theorem dsc_neg {R : Type*} [CommRing R] (A B C : R) : dsc (-A) B (-C) = Box.disc A B C := by
  unfold dsc Box.disc; ring

theorem cast_disc {R : Type*} [CommRing R] (A B C : ℤ) :
    ((Box.disc A B C : ℤ) : R) = Box.disc (A : R) B C := by simp [Box.disc]

/-- `u` is a root of the irreducible cubic `z³ - A z² + B z - C`. -/
def Rt {L : Type} [Field L] (t : ℤ × ℤ × ℤ) (u : 𝓞 L) : Prop :=
  NoRoot (-t.1) t.2.1 (-t.2.2) ∧ cub ((-t.1 : ℤ) : 𝓞 L) t.2.1 ((-t.2.2 : ℤ) : 𝓞 L) u = 0

theorem cub_of_neg {R : Type*} [CommRing R] {A B C : ℤ} {z : R}
    (h : cub ((-A : ℤ) : R) B ((-C : ℤ) : R) z = 0) : Box.cub (A : R) B C z = 0 := by
  rwa [Int.cast_neg, Int.cast_neg, cub_neg] at h

theorem neg_of_cub {R : Type*} [CommRing R] {A B C : ℤ} {z : R}
    (h : Box.cub (A : R) B C z = 0) : cub ((-A : ℤ) : R) B ((-C : ℤ) : R) z = 0 := by
  rwa [Int.cast_neg, Int.cast_neg, cub_neg]

theorem roots_complex {H A B C w α β : ℝ} (r : Box.Roots H A B C w α β) :
    Box.cub (A : ℂ) B C w = 0 ∧ Box.cub (A : ℂ) B C ⟨α, β⟩ = 0 := by
  rw [r.cub_complex, r.cub_complex]; simp

theorem disc_bounds {H : ℝ} (hH : 1000 ≤ H) {A B C : ℤ} (h : Box.InBox H A B C) :
    8 * H ^ 6 ≤ ((|dsc (-A) B (-C)| : ℤ) : ℝ) ∧ ((|dsc (-A) B (-C)| : ℤ) : ℝ) ≤ 32 * H ^ 6 ∧
      dsc (-A) B (-C) < 0 := by
  obtain ⟨w, α, β, r⟩ := (h.bds hH).exists_roots
  obtain ⟨h1, h2⟩ := r.disc_bds hH
  rw [← cast_disc, ← dsc_neg] at h1 h2
  have h0 : 0 < H ^ 6 := by positivity
  have hneg : ((dsc (-A) B (-C) : ℤ) : ℝ) < 0 := by linarith
  rw [Int.cast_abs, abs_of_neg hneg]
  exact ⟨by linarith, by linarith, by exact_mod_cast hneg⟩

variable {L : Type} [Field L] [NumberField L]

/-- Embeddings starting with a real one. -/
theorem exists_emb {H : ℝ} (hH : 1000 ≤ H) (h3 : finrank ℚ L = 3) {t : ℤ × ℤ × ℤ} {u : 𝓞 L}
    (hb : Box.InBox H t.1 t.2.1 t.2.2) (hu : Rt t u) :
    ∃ E : Emb L, ComplexEmbedding.IsReal (E.σ 0) := by
  obtain ⟨w, -, -, hw⟩ := (hb.bds hH).exists_real_root
  obtain ⟨φ, -⟩ := exists_hom h3 hu.1 (cub_coe hu.2) (neg_of_cub hw)
  refine ⟨Emb.ofFirst h3 (Complex.ofRealHom.comp φ.toRingHom), ?_⟩
  rw [Emb.ofFirst_zero, ComplexEmbedding.isReal_iff]; ext x; simp

/-! ### Schmidt's bound -/

/-- Minkowski: a generator with one conjugate below `1` and the others below `4 B`. -/
theorem Emb.exists_small (E : Emb L) (hr : ComplexEmbedding.IsReal (E.σ 0)) {B : ℕ}
    (hB : 1 ≤ B) (hD : |(discr L : ℝ)| ≤ (B : ℝ) ^ 4) :
    ∃ θ : 𝓞 L, θ ≠ 0 ∧ ‖E.σ 0 θ‖ < 1 ∧ ∀ i, ‖E.σ i θ‖ < 4 * B := by
  classical
  let w₀ : InfinitePlace L := InfinitePlace.mk (E.σ 0)
  let g : InfinitePlace L → ℝ≥0 := fun w => if w = w₀ then 1 else 4 * B
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hmult : mult w₀ = 1 := IsReal.mult_eq_one (isReal_mk_iff.2 hr)
  have hvol : minkowskiBound L ↑1 < MeasureTheory.volume (convexBodyLT L g) := by
    rw [convexBodyLT_volume]
    have hprod : ∏ w, g w ^ mult w = (4 * B) * (4 * B) := by
      have hsum := sum_mult_eq (K := L)
      rw [E.deg, ← add_sum_erase _ _ (mem_univ w₀), hmult] at hsum
      rw [← mul_prod_erase _ _ (mem_univ w₀), prod_congr rfl (g := fun w => (4 * B : ℝ≥0) ^ mult w)
        fun w hw => by simp [g, ne_of_mem_erase hw], prod_pow_eq_pow_sum,
        show ∑ w ∈ univ.erase w₀, mult w = 2 by omega]
      simp [g, sq]
    rw [hprod]
    have hle : (minkowskiBound L ↑1).toReal ≤ 8 * (B : ℝ) ^ 2 := by
      simp_rw [minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis,
        volume_fundamentalDomain_latticeBasis, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_inv, ENNReal.coe_toReal, ENNReal.toReal_ofNat, mixedEmbedding.finrank, E.deg]
      rw [Real.coe_sqrt, coe_nnNorm, Int.norm_eq_abs]
      have h1 : Real.sqrt |(discr L : ℝ)| ≤ (B : ℝ) ^ 2 := by
        rw [Real.sqrt_le_left (by positivity)]; nlinarith
      have h2 : (2 : ℝ)⁻¹ ^ nrComplexPlaces L ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      simp only [Units.val_one, map_one, Rat.cast_one, ENNReal.ofReal_one, ENNReal.toReal_one,
        one_mul]
      calc _ ≤ 1 * (B : ℝ) ^ 2 * 2 ^ 3 := by gcongr
        _ = _ := by ring
    rw [← ENNReal.ofReal_toReal (minkowskiBound_lt_top L _).ne, ← ENNReal.coe_mul,
      ← ENNReal.ofReal_coe_nnreal]
    refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).2
      (hle.trans_lt ?_)
    have h8 : (1 : ℝ) ≤ convexBodyLTFactor L := by exact_mod_cast one_le_convexBodyLTFactor L
    push_cast
    refine lt_of_lt_of_le ?_ (le_mul_of_one_le_left (by positivity) h8)
    nlinarith
  obtain ⟨θ, h0, hθ⟩ := exists_ne_zero_mem_ringOfIntegers_lt L hvol
  have hb : ∀ i, ‖E.σ i θ‖ < g (InfinitePlace.mk (E.σ i)) := fun i => hθ _
  refine ⟨θ, h0, by simpa [g, w₀] using hb 0, fun i => ?_⟩
  refine (hb i).trans_le ?_
  simp only [g]; split_ifs
  · push_cast; linarith
  · simp

/-- The box of keys. -/
def keys (B : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  Icc (-(12 * B : ℤ)) (12 * B) ×ˢ Icc (-(24 * B ^ 2 : ℤ)) (24 * B ^ 2) ×ˢ
    Icc (-(16 * B ^ 2 : ℤ)) (16 * B ^ 2)

theorem card_keys (B : ℕ) (hB : 1 ≤ B) : (keys B).card ≤ 25 * 49 * 33 * B ^ 5 := by
  simp only [keys, card_product, Int.card_Icc]
  have e1 : (12 * (B : ℤ) + 1 - -(12 * B)).toNat = 24 * B + 1 := by omega
  have e2 : (24 * (B : ℤ) ^ 2 + 1 - -(24 * B ^ 2)).toNat = 48 * B ^ 2 + 1 := by
    rw [show (24 * (B : ℤ) ^ 2 + 1 - -(24 * B ^ 2)) = ((48 * B ^ 2 + 1 : ℕ) : ℤ) by push_cast; ring]
    rfl
  have e3 : (16 * (B : ℤ) ^ 2 + 1 - -(16 * B ^ 2)).toNat = 32 * B ^ 2 + 1 := by
    rw [show (16 * (B : ℤ) ^ 2 + 1 - -(16 * B ^ 2)) = ((32 * B ^ 2 + 1 : ℕ) : ℤ) by push_cast; ring]
    rfl
  rw [e1, e2, e3]
  have hB2 : 1 ≤ B ^ 2 := Nat.one_le_pow _ _ hB
  calc _ ≤ (25 * B) * ((49 * B ^ 2) * (33 * B ^ 2)) := by gcongr <;> omega
    _ = _ := by ring

theorem mem_Icc_of_abs {n m : ℤ} (h : |(n : ℝ)| ≤ m) : n ∈ Icc (-m) m :=
  mem_Icc.2 (abs_le.1 (by exact_mod_cast h))

/-- Schmidt: a generator whose cubic has small coefficients. -/
theorem Emb.exists_key (E : Emb L) (hr : ComplexEmbedding.IsReal (E.σ 0)) {B : ℕ} (hB : 1 ≤ B) (hD : |(discr L : ℝ)| ≤ (B : ℝ) ^ 4) :
    ∃ κ ∈ keys B, ∃ θ : 𝓞 L, NoRoot κ.1 κ.2.1 κ.2.2 ∧ cub (κ.1 : 𝓞 L) κ.2.1 κ.2.2 θ = 0 := by
  obtain ⟨θ, h0, hθ0, hθ⟩ := E.exists_small hr hB hD
  obtain ⟨a, b, c, hno, hr⟩ := exists_gen E.deg θ fun n hn => by
    subst hn
    simp only [map_intCast, Complex.norm_intCast] at hθ0
    have : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hθ0)
    exact h0 (by rw [this]; simp)
  obtain ⟨ha, hb, hc⟩ := E.coeffs hno (cub_coe hr)
  simp only [Emb.tr, Emb.md, Emb.nm] at ha hb hc
  have h1 := (hθ 1).le
  have h2 := (hθ 2).le
  have h0' := hθ0.le
  generalize E.σ 0 θ = x at *
  generalize E.σ 1 θ = y at *
  generalize E.σ 2 θ = z at *
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have mxy : ‖x * y‖ ≤ 1 * (4 * B) := by rw [norm_mul]; gcongr
  have mxz : ‖x * z‖ ≤ 1 * (4 * B) := by rw [norm_mul]; gcongr
  have myz : ‖y * z‖ ≤ (4 * B) * (4 * B) := by rw [norm_mul]; gcongr
  have mxyz : ‖x * y * z‖ ≤ 1 * (4 * B) * (4 * B) := by rw [norm_mul]; gcongr
  have na : |(a : ℝ)| ≤ ‖x‖ + ‖y‖ + ‖z‖ := by
    rw [← Complex.norm_intCast, ha, norm_neg]; exact norm_add₃_le
  have nb : |(b : ℝ)| ≤ ‖x * y‖ + ‖x * z‖ + ‖y * z‖ := by
    rw [← Complex.norm_intCast, hb]; exact norm_add₃_le
  have nc : |(c : ℝ)| = ‖x * y * z‖ := by rw [← Complex.norm_intCast, hc, norm_neg]
  refine ⟨(a, b, c), ?_, θ, hno, hr⟩
  simp only [keys, mem_product]
  refine ⟨mem_Icc_of_abs ?_, mem_Icc_of_abs ?_, mem_Icc_of_abs ?_⟩
  · change |(a : ℝ)| ≤ _
    push_cast; linarith
  · change |(b : ℝ)| ≤ _
    push_cast; nlinarith
  · change |(c : ℝ)| ≤ _
    push_cast; linarith

/-! ### Packing in one field -/

/-- The position of the nonreal conjugates of a root. -/
theorem Emb.pos (E : Emb L) (hr : ComplexEmbedding.IsReal (E.σ 0)) {H : ℝ} (hH : 1000 ≤ H)
    {t : ℤ × ℤ × ℤ} {u : 𝓞 L} (hb : Box.InBox H t.1 t.2.1 t.2.2) (hu : Rt t u) :
    (E.σ 0 u).im = 0 ∧ -(53 / 100) ≤ (E.σ 0 u).re ∧ (E.σ 0 u).re ≤ -(47 / 100) ∧
      ∀ i, i ≠ 0 → (E.σ i u).re = (E.σ 1 u).re ∧ |(E.σ i u).im| = |(E.σ 1 u).im| ∧
        9 / 10 * H ≤ (E.σ i u).re ∧ (E.σ i u).re ≤ 11 / 10 * H ∧
        9 / 10 * H ≤ |(E.σ i u).im| ∧ |(E.σ i u).im| ≤ 11 / 10 * H := by
  obtain ⟨w, α, β, r⟩ := (hb.bds hH).exists_roots
  have hβ := r.beta_pos hH
  have hc : ∀ i, E.σ i u = w ∨ E.σ i u = ⟨α, β⟩ ∨ E.σ i u = ⟨α, -β⟩ := fun i => by
    have := cub_of_neg (map_cub_int (E.σ i) (cub_coe hu.2))
    simp only [← Complex.ofReal_intCast] at this
    rw [r.cub_complex] at this
    simpa [sub_eq_zero, or_assoc] using this
  have h0 : E.σ 0 u = w := by
    have him : (E.σ 0 u).im = 0 := by
      rw [← hr.coe_embedding_apply]; rfl
    rcases hc 0 with h | h | h
    · exact h
    · rw [h] at him; exact absurd him hβ.ne'
    · rw [h] at him; exact absurd (neg_eq_zero.1 him) hβ.ne'
  have hi : ∀ i, i ≠ 0 → (E.σ i u).re = α ∧ |(E.σ i u).im| = β := fun i hi => by
    rcases hc i with h | h | h
    · exact absurd (E.v_inj hu.1 (cub_coe hu.2) (h.trans h0.symm)) hi
    · rw [h]; exact ⟨rfl, abs_of_pos hβ⟩
    · rw [h]; exact ⟨rfl, by simp [abs_of_pos hβ]⟩
  rw [h0]
  refine ⟨rfl, r.w1, r.w2, fun i hi' => ?_⟩
  rw [(hi i hi').1, (hi i hi').2, (hi 1 (by decide)).1, (hi 1 (by decide)).2]
  exact ⟨rfl, rfl, by linarith [r.a1], by linarith [r.a2], by linarith [r.b1], by linarith [r.b2]⟩

theorem norm_sub_lt_two {z z' : ℂ} (h1 : |z.re - z'.re| < 1) (h2 : |abs z.im - abs z'.im| < 1)
    (h3 : 0 < z.im ↔ 0 < z'.im) (h4 : z.im ≠ 0) (h5 : z'.im ≠ 0) : ‖z - z'‖ < 2 := by
  have h6 : |z.im - z'.im| < 1 := by
    rcases h4.lt_or_gt with h | h
    · have h' : z'.im < 0 := h5.lt_or_gt.resolve_right fun h' => h.not_gt (h3.2 h')
      rwa [abs_of_neg h, abs_of_neg h', neg_sub_neg, abs_sub_comm] at h2
    · rwa [abs_of_pos h, abs_of_pos (h3.1 h)] at h2
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
  rw [Complex.sub_re, Complex.sub_im]; linarith

/-- One field carries at most `(2 M)²` members when `H ≤ 4 M`. -/
theorem card_le_of_field {H : ℝ} (hH : 1000 ≤ H) {M : ℕ} (hM : H ≤ 4 * M) (E : Emb L)
    (hr : ComplexEmbedding.IsReal (E.σ 0)) (T : Finset (ℤ × ℤ × ℤ))
    (hT : ∀ t ∈ T, Box.InBox H t.1 t.2.1 t.2.2 ∧ ∃ u : 𝓞 L, Rt t u) : T.card ≤ (2 * M) ^ 2 := by
  classical
  choose! u hu using fun t ht => (hT t ht).2
  have P := fun t ht => E.pos hr hH (hT t ht).1 (hu t ht)
  have hne : (1 : Fin 3) ≠ 0 := by decide
  have him : ∀ t ∈ T, ∀ i, i ≠ 0 → (E.σ i (u t)).im ≠ 0 := fun t ht i hi h => by
    have := ((P t ht).2.2.2 i hi).2.2.2.2.1
    rw [h, abs_zero] at this; linarith
  -- the two nonreal embeddings have opposite signs
  have hopp : ∀ t ∈ T, (0 < (E.σ 2 (u t)).im ↔ ¬ 0 < (E.σ 1 (u t)).im) := fun t ht => by
    have e := (P t ht).2.2.2 2 (by decide)
    have n1 := him t ht 1 hne
    have n2 := him t ht 2 (by decide)
    have hd : E.σ 2 (u t) ≠ E.σ 1 (u t) :=
      (E.v_inj (hu t ht).1 (cub_coe (hu t ht).2)).ne (by decide)
    rcases abs_eq_abs.1 e.2.1 with h | h
    · exact absurd (Complex.ext e.1 h) hd
    · rw [h]
      rcases n1.lt_or_gt with h' | h'
      · exact ⟨fun _ => h'.not_gt, fun _ => by linarith⟩
      · exact ⟨fun h'' => absurd h' (by linarith), fun h'' => absurd h' h''⟩
  let f : ℤ × ℤ × ℤ → Fin 2 → ℝ := fun t =>
    ![(E.σ 1 (u t)).re - 9 / 10 * H + (if 0 < (E.σ 1 (u t)).im then (M : ℝ) else 0),
      |(E.σ 1 (u t)).im| - 9 / 10 * H]
  have key := Zeta.card_le_grid T f (2 * M) ?_ ?_
  · simpa using key
  · intro t ht i
    obtain ⟨-, -, a1, a2, b1, b2⟩ := (P t ht).2.2.2 1 hne
    push_cast
    fin_cases i
    · simp only [f]; simp; split_ifs <;> constructor <;> linarith
    · simp only [f]; simp; constructor <;> linarith
  intro t ht t' ht' hcl
  obtain ⟨z0, w1, w2, Q⟩ := P t ht
  obtain ⟨z0', w1', w2', Q'⟩ := P t' ht'
  obtain ⟨-, -, a1, a2, -, -⟩ := Q 1 hne
  obtain ⟨-, -, a1', a2', -, -⟩ := Q' 1 hne
  have c0 := hcl 0
  have c1 := hcl 1
  simp [f] at c0 c1
  rw [abs_lt] at c0 c1
  have hs : (0 < (E.σ 1 (u t)).im ↔ 0 < (E.σ 1 (u t')).im) ∧
      |(E.σ 1 (u t)).re - (E.σ 1 (u t')).re| < 1 := by
    rw [abs_lt]
    by_cases s1 : 0 < (E.σ 1 (u t)).im <;> by_cases s2 : 0 < (E.σ 1 (u t')).im <;>
      simp only [s1, s2, ↓reduceIte] at c0 ⊢ <;> simp <;> (try constructor) <;> linarith
  have hcx : ∀ i, i ≠ 0 → (0 < (E.σ i (u t)).im ↔ 0 < (E.σ i (u t')).im) →
      ‖E.σ i (u t) - E.σ i (u t')‖ < 2 := fun i hi h =>
    norm_sub_lt_two (by rw [(Q i hi).1, (Q' i hi).1]; exact hs.2)
      (by rw [(Q i hi).2.1, (Q' i hi).2.1, abs_lt]; constructor <;> linarith) h (him t ht i hi)
      (him t' ht' i hi)
  have d1 := hcx 1 hne hs.1
  have d2 := hcx 2 (by decide) (by rw [hopp t ht, hopp t' ht', hs.1])
  have d0 : ‖E.σ 0 (u t) - E.σ 0 (u t')‖ ≤ 1 / 10 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.sub_re, Complex.sub_im, z0, z0', sub_self, abs_zero, add_zero, abs_le]
    constructor <;> linarith
  have heq : u t = u t' := sub_eq_zero.1 (E.eq_zero_of_nm_lt (x := u t - u t') (by
    have e : ∀ i, E.σ i ((u t - u t' : 𝓞 L) : L) = E.σ i (u t) - E.σ i (u t') := fun i => by
      rw [← Emb.v_apply, map_sub]; rfl
    simp only [Emb.nm, e, norm_mul]
    refine lt_of_le_of_lt (b := 1 / 10 * 2 * 2) ?_ (by norm_num)
    gcongr))
  obtain ⟨x1, x2, x3⟩ := E.coeffs (hu t ht).1 (cub_coe (hu t ht).2)
  obtain ⟨y1, y2, y3⟩ := E.coeffs (hu t' ht').1 (cub_coe (hu t' ht').2)
  rw [heq] at x1 x2 x3
  have e1 : -t.1 = -t'.1 := by exact_mod_cast x1.trans y1.symm
  have e2 : t.2.1 = t'.2.1 := by exact_mod_cast x2.trans y2.symm
  have e3 : -t.2.2 = -t'.2.2 := by exact_mod_cast x3.trans y3.symm
  exact Prod.ext (neg_inj.1 e1) (Prod.ext e2 (neg_inj.1 e3))

/-- `t` comes from a field of discriminant at most `B⁴`. -/
def Small (H : ℝ) (B : ℕ) (t : ℤ × ℤ × ℤ) : Prop :=
  Box.InBox H t.1 t.2.1 t.2.2 ∧ ∃ (L : Type) (_ : Field L) (_ : NumberField L) (u : 𝓞 L),
    finrank ℚ L = 3 ∧ Rt t u ∧ |(discr L : ℝ)| ≤ (B : ℝ) ^ 4

/-- `t` comes from a field generated by a root of the cubic `κ`. -/
def Keyed (κ : ℤ × ℤ × ℤ) (t : ℤ × ℤ × ℤ) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (u θ : 𝓞 L),
    finrank ℚ L = 3 ∧ Rt t u ∧ NoRoot κ.1 κ.2.1 κ.2.2 ∧ cub (κ.1 : 𝓞 L) κ.2.1 κ.2.2 θ = 0

theorem Small.keyed {H : ℝ} (hH : 1000 ≤ H) {B : ℕ} (hB : 1 ≤ B) {t : ℤ × ℤ × ℤ}
    (h : Small H B t) : ∃ κ ∈ keys B, Keyed κ t := by
  obtain ⟨hb, L, _, _, u, h3, hu, hD⟩ := h
  obtain ⟨E, hr⟩ := exists_emb hH h3 hb hu
  obtain ⟨κ, hκ, θ, hno, hθ⟩ := E.exists_key hr hB hD
  exact ⟨κ, hκ, L, inferInstance, inferInstance, u, θ, h3, hu, hno, hθ⟩

/-- The tail bound. -/
theorem card_small_le {H : ℝ} (hH : 1000 ≤ H) {B M : ℕ} (hB : 1 ≤ B) (hM : H ≤ 4 * M)
    (T : Finset (ℤ × ℤ × ℤ)) (hT : ∀ t ∈ T, Small H B t) :
    T.card ≤ (2 * M) ^ 2 * (25 * 49 * 33 * B ^ 5) := by
  classical
  choose! κ hκ hk using fun t h => (hT t h).keyed hH hB
  have hsub : T.image κ ⊆ keys B := fun k hk' => by
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hk'; exact hκ t ht
  refine (card_le_mul_card_image (f := κ) T ((2 * M) ^ 2) fun k hk' => ?_).trans
    (Nat.mul_le_mul_left _ ((card_le_card hsub).trans (card_keys B hB)))
  obtain ⟨t₀, h₀, rfl⟩ := mem_image.1 hk'
  obtain ⟨L, _, _, u₀, θ₀, h3, hu₀, -, hθ₀⟩ := hk t₀ h₀
  obtain ⟨E, hr⟩ := exists_emb hH h3 (hT t₀ h₀).1 hu₀
  refine card_le_of_field hH hM E hr _ fun t ht => ?_
  obtain ⟨ht, e⟩ := mem_filter.1 ht
  obtain ⟨L', _, _, u, θ, h3', hu, hno, hθ⟩ := e ▸ hk t ht
  obtain ⟨φ, -⟩ := exists_hom h3' hno (cub_coe hθ) (cub_coe hθ₀)
  exact ⟨(hT t ht).1, RingOfIntegers.mapRingHom φ.toRingHom u, hu.1, map_cub_int _ hu.2⟩

end

end CubicSupply.Ar
end
