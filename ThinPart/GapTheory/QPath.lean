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

public import ThinPart.GapTheory.QGauge
public import ThinPart.GapTheory.QOrd

@[expose] public section

set_option linter.all false

/-!
# Realizing the adjoint action of a label in the connected adjoint group
-/

set_option linter.all false
set_option linter.style.openClassical false

namespace GapTheory

open Matrix Finset ThinPart OrbitGeom NumberField
open LieArith (Proj)
open GapTheory.QF (nrd trd)
open GapTheory.QF.Algebra (Q sc nrd_sc_add nrd_smul trd_smul)
open scoped Classical

noncomputable section

/-! ### Quadratic interpolation -/

/-- The quadratic interpolation with coefficients `A`, `B`, `C`. -/
def bq {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (A B C : M) (t : R) : M :=
  (1 - t) ^ 2 • A + ((1 - t) * t) • B + t ^ 2 • C

section Bq

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (A B C : M)

theorem bq_zero : bq A B C (0 : R) = A := by simp [bq]
theorem bq_one : bq A B C (1 : R) = C := by simp [bq]

end Bq

theorem bq_rat {K R M N : Type} [Field K] [CharZero K] [Field R] [CharZero R] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module R N] {F : Type} [FunLike F M N] [AddMonoidHomClass F M N]
    (f : F) (A B C : M) (q : ℚ) : f (bq A B C (q : K)) = bq (f A) (f B) (f C) (q : R) := by
  have e1 : ∀ {L : Type} [Field L] [CharZero L], (1 - (q : L)) ^ 2 = (((1 - q) ^ 2 : ℚ) : L) := by
    intro L _ _; rw [_root_.Rat.cast_pow, _root_.Rat.cast_sub, _root_.Rat.cast_one]
  have e2 : ∀ {L : Type} [Field L] [CharZero L], (1 - (q : L)) * q = (((1 - q) * q : ℚ) : L) := by
    intro L _ _; rw [_root_.Rat.cast_mul, _root_.Rat.cast_sub, _root_.Rat.cast_one]
  have e3 : ∀ {L : Type} [Field L] [CharZero L], (q : L) ^ 2 = ((q ^ 2 : ℚ) : L) := by
    intro L _ _; rw [_root_.Rat.cast_pow]
  simp only [bq, e1, e2, e3, map_add, map_ratCast_smul f K R]

theorem continuous_bq {M : Type} [AddCommGroup M] [Module ℝ M] [TopologicalSpace M]
    [ContinuousAdd M] [ContinuousSMul ℝ M] (A B C : M) : Continuous (bq (R := ℝ) A B C) := by
  unfold bq; fun_prop

/-- The trace `τ` and norm `ν` of a quaternion joined to `1` by a segment of units. -/
def Seg (τ ν : ℂ) : Prop := ‖ν - 1‖ ≤ 1 / 2 ∧ -1 / 2 ≤ τ.re

theorem Seg.conj {τ ν : ℂ} (h : Seg τ ν) :
    Seg ((starRingEnd ℂ) τ) ((starRingEnd ℂ) ν) := by
  refine ⟨?_, by simpa using h.2⟩
  have : (starRingEnd ℂ) ν - 1 = (starRingEnd ℂ) (ν - 1) := by simp
  rw [this, Complex.norm_conj]; exact h.1

theorem re_bq (τ ν : ℂ) (t : ℝ) :
    (bq (1 : ℂ) τ ν (t : ℂ)).re = (1 - t) ^ 2 + (1 - t) * t * τ.re + t ^ 2 * ν.re := by
  have e : bq (1 : ℂ) τ ν (t : ℂ) = (((1 - t) ^ 2 : ℝ) : ℂ) + (((1 - t) * t : ℝ) : ℂ) * τ +
      ((t ^ 2 : ℝ) : ℂ) * ν := by simp [bq]
  rw [e, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    Complex.ofReal_re]

theorem ar_seg {s t a b : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) (ha : -1 / 2 ≤ a)
    (hb : 1 / 2 ≤ b) : 0 < s ^ 2 + s * t * a + t ^ 2 * b := by
  have h1 := mul_le_mul_of_nonneg_left ha (mul_nonneg hs ht)
  have h2 := mul_le_mul_of_nonneg_left hb (sq_nonneg t)
  nlinarith [sq_nonneg (s - t / 4), sq_nonneg (s - t)]

theorem Seg.ne {τ ν : ℂ} (h : Seg τ ν) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    bq (1 : ℂ) τ ν (t : ℂ) ≠ 0 := fun e => by
  have h2 := (abs_le.1 ((Complex.abs_re_le_norm _).trans h.1)).1
  rw [Complex.sub_re, Complex.one_re] at h2
  have := ar_seg (sub_nonneg.2 h1) h0 (by ring) h.2 (by linarith : 1 / 2 ≤ ν.re)
  rw [← re_bq, e, Complex.zero_re] at this
  exact lt_irrefl _ this

theorem seg_of_near {τ ν ε μ : ℂ} {δ : ℝ} (hν : ‖ν - 1‖ ≤ 1 / 4) (hε : ε = 1 ∨ ε = -1)
    (hτ : 0 ≤ (ε * τ).re) (hμ : ‖μ - ε‖ ≤ δ) (hδ : δ * (1 + ‖τ‖) ≤ 1 / 16) :
    Seg (μ * τ) (μ ^ 2 * ν) := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hμ
  have hε1 : ‖ε‖ = 1 := by rcases hε with rfl | rfl <;> simp
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> simp
  have hτ0 := norm_nonneg τ
  have hδ1 : δ ≤ 1 / 16 := by nlinarith
  have hδ2 : ‖(μ - ε) * τ‖ ≤ 1 / 16 := by
    rw [norm_mul]; nlinarith
  constructor
  · have h1 : ‖μ + ε‖ ≤ 3 := by
      have := norm_add_le (μ - ε) (ε + ε)
      rw [show μ - ε + (ε + ε) = μ + ε by ring] at this
      have := norm_add_le ε ε
      linarith
    have h2 : ‖(μ - ε) * (μ + ε)‖ ≤ 3 / 16 := by
      rw [norm_mul]; nlinarith [norm_nonneg (μ + ε), norm_nonneg (μ - ε)]
    have h3 : ‖ν‖ ≤ 5 / 4 := by
      have := norm_add_le (ν - 1) 1
      rw [sub_add_cancel, norm_one] at this; linarith
    have h4 : ‖(μ - ε) * (μ + ε) * ν‖ ≤ 3 / 16 * (5 / 4) := by
      rw [norm_mul]; exact mul_le_mul h2 h3 (norm_nonneg _) (by norm_num)
    rw [show μ ^ 2 * ν - 1 = (μ - ε) * (μ + ε) * ν + (ν - 1) by linear_combination ν * hε2]
    exact (norm_add_le _ _).trans (by linarith)
  · have := (abs_le.1 ((Complex.abs_re_le_norm _).trans hδ2)).1
    rw [show μ * τ = ε * τ + (μ - ε) * τ by ring, Complex.add_re]; linarith

/-! ### Choosing the sign -/

section Sign

variable {K : Type} [Field K] [NumberField K] {a b : K}

theorem seg_emb {τ ν : K} (h : ∀ w : InfinitePlace K, Seg (w.embedding τ) (w.embedding ν))
    (σ : K →+* ℂ) : Seg (σ τ) (σ ν) := by
  have := h (InfinitePlace.mk σ)
  rcases InfinitePlace.embedding_mk_eq σ with e | e <;> rw [e] at this
  · exact this
  · simpa using this.conj

/-- The sign making the real part of `τ` nonnegative. -/
def sgnC (τ : ℂ) : ℂ := if 0 ≤ τ.re then 1 else -1

theorem sgnC_spec (τ : ℂ) : (sgnC τ = 1 ∨ sgnC τ = -1) ∧ 0 ≤ (sgnC τ * τ).re ∧
    ((sgnC τ).re : ℂ) = sgnC τ := by
  unfold sgnC; split_ifs with h
  · simp [h]
  · simp; linarith

theorem ar_delta {x y : ℝ} (hy : 0 ≤ y) (h : x ≤ y) : 1 / 16 / (1 + y) * (1 + x) ≤ 1 / 16 := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; linarith

theorem exists_seg {l : K} (hl : l ≠ 0) {T : ℕ} (hT : 0 < T) {x : Q K a b}
    (hx : Shell l T (nrd x)) : ∃ μ : K, μ ≠ 0 ∧
      ∀ σ : K →+* ℂ, Seg (σ (trd (μ • x))) (σ (nrd (μ • x))) := by
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hTK : (T : K) ≠ 0 := by exact_mod_cast hT.ne'
  obtain ⟨s, es⟩ : ∃ s : K, s = (l * T)⁻¹ := ⟨_, rfl⟩
  have hs0 : s ≠ 0 := by rw [es]; exact inv_ne_zero (mul_ne_zero hl hTK)
  have hν : ∀ w : InfinitePlace K, ‖w.embedding (s ^ 2 * nrd x) - 1‖ ≤ 1 / 4 := fun w => by
    have h1 := (le_hs w _).trans hx
    rw [← InfinitePlace.norm_embedding_eq] at h1
    have hT2 : (0 : ℝ) < (T : ℝ) ^ 2 := by positivity
    have e : s ^ 2 * nrd x - 1 = (nrd x / l ^ 2 - (T : K) ^ 2) / (T : K) ^ 2 := by
      rw [es]; field_simp
    rw [← map_one w.embedding, ← map_sub, e, map_div₀, norm_div, map_pow, map_natCast,
      norm_pow, Complex.norm_natCast, div_le_iff₀ hT2]
    linarith
  obtain ⟨τ, hτ⟩ : ∃ τ : K, τ = s * trd x := ⟨_, rfl⟩
  have hH := hs_nonneg τ
  obtain ⟨μ, hμ⟩ := exists_approx (K := K) (fun w => sgnC (w.embedding τ))
    (ε := 1 / 16 / (1 + hs τ)) (by positivity)
  have key : ∀ w : InfinitePlace K, Seg (w.embedding (μ * τ))
      (w.embedding (μ ^ 2 * (s ^ 2 * nrd x))) := fun w => by
    obtain ⟨h1, h2, h3⟩ := sgnC_spec (w.embedding τ)
    have h4 := hμ w
    simp only [h3, ite_self] at h4
    rw [map_mul, map_mul, map_pow]
    refine seg_of_near (hν w) h1 h2 h4 ?_
    exact ar_delta hH (emb_le_hs w.embedding τ)
  refine ⟨μ * s, mul_ne_zero (fun e => ?_) hs0, fun σ => ?_⟩
  · have := (key (Classical.arbitrary _)).1
    rw [e] at this; norm_num at this
  · rw [trd_smul, nrd_smul, mul_assoc, ← hτ, mul_pow, mul_assoc]
    exact seg_emb key σ

end Sign

/-! ### Paths in the automorphism group -/

section Path

variable {n : ℕ} {c : Bracket n ℝ}

theorem kinv_mul_of (hc : IsSemisimple c) {g : GL (Fin n) ℝ}
    (hg : PreservesBracket c (g : Mat n ℝ)) : kinv c g * g = 1 := by
  rw [kinv, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (g : Mat n ℝ)ᵀ,
    gram_of_preserves hg, nonsing_inv_mul _ hc.nondeg]

/-- The end of a continuous path through `1` that is an automorphism at rational times. -/
theorem exists_G_of_path (hc : IsSemisimple c) {f : ℝ → Mat n ℝ} (hf : Continuous f)
    (h0 : f 0 = 1) (hq : ∀ q : ℚ, ∃ g : GL (Fin n) ℝ, (g : Mat n ℝ) = f q ∧
      PreservesBracket c (g : Mat n ℝ)) : ∃ g : AdjointGroup c, mat g = f 1 := by
  have hp : ∀ t, PreservesBracket c (f t) := fun t =>
    Rat.denseRange_cast.induction_on t (isClosed_preserves.preimage hf) fun q => by
      obtain ⟨g, e, h⟩ := hq q; rwa [e] at h
  have hi : ∀ t, kinv c (f t) * f t = 1 := fun t =>
    Rat.denseRange_cast.induction_on t (p := fun t => kinv c (f t) * f t = 1)
      (isClosed_eq ((continuous_kinv.comp hf).matrix_mul hf) continuous_const) fun q => by
        obtain ⟨g, e, h⟩ := hq q; rw [← e]; exact kinv_mul_of hc h
  let γ : ℝ → GL (Fin n) ℝ := fun t => ⟨f t, kinv c (f t), mul_eq_one_comm.1 (hi t), hi t⟩
  have hγ : Continuous γ := Units.continuous_iff.2 ⟨hf, continuous_kinv.comp hf⟩
  have hm : γ 1 ∈ AdjointGroup c := mem_adjointGroup.2
    (subset_component (isPreconnected_range hγ) ⟨0, Units.ext h0⟩
      (by rintro _ ⟨t, rfl⟩; exact hp t) ⟨1, rfl⟩)
  exact ⟨⟨γ 1, hm⟩, rfl⟩

/-- Clamping to `[0, 1]`. -/
def clp (t : ℝ) : ℝ := max 0 (min 1 t)

theorem clp_mem (t : ℝ) : 0 ≤ clp t ∧ clp t ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem continuous_clp : Continuous clp := by unfold clp; fun_prop

theorem clp_rat (q : ℚ) : clp q = ((max 0 (min 1 q) : ℚ) : ℝ) := by
  simp [clp]

end Path

/-! ### The scalar algebra -/

section Scal

variable {k : Type} [Field k] [NumberField k] {D n : ℕ} {ck : Bracket D k}
  {c : Bracket n ℝ} {φ : Vec D k →+ Vec n ℝ} (P : Proj ck c φ)

/-- The element of the complexified scalar algebra with prescribed values. -/
def spc (f : (k →+* ℂ) → ℂ) : Mat n ℂ := ∑ σ, f σ • idem (realC P) σ

theorem spc_mul (f g : (k →+* ℂ) → ℂ) : spc P f * spc P g = spc P fun σ => f σ * g σ := by
  simp only [spc, sum_mul, mul_sum, smul_mul_smul_comm, idem_mul_idem, smul_ite, smul_zero,
    sum_ite_eq, mem_univ, ite_true]

theorem spc_one : spc P (fun _ => 1) = 1 := by simp [spc, sum_idem]

theorem spc_scal (r : k) : cplx n (P.scal r) = spc P fun σ => σ r := by
  rw [← scalC_realC, ← mul_one (scalC (realC P) r), ← sum_idem (realC P), mul_sum]
  exact sum_congr rfl fun σ _ => scalC_mul_idem _ r σ

theorem spc_bq (τ ν : k) (t : ℝ) : cplx n (bq 1 (P.scal τ) (P.scal ν) t) =
    spc P fun σ => bq (1 : ℂ) (σ τ) (σ ν) (t : ℂ) := by
  have e : ∀ (s : ℝ) (M : Mat n ℝ), cplx n (s • M) = (s : ℂ) • cplx n M := fun s M => by
    ext i j; simp [cplx_apply]
  have e1 : cplx n 1 = spc P fun _ => 1 := by rw [map_one, spc_one]
  simp only [bq, map_add, e, e1, spc_scal, spc, smul_sum, smul_smul, ← sum_add_distrib,
    ← add_smul, smul_eq_mul]
  push_cast; rfl

/-- The real part of a complex matrix. -/
def reM (X : Mat n ℂ) : Mat n ℝ := X.map Complex.re

theorem reM_mul (A : Mat n ℝ) (X : Mat n ℂ) : reM (cplx n A * X) = A * reM X := by
  ext i j; simp [reM, Matrix.mul_apply, cplx_apply]

theorem reM_one : reM (1 : Mat n ℂ) = 1 := by
  ext i j; by_cases h : i = j <;> simp [reM, Matrix.one_apply, h]

/-- The inverse of the interpolated scalar. -/
def bqInv (τ ν : k) (t : ℝ) : Mat n ℝ :=
  reM (spc P fun σ => (bq (1 : ℂ) (σ τ) (σ ν) (t : ℂ))⁻¹)

variable {P} {τ ν : k}

theorem bqInv_mul (h : ∀ σ : k →+* ℂ, Seg (σ τ) (σ ν)) (t : ℝ) :
    bqInv P τ ν (clp t) * bq 1 (P.scal τ) (P.scal ν) (clp t) = 1 := by
  rw [mul_eq_one_comm, bqInv, ← reM_mul, spc_bq, spc_mul, ← reM_one, ← spc_one P]
  congr 2; funext σ
  exact mul_inv_cancel₀ ((h σ).ne (clp_mem t).1 (clp_mem t).2)

theorem continuous_bqInv (h : ∀ σ : k →+* ℂ, Seg (σ τ) (σ ν)) :
    Continuous fun t => bqInv P τ ν (clp t) := by
  refine Continuous.matrix_map (continuous_finsetSum _ fun σ _ => ?_) Complex.continuous_re
  refine Continuous.smul (Continuous.inv₀ ?_ fun t =>
    (h σ).ne (clp_mem t).1 (clp_mem t).2) continuous_const
  have := continuous_clp
  unfold bq; fun_prop

/-! ### The path attached to a quaternion -/

variable (B : QMod ck) (y : B.A)

variable (P) in
/-- The interpolation of `cj`. -/
def cjP (t : ℝ) : Mat n ℝ :=
  bq 1 (P.real (trd y • (1 : Mat D k) + ad ck (B.ofQ y))) (P.real (B.cj y)) t

theorem cjP_rat (q : ℚ) : cjP P B y q = P.real (B.cj (sc (1 - (q : k)) + (q : k) • y)) := by
  rw [B.cj_path, cjP, ← map_one P.real, ← bq_rat (K := k)]; rfl

theorem nrd_path (q : ℚ) : nrd (sc (1 - (q : k)) + (q : k) • y) = bq 1 (trd y) (nrd y) (q : k) := by
  rw [nrd_sc_add, trd_smul, nrd_smul]; simp only [bq, smul_eq_mul]; ring

theorem cjP_eq (h : ∀ σ : k →+* ℂ, Seg (σ (trd y)) (σ (nrd y))) {t : ℝ} {z : B.A}
    (hz : nrd z ≠ 0) (h1 : cjP P B y (clp t) = P.real (B.cj z))
    (h2 : bq 1 (P.scal (trd y)) (P.scal (nrd y)) (clp t) = P.scal (nrd z)) :
    bqInv P (trd y) (nrd y) (clp t) * cjP P B y (clp t) = P.real (B.adm z) := by
  have := bqInv_mul (P := P) h t
  rw [h2] at this
  rw [h1, show B.cj z = nrd z • B.adm z by rw [QMod.adm, smul_inv_smul₀ hz], P.real_smul,
    ← Matrix.mul_assoc, this, Matrix.one_mul]

theorem nrd_ne_of_seg (h : ∀ σ : k →+* ℂ, Seg (σ (trd y)) (σ (nrd y))) {t : ℝ} {z : k}
    (hz : ∀ σ : k →+* ℂ, σ z = bq (1 : ℂ) (σ (trd y)) (σ (nrd y)) (clp t : ℂ)) : z ≠ 0 := by
  rintro rfl
  let σ := (Classical.arbitrary (InfinitePlace k)).embedding
  exact (h σ).ne (clp_mem t).1 (clp_mem t).2 (by rw [← hz, map_zero])

/-- **Realization.** A quaternion joined to `1` by a segment of units acts through `G`. -/
theorem exists_G_adm (hc : IsSemisimple c)
    (h : ∀ σ : k →+* ℂ, Seg (σ (trd y)) (σ (nrd y))) :
    ∃ g : AdjointGroup c, P.real (B.adm y) = mat g := by
  obtain ⟨g, hg⟩ := exists_G_of_path hc
    (f := fun t => bqInv P (trd y) (nrd y) (clp t) * cjP P B y (clp t))
    ((continuous_bqInv h).matrix_mul ((continuous_bq _ _ _).comp continuous_clp))
    (by
      have := bqInv_mul (P := P) h 0
      simp only [show clp 0 = 0 by simp [clp], cjP, bq_zero] at this ⊢
      exact this) fun q => by
    obtain ⟨q', hq'⟩ : ∃ q' : ℚ, q' = max 0 (min 1 q) := ⟨_, rfl⟩
    have e : clp q = q' := by rw [hq', clp_rat]
    have hz : nrd (sc (1 - (q' : k)) + (q' : k) • y) ≠ 0 := nrd_ne_of_seg B y h (t := q)
      fun σ => by rw [nrd_path, bq_rat (R := ℂ), map_one, e]; simp
    refine ⟨Units.map P.real.toMonoidHom (B.admU hz), ?_, preserves_real P (B.preserves_adm hz)⟩
    refine (cjP_eq B y h hz ?_ ?_).symm
    · rw [e, cjP_rat]
    · rw [e, nrd_path, bq_rat (R := ℝ), map_one]
  refine ⟨g, ?_⟩
  have e : clp 1 = 1 := by simp [clp]
  have hz : nrd y ≠ 0 := nrd_ne_of_seg B y h (t := 1) fun σ => by rw [e]; simp [bq_one]
  rw [hg, cjP_eq B y h hz (by rw [e, cjP, bq_one]) (by rw [e, bq_one])]

end Scal

/-! ### A noncompact place -/

section Cpt

variable {k : Type} [Field k] [NumberField k] {D n : ℕ} {ck : Bracket D k}
  {c : Bracket n ℝ} {φ : Vec D k →+ Vec n ℝ}

theorem denseRange_proj (P : Proj ck c φ) : DenseRange φ := fun v => by
  refine P.induction (p := fun v => v ∈ closure (Set.range φ))
    (fun x => subset_closure ⟨x, rfl⟩) (subset_closure ⟨0, map_zero φ⟩)
    (fun x y hx hy => map_mem_closure₂ continuous_add hx hy ?_)
    (fun s x hx => Rat.denseRange_cast.induction_on s (p := fun s => s • x ∈ closure (Set.range φ))
      (isClosed_closure.preimage (continuous_id.smul continuous_const)) fun q =>
        map_mem_closure (f := fun x => (q : ℝ) • x) (continuous_const_smul _) hx ?_) v
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; exact ⟨x + y, map_add φ x y⟩
  · rintro _ ⟨x, rfl⟩; exact ⟨(q : k) • x, map_ratCast_smul φ k ℝ q x⟩

theorem ar_neg {u w : ℝ} (h : ∀ t : ℝ, 2 * t * u + t ^ 2 * w ≤ 0) : u = 0 := by
  have hp : 0 < 1 + |w| := by positivity
  have h1 := h (u / (1 + |w|))
  have h2 : 2 * (u / (1 + |w|)) * u + (u / (1 + |w|)) ^ 2 * w =
      u ^ 2 * (2 * (1 + |w|) + w) / (1 + |w|) ^ 2 := by field_simp
  rw [h2, div_le_iff₀ (by positivity), zero_mul] at h1
  have h3 : 0 < 2 * (1 + |w|) + w := by linarith [neg_abs_le w, abs_nonneg w]
  have h4 : u ^ 2 ≤ 0 := nonpos_of_mul_nonpos_left h1 h3
  exact (pow_eq_zero_iff two_ne_zero).1 (le_antisymm h4 (sq_nonneg u))

theorem kil_comb (v w : Vec n ℝ) (t : ℝ) : killing c (v + t • w) (v + t • w) =
    killing c v v + (2 * t * killing c v w + t ^ 2 * killing c w w) := by
  simp only [← killL_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul]
  simp only [killL_apply, killing_comm c w v]; ring

/-- Some embedding carries a nonnegative Killing square. -/
theorem exists_kil_nonneg (P : Proj ck c φ) (hc : IsAdmissible c) :
    ∃ (σ : k →+* ℂ) (z : Vec D k), z ≠ 0 ∧ 0 ≤ (σ (killing ck z z)).re := by
  by_contra! H
  have h1 : ∀ z, killing c (φ z) (φ z) ≤ 0 := fun z => by
    by_cases hz : z = 0
    · subst hz; rw [map_zero, ← form_killingMat, form_zero_left]
    have e : ((killing c (φ z) (φ z) : ℝ) : ℂ) =
        ∑ σ, (mult (realC P) (idx0 P) σ : ℂ) * σ (killing ck z z) := by
      rw [killing_real, ← trace_cplx]; exact trace_ρ (realC P) (idx0 P) _
    rw [← Complex.ofReal_re (killing c (φ z) (φ z)), e, Complex.re_sum]
    exact sum_nonpos fun σ _ => by
      simpa using mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (H σ z hz).le
  have hcont : Continuous fun v : Vec n ℝ => killing c v v :=
    (continuous_ad.matrix_mul continuous_ad).matrix_trace
  have h2 : ∀ v, killing c v v ≤ 0 := fun v =>
    (denseRange_proj P).induction_on v (isClosed_le hcont continuous_const) h1
  obtain ⟨v, -, hv, hv0⟩ := hc.2.2 ⊤ (fun _ _ _ => trivial) fun e => by
    have : (Pi.single ⟨0, hc.1⟩ 1 : Vec n ℝ) ∈ (⊤ : Submodule ℝ (Vec n ℝ)) := trivial
    rw [e, Submodule.mem_bot] at this
    simpa using congrFun this ⟨0, hc.1⟩
  refine hv (eq_zero_of_killing hc.2.1 fun w => ar_neg (w := killing c w w) fun t => ?_)
  have := h2 (v + t • w)
  rw [kil_comb, le_antisymm (h2 v) hv0, zero_add] at this
  exact this

end Cpt

end

end GapTheory
