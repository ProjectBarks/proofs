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
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.Basic
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.ConvexBody
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.MulVolume
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.SuccessiveMinima
public import TauCeti.Algebra.Module.ZLattice.Basic

@[expose] public section

set_option linter.all false

/-!
# Counting points of free `𝓞 K`-lattices in balls for the house
-/

set_option linter.all false
set_option linter.style.openClassical false

namespace GapTheory

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory Metric
  Module Finset Matrix
open TauCeti.NumberField.mixedEmbedding (normAtPlace_le_norm
  two_pow_mul_two_pow_le_volume_real_closedBall closedBall_zero_eq_setOf_forall_normAtPlace_le)
open scoped Classical Pointwise

noncomputable section

variable {K : Type} [Field K] [NumberField K]

/-! ### Scalars -/

/-- The absolute norm. -/
def nrm (x : K) : ℝ := |(Algebra.norm ℚ x : ℝ)|

/-- The house. -/
def hs (x : K) : ℝ := ‖mixedEmbedding K x‖

theorem nrm_nonneg (x : K) : 0 ≤ nrm x := abs_nonneg _
theorem nrm_mul (x y : K) : nrm (x * y) = nrm x * nrm y := by simp [nrm]
theorem nrm_pow (x : K) (n : ℕ) : nrm (x ^ n) = nrm x ^ n := by simp [nrm]
theorem nrm_inv (x : K) : nrm x⁻¹ = (nrm x)⁻¹ := by simp [nrm, Algebra.norm_inv]
theorem nrm_div (x y : K) : nrm (x / y) = nrm x / nrm y := by
  rw [div_eq_mul_inv, nrm_mul, nrm_inv, div_eq_mul_inv]

theorem nrm_one : nrm (1 : K) = 1 := by simp [nrm]
theorem nrm_pos {x : K} (hx : x ≠ 0) : 0 < nrm x := by
  simpa [nrm] using hx
theorem nrm_eq_prod (x : K) : nrm x = ∏ w : InfinitePlace K, w x ^ mult w := by
  rw [prod_eq_abs_norm]; simp [nrm]
theorem prod_pow_mult (c : ℝ) : ∏ w : InfinitePlace K, c ^ mult w = c ^ finrank ℚ K := by
  rw [prod_pow_eq_pow_sum, sum_mult_eq]
theorem nrm_neg (x : K) : nrm (-x) = nrm x := by
  simp only [nrm_eq_prod]
  exact prod_congr rfl fun w _ => by rw [← norm_embedding_eq, ← norm_embedding_eq]; simp
theorem nrm_natCast (n : ℕ) : nrm (n : K) = (n : ℝ) ^ finrank ℚ K := by
  rw [nrm_eq_prod]; simp [prod_pow_mult]
theorem one_le_nrm {x : K} (hx : IsIntegral ℤ x) (h0 : x ≠ 0) : 1 ≤ nrm x := by
  let y : 𝓞 K := ⟨x, hx⟩
  have h1 := Algebra.coe_norm_int y
  have h2 : Algebra.norm ℤ y ≠ 0 := by
    rw [Algebra.norm_ne_zero_iff]; exact fun e => h0 (congrArg Subtype.val e)
  change _ = Algebra.norm ℚ x at h1
  rw [nrm, ← h1]
  exact_mod_cast Int.one_le_abs h2

theorem norm_le_of_places {x : mixedSpace K} {r : ℝ} (h : ∀ w, normAtPlace w x ≤ r) :
    ‖x‖ ≤ r := by
  rw [norm_eq_sup'_normAtPlace]; exact sup'_le _ _ fun w _ => h w

theorem norm_mul_le' (x y : mixedSpace K) : ‖x * y‖ ≤ ‖x‖ * ‖y‖ :=
  norm_le_of_places fun w => by
    rw [map_mul]
    exact mul_le_mul (normAtPlace_le_norm w x) (normAtPlace_le_norm w y)
      (normAtPlace_nonneg _ _) (norm_nonneg _)

theorem hs_nonneg (x : K) : 0 ≤ hs x := norm_nonneg _
theorem hs_le_iff {x : K} {r : ℝ} : hs x ≤ r ↔ ∀ w : InfinitePlace K, w x ≤ r :=
  ⟨fun h w => by rw [← normAtPlace_apply]; exact (normAtPlace_le_norm w _).trans h,
    fun h => norm_le_of_places fun w => by rw [normAtPlace_apply]; exact h w⟩
theorem le_hs (w : InfinitePlace K) (x : K) : w x ≤ hs x := hs_le_iff.1 le_rfl w
theorem hs_le_of_emb {x : K} {r : ℝ} (h : ∀ σ : K →+* ℂ, ‖σ x‖ ≤ r) : hs x ≤ r :=
  hs_le_iff.2 fun w => by rw [← norm_embedding_eq]; exact h _
theorem emb_le_hs (σ : K →+* ℂ) (x : K) : ‖σ x‖ ≤ hs x := le_hs (InfinitePlace.mk σ) x
theorem hs_mul_le (x y : K) : hs (x * y) ≤ hs x * hs y := by
  rw [hs, map_mul]; exact norm_mul_le' _ _
theorem hs_add_le (x y : K) : hs (x + y) ≤ hs x + hs y := by
  rw [hs, map_add]; exact norm_add_le _ _
theorem hs_sub_le (x y : K) : hs (x - y) ≤ hs x + hs y := by
  rw [hs, map_sub]; exact norm_sub_le _ _
theorem hs_neg (x : K) : hs (-x) = hs x := by rw [hs, map_neg, norm_neg]; rfl
theorem hs_zero : hs (0 : K) = 0 := by simp [hs]
theorem hs_natCast (n : ℕ) : hs (n : K) = n :=
  le_antisymm (hs_le_iff.2 fun w => by simp) (by
    simpa using le_hs (Classical.arbitrary (InfinitePlace K)) (n : K))
theorem hs_sum_le {ι : Type*} (s : Finset ι) (f : ι → K) : hs (∑ i ∈ s, f i) ≤ ∑ i ∈ s, hs (f i) := by
  rw [hs, map_sum]; exact norm_sum_le _ _

theorem nrm_le_hs (x : K) : nrm x ≤ hs x ^ finrank ℚ K := by
  rw [nrm_eq_prod, ← prod_pow_mult (K := K)]
  exact prod_le_prod₀ (fun _ _ => by positivity) fun w _ =>
    pow_le_pow_left₀ (apply_nonneg _ _) (le_hs w x) _

theorem le_nrm {x : K} {r : ℝ} (hr : 0 ≤ r) (h : ∀ w : InfinitePlace K, r ≤ w x) :
    r ^ finrank ℚ K ≤ nrm x := by
  rw [nrm_eq_prod, ← prod_pow_mult (K := K)]
  exact prod_le_prod₀ (fun _ _ => by positivity) fun w _ => pow_le_pow_left₀ hr (h w) _

/-! ### The density of lattice points -/

variable (K) in
/-- The covolume of `𝓞 K`. -/
def cov1 : ℝ := ZLattice.covolume (mixedEmbedding.integerLattice K)

variable (K) in
/-- The number of integers per unit of volume, in units of the unit ball. -/
def u1 : ℝ := volume.real (closedBall (0 : mixedSpace K) 1) / cov1 K

theorem cov1_pos : 0 < cov1 K := ZLattice.covolume_pos _ volume

theorem u1_bounds : 2 ^ finrank ℚ K ≤ u1 K * √|(discr K : ℝ)| ∧
    u1 K * √|(discr K : ℝ)| ≤ 4 ^ finrank ℚ K := by
  have hc := cov1_pos (K := K)
  have hd : cov1 K * 2 ^ nrComplexPlaces K = √|(discr K : ℝ)| := by
    rw [cov1, covolume_integerLattice, mul_comm, ← mul_assoc, ← mul_pow]; norm_num
  have e : u1 K * √|(discr K : ℝ)| =
      volume.real (closedBall (0 : mixedSpace K) 1) * 2 ^ nrComplexPlaces K := by
    rw [← hd, u1]; field_simp
  rw [e, ← card_add_two_mul_card_eq_rank K]
  constructor
  · calc (2 : ℝ) ^ (nrRealPlaces K + 2 * nrComplexPlaces K) =
          2 ^ nrRealPlaces K * 2 ^ nrComplexPlaces K * 2 ^ nrComplexPlaces K := by ring
      _ ≤ _ := by gcongr; exact two_pow_mul_two_pow_le_volume_real_closedBall K
  · rw [closedBall_zero_eq_setOf_forall_normAtPlace_le,
      volume_real_setOf_forall_normAtPlace_le fun _ => zero_le_one]
    simp only [one_pow, prod_const_one, mul_one]
    calc (2 : ℝ) ^ nrRealPlaces K * Real.pi ^ nrComplexPlaces K * 2 ^ nrComplexPlaces K ≤
          4 ^ nrRealPlaces K * 4 ^ nrComplexPlaces K * 4 ^ nrComplexPlaces K := by
          gcongr
          · norm_num
          · exact Real.pi_le_four
          · norm_num
      _ = _ := by ring

theorem u1_pos : 0 < u1 K := by
  have := (u1_bounds (K := K)).1
  have h : 0 < u1 K * √|(discr K : ℝ)| := lt_of_lt_of_le (by positivity) this
  exact pos_of_mul_pos_left h (Real.sqrt_nonneg _)

/-! ### Rounding -/

variable (K) in
/-- A bound for the fundamental domain of `𝓞 K`. -/
def rho1 : ℝ := ∑ i, ‖latticeBasis K i‖

theorem rho1_nonneg : 0 ≤ rho1 K := sum_nonneg fun _ _ => norm_nonneg _

theorem exists_round1 (x : mixedSpace K) :
    ∃ z : K, IsIntegral ℤ z ∧ ‖x - mixedEmbedding K z‖ ≤ rho1 K := by
  obtain ⟨z, hz⟩ := (mem_span_latticeBasis K).1 (ZSpan.floor (latticeBasis K) x).2
  refine ⟨z, z.2, ?_⟩
  have : mixedEmbedding K (z : K) = ZSpan.floor (latticeBasis K) x := hz
  rw [this]; exact ZSpan.norm_fract_le _ _

/-- The mixed embedding is dense. -/
theorem exists_approx (f : InfinitePlace K → ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : K, ∀ w : InfinitePlace K,
      ‖w.embedding x - (if w.IsReal then ((f w).re : ℂ) else f w)‖ ≤ ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (rho1 K / ε)
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (div_nonneg rho1_nonneg hε.le) hn
  have hnK : (n : K) ≠ 0 := by exact_mod_cast hn0.ne'
  let y : mixedSpace K := (fun w => (f w.1).re, fun w => f w.1)
  obtain ⟨z, -, hz⟩ := exists_round1 ((n : ℝ) • y)
  refine ⟨z / n, fun w => ?_⟩
  have key : ‖y - mixedEmbedding K (z / n)‖ ≤ ε := by
    have e : mixedEmbedding K (z / n) = (n : ℝ)⁻¹ • mixedEmbedding K z := by
      rw [eq_inv_smul_iff₀ hn0.ne', Nat.cast_smul_eq_nsmul, ← map_nsmul, nsmul_eq_mul,
        mul_div_cancel₀ _ hnK]
    rw [e, show y - (n : ℝ)⁻¹ • mixedEmbedding K z =
      (n : ℝ)⁻¹ • ((n : ℝ) • y - mixedEmbedding K z) by
        rw [smul_sub, smul_smul, inv_mul_cancel₀ hn0.ne', one_smul], _root_.norm_smul, norm_inv,
      Real.norm_natCast, inv_mul_le_iff₀ hn0]
    exact hz.trans ((div_lt_iff₀ hε).1 hn).le
  have h := (normAtPlace_le_norm w _).trans key
  rw [norm_sub_rev]
  by_cases hw : w.IsReal
  · rw [normAtPlace_apply_of_isReal hw] at h
    rw [if_pos hw, ← embedding_of_isReal_apply hw, ← Complex.ofReal_sub, Complex.norm_real]
    simpa [y] using h
  · rw [normAtPlace_apply_of_isComplex (not_isReal_iff_isComplex.1 hw)] at h
    rw [if_neg hw]; simpa [y] using h

/-! ### Vectors -/

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The ambient real space. -/
abbrev Sp (K κ : Type) [Field K] : Type := κ → mixedSpace K

/-- The embedding of vectors. -/
def em (v : κ → K) : Sp K κ := fun i => mixedEmbedding K (v i)

/-- The size of a vector. -/
def sz (v : κ → K) : ℝ := ‖em v‖

/-- Integral vectors. -/
def IntV (v : κ → K) : Prop := ∀ i, IsIntegral ℤ (v i)

theorem em_add (v w : κ → K) : em (v + w) = em v + em w := by ext1 i; simp [em]
theorem em_sub (v w : κ → K) : em (v - w) = em v - em w := by ext1 i; simp [em]
theorem em_neg (v : κ → K) : em (-v) = -em v := by ext1 i; simp [em]
theorem em_zero : em (0 : κ → K) = 0 := by ext1 i; simp [em]
theorem em_inj : Function.Injective (em : (κ → K) → Sp K κ) := fun v w h =>
  funext fun i => mixedEmbedding_injective K (congrFun h i)

theorem sz_nonneg (v : κ → K) : 0 ≤ sz v := norm_nonneg _
theorem sz_le_iff {v : κ → K} {r : ℝ} (hr : 0 ≤ r) : sz v ≤ r ↔ ∀ i, hs (v i) ≤ r :=
  pi_norm_le_iff_of_nonneg hr
theorem hs_le_sz (v : κ → K) (i : κ) : hs (v i) ≤ sz v := norm_le_pi_norm (em v) i
theorem sz_add_le (v w : κ → K) : sz (v + w) ≤ sz v + sz w := by
  rw [sz, em_add]; exact norm_add_le _ _
theorem sz_sub_le (v w : κ → K) : sz (v - w) ≤ sz v + sz w := by
  rw [sz, em_sub]; exact norm_sub_le _ _
theorem sz_neg (v : κ → K) : sz (-v) = sz v := by rw [sz, em_neg, norm_neg]; rfl
theorem sz_sub_comm (v w : κ → K) : sz (v - w) = sz (w - v) := by
  rw [← sz_neg, neg_sub]
theorem sz_smul_le (c : K) (v : κ → K) : sz (c • v) ≤ hs c * sz v :=
  (sz_le_iff (mul_nonneg (hs_nonneg _) (sz_nonneg _))).2 fun i =>
    (hs_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hs_le_sz v i) (hs_nonneg _))

theorem IntV.add {v w : κ → K} (hv : IntV v) (hw : IntV w) : IntV (v + w) :=
  fun i => (hv i).add (hw i)
theorem IntV.sub {v w : κ → K} (hv : IntV v) (hw : IntV w) : IntV (v - w) :=
  fun i => (hv i).sub (hw i)
theorem IntV.zero : IntV (0 : κ → K) := fun _ => isIntegral_zero
theorem IntV.smul {c : K} {v : κ → K} (hc : IsIntegral ℤ c) (hv : IntV v) : IntV (c • v) :=
  fun i => hc.mul (hv i)

variable (K κ) in
/-- The expected number of points of `(𝓞 K)^κ` in a ball of radius `r`. -/
def cnt (r : ℝ) : ℝ := (u1 K * r ^ finrank ℚ K) ^ Fintype.card κ

theorem cnt_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ cnt K κ r := by
  have := u1_pos (K := K); unfold cnt; positivity

theorem cnt_mul (s r : ℝ) : cnt K κ (s * r) =
    (s ^ finrank ℚ K) ^ Fintype.card κ * cnt K κ r := by
  rw [cnt, cnt]; ring

theorem cnt_mono {r s : ℝ} (hr : 0 ≤ r) (h : r ≤ s) : cnt K κ r ≤ cnt K κ s := by
  have := u1_pos (K := K); unfold cnt; gcongr

variable (K κ) in
/-- The integral basis of `(𝓞 K)^κ`. -/
def pb := Pi.basis fun _ : κ => latticeBasis K

variable (K κ) in
/-- The fundamental domain. -/
def fd : Set (Sp K κ) := ZSpan.fundamentalDomain (pb K κ)

variable (K κ) in
/-- The size of the image of the fundamental domain under a matrix with entries of house
at most one. -/
def cell : ℝ := Fintype.card κ * ∑ i, ‖pb K κ i‖

theorem cell_nonneg : 0 ≤ cell K κ := by unfold cell; positivity

theorem mem_span_pb {x : Sp K κ} :
    x ∈ Submodule.span ℤ (Set.range (pb K κ)) ↔ ∃ z, IntV z ∧ em z = x := by
  rw [pb, mem_span_pi_latticeBasis]
  exact ⟨fun ⟨z, h⟩ => ⟨fun i => z i, fun i => (z i).2, h⟩,
    fun ⟨z, hz, h⟩ => ⟨fun i => ⟨z i, hz i⟩, h⟩⟩

theorem norm_le_of_mem_fd {x : Sp K κ} (hx : x ∈ fd K κ) : ‖x‖ ≤ ∑ i, ‖pb K κ i‖ := by
  rw [← ZSpan.fract_eq_self.2 hx]; exact ZSpan.norm_fract_le _ _

theorem vol_fd : volume.real (fd K κ) = cov1 K ^ Fintype.card κ := by
  rw [fd, pb, ZSpan.fundamentalDomain_pi_basis, measureReal_def, volume_pi_pi, cov1,
    ZLattice.covolume_eq_measure_fundamentalDomain _ volume (fundamentalDomain_integerLattice K)]
  simp [measureReal_def]

theorem vol_ball (c : Sp K κ) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedBall c r) = cnt K κ r * cov1 K ^ Fintype.card κ := by
  rw [Measure.addHaar_real_closedBall' volume c hr, mixedEmbedding.finrank_pi, closedBall_pi _ zero_le_one,
    measureReal_def, volume_pi_pi, cnt, ← mul_pow, u1,
    div_mul_eq_mul_div, div_mul_cancel₀ _ cov1_pos.ne']
  simp [measureReal_def, mul_comm, mul_pow, ← pow_mul]

/-! ### Change of variables -/

/-- The real extension of a matrix. -/
def ext' (L : Matrix κ κ K) : Sp K κ →ₗ[ℝ] Sp K κ :=
  (Matrix.toLin' (Matrix.of fun j i => mixedEmbedding K (Lᵀ i j))).restrictScalars ℝ

theorem ext'_apply (L : Matrix κ κ K) (x : Sp K κ) (i : κ) :
    ext' L x i = ∑ j, mixedEmbedding K (L i j) * x j := rfl

theorem ext'_em (L : Matrix κ κ K) (v : κ → K) : ext' L (em v) = em (L *ᵥ v) := by
  ext1 i; rw [ext'_apply]; simp [em, mulVec, dotProduct]

theorem abs_det_ext' (L : Matrix κ κ K) : |LinearMap.det (ext' L)| = nrm L.det := by
  have := abs_det_changeOfVariables (K := K) (ι := κ) Lᵀ
  rw [show Matrix.of Lᵀ = Lᵀ from rfl, det_transpose] at this
  exact this

theorem det_ext'_ne {L : Matrix κ κ K} (hL : L.det ≠ 0) : LinearMap.det (ext' L) ≠ 0 := by
  rw [← abs_ne_zero, abs_det_ext']; exact (nrm_pos hL).ne'

theorem ext'_inv {L : Matrix κ κ K} (hL : L.det ≠ 0) (x : Sp K κ) :
    ext' L (ext' L⁻¹ x) = x := by
  have : (Matrix.of fun j i => mixedEmbedding K (Lᵀ i j)) *
      (Matrix.of fun j i => mixedEmbedding K (L⁻¹ᵀ i j)) = (1 : Matrix κ κ (mixedSpace K)) := by
    change L.map (mixedEmbedding K) * L⁻¹.map (mixedEmbedding K) = 1
    rw [← Matrix.map_mul, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hL)]; simp
  simp only [ext', LinearMap.restrictScalars_apply, toLin'_apply, mulVec_mulVec, this,
    one_mulVec]

theorem det_inv_ne {L : Matrix κ κ K} (hL : L.det ≠ 0) : L⁻¹.det ≠ 0 := by
  rw [det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hL

theorem ext'_inv' {L : Matrix κ κ K} (hL : L.det ≠ 0) (x : Sp K κ) :
    ext' L⁻¹ (ext' L x) = x := by
  have := ext'_inv (det_inv_ne hL) x
  rwa [nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.2 hL)] at this

theorem mulVec_inv {L : Matrix κ κ K} (hL : L.det ≠ 0) (v : κ → K) : L *ᵥ (L⁻¹ *ᵥ v) = v := by
  rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hL), one_mulVec]

theorem inv_mulVec {L : Matrix κ κ K} (hL : L.det ≠ 0) (v : κ → K) : L⁻¹ *ᵥ (L *ᵥ v) = v := by
  rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hL), one_mulVec]

theorem norm_ext'_le {L : Matrix κ κ K} {C : ℝ} (hC : 0 ≤ C) (hLC : ∀ i j, hs (L i j) ≤ C)
    {x : Sp K κ} (hx : x ∈ fd K κ) : ‖ext' L x‖ ≤ cell K κ * C := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg cell_nonneg hC)).2 fun i => ?_
  rw [ext'_apply]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j, ‖mixedEmbedding K (L i j) * x j‖ ≤ ∑ _j : κ, C * ∑ i, ‖pb K κ i‖ :=
        sum_le_sum fun j _ => (norm_mul_le' _ _).trans (mul_le_mul (hLC i j)
          ((norm_le_pi_norm x j).trans (norm_le_of_mem_fd hx)) (norm_nonneg _) hC)
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, cell]; ring

/-- The preimage of a ball. -/
def pre (L : Matrix κ κ K) (c : Sp K κ) (r : ℝ) : Set (Sp K κ) := ext' L ⁻¹' closedBall c r

theorem vol_pre_ne_top {L : Matrix κ κ K} (hL : L.det ≠ 0) (c : Sp K κ) (r : ℝ) :
    volume (pre L c r) ≠ ⊤ := by
  rw [pre, Measure.addHaar_preimage_linearMap _ (det_ext'_ne hL)]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne

theorem vol_pre {L : Matrix κ κ K} (hL : L.det ≠ 0) (c : Sp K κ) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (pre L c r) * nrm L.det = cnt K κ r * cov1 K ^ Fintype.card κ := by
  rw [pre, measureReal_def, Measure.addHaar_preimage_linearMap _ (det_ext'_ne hL),
    ENNReal.toReal_mul, abs_inv, abs_det_ext', ENNReal.toReal_ofReal (inv_nonneg.2 (nrm_nonneg _)),
    ← vol_ball c hr, measureReal_def]
  have := (nrm_pos hL).ne'
  field_simp

/-- A translate of the fundamental domain. -/
def fdAt (p : Sp K κ) : Set (Sp K κ) := (fun x => -p + x) ⁻¹' fd K κ

theorem mem_fdAt {p x : Sp K κ} : x ∈ fdAt p ↔ x - p ∈ fd K κ := by
  rw [fdAt, Set.mem_preimage, neg_add_eq_sub]

theorem vol_fdAt (p : Sp K κ) : volume.real (fdAt p) = cov1 K ^ Fintype.card κ := by
  rw [fdAt, measureReal_def, measure_preimage_add, ← measureReal_def, vol_fd]

theorem vol_fdAt_ne_top (p : Sp K κ) : volume (fdAt p) ≠ ⊤ := by
  rw [fdAt, measure_preimage_add]
  exact (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne

theorem cov_pow_pos : 0 < cov1 K ^ Fintype.card κ := pow_pos cov1_pos _

/-- **Packing.** -/
theorem pack {L : Matrix κ κ K} (hL : L.det ≠ 0) {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hLC : ∀ i j, hs (L i j) ≤ C) (F : Finset (κ → K)) (hF : ∀ p ∈ F, sz p ≤ R)
    (hd : ∀ p ∈ F, ∀ q ∈ F, IntV (L⁻¹ *ᵥ (p - q))) :
    F.card * nrm L.det ≤ cnt K κ (R + cell K κ * C) := by
  have hR' : 0 ≤ R + cell K κ * C := add_nonneg hR (mul_nonneg cell_nonneg hC)
  let f : (κ → K) → Set (Sp K κ) := fun p => fdAt (em (L⁻¹ *ᵥ p))
  have h1 : volume.real (⋃ p ∈ F, f p) = F.card * cov1 K ^ Fintype.card κ := by
    rw [measureReal_biUnion_finset (f := f) ?_ (fun p _ => (measurable_const_add _)
      (ZSpan.fundamentalDomain_measurableSet _)) fun p _ => vol_fdAt_ne_top _]
    · simp [f, vol_fdAt]
    · intro p hp q hq hpq
      refine Set.disjoint_left.2 fun x hxp hxq => hpq ?_
      rw [mem_fdAt] at hxp hxq
      have hm : em (L⁻¹ *ᵥ p) - em (L⁻¹ *ᵥ q) ∈ Submodule.span ℤ (Set.range (pb K κ)) :=
        mem_span_pb.2 ⟨_, hd p hp q hq, by rw [mulVec_sub, em_sub]⟩
      have := ZSpan.eq_of_sub_mem_fundamentalDomain (pb K κ) (x := x - em (L⁻¹ *ᵥ q)) hm
        (zero_mem _) (by rwa [sub_sub_sub_cancel_right]) (by rwa [sub_zero])
      rw [sub_eq_zero] at this
      rw [← mulVec_inv hL p, em_inj this, mulVec_inv hL]
  have h2 : volume.real (⋃ p ∈ F, f p) ≤ volume.real (pre L 0 (R + cell K κ * C)) := by
    refine measureReal_mono ?_ (vol_pre_ne_top hL _ _)
    simp only [Set.iUnion_subset_iff]
    intro p hp x hx
    rw [mem_fdAt] at hx
    have := norm_ext'_le hC hLC hx
    rw [map_sub, ext'_em, mulVec_inv hL] at this
    rw [pre, Set.mem_preimage, mem_closedBall_zero_iff]
    exact (norm_le_insert' _ _).trans (add_le_add (hF p hp) this)
  have h3 := mul_le_mul_of_nonneg_right (h1 ▸ h2) (nrm_nonneg L.det)
  rw [vol_pre hL _ hR', mul_right_comm] at h3
  exact le_of_mul_le_mul_right h3 cov_pow_pos

/-- Finitely many lattice points in a ball. -/
theorem finite_ball {L : Matrix κ κ K} (hL : L.det ≠ 0) (c : κ → K) (r : ℝ) :
    {z : κ → K | IntV z ∧ sz (L *ᵥ z - c) ≤ r}.Finite := by
  let C := ∑ i, ∑ j, hs (L⁻¹ i j)
  have hC : ∀ i j, hs (L⁻¹ i j) ≤ C := fun i j =>
    (single_le_sum (f := fun j => hs (L⁻¹ i j)) (fun _ _ => hs_nonneg _) (mem_univ j)).trans
      (single_le_sum (f := fun i => ∑ j, hs (L⁻¹ i j))
        (fun _ _ => sum_nonneg fun _ _ => hs_nonneg _) (mem_univ i))
  let M := Fintype.card κ * (|C| * (|r| + sz c))
  have hM : 0 ≤ M := by have := sz_nonneg c; positivity
  refine ((ZSpan.setFinite_inter (pb K κ) (isBounded_closedBall (x := (0 : Sp K κ))
    (r := M))).preimage em_inj.injOn).subset fun z hz => ⟨?_, mem_span_pb.2 ⟨z, hz.1, rfl⟩⟩
  rw [mem_closedBall_zero_iff]
  change sz z ≤ M
  have h1 : sz (L *ᵥ z) ≤ |r| + sz c := by
    have := sz_add_le (L *ᵥ z - c) c
    rw [sub_add_cancel] at this
    linarith [hz.2, le_abs_self r]
  rw [← inv_mulVec hL z]
  refine (sz_le_iff hM).2 fun i => (hs_sum_le _ _).trans ?_
  calc ∑ j, hs (L⁻¹ i j * (L *ᵥ z) j) ≤ ∑ _j : κ, |C| * (|r| + sz c) :=
        sum_le_sum fun j _ => (hs_mul_le _ _).trans (mul_le_mul ((hC i j).trans (le_abs_self _))
          ((hs_le_sz _ j).trans h1) (hs_nonneg _) (abs_nonneg _))
    _ = _ := by simp [M]

/-- **Covering.** -/
theorem cover {L : Matrix κ κ K} (hL : L.det ≠ 0) {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hLC : ∀ i j, hs (L i j) ≤ C) (c : κ → K) :
    ∃ F : Finset (κ → K), (∀ z ∈ F, IntV z ∧ sz (L *ᵥ z - c) ≤ R + cell K κ * C) ∧
      cnt K κ R ≤ F.card * nrm L.det := by
  obtain ⟨F, hF⟩ : ∃ F : Finset (κ → K), ∀ z,
      z ∈ F ↔ IntV z ∧ sz (L *ᵥ z - c) ≤ R + cell K κ * C :=
    ⟨(finite_ball hL c _).toFinset, fun z => Set.Finite.mem_toFinset _⟩
  refine ⟨F, fun z hz => (hF z).1 hz, ?_⟩
  have h1 : pre L (em c) R ⊆ ⋃ z ∈ F, fdAt (em z) := by
    intro x hx
    obtain ⟨z, hz, e⟩ := mem_span_pb.1 (ZSpan.floor (pb K κ) x).2
    have hf : x - em z ∈ fd K κ := by rw [e]; exact ZSpan.fract_mem_fundamentalDomain _ _
    have := norm_ext'_le hC hLC hf
    rw [map_sub, ext'_em] at this
    rw [pre, Set.mem_preimage, mem_closedBall, dist_eq_norm] at hx
    refine Set.mem_biUnion (x := z) ?_ (mem_fdAt.2 hf)
    rw [mem_coe, hF]
    refine ⟨hz, ?_⟩
    rw [sz, em_sub, norm_sub_rev]
    rw [norm_sub_rev] at hx
    exact (norm_sub_le_norm_sub_add_norm_sub (em c) (ext' L x) (em (L *ᵥ z))).trans
      (add_le_add hx this)
  have h2 := measureReal_mono h1 (measure_biUnion_lt_top F.finite_toSet
    fun z _ => (vol_fdAt_ne_top (em z)).lt_top).ne
  have h3 := h2.trans (measureReal_biUnion_finset_le F _)
  simp only [vol_fdAt, sum_const, nsmul_eq_mul] at h3
  have h4 := mul_le_mul_of_nonneg_right h3 (nrm_nonneg L.det)
  rw [vol_pre hL _ hR, mul_right_comm] at h4
  exact le_of_mul_le_mul_right h4 cov_pow_pos

end

end GapTheory
