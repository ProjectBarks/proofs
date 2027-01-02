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

public import ThinPart.GapTheory.QOrd

@[expose] public section

set_option linter.all false

/-!
# Generating norms in the shell and residues
-/

set_option linter.all false
set_option linter.style.openClassical false

namespace GapTheory

open NumberField Module Finset Matrix GapTheory.QF
open GapTheory.QF.Algebra (Q sc coord)
open scoped Classical

noncomputable section

variable {K : Type} [Field K] [NumberField K] {a b : K}

theorem scX_nonneg (T : ℕ) : 0 ≤ scX K T := by unfold scX; positivity

theorem scX_pos {T : ℕ} (hT : 0 < T) : 0 < scX K T := by unfold scX; positivity

/-- Many integers `t` for which `ν₀ + m t` lies in the shell. -/
theorem exists_shell_pts {l : K} (hl : l ≠ 0) (ν₀ : K) {m : K} (hm : m ≠ 0) :
    ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → ∃ F : Finset K,
      (∀ t ∈ F, IsIntegral ℤ t ∧ Shell l T (ν₀ + m * t)) ∧
      u1 K * scX K T * nrm l ^ 2 ≤ 8 ^ finrank ℚ K * nrm m * F.card := by
  have hs0 : m / l ^ 2 ≠ 0 := div_ne_zero hm (pow_ne_zero _ hl)
  obtain ⟨T₀, hT₀⟩ := exists_nat_ge (8 * (cell K Unit * hs (m / l ^ 2)) + 1)
  refine ⟨T₀, fun T hT => ?_⟩
  have hT' : (T₀ : ℝ) ≤ T := by exact_mod_cast hT
  have hc0 : 0 ≤ cell K Unit * hs (m / l ^ 2) := mul_nonneg cell_nonneg (hs_nonneg _)
  have hT1 : (1 : ℝ) ≤ T := by linarith
  obtain ⟨F, hF, hc⟩ := cover1 hs0 (R := (T : ℝ) ^ 2 / 8) (by positivity)
    ((T : K) ^ 2 - ν₀ / l ^ 2)
  refine ⟨F, fun t ht => ⟨(hF t ht).1, ?_⟩, ?_⟩
  · have e : (ν₀ + m * t) / l ^ 2 - (T : K) ^ 2 = m / l ^ 2 * t - ((T : K) ^ 2 - ν₀ / l ^ 2) := by
      ring
    rw [Shell, e]
    refine (hF t ht).2.trans ?_
    nlinarith
  · rw [nrm_div, nrm_pow, div_pow] at hc
    have h1 := nrm_pos hl
    have h2 := nrm_pos hm
    rw [scX]
    have e : u1 K * (((T : ℝ) ^ 2) ^ finrank ℚ K / 8 ^ finrank ℚ K) =
        u1 K * ((T : ℝ) ^ 2) ^ finrank ℚ K / 8 ^ finrank ℚ K := by ring
    rw [e, div_le_iff₀ (by positivity), ← mul_div_assoc, div_mul_eq_mul_div,
      le_div_iff₀ (by positivity)] at hc
    linarith

theorem Shell.le_nrm' {l ν : K} {T : ℕ} (hl : l ≠ 0) (h : Shell l T ν) :
    scX K T * nrm l ^ 2 ≤ 2 ^ finrank ℚ K * nrm ν := by
  have := (h.nrm_bounds hl).1
  have h2 : scX K T ≤ 2 ^ finrank ℚ K * (3 / 4 * (T : ℝ) ^ 2) ^ finrank ℚ K := by
    rw [scX, ← mul_pow]; gcongr; nlinarith [sq_nonneg (T : ℝ)]
  calc scX K T * nrm l ^ 2 ≤ 2 ^ finrank ℚ K * (3 / 4 * (T : ℝ) ^ 2) ^ finrank ℚ K *
        nrm l ^ 2 := by gcongr
    _ ≤ _ := by rw [mul_assoc]; gcongr

/-- The absolute norm of a principal ideal. -/
theorem absNorm_span_eq (m : 𝓞 K) : ((Ideal.absNorm (Ideal.span {m}) : ℕ) : ℝ) = nrm (m : K) := by
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]
  have := Algebra.coe_norm_int m
  change _ = |((Algebra.norm ℚ (algebraMap (𝓞 K) K m) : ℚ) : ℝ)|
  rw [← this]; simp

/-- `x ∈ I`, for `x : K`. -/
def InI (I : Ideal (𝓞 K)) (x : K) : Prop := ∃ y ∈ I, (y : K) = x

theorem InI.int {I : Ideal (𝓞 K)} {x : K} (h : InI I x) : IsIntegral ℤ x := by
  obtain ⟨y, -, rfl⟩ := h; exact y.2

theorem InI.coe {I : Ideal (𝓞 K)} {y : 𝓞 K} : InI I (y : K) ↔ y ∈ I :=
  ⟨fun ⟨z, hz, e⟩ => (RingOfIntegers.coe_injective e : z = y) ▸ hz, fun h => ⟨y, h, rfl⟩⟩

theorem InI.add {I : Ideal (𝓞 K)} {x y : K} (hx : InI I x) (hy : InI I y) : InI I (x + y) := by
  obtain ⟨x, hx, rfl⟩ := hx; obtain ⟨y, hy, rfl⟩ := hy; exact ⟨x + y, add_mem hx hy, by simp⟩

theorem InI.sub {I : Ideal (𝓞 K)} {x y : K} (hx : InI I x) (hy : InI I y) : InI I (x - y) := by
  obtain ⟨x, hx, rfl⟩ := hx; obtain ⟨y, hy, rfl⟩ := hy; exact ⟨x - y, sub_mem hx hy, by simp⟩

theorem InI.mul {I : Ideal (𝓞 K)} {x c : K} (hc : IsIntegral ℤ c) (hx : InI I x) :
    InI I (c * x) := by
  obtain ⟨x, hx, rfl⟩ := hx; exact ⟨⟨c, hc⟩ * x, I.mul_mem_left _ hx, rfl⟩

theorem InI.zero {I : Ideal (𝓞 K)} : InI I 0 := ⟨0, I.zero_mem, by simp⟩

/-- A largest fibre. -/
theorem exists_big_fiber {α β : Type} (F : Finset α) (f : α → β) (G : Finset β)
    (hG : G.Nonempty) (hf : ∀ x ∈ F, f x ∈ G) :
    ∃ c ∈ G, (F.card : ℝ) ≤ G.card * (F.filter fun x => f x = c).card := by
  obtain ⟨c, hc, hmax⟩ := exists_max_image G (fun c => (F.filter fun x => f x = c).card) hG
  refine ⟨c, hc, ?_⟩
  have : F.card ≤ G.card * (F.filter fun x => f x = c).card := by
    rw [card_eq_sum_card_fiberwise hf]
    simpa using sum_le_card_nsmul G _ _ hmax
  exact_mod_cast this

/-- At least `N(ν)` elements of `I` that are incongruent modulo `ν I`. -/
theorem exists_res {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) {ν : K} (hν : IsIntegral ℤ ν) (hν0 : ν ≠ 0) :
    ∃ R : Finset K, nrm ν ≤ R.card ∧ (∀ r ∈ R, InI I r) ∧
      ∀ r ∈ R, ∀ r' ∈ R, InI I ((r - r') / ν) → r = r' := by
  let ν' : 𝓞 K := ⟨ν, hν⟩
  let J : Ideal (𝓞 K) := Ideal.span {ν'} * I
  have hν' : Ideal.span {ν'} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact fun e => hν0 (congrArg Subtype.val e)
  have hJ : J ≠ ⊥ := mul_ne_zero hν' hI
  have := Ring.HasFiniteQuotients.finiteQuotient hI
  have := Ring.HasFiniteQuotients.finiteQuotient hJ
  have := Fintype.ofFinite (𝓞 K ⧸ I)
  have := Fintype.ofFinite (𝓞 K ⧸ J)
  let f : 𝓞 K ⧸ J → 𝓞 K ⧸ I := fun q => Ideal.Quotient.mk I q.out
  obtain ⟨c, -, hc⟩ := exists_big_fiber univ f univ univ_nonempty fun _ _ => mem_univ _
  set G := univ.filter fun q => f q = c
  have hcard : nrm ν ≤ G.card := by
    have e1 : ((univ : Finset (𝓞 K ⧸ J)).card : ℝ) = nrm ν * (univ : Finset (𝓞 K ⧸ I)).card := by
      rw [card_univ, card_univ, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        ← Ideal.absNorm_eq_natCard, ← Ideal.absNorm_eq_natCard]
      simp only [J]; rw [map_mul, Nat.cast_mul, absNorm_span_eq]; rfl
    rw [e1, mul_comm] at hc
    exact le_of_mul_le_mul_left hc (by exact_mod_cast card_pos.2 univ_nonempty)
  rcases G.eq_empty_or_nonempty with h0 | ⟨q₀, hq₀⟩
  · rw [h0] at hcard; simp at hcard; linarith [nrm_pos hν0]
  let ρ : 𝓞 K ⧸ J → K := fun q => ((q.out - q₀.out : 𝓞 K) : K)
  have hρ : Function.Injective ρ := fun q q' e =>
    Quotient.out_injective (sub_left_injective (RingOfIntegers.coe_injective e))
  refine ⟨G.image ρ, by rwa [card_image_of_injective _ hρ], fun r hr => ?_, fun r hr r' hr' h => ?_⟩
  · obtain ⟨q, hq, rfl⟩ := mem_image.1 hr
    exact InI.coe.2 (Ideal.Quotient.eq.1 ((mem_filter.1 hq).2.trans (mem_filter.1 hq₀).2.symm))
  · obtain ⟨q, -, rfl⟩ := mem_image.1 hr
    obtain ⟨q', -, rfl⟩ := mem_image.1 hr'
    obtain ⟨y, hy, e⟩ := h
    rw [eq_div_iff hν0] at e
    have : q.out - q'.out ∈ J := Ideal.mem_span_singleton_mul.2 ⟨y, hy, by
      apply RingOfIntegers.coe_injective
      change ν * (y : K) = ((q.out - q'.out : 𝓞 K) : K)
      rw [mul_comm, e]; simp [ρ]⟩
    have := Ideal.Quotient.eq.2 this
    rw [show q = q' by simpa using this]

/-- Few elements of a fixed set of bounded house. -/
theorem exists_card_le_of_den {d : K} (hd : d ≠ 0) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F : Finset K, (∀ x ∈ F, IsIntegral ℤ (d * x) ∧ hs x ≤ R) →
      (F.card : ℝ) ≤ C := by
  refine ⟨(finite_hs (K := K) (hs d * R)).toFinset.card, by positivity, fun F hF => ?_⟩
  have : (F.image (d * ·)).card ≤ (finite_hs (K := K) (hs d * R)).toFinset.card :=
    card_le_card fun y hy => by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
      exact (Set.Finite.mem_toFinset _).2 ⟨(hF x hx).1,
        (hs_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hF x hx).2 (hs_nonneg _))⟩
  rw [card_image_of_injective F (f := fun x => d * x) (mul_right_injective₀ hd)] at this
  exact_mod_cast this

/-- Counting through fibres. -/
theorem card_le_fibers {α β : Type} (F : Finset α) (f : α → β) {C D : ℝ}
    (hD0 : 0 ≤ D) (hC : ((F.image f).card : ℝ) ≤ C)
    (hD : ∀ c ∈ F.image f, ((F.filter fun x => f x = c).card : ℝ) ≤ D) :
    (F.card : ℝ) ≤ C * D := by
  rw [card_eq_sum_card_image f F, Nat.cast_sum]
  refine (sum_le_sum hD).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hC hD0

/-! ### Sizes of quaternions -/

theorem coord_add' (x y : Q K a b) : coord (x + y) = coord x + coord y :=
  funext fun i => QF.Algebra.coord_add x y i

theorem sz_mulVec_le {κ : Type} [Fintype κ] [DecidableEq κ] (L : Matrix κ κ K) (v : κ → K) :
    sz (L *ᵥ v) ≤ Fintype.card κ * msz L * sz v := by
  have := msz_nonneg L; have := sz_nonneg v
  refine (sz_le_iff (by positivity)).2 fun i => (hs_sum_le _ _).trans ?_
  calc ∑ j, hs (L i j * v j) ≤ ∑ _j : κ, msz L * sz v := sum_le_sum fun j _ =>
        (hs_mul_le _ _).trans (mul_le_mul (hs_le_msz L i j) (hs_le_sz v j) (hs_nonneg _) (msz_nonneg L))
    _ = _ := by simp [mul_assoc]

/-- The size of a quaternion in standard coordinates. -/
def qs (x : Q K a b) : ℝ := sz (coord x)

theorem qs_nonneg (x : Q K a b) : 0 ≤ qs x := sz_nonneg _

theorem qs_add_le (x y : Q K a b) : qs (x + y) ≤ qs x + qs y := by
  rw [qs, coord_add']; exact sz_add_le _ _

theorem qs_smul_le (c : K) (x : Q K a b) : qs (c • x) ≤ hs c * qs x := by
  rw [qs, coord_smul']; exact sz_smul_le _ _

theorem hs_le_qs (x : Q K a b) (i : Fin 4) : hs (coord x i) ≤ qs x := hs_le_sz _ i

/-- A constant for the submultiplicativity of `qs`. -/
def qm (a b : K) : ℝ := ∑ i : Fin 4, 4 * msz (QF.Lattice.lmat (QF.Algebra.bas i : Q K a b))

theorem qm_nonneg (a b : K) : 0 ≤ qm a b :=
  sum_nonneg fun _ _ => mul_nonneg (by norm_num) (msz_nonneg _)

theorem qs_sum_le {ι : Type} (s : Finset ι) (f : ι → Q K a b) :
    qs (∑ i ∈ s, f i) ≤ ∑ i ∈ s, qs (f i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty, qs]
    exact (sz_le_iff le_rfl).2 fun i => by rw [QF.Algebra.coord_zero, hs_zero]
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]; exact (qs_add_le _ _).trans (by linarith)

theorem qs_mul_le (x y : Q K a b) : qs (x * y) ≤ qm a b * qs x * qs y := by
  conv_lhs => rw [← QF.Algebra.sum_bas x, sum_mul]
  refine (qs_sum_le _ _).trans ?_
  rw [qm, sum_mul, sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [smul_mul_assoc]
  have := sz_mulVec_le (QF.Lattice.lmat (QF.Algebra.bas i : Q K a b)) (coord y)
  rw [QF.Lattice.lmat_mulVec] at this
  simp only [Fintype.card_fin, Nat.cast_ofNat] at this
  refine (qs_smul_le _ _).trans ((mul_le_mul (hs_le_qs x i) this (sz_nonneg _)
    (qs_nonneg x)).trans (le_of_eq ?_))
  rw [qs, qs]; ring

theorem qs_star_le (x : Q K a b) : qs (star x) ≤ qs x :=
  (sz_le_iff (qs_nonneg x)).2 fun i => by
    fin_cases i
    · simpa [coord] using hs_le_qs x 0
    · simpa [coord, hs_neg] using hs_le_qs x 1
    · simpa [coord, hs_neg] using hs_le_qs x 2
    · simpa [coord, hs_neg] using hs_le_qs x 3

theorem hs_nrd_le (x : Q K a b) : hs (nrd x) ≤ qm a b * qs x * qs x := by
  have := (hs_le_qs (x * star x) 0).trans (qs_mul_le x (star x))
  rw [QF.Algebra.mul_star_self] at this
  have := qm_nonneg a b; have := qs_nonneg x
  exact le_trans ‹_› (by gcongr; exact qs_star_le x)

theorem sz_gv_le (s : K) (x : Q K a b) : sz (gv s x) ≤ 4 * msz (gm a b 1) * hs s⁻¹ * qs x := by
  have e : gv s x = s⁻¹ • (gm a b 1 *ᵥ coord x) := by
    rw [gm_mulVec]; funext i; simp [gv]; ring
  rw [e]
  have := sz_mulVec_le (gm a b 1) (coord x)
  simp only [Fintype.card_fin, Nat.cast_ofNat] at this
  refine (sz_smul_le _ _).trans ((mul_le_mul_of_nonneg_left this (hs_nonneg _)).trans ?_)
  rw [qs]; exact le_of_eq (by ring)

theorem Shell.hs_inv_le {l ν : K} {T : ℕ} (hT : 0 < T) (h : Shell l T ν) :
    hs (l ^ 2 / ν) ≤ 2 / (T : ℝ) ^ 2 := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  refine hs_le_iff.2 fun w => ?_
  have h1 := (h.bounds w).1
  rw [← inv_div, map_inv₀, inv_le_comm₀ (lt_of_lt_of_le (by positivity) h1) (by positivity),
    inv_div]
  nlinarith

theorem le_scX {T : ℕ} (hT : 0 < T) : (T : ℝ) ≤ scX K T := by
  have : (1 : ℝ) ≤ T := by exact_mod_cast hT
  exact (show (T : ℝ) ≤ (T : ℝ) ^ 2 by nlinarith).trans
    (le_self_pow₀ (by nlinarith) finrank_pos.ne')

theorem Shell.nrm_le' {l ν : K} {T : ℕ} (hl : l ≠ 0) (h : Shell l T ν) :
    nrm ν ≤ 2 ^ finrank ℚ K * scX K T * nrm l ^ 2 := by
  refine (h.nrm_bounds hl).2.trans ?_
  rw [scX, ← mul_pow]; gcongr; nlinarith [sq_nonneg (T : ℝ)]

/-- For large `T`, norms in the shell exceed any bound. -/
theorem exists_nrm_ge {l : K} (hl : l ≠ 0) (B : ℝ) :
    ∃ T₀ : ℕ, ∀ (T : ℕ) (ν : K), T₀ ≤ T → 0 < T → Shell l T ν → B ≤ nrm ν := by
  have nl := nrm_pos hl
  obtain ⟨T₀, hT₀⟩ := exists_nat_ge (B * 2 ^ finrank ℚ K / nrm l ^ 2)
  refine ⟨T₀, fun T ν hT hT0 hν => ?_⟩
  have h1 := hν.le_nrm' hl
  have h7 : (T₀ : ℝ) ≤ T := by exact_mod_cast hT
  rw [div_le_iff₀ (by positivity)] at hT₀
  have h2 : (T₀ : ℝ) * nrm l ^ 2 ≤ scX K T * nrm l ^ 2 :=
    mul_le_mul_of_nonneg_right (h7.trans (le_scX hT0)) (by positivity)
  exact le_of_mul_le_mul_left (a := (2 : ℝ) ^ finrank ℚ K) (by linarith) (by positivity)

/-- Gauge size from the standard size, for a norm in the shell. -/
theorem Shell.sz_gv_le {l ν : K} {T : ℕ} (hl : l ≠ 0) (hT : 0 < T) (h : Shell l T ν)
    (x : Q K a b) :
    sz (gv (l * ν) x) ≤ 4 * msz (gm a b 1) * (2 * hs (l ^ 3)⁻¹) * qs x / (T : ℝ) ^ 2 := by
  have h2 : hs (l * ν)⁻¹ ≤ 2 * hs (l ^ 3)⁻¹ / (T : ℝ) ^ 2 := by
    rw [show (l * ν)⁻¹ = (l ^ 3)⁻¹ * (l ^ 2 / ν) by field_simp]
    refine (hs_mul_le _ _).trans ((mul_le_mul_of_nonneg_left (h.hs_inv_le hT)
      (hs_nonneg _)).trans (le_of_eq (by ring)))
  have m0 := msz_nonneg (gm a b 1)
  refine (GapTheory.sz_gv_le _ _).trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h2 (by positivity)) (qs_nonneg _)).trans (le_of_eq ?_))
  ring

theorem Shell.scale {l ν c : K} {T : ℕ} (hc : c ≠ 0) (h : Shell (l / c) T ν) :
    Shell l T (c ^ 2 * ν) := by
  have : c ^ 2 * ν / l ^ 2 = ν / (l / c) ^ 2 := by rw [div_pow, div_div_eq_mul_div]; ring
  rwa [Shell, this]

theorem exists_denQ (x : Q K a b) : ∃ n : ℕ, 0 < n ∧ OQ ((n : K) • x) := by
  obtain ⟨n, hn, h⟩ := exists_denF (coord x)
  exact ⟨n, hn, fun i => by rw [QF.Algebra.coord_smul]; exact h i⟩

theorem OQ.nsmul {n : ℕ} {x : Q K a b} (hx : OQ ((n : K) • x)) (m : ℕ) :
    OQ (((m * n : ℕ) : K) • x) := by
  rw [Nat.cast_mul, mul_smul]; exact hx.smul (intN m)

theorem OQ.trd {x : Q K a b} (hx : OQ x) : IsIntegral ℤ (trd x) := (intOfNat 2).mul (hx 0)

theorem oq_zero : OQ (0 : Q K a b) := fun i => by
  rw [QF.Algebra.coord_zero]; exact isIntegral_zero

/-- `Red` from four quaternions. -/
theorem red_of {l : K} {x : Q K a b} (z : Fin 4 → Q K a b) (hz : ∀ j, OQ (z j))
    (hind : (Matrix.of fun j => coord (z j)).det ≠ 0)
    (hs' : ∀ j, sz (gv (l * nrd x) (star x * z j)) ≤ kap K) : Red (qlat l x) := by
  refine ⟨(Matrix.of fun j => coord (z j))ᵀ, fun i j => hz j i, by rwa [det_transpose],
    fun j => ?_⟩
  have : (qlat l x * (Matrix.of fun j => coord (z j))ᵀ)ᵀ j = qlat l x *ᵥ coord (z j) := rfl
  rw [this, qlat_mulVec]; exact hs' j

/-! ### Assembling a supply -/

/-- The loss of `supply_of'`. -/
def supE (l c m : K) (E : ℝ) : ℝ :=
  2 * (8 ^ finrank ℚ K * nrm m / nrm (l / c) ^ 2) * (2 ^ finrank ℚ K * E / nrm (l / c) ^ 2)

/-- A supply from a family of labels for each norm in a progression, up to boundedly many
exceptions. -/
theorem supply_of' {l : K} (hl : l ≠ 0) {c : K} (hc : c ≠ 0) {ν₀ m : K} (hν₀ : IsIntegral ℤ ν₀)
    (hm : IsIntegral ℤ m) (hm0 : m ≠ 0) {E B : ℝ} (hE : 0 < E) (hB : 0 ≤ B) (T₁ : ℕ)
    (h : ∀ T : ℕ, T₁ ≤ T → 0 < T → ∀ F : Finset K,
      (∀ ν ∈ F, IsIntegral ℤ ν ∧ Shell (l / c) T ν ∧ ∃ t, IsIntegral ℤ t ∧ ν = ν₀ + m * t) →
      ∃ F' ⊆ F, (F.card : ℝ) ≤ F'.card + B ∧ ∀ ν ∈ F', ∃ G : Finset (Q K a b),
        nrm ν ≤ E * G.card ∧ (∀ x ∈ G, Lab l T x ∧ nrd x = c ^ 2 * ν) ∧ Sep G) :
    Supply a b l (supE l c m E) := by
  have hl' : l / c ≠ 0 := div_ne_zero hl hc
  obtain ⟨T₀, hT₀⟩ := exists_shell_pts hl' ν₀ hm0
  set d := finrank ℚ K
  set A1 : ℝ := 8 ^ d * nrm m / nrm (l / c) ^ 2
  set A2 : ℝ := 2 ^ d * E / nrm (l / c) ^ 2
  have n1 := nrm_pos hl'
  have n2 := nrm_pos hm0
  have u0 := u1_pos (K := K)
  have A10 : 0 < A1 := by positivity
  have A20 : 0 < A2 := by positivity
  obtain ⟨T₂, hT₂⟩ := exists_nat_ge (2 * B * A1 / u1 K + 1)
  rw [show supE l c m E = 2 * A1 * A2 by simp only [supE, A1, A2, d]]
  refine ⟨max (max T₀ T₁) T₂, fun T hT => ?_⟩
  have hT2 : (T₂ : ℝ) ≤ T := by exact_mod_cast le_of_max_le_right hT
  have hT0 : 0 < T := by
    have : (0 : ℝ) < T := by
      have : 0 ≤ 2 * B * A1 / u1 K := by positivity
      linarith
    exact_mod_cast this
  have hX : (T : ℝ) ≤ scX K T := by
    have : (1 : ℝ) ≤ T := by exact_mod_cast hT0
    exact (show (T : ℝ) ≤ (T : ℝ) ^ 2 by nlinarith).trans
      (le_self_pow₀ (by nlinarith) finrank_pos.ne')
  obtain ⟨F, hF, hFc⟩ := hT₀ T (le_of_max_le_left (le_of_max_le_left hT))
  let φ : K → K := fun t => ν₀ + m * t
  have hφ : Function.Injective φ := fun s t e => mul_left_cancel₀ hm0 (add_left_cancel e)
  have hF' : ∀ ν ∈ F.image φ, IsIntegral ℤ ν ∧ Shell (l / c) T ν ∧
      ∃ t, IsIntegral ℤ t ∧ ν = ν₀ + m * t := fun ν hν => by
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hν
    exact ⟨hν₀.add (hm.mul (hF t ht).1), (hF t ht).2, t, (hF t ht).1, rfl⟩
  obtain ⟨F', hsub, hcard, hG⟩ := h T (le_of_max_le_right (le_of_max_le_left hT)) hT0 _ hF'
  rw [card_image_of_injective _ hφ] at hcard
  choose! G hG1 hG2 hG3 using hG
  have X0 := scX_pos (K := K) hT0
  refine ⟨F'.biUnion G, ?_, fun x hx => ?_, fun x hx y hy g hg hg1 e => ?_⟩
  · have hdis : (F' : Set K).PairwiseDisjoint G := fun ν hν ν' hν' hne =>
      disjoint_left.2 fun x hx hx' => hne (mul_left_cancel₀ (pow_ne_zero 2 hc)
        ((hG2 ν hν x hx).2.symm.trans (hG2 ν' hν' x hx').2))
    rw [card_biUnion hdis, Nat.cast_sum]
    have s1 : u1 K * scX K T ≤ A1 * F.card := by
      simp only [A1]; rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; exact hFc
    have s2 : 2 * B * A1 ≤ u1 K * scX K T := by
      have : 2 * B * A1 / u1 K ≤ scX K T := by linarith
      rw [div_le_iff₀ u0] at this; linarith
    have s3 : u1 K * scX K T ≤ 2 * A1 * F'.card := by nlinarith
    have s4 : (F'.card : ℝ) * scX K T ≤ A2 * ∑ ν ∈ F', ((G ν).card : ℝ) := by
      rw [mul_sum, ← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun ν hν => ?_
      have := (hF' ν (hsub hν)).2.1.le_nrm' hl'
      simp only [A2]; rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      calc _ ≤ 2 ^ d * nrm ν := this
        _ ≤ 2 ^ d * (E * (G ν).card) := by gcongr; exact hG1 ν hν
        _ = _ := by ring
    calc u1 K * scX K T ^ 2 = u1 K * scX K T * scX K T := by ring
      _ ≤ 2 * A1 * F'.card * scX K T := by gcongr
      _ = 2 * A1 * (F'.card * scX K T) := by ring
      _ ≤ 2 * A1 * (A2 * ∑ ν ∈ F', ((G ν).card : ℝ)) := by gcongr
      _ = _ := by ring
  · obtain ⟨ν, hν, hx⟩ := mem_biUnion.1 hx
    exact (hG2 ν hν x hx).1
  · obtain ⟨ν, hν, hx⟩ := mem_biUnion.1 hx
    obtain ⟨ν', hν', hy⟩ := mem_biUnion.1 hy
    have : ν = ν' := mul_left_cancel₀ (pow_ne_zero 2 hc) (by
      rw [← (hG2 ν hν x hx).2, ← (hG2 ν' hν' y hy).2, e, nrd_mul, hg1, one_mul])
    subst this
    exact hG3 ν hν x hx y hy g hg hg1 e

/-- A supply from a family of labels for each norm in a progression, up to boundedly many
exceptions. -/
theorem supply_of {l : K} (hl : l ≠ 0) {c : K} (hc : c ≠ 0) {ν₀ m : K} (hν₀ : IsIntegral ℤ ν₀)
    (hm : IsIntegral ℤ m) (hm0 : m ≠ 0) {E B : ℝ} (hE : 0 < E) (hB : 0 ≤ B) (T₁ : ℕ)
    (h : ∀ T : ℕ, T₁ ≤ T → 0 < T → ∀ F : Finset K,
      (∀ ν ∈ F, IsIntegral ℤ ν ∧ Shell (l / c) T ν ∧ ∃ t, IsIntegral ℤ t ∧ ν = ν₀ + m * t) →
      ∃ F' ⊆ F, (F.card : ℝ) ≤ F'.card + B ∧ ∀ ν ∈ F', ∃ G : Finset (Q K a b),
        nrm ν ≤ E * G.card ∧ (∀ x ∈ G, Lab l T x ∧ nrd x = c ^ 2 * ν) ∧ Sep G) :
    ∃ E', Supply a b l E' := ⟨_, supply_of' hl hc hν₀ hm hm0 hE hB T₁ h⟩

end

end GapTheory
