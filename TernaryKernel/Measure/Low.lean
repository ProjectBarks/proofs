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

public import TernaryKernel.Measure.Mix

/-! # Lower bound for the kernel near `diag(p^{-J}, 1, p^J)` -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace ShellLib.Sh

open MeasureTheory Filter Topology Finset ShellLib.Dc ShellLib.Dc.Loc TernaryKernel Matrix

noncomputable section

section Abs
variable {G : Type} [Amb G]

/-- Lower bound for the kernel from a set of elements that stay small under conjugation. -/
theorem ker_ge {a : G → ℝ} (ha : Cc a) (ha0 : ∀ x, 0 ≤ a x) {S : Set G} (hS : MeasurableSet S)
    {d c₁ c₂ : G} (h1 : ∀ e ∈ S, a (c₁ * e) = 1)
    (h2 : ∀ e ∈ S, a (c₂⁻¹ * (d⁻¹ * e * d)) = 1) :
    haar.real S ≤ ker a d (c₁ * d * c₂) := by
  have hcc : Cc fun x ↦ a x * a ((c₁ * d * c₂)⁻¹ * x * d) :=
    ha.mul_right ((ha.shiftR _).shiftL _).cont
  rw [ker, ← integral_left c₁]
  set F := fun e ↦ a (c₁ * e) * a ((c₁ * d * c₂)⁻¹ * (c₁ * e) * d)
  have hF : Integrable F haar := (hcc.shiftL c₁).int
  refine le_trans ?_ (setIntegral_le_integral (s := S) hF
    (ae_of_all _ fun _ ↦ mul_nonneg (ha0 _) (ha0 _)))
  rw [setIntegral_congr_fun (g := fun _ ↦ (1 : ℝ)) hS fun e he ↦ ?_]
  · simp
  · simp only [F]
    rw [h1 e he, show (c₁ * d * c₂)⁻¹ * (c₁ * e) * d = c₂⁻¹ * (d⁻¹ * e * d) by group, h2 e he,
      mul_one]

/-- Volume bound from a covering by left translates. -/
theorem vol_le_of_cover {ι : Type*} (I : Finset ι) (f : ι → G) {U S : Set G}
    (hS : IsCompact S) (h : ∀ g ∈ U, ∃ i ∈ I, f i * g ∈ S) :
    haar.real U ≤ I.card * haar.real S := by
  let V : ι → Set G := fun i ↦ (f i * ·) ⁻¹' S
  have hcov : U ⊆ ⋃ i ∈ I, V i := fun g hg ↦ by
    obtain ⟨i, hi, h⟩ := h g hg
    exact Set.mem_iUnion₂.2 ⟨i, hi, h⟩
  have hle : haar U ≤ I.card * haar S := by
    refine (measure_mono hcov).trans ((measure_biUnion_finset_le _ _).trans ?_)
    simp [V]
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    (hS.measure_ne_top (μ := haar))) hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at this

end Abs

section Loc
variable {F : Type*} [Field F] {K : Loc F}

/-- The exponents of `dil K J`. -/
def ex (J : ℕ) : Fin 3 → ℤ := ![-J, 0, J]

theorem mat_dil' (J : ℕ) : mat (dil K J) = diagonal fun i ↦ K.pw (ex J i) := by
  change diagonal _ = _
  congr 1; ext i; fin_cases i <;> simp [ex, pw_zero]

theorem mat_dil_inv (J : ℕ) : mat (dil K J)⁻¹ = diagonal fun i ↦ K.pw (-ex J i) := by
  refine mat_inv_eq ?_
  rw [mat_dil', diagonal_mul_diagonal, ← diagonal_one]
  congr 1; ext i; rw [← pw_add, add_neg_cancel, pw_zero]

theorem conj_dil_apply (J : ℕ) (e : SL3 F) (i j : Fin 3) :
    mat ((dil K J)⁻¹ * e * dil K J) i j = K.pw (ex J j - ex J i) * mat e i j := by
  rw [mat_mul, mat_mul, mat_dil_inv, mat_dil', mul_diagonal, diagonal_mul, sub_eq_add_neg,
    pw_add]; ring

/-- An integral matrix with small entries below the diagonal stays integral under
conjugation by `dil K J`. -/
theorem conj_dil_mem {J : ℕ} {e : SL3 F} (he : e ∈ cong K 0)
    (h1 : mat e 1 0 ∈ K.ball (-J)) (h2 : mat e 2 0 ∈ K.ball (-(J + J)))
    (h3 : mat e 2 1 ∈ K.ball (-J)) : (dil K J)⁻¹ * e * dil K J ∈ cong K 0 := by
  rw [mem_cong_zero] at he ⊢
  intro i j
  rw [conj_dil_apply, pw_mul_mem_ball, zero_add]
  fin_cases i <;> fin_cases j <;> simp [ex] <;>
    first | exact h1 | exact h2 | exact h3 | exact ball_mono (by omega) (he _ _) |
      (convert h2 using 2; ring) | (convert h1 using 2; ring) | (convert h3 using 2; ring)

/-- A representative modulo `p^k`. -/
theorem exists_rep (k : ℕ) {x : F} (hx : x ∈ K.O) :
    ∃ m : ℕ, m < K.p ^ k ∧ x - m ∈ K.ball (-k) := by
  obtain ⟨m, hm, h⟩ := exists_near (K := K) (i := -k) k (x := x) (by rwa [neg_add_cancel, mem_ball_zero])
  exact ⟨m, hm, by simpa [pw_zero] using h⟩

theorem tv_mem0 {i j : Fin 3} (h : i ≠ j) {c : F} (hc : c ∈ K.O) : tv h c ∈ cong K 0 :=
  tv_mem_cong h (by rwa [Nat.cast_zero, neg_zero, mem_ball_zero])

theorem off_mem {g : SL3 F} (hg : g ∈ cong K 1) {i j : Fin 3} (h : i ≠ j) :
    mat g i j ∈ K.ball (-1) := by simpa [h] using hg i j

theorem diag_mem {g : SL3 F} (hg : g ∈ cong K 1) (i : Fin 3) :
    mat g i i - 1 ∈ K.ball (-1) := by simpa using hg i i

theorem mem0_of_mem1 {g : SL3 F} (hg : g ∈ cong K 1) : g ∈ cong K 0 := cong_anti (by omega) hg

theorem ent0 {g : SL3 F} (hg : g ∈ cong K 0) (i j : Fin 3) : mat g i j ∈ K.O :=
  mem_ball_zero.1 (mem_cong_zero.1 hg i j)

/-- One elimination step with an approximate coefficient. -/
theorem exists_elim (hinv : ∀ x : F, x - 1 ∈ K.ball (-1) → x ≠ 0 ∧ x⁻¹ ∈ K.O) (k : ℕ)
    {u d : F} (hu : u ∈ K.O) (hd : d - 1 ∈ K.ball (-1)) :
    ∃ m : ℕ, m < K.p ^ k ∧ u + -(m : F) * d ∈ K.ball (-k) := by
  obtain ⟨h0, hi⟩ := hinv d hd
  have hd0 : d ∈ K.O := by simpa using add_mem (mem_ball_zero.1 (ball_mono (by omega) hd)) (one_mem K.O)
  obtain ⟨m, hm, h⟩ := exists_rep k (mul_mem hu hi)
  refine ⟨m, hm, ?_⟩
  rw [show u + -(m : F) * d = d * (u * d⁻¹ - m) by field_simp; ring]
  exact mul_mem_ball hd0 h

/-- The lower unipotent element with integral parameters. -/
def lowE (t : ℕ × ℕ × ℕ) : SL3 F :=
  tv (i := 1) (j := 0) (by decide) (-(t.1 : F)) *
    (tv (i := 2) (j := 0) (by decide) (-(t.2.1 : F)) *
      tv (i := 2) (j := 1) (by decide) (-(t.2.2 : F)))

theorem lowE_apply (a b c : ℕ) (g : SL3 F) :
    mat (lowE (a, b, c) * g) 1 0 = mat g 1 0 + -(a : F) * mat g 0 0 ∧
    mat (lowE (a, b, c) * g) 2 0 = mat g 2 0 + -(c : F) * mat g 1 0 + -(b : F) * mat g 0 0 ∧
    mat (lowE (a, b, c) * g) 2 1 = mat g 2 1 + -(c : F) * mat g 1 1 + -(b : F) * mat g 0 1 := by
  simp only [lowE, mat_mul, mul_assoc, tv_mul_apply]
  simp

theorem lowE_mem (t : ℕ × ℕ × ℕ) : lowE t ∈ cong K 0 :=
  mul_mem (tv_mem0 _ (neg_mem (natCast_mem _ _))) (mul_mem (tv_mem0 _ (neg_mem (natCast_mem _ _)))
    (tv_mem0 _ (neg_mem (natCast_mem _ _))))

/-- Parameters for the covering. -/
def grid (p J : ℕ) : Finset (ℕ × ℕ × ℕ) := range (p ^ J) ×ˢ range (p ^ (J + J)) ×ˢ range (p ^ J)

theorem card_grid (p J : ℕ) : (grid p J).card = (p ^ J) ^ 4 := by
  simp only [grid, card_product, card_range]; ring

theorem exists_lowE (hinv : ∀ x : F, x - 1 ∈ K.ball (-1) → x ≠ 0 ∧ x⁻¹ ∈ K.O) (J : ℕ)
    {g : SL3 F} (hg : g ∈ cong K 1) : ∃ t ∈ grid K.p J,
      lowE t * g ∈ cong K 0 ∧ (dil K J)⁻¹ * (lowE t * g) * dil K J ∈ cong K 0 := by
  have g0 := mem0_of_mem1 hg
  have E := ent0 g0
  have hΔ : mat g 0 0 * mat g 1 1 - mat g 0 1 * mat g 1 0 - 1 ∈ K.ball (-1) := by
    rw [show mat g 0 0 * mat g 1 1 - mat g 0 1 * mat g 1 0 - 1 =
      mat g 0 0 * (mat g 1 1 - 1) + (mat g 0 0 - 1) - mat g 0 1 * mat g 1 0 by ring]
    exact sub_mem (add_mem (mul_mem_ball (E 0 0) (diag_mem hg 1)) (diag_mem hg 0))
      (mul_mem_ball (E 0 1) (off_mem hg (by decide)))
  obtain ⟨c, hc, hc'⟩ := exists_elim hinv J
    (sub_mem (mul_mem (E 0 0) (E 2 1)) (mul_mem (E 0 1) (E 2 0))) hΔ
  obtain ⟨b, hb, hb'⟩ := exists_elim hinv (J + J)
    (add_mem (E 2 0) (mul_mem (neg_mem (natCast_mem K.O c)) (E 1 0))) (diag_mem hg 0)
  obtain ⟨a, ha, ha'⟩ := exists_elim hinv J (E 1 0) (diag_mem hg 0)
  obtain ⟨e1, e2, e3⟩ := lowE_apply a b c g
  have m3 := mul_mem (lowE_mem (K := K) (a, b, c)) g0
  refine ⟨(a, b, c), by simp [grid, ha, hb, hc], m3, conj_dil_mem m3 (e1 ▸ ha') ?_ ?_⟩
  · rw [e2]; simpa using hb'
  · obtain ⟨h0, hi⟩ := hinv _ (diag_mem hg 0)
    rw [e3, show mat g 2 1 + -(c : F) * mat g 1 1 + -(b : F) * mat g 0 1 =
      (mat g 0 0)⁻¹ * ((mat g 0 0 * mat g 2 1 - mat g 0 1 * mat g 2 0 +
        -(c : F) * (mat g 0 0 * mat g 1 1 - mat g 0 1 * mat g 1 0)) +
        mat g 0 1 * (mat g 2 0 + -(c : F) * mat g 1 0 + -(b : F) * mat g 0 0)) by
      field_simp; ring]
    exact mul_mem_ball hi (add_mem hc' (mul_mem_ball (E 0 1) (ball_mono (by push_cast; omega) hb')))

end Loc

/-! ### The bump and the volume bound -/

variable {v : Place}

theorem inv_of_near (x : Kv v) (hx : x - 1 ∈ (loc v).ball (-1)) :
    x ≠ 0 ∧ x⁻¹ ∈ (loc v).O := by
  have h1 : Valued.v (x - 1) < 1 := by
    rw [mem_ball, pw_neg, inv_mul_eq_div] at hx
    change Valued.v ((x - 1) / (loc v).pw 1) ≤ 1 at hx
    rw [map_div₀, show (1 : ℤ) = (1 : ℕ) from rfl,
      pw_nat, loc_p, valued_prime_pow, div_le_one₀ (zero_lt_iff.2 WithZero.exp_ne_zero)] at hx
    refine hx.trans_lt ?_
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
  have h2 : Valued.v x = 1 := by
    have := Valuation.map_add_eq_of_lt_left Valued.v (x := (1 : Kv v)) (y := x - 1) (by simpa using h1)
    simpa using this
  refine ⟨fun h ↦ by simp [h] at h2, ?_⟩
  change Valued.v x⁻¹ ≤ 1
  rw [map_inv₀, h2, inv_one]

theorem isCompact_cong (n : ℕ) : IsCompact (cong (loc v) n : Set (Gv v)) :=
  (isCompact_MB (v := v) 0).of_isClosed_subset
    (Subgroup.isClosed_of_isOpen _ (isOpen_cong n)) fun _ hg ↦
      mem_cong_zero.1 (cong_anti (Nat.zero_le n) hg)

variable (v) in
/-- Elements of `SL₃(ℤ_v)` that stay there under conjugation by `dil`. -/
def smallS (J : ℕ) : Set (Gv v) :=
  (cong (loc v) 0 : Set (Gv v)) ∩ (fun e ↦ (dil (loc v) J)⁻¹ * e * dil (loc v) J) ⁻¹' cong (loc v) 0

theorem isCompact_smallS (J : ℕ) : IsCompact (smallS v J) :=
  (isCompact_cong 0).inter_right ((isCompact_cong (v := v) 0).isClosed.preimage
    (f := fun e : Gv v ↦ (dil (loc v) J)⁻¹ * e * dil (loc v) J)
    ((continuous_const_mul _).mul continuous_const))

theorem exists_vol_smallS : ∃ c : ℝ, 0 < c ∧ ∀ J : ℕ,
    c / ((v.prime ^ J : ℕ) : ℝ) ^ 4 ≤ haar.real (smallS v J) := by
  have hpos : 0 < haar.real (cong (loc v) 1 : Set (Gv v)) := ENNReal.toReal_pos
    ((isOpen_cong 1).measure_pos haar ⟨1, one_mem _⟩).ne' (isCompact_cong 1).measure_ne_top
  refine ⟨_, hpos, fun J ↦ ?_⟩
  have hp : (0 : ℝ) < ((v.prime ^ J : ℕ) : ℝ) := by
    exact_mod_cast pow_pos (loc v).prime.pos J
  rw [div_le_iff₀ (by positivity), mul_comm]
  have := vol_le_of_cover (grid v.prime J) lowE (isCompact_smallS (v := v) J)
    (U := (cong (loc v) 1 : Set (Gv v))) fun g hg ↦ exists_lowE inv_of_near J hg
  rwa [card_grid, Nat.cast_pow] at this

variable (v) in
/-- The set of elements with entries in `p^{-k} ℤ_v`. -/
def boxS (k : ℕ) : Set (Gv v) := {g | MB (loc v) k (mat g)}

theorem isClopen_boxS (k : ℕ) : IsClopen (boxS v k) :=
  ⟨(isCompact_MB _).isClosed, isOpen_MB cont_ent⟩

theorem cc_boxS (k : ℕ) : Cc ((boxS v k).indicator fun _ ↦ (1 : ℝ)) := by
  obtain ⟨r, hr⟩ := exists_ball (isCompact_MB (v := v) k)
  refine ⟨(isClopen_boxS k).continuous_indicator continuous_const, r, fun x hx ↦ hr ?_⟩
  by_contra h
  exact hx (Set.indicator_of_notMem h _)

theorem boxS_nonneg (k : ℕ) (x : Gv v) : 0 ≤ (boxS v k).indicator (fun _ ↦ (1 : ℝ)) x :=
  Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x

theorem boxS_mul_iff {k : ℕ} {u : Gv v} (hu : u ∈ cong (loc v) 0) (x : Gv v) :
    x * u ∈ boxS v k ↔ x ∈ boxS v k := by
  have key : ∀ {u x : Gv v}, u ∈ cong (loc v) 0 → x ∈ boxS v k → x * u ∈ boxS v k :=
    fun hu hx ↦ (MB.mul hx (mem_cong_zero.1 hu)).cast (add_zero _)
  exact ⟨fun h ↦ by simpa using key (inv_mem hu) h, key hu⟩

theorem one_mem_boxS (k : ℕ) : (1 : Gv v) ∈ boxS v k := mb_one.mono (by omega)

variable (v) in
/-- The indicator of `boxS v k`. -/
def bump (k : ℕ) : Bump v where
  a := (boxS v k).indicator fun _ ↦ 1
  cc := cc_boxS k
  nonneg := boxS_nonneg k
  inv u hu x := by
    by_cases h : x ∈ boxS v k
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((boxS_mul_iff hu x).2 h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt (boxS_mul_iff hu x).1 h)]
  pos := (cc_boxS k).cont.integral_pos_of_hasCompactSupport_nonneg_nonzero (cc_boxS k).hasSupp
    (boxS_nonneg k) (x := 1) (by rw [Set.indicator_of_mem (one_mem_boxS k)]; simp)

theorem bump_eq {k : ℕ} {x : Gv v} (h : Bd (loc v) k x) : (bump v k).a x = 1 :=
  Set.indicator_of_mem (s := boxS v k) (show x ∈ boxS v k from h.1) fun _ ↦ (1 : ℝ)

theorem bd_of_mem0 {g : Gv v} (h : g ∈ cong (loc v) 0) : Bd (loc v) 0 g :=
  bd_zero_of (mem_cong_zero.1 h)

/-- The kernel of a large enough bump is `≫ p^{-4J}` near `dil`. -/
theorem exists_bump_ge (v : Place) (k : ℕ) : ∃ (b : Bump v) (c : ℝ), 0 < c ∧ ∀ (J : ℕ) (c₁ c₂ : Gv v),
    Bd (loc v) k c₁ → Bd (loc v) k c₂ →
      c / ((v.prime ^ J : ℕ) : ℝ) ^ 4 ≤ ker b.a (dil (loc v) J) (c₁ * dil (loc v) J * c₂) := by
  obtain ⟨c, hc, hv⟩ := exists_vol_smallS (v := v)
  refine ⟨bump v k, c, hc, fun J c₁ c₂ h1 h2 ↦ (hv J).trans ?_⟩
  have a1 : ∀ e ∈ smallS v J, (bump v k).a (c₁ * e) = 1 := fun e he ↦
    bump_eq ((h1.mul (bd_of_mem0 he.1)).mono (le_refl k))
  have a2 : ∀ e ∈ smallS v J, (bump v k).a (c₂⁻¹ * ((dil (loc v) J)⁻¹ * e * dil (loc v) J)) = 1 :=
    fun e he ↦ bump_eq ((h2.inv.mul (bd_of_mem0 (g := (dil (loc v) J)⁻¹ * e * dil (loc v) J)
      he.2)).mono (le_refl k))
  exact ker_ge (G := Gv v) (bump v k).cc (bump v k).nonneg
    (isCompact_smallS (v := v) J).isClosed.measurableSet a1 a2

end

end ShellLib.Sh
