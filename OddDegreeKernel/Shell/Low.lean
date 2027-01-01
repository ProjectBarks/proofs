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

public import OddDegreeKernel.Shell.Shears
public import OddDegreeKernel.Shell.Gap
import all OddDegreeKernel.Shell.Shears
import all OddDegreeKernel.Shell.Gap

/-! # Lower bound for the averaged kernel -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace LayerPart.Sh

noncomputable section

open MeasureTheory Filter Topology Finset Matrix

section Abs
variable {G : Type} [Amb G]

theorem ball_mono {x : G} {u v : ℝ} (h : x ∈ ball u) (h' : u ≤ v) : x ∈ ball v :=
  le_trans (α := ℝ) h h'

theorem int_plat_pos {r : ℝ} (hr : 0 ≤ r) : 0 < ∫ g : G, plat r g ∂haar :=
  (cc_plat r).cont.integral_pos_of_hasCompactSupport_nonneg_nonzero (cc_plat r).hasSupp
    (plat_nonneg r) (x := 1) (by rw [plat_eq (show nrm (1 : G) ≤ r by rwa [nrm_one])]; simp)

/-- Lower bound for the kernel from a set of elements that stay small under conjugation. -/
theorem ker_ge {r : ℝ} {S : Set G} (hS : MeasurableSet S) {d c₁ c₂ s t : G}
    (h1 : ∀ e ∈ S, c₁ * e * s⁻¹ ∈ ball r)
    (h2 : ∀ e ∈ S, c₂⁻¹ * (d⁻¹ * e * d) * t ∈ ball r) :
    haar.real S ≤ ker (plat r) (s * d * t) (c₁ * d * c₂) := by
  have ha := cc_plat (G := G) r
  have hcc : Cc fun x ↦ plat r x * plat r ((c₁ * d * c₂)⁻¹ * x * (s * d * t)) :=
    ha.mul_right ((ha.shiftR _).shiftL _).cont
  rw [ker, ← integral_right s⁻¹, ← integral_left c₁]
  set F := fun e ↦ plat r (c₁ * e * s⁻¹) *
    plat r ((c₁ * d * c₂)⁻¹ * (c₁ * e * s⁻¹) * (s * d * t))
  have hF : Integrable F haar := ((hcc.shiftR s⁻¹).shiftL c₁).int
  refine le_trans ?_ (setIntegral_le_integral (s := S) hF
    (ae_of_all _ fun _ ↦ mul_nonneg (plat_nonneg _ _) (plat_nonneg _ _)))
  rw [setIntegral_congr_fun (g := fun _ ↦ (1 : ℝ)) hS fun e he ↦ ?_]
  · simp
  · simp only [F]
    rw [plat_eq (h1 e he), show (c₁ * d * c₂)⁻¹ * (c₁ * e * s⁻¹) * (s * d * t) =
      c₂⁻¹ * (d⁻¹ * e * d) * t by group, plat_eq (h2 e he), mul_one]

/-- For bounded shears and a set `S` of elements that stay bounded under conjugation by `d`,
the averaged kernel on `B d B` is at least the volume of `S`. -/
theorem exists_kavg_ge {Φ : Flow G} (R A : ℝ)
    (hsh : ∀ s, 0 ≤ s → s ≤ 1 → Φ.s₀ s ∈ ball 1 ∧ Φ.s₁ s ∈ ball 1) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ (T : Shift Φ) (S : Set G), MeasurableSet S →
      (∀ e ∈ S, e ∈ ball A ∧ T.d⁻¹ * e * T.d ∈ ball A) →
      ∀ c₁ ∈ ball R, ∀ c₂ ∈ ball R, haar.real S ≤ kavg T (plat r) (c₁ * T.d * c₂) := by
  obtain ⟨r1, h1⟩ := exists_ball_inv (G := G) R
  obtain ⟨r2, h2⟩ := exists_ball_mul (G := G) (max R r1) A
  obtain ⟨r3, h3⟩ := exists_ball_mul (G := G) r2 1
  refine ⟨max r3 0, le_max_right _ _, fun T S hS hA c₁ hc₁ c₂ hc₂ ↦ ?_⟩
  refine le_avg2 (pow_pos T.pos 2) fun i hi j hj ↦ ?_
  obtain ⟨a0, a1⟩ := sh_mem hi
  obtain ⟨b0, b1⟩ := sh_mem hj
  refine ker_ge hS (fun e he ↦ ?_) fun e he ↦ ?_
  · rw [inv_inv]
    exact ball_mono (h3 _ (h2 _ (ball_mono hc₁ (le_max_left _ _)) _ (hA e he).1) _
      (hsh _ b0 b1).2) (le_max_left _ _)
  · exact ball_mono (h3 _ (h2 _ (ball_mono (h1 _ hc₂) (le_max_right _ _)) _ (hA e he).2) _
      (hsh _ a0 a1).1) (le_max_left _ _)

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

variable {n : ℕ}

theorem Tri.sh_ball (τ : Tri n) (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    τ.flow.s₀ s ∈ ball 1 ∧ τ.flow.s₁ s ∈ ball 1 := by
  change sz (tv τ.hjk s) ≤ 1 ∧ sz (tv τ.hjk.symm s) ≤ 1
  rw [sz_tv, sz_tv, abs_of_nonneg h0]; exact ⟨h1, h1⟩

/-! ### Row operations -/

/-- The vector `q` with its `k`-th entry set to zero. -/
def offk (k : Fin n) (q : Fin n → ℝ) : Fin n → ℝ := fun j ↦ if j = k then 0 else q j

/-- The matrix `1 + ∑_{j ≠ k} q_j E_{kj}`. -/
def loM (k : Fin n) (q : Fin n → ℝ) : MR n :=
  1 + replicateCol Unit (Pi.single k (1 : ℝ)) * replicateRow Unit (offk k q)

theorem det_loM (k : Fin n) (q : Fin n → ℝ) : (loM k q).det = 1 := by
  rw [loM, det_one_add_replicateCol_mul_replicateRow]; simp [offk]

/-- The unipotent element adding multiples of the other rows to row `k`. -/
def lo (k : Fin n) (q : Fin n → ℝ) : SL n := ⟨loM k q, det_loM k q⟩

theorem lo_mul (k : Fin n) (q : Fin n → ℝ) (g : SL n) (i j : Fin n) :
    mt (lo k q * g) i j = mt g i j + if i = k then ∑ l, offk k q l * mt g l j else 0 := by
  change ((loM k q) * mt g) i j = _
  rw [loM, add_mul, one_mul, Matrix.add_apply, Matrix.mul_apply]
  congr 1
  by_cases h : i = k
  · subst h; simp [Matrix.mul_apply]
  · simp [h, Matrix.mul_apply]

/-- The coefficients that clear the off-diagonal entries of row `k`. -/
def clr (k : Fin n) (g : SL n) : Fin n → ℝ := fun l ↦ mt g⁻¹ k l / mt g⁻¹ k k

theorem clr_spec {k j : Fin n} (hj : j ≠ k) {g : SL n} (h : mt g⁻¹ k k ≠ 0) :
    mt g k j + ∑ l, offk k (clr k g) l * mt g l j = 0 := by
  have e : ∑ l, mt g⁻¹ k l * mt g l j = 0 := by
    rw [← Matrix.mul_apply, mt_inv_mul, Matrix.one_apply_ne hj.symm]
  rw [← add_sum_erase _ _ (mem_univ k)] at e
  have e2 : ∑ l, offk k (clr k g) l * mt g l j =
      (∑ l ∈ univ.erase k, mt g⁻¹ k l * mt g l j) / mt g⁻¹ k k := by
    rw [← add_sum_erase _ _ (mem_univ k), sum_div]
    simp only [offk, if_true, zero_mul, zero_add]
    exact sum_congr rfl fun l hl ↦ by rw [if_neg (ne_of_mem_erase hl), clr]; ring
  rw [e2, eq_neg_of_add_eq_zero_right e]
  field_simp
  ring

/-- A compact neighbourhood of `1` on which inverses are close to `1`. -/
def nbhd (n : ℕ) : Set (SL n) := {g | sz g ≤ 1 ∧ sz g⁻¹ ≤ 1 / 2}

theorem sz_one : sz (1 : SL n) = 0 := nrm_one (G := SL n)

theorem nbhd_mem : nbhd n ∈ 𝓝 (1 : SL n) := by
  have h1 : ∀ᶠ g : SL n in 𝓝 1, sz g ≤ 1 := ball_mem_nhds (G := SL n) one_pos
  have h2 : ∀ᶠ g : SL n in 𝓝 1, sz g⁻¹ < 1 / 2 :=
    (isOpen_lt (cont_sz.comp continuous_inv) continuous_const).mem_nhds
      (show sz (1 : SL n)⁻¹ < 1 / 2 by rw [inv_one, sz_one]; norm_num)
  exact (h1.and h2).mono fun g h ↦ ⟨h.1, h.2.le⟩

theorem isCompact_nbhd : IsCompact (nbhd n) :=
  (isCompact_sz 1).of_isClosed_subset ((isClosed_le cont_sz continuous_const).inter
    (isClosed_le (cont_sz.comp continuous_inv) continuous_const)) fun _ h ↦ h.1

theorem off_le {g : SL n} {r : ℝ} (h : sz g ≤ r) {i j : Fin n} (hij : i ≠ j) :
    |mt g i j| ≤ r := by simpa [Matrix.one_apply_ne hij] using (ent_le_sz g i j).trans h

theorem diag_ge {g : SL n} (h : g ∈ nbhd n) (k : Fin n) : 1 / 2 ≤ mt g⁻¹ k k := by
  have := (ent_le_sz g⁻¹ k k).trans h.2
  rw [Matrix.one_apply_eq] at this
  linarith [(abs_le.1 this).1]

theorem clr_le {g : SL n} (h : g ∈ nbhd n) {k l : Fin n} (hl : l ≠ k) : |clr k g l| ≤ 1 := by
  have h1 := diag_ge h k
  have h0 : 0 < mt g⁻¹ k k := by linarith
  rw [clr, abs_div, abs_of_pos h0, div_le_one h0]
  exact (off_le h.2 hl.symm).trans h1

theorem abs_sum_le' {f : Fin n → ℝ} {c : ℝ} (h : ∀ i, |f i| ≤ c) : |∑ i, f i| ≤ n * c :=
  (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ c fun i _ ↦ h i).trans (by simp))

theorem abs_mul_le' {a b c d : ℝ} (h : |a| ≤ c) (h' : |b| ≤ d) : |a * b| ≤ c * d := by
  rw [abs_mul]; exact mul_le_mul h h' (abs_nonneg _) ((abs_nonneg _).trans h)

theorem nbhd_ent {g : SL n} (h : g ∈ nbhd n) (i j : Fin n) : |mt g i j| ≤ 2 := by
  linarith [ent_le h.1 i j]

/-- A bound for the size of the elements of the small set. -/
def loB (n : ℕ) : ℝ := n * n * (2 + n * (3 * 2) + 1)

theorem sz_lo_le {g : SL n} (h : g ∈ nbhd n) (k : Fin n) {q : Fin n → ℝ}
    (hq : ∀ l, l ≠ k → |q l| ≤ 3) : sz (lo k q * g) ≤ loB n := by
  refine sz_le_of fun i j ↦ ?_
  rw [lo_mul]
  refine (abs_add_le _ _).trans (add_le_add (nbhd_ent h i j) ?_)
  split_ifs
  · refine abs_sum_le' fun l ↦ abs_mul_le' ?_ (nbhd_ent h l j)
    unfold offk; split_ifs with hl
    · norm_num
    · exact hq l hl
  · rw [abs_zero]; positivity

/-- Elements of bounded size whose off-diagonal entries in row `k` are at most `1/Y`. -/
def smallS (k : Fin n) (Y : ℝ) : Set (SL n) :=
  {e | sz e ≤ loB n ∧ ∀ j, j ≠ k → |mt e k j| ≤ Y⁻¹}

theorem isClosed_smallS (k : Fin n) (Y : ℝ) : IsClosed (smallS k Y) := by
  have : {e : SL n | ∀ j, j ≠ k → |mt e k j| ≤ Y⁻¹} =
      ⋂ j, ⋂ (_ : j ≠ k), {e | |mt e k j| ≤ Y⁻¹} := by ext; simp
  change IsClosed ({e | sz e ≤ loB n} ∩ {e : SL n | ∀ j, j ≠ k → |mt e k j| ≤ Y⁻¹})
  rw [this]
  exact (isClosed_le cont_sz continuous_const).inter (isClosed_iInter fun j ↦
    isClosed_iInter fun _ ↦ isClosed_le (cont_ent k j).abs continuous_const)

theorem isCompact_smallS (k : Fin n) (Y : ℝ) : IsCompact (smallS k Y) :=
  (isCompact_sz _).of_isClosed_subset (isClosed_smallS k Y) fun _ h ↦ h.1

/-- Grid points for the off-diagonal entries of row `k`. -/
def gridS (k : Fin n) (N : ℕ) : Finset ({j // j ≠ k} → ℤ) :=
  Fintype.piFinset fun _ ↦ Icc (-(N : ℤ)) N

theorem card_gridS (k : Fin n) (N : ℕ) : (gridS k N).card = (2 * N + 1) ^ (n - 1) := by
  simp only [gridS, Fintype.card_piFinset, Int.card_Icc, prod_const, card_univ]
  rw [show ((N : ℤ) + 1 - -N).toNat = 2 * N + 1 by omega]
  simp

/-- The coefficients attached to a grid point. -/
def gq (k : Fin n) (N : ℕ) (z : {j // j ≠ k} → ℤ) : Fin n → ℝ :=
  fun l ↦ if h : l ≠ k then z ⟨l, h⟩ / N else 0

theorem exists_gridS (k : Fin n) {N : ℕ} (hN : 0 < N) {Y : ℝ} (hY : 0 < Y)
    (hNY : n * 2 * Y ≤ N) {g : SL n} (hg : g ∈ nbhd n) :
    ∃ z ∈ gridS k N, lo k (gq k N z) * g ∈ smallS k Y := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  let z : {j // j ≠ k} → ℤ := fun l ↦ ⌊N * clr k g l⌋
  have hd : ∀ l, l ≠ k → |gq k N z l - clr k g l| ≤ 1 / N := fun l hl ↦ by
    have f1 := Int.floor_le (N * clr k g l)
    have f2 := Int.lt_floor_add_one (N * clr k g l)
    rw [gq, dif_pos hl]
    simp only [z]
    rw [show (⌊N * clr k g l⌋ : ℝ) / N - clr k g l = (⌊N * clr k g l⌋ - N * clr k g l) / N by
      field_simp, abs_div, abs_of_pos hN0]
    gcongr
    exact abs_le.2 ⟨by linarith, by linarith⟩
  refine ⟨z, Fintype.mem_piFinset.2 fun l ↦ ?_, sz_lo_le hg k fun l hl ↦ ?_, fun j hj ↦ ?_⟩
  · obtain ⟨a, b⟩ := abs_le.1 (clr_le hg l.2)
    rw [mem_Icc]
    constructor
    · rw [Int.le_floor]; push_cast; nlinarith
    · rw [Int.floor_le_iff]; push_cast; nlinarith
  · have := (div_le_one hN0).2 hN1
    have := abs_sub_abs_le_abs_sub (gq k N z l) (clr k g l)
    linarith [hd l hl, clr_le hg hl]
  · have h0 : mt g⁻¹ k k ≠ 0 := by linarith [diag_ge hg k]
    rw [lo_mul, if_pos rfl, ← sub_zero (_ + _), ← clr_spec hj h0, add_sub_add_left_eq_sub,
      ← sum_sub_distrib]
    refine (abs_sum_le' (c := 1 / N * 2) fun l ↦ ?_).trans ?_
    · rw [← sub_mul]
      refine abs_mul_le' ?_ (nbhd_ent hg l j)
      unfold offk; split_ifs with hl
      · simp
      · exact hd l hl
    · rw [show (n : ℝ) * (1 / N * 2) = n * 2 / N by ring, div_le_iff₀ hN0, inv_mul_eq_div,
        le_div_iff₀ hY]
      exact hNY

/-- The small set has volume `≫ Y^{-(n-1)}`. -/
theorem exists_vol_smallS (k : Fin n) : ∃ c : ℝ, 0 < c ∧ ∀ Y : ℝ, 1 ≤ Y →
    c / Y ^ (n - 1) ≤ haar.real (smallS k Y) := by
  have hpos : 0 < haar.real (nbhd n) := ENNReal.toReal_pos
    (haar.measure_pos_of_mem_nhds nbhd_mem).ne' isCompact_nbhd.measure_ne_top
  have hn : (0 : ℝ) < n := by exact_mod_cast k.pos
  refine ⟨haar.real (nbhd n) / (4 * n + 3) ^ (n - 1), by positivity, fun Y hY ↦ ?_⟩
  have hY0 : 0 < Y := by linarith
  set N := ⌈n * 2 * Y⌉₊
  have hN1 : n * 2 * Y ≤ N := Nat.le_ceil _
  have hN2 : (N : ℝ) < n * 2 * Y + 1 := Nat.ceil_lt_add_one (by positivity)
  have hN : 0 < N := Nat.ceil_pos.2 (by positivity)
  have hle := vol_le_of_cover (gridS k N) (fun z ↦ lo k (gq k N z)) (isCompact_smallS k Y)
    fun g hg ↦ exists_gridS k hN hY0 hN1 hg
  have hcard : ((gridS k N).card : ℝ) ≤ (4 * n + 3) ^ (n - 1) * Y ^ (n - 1) := by
    rw [card_gridS, ← mul_pow]; push_cast
    gcongr; linarith
  rw [div_div, div_le_iff₀ (by positivity), mul_comm]
  exact hle.trans (mul_le_mul_of_nonneg_right hcard measureReal_nonneg)

/-- Conjugation by `d` expands the off-diagonal entries of row `k` by at most `C Y` and all
other entries by at most `C`. -/
def Expands (k : Fin n) (C Y : ℝ) (d : Fin n → ℝ) : Prop :=
  ∀ i j, |d j / d i| ≤ if i = k ∧ j ≠ k then C * Y else C

theorem conj_smallS {k : Fin n} {C Y : ℝ} (hY : 0 < Y) {g : SL n} {d : Fin n → ℝ}
    (hg : IsDg g d) (hd : Expands k C Y d) {e : SL n} (he : e ∈ smallS k Y) :
    sz (g⁻¹ * e * g) ≤ n * n * ((loB n + 1) * C) := by
  refine sz_le fun i j ↦ ?_
  rw [hg.conj_apply, abs_mul]
  have h := hd i j
  have hB : 0 ≤ loB n := by unfold loB; positivity
  split_ifs at h with hc
  · obtain ⟨rfl, hj⟩ := hc
    rw [Matrix.one_apply_ne (Ne.symm hj), sub_zero]
    have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h) hY
    calc _ ≤ Y⁻¹ * (C * Y) := mul_le_mul (he.2 j hj) h (abs_nonneg _) (by positivity)
      _ = C := by field_simp
      _ ≤ _ := le_mul_of_one_le_left hC (by linarith)
  · exact mul_le_mul ((ent_le_sz e i j).trans (he.1.trans (by linarith))) h (abs_nonneg _)
      (by positivity)

/-- **Lower bound for the averaged kernel.** For a diagonal element that expands only row `k`
by a factor of order `Y`, the averaged kernel is `≫ Y^{-(n-1)}` on `B d B`. -/
theorem exists_bump_ge (τ : Tri n) (R C : ℝ) : ∃ r c : ℝ, 0 ≤ r ∧ 0 < c ∧
    ∀ (T : Shift τ.flow) (d : Fin n → ℝ) (Y : ℝ), 1 ≤ Y → IsDg T.d d → Expands τ.k C Y d →
      ∀ c₁ ∈ ball R, ∀ c₂ ∈ ball R, c / Y ^ (n - 1) ≤ kavg T (plat r) (c₁ * T.d * c₂) := by
  obtain ⟨c, hc, hvol⟩ := exists_vol_smallS τ.k
  obtain ⟨r, hr, hge⟩ := exists_kavg_ge (Φ := τ.flow) R
    (max (loB n) (n * n * ((loB n + 1) * C))) τ.sh_ball
  refine ⟨r, c, hr, hc, fun T d Y hY hg hd c₁ h1 c₂ h2 ↦ (hvol Y hY).trans ?_⟩
  exact hge T _ (isClosed_smallS _ _).measurableSet (fun e he ↦
    ⟨ball_mono he.1 (le_max_left _ _),
      ball_mono (conj_smallS (by linarith) hg hd he) (le_max_right _ _)⟩) c₁ h1 c₂ h2

end

end LayerPart.Sh
