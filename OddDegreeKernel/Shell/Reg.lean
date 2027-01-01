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

public import OddDegreeKernel.Inputs

/-! # Separated points modulo a subgroup of the units -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace LayerPart.Sh

noncomputable section

open MeasureTheory Metric Set NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem Inputs

open scoped Pointwise

section Lattice

variable {ι : Type} [Fintype ι] (Λ : Submodule ℤ (ι → ℝ)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]

/-- A fundamental domain of a lattice, with its volume. -/
theorem exists_domain : ∃ F : Set (ι → ℝ), IsAddFundamentalDomain Λ F volume ∧
    ZLattice.covolume Λ = (volume F).toReal ∧ volume F ≠ ⊤ := by
  let b := Module.Free.chooseBasis ℤ Λ
  have h := ZLattice.isAddFundamentalDomain b volume
  exact ⟨_, h, ZLattice.covolume_eq_measure_fundamentalDomain Λ volume h,
    (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne⟩

/-- The volume of a closed sup-norm ball. -/
theorem vol_closedBall (x : ι → ℝ) {R : ℝ} (hR : 0 ≤ R) :
    volume (closedBall x R) = ENNReal.ofReal ((2 * R) ^ Fintype.card ι) := by
  rw [volume_pi_closedBall x hR]
  simp [Real.volume_closedBall, ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 2 * R)]

/-- Multiplicity version of the covering bound: if for each of the indices `c` the balls
around `P`, translated by `φ c w`, cover the space and the translations are pairwise
distinct, then `|κ|` times the covolume is at most the total volume of the balls. -/
theorem mul_covolume_le {κ W : Type} [Fintype κ] (P : Finset (ι → ℝ)) {R : ℝ} (hR : 0 ≤ R)
    (φ : κ → W → Λ) (hφ : Function.Injective fun cw : κ × W ↦ φ cw.1 cw.2)
    (h : ∀ c x, ∃ p ∈ P, ∃ w, ‖x - φ c w - p‖ ≤ R) :
    Fintype.card κ * ZLattice.covolume Λ ≤ P.card * (2 * R) ^ Fintype.card ι := by
  have : MeasurableVAdd Λ (ι → ℝ) := (inferInstance : MeasurableVAdd Λ.toAddSubgroup (ι → ℝ))
  have : VAddInvariantMeasure Λ (ι → ℝ) volume :=
    (inferInstance : VAddInvariantMeasure Λ.toAddSubgroup (ι → ℝ) volume)
  obtain ⟨F, hF, hcov, -⟩ := exists_domain Λ
  let V : (ι → ℝ) → Λ → ENNReal := fun p l ↦ volume ((l +ᵥ closedBall p R) ∩ F)
  have h1 : ∀ c, volume F ≤ ∑ p ∈ P, ∑' w, V p (φ c w) := fun c ↦ by
    have hsub : F ⊆ ⋃ p ∈ P, ⋃ l ∈ range (φ c), (l +ᵥ closedBall p R) ∩ F := by
      intro x hx
      obtain ⟨p, hp, w, hd⟩ := h c x
      refine mem_iUnion₂.2 ⟨p, hp, mem_iUnion₂.2 ⟨_, ⟨w, rfl⟩, ⟨x - φ c w, ?_⟩, hx⟩⟩
      exact ⟨by rwa [mem_closedBall, dist_eq_norm], by
        change (φ c w : ι → ℝ) + (x - φ c w) = x; abel⟩
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans
      (Finset.sum_le_sum fun p _ ↦ (measure_biUnion_le _ (to_countable _) _).trans ?_))
    exact tsum_range_le_tsum_comp (V p) (φ c)
  have h2 : ∀ p, ∑ c, ∑' w, V p (φ c w) ≤ ENNReal.ofReal ((2 * R) ^ Fintype.card ι) := fun p ↦ by
    rw [← vol_closedBall p hR, hF.measure_eq_tsum (closedBall p R), ← tsum_fintype (L := SummationFilter.unconditional _)]
    rw [← ENNReal.tsum_prod (f := fun c w ↦ V p (φ c w))]
    exact ENNReal.tsum_comp_le_tsum_of_injective hφ (V p)
  have h3 : (Fintype.card κ : ENNReal) * volume F ≤
      ENNReal.ofReal (P.card * (2 * R) ^ Fintype.card ι) := by
    calc _ = ∑ _c : κ, volume F := by simp
      _ ≤ ∑ c, ∑ p ∈ P, ∑' w, V p (φ c w) := Finset.sum_le_sum fun c _ ↦ h1 c
      _ = ∑ p ∈ P, ∑ c, ∑' w, V p (φ c w) := Finset.sum_comm
      _ ≤ ∑ _p ∈ P, ENNReal.ofReal ((2 * R) ^ Fintype.card ι) := Finset.sum_le_sum fun p _ ↦ h2 p
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
  rw [hcov]
  have := ENNReal.toReal_le_of_le_ofReal (by positivity) h3
  rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at this

end Lattice

/-- `P` is `r`-separated modulo the set `Λ`: distinct points stay farther than `r` apart
after any translation by an element of `Λ`. -/
def Separated {E : Type*} [SeminormedAddCommGroup E] (Λ : Set E) (r : ℝ) (P : Finset E) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ∀ l ∈ Λ, r < ‖p - q - l‖

/-- Growing a separated set greedily: either it reaches size `N`, or it covers. -/
theorem exists_separated {E : Type*} [SeminormedAddCommGroup E] (Λ : AddSubgroup E) {r : ℝ}
    (hr : 0 ≤ r) (N : ℕ) :
    ∃ P : Finset E, Separated (Λ : Set E) r P ∧
      (N ≤ P.card ∨ ∀ x, ∃ p ∈ P, ∃ l ∈ Λ, ‖x - p - l‖ ≤ r) := by
  classical
  induction N with
  | zero => exact ⟨∅, by simp [Separated], Or.inl le_rfl⟩
  | succ N ih =>
    obtain ⟨P, hP, h | h⟩ := ih
    · by_cases hc : ∀ x, ∃ p ∈ P, ∃ l ∈ Λ, ‖x - p - l‖ ≤ r
      · exact ⟨P, hP, Or.inr hc⟩
      push Not at hc
      obtain ⟨x, hx⟩ := hc
      have hxP : x ∉ P := fun hm => by
        have := hx x hm 0 Λ.zero_mem
        simp at this
        linarith
      refine ⟨insert x P, ?_, Or.inl ?_⟩
      · intro p hp q hq hpq l hl
        rw [Finset.mem_insert] at hp hq
        rcases hp with rfl | hp <;> rcases hq with rfl | hq
        · exact absurd rfl hpq
        · exact hx q hq l hl
        · have := hx p hp (-l) (Λ.neg_mem hl)
          rwa [show p - q - l = -(q - p - -l) by abel, norm_neg]
        · exact hP p hp q hq hpq l hl
      · rw [Finset.card_insert_of_notMem hxP]; omega
    · exact ⟨P, hP, Or.inr h⟩

/-- If every separated cover has at least `M / C` points, there is a separated set of
that size. -/
theorem exists_separated_card {E : Type*} [SeminormedAddCommGroup E] (Λ : AddSubgroup E)
    {r M C : ℝ} (hr : 0 ≤ r) (hC : 0 < C)
    (h : ∀ P : Finset E, (∀ x, ∃ p ∈ P, ∃ l ∈ Λ, ‖x - p - l‖ ≤ r) → M ≤ P.card * C) :
    ∃ P : Finset E, Separated (Λ : Set E) r P ∧ M / C ≤ P.card := by
  obtain ⟨P, hP, hN | hc⟩ := exists_separated Λ hr ⌈M / C⌉₊
  · exact ⟨P, hP, (Nat.le_ceil _).trans (by exact_mod_cast hN)⟩
  · exact ⟨P, hP, (div_le_iff₀ hC).2 (h P hc)⟩

open scoped Classical in
/-- The coordinate of a point of `logSpace L` at any place, extended with sum zero. -/
def ext3 {L : Type} [Field L] [NumberField L] (p : logSpace L) (w : InfinitePlace L) : ℝ :=
  if h : w ≠ w₀ then p ⟨w, h⟩ else -∑ v, p v

open scoped Classical in
theorem sum_ext3 {L : Type} [Field L] [NumberField L] (p : logSpace L) : ∑ w, ext3 p w = 0 := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀]
  have : ∀ v : {w : InfinitePlace L // w ≠ w₀}, ext3 p v = p v := fun v ↦ dif_pos v.2
  simp only [this]
  simp [ext3]

open scoped Classical in
theorem ext3_log {L : Type} [Field L] [NumberField L] (hm : ∀ w : InfinitePlace L, w.mult = 1)
    (u : (𝓞 L)ˣ) (w : InfinitePlace L) :
    ext3 (logEmbedding L (Additive.ofMul u)) w = Real.log (w (u : L)) := by
  unfold ext3
  split_ifs with h
  · simp [hm]
  · rw [sum_logEmbedding_component, not_not.1 h, hm]; simp

variable {L : Type} [Field L] [NumberField L]

/-- The logarithm of a unit. -/
def lg (u : (𝓞 L)ˣ) : logSpace L := logEmbedding L (Additive.ofMul u)

theorem lg_mul (u v : (𝓞 L)ˣ) : lg (u * v) = lg u + lg v := map_add (logEmbedding L) _ _
theorem lg_inv (u : (𝓞 L)ˣ) : lg u⁻¹ = -lg u := map_neg (logEmbedding L) _

theorem normOne_one : NormOne (1 : (𝓞 L)ˣ) := by simp [NormOne]
theorem normOne_mul {u v : (𝓞 L)ˣ} (hu : NormOne u) (hv : NormOne v) : NormOne (u * v) := by
  unfold NormOne at *; simp [hu, hv]
theorem normOne_inv {u : (𝓞 L)ˣ} (hu : NormOne u) : NormOne u⁻¹ := by
  have : Algebra.norm ℚ (((u⁻¹ : (𝓞 L)ˣ) : 𝓞 L) : L) * Algebra.norm ℚ ((u : 𝓞 L) : L) = 1 := by
    rw [← map_mul, ← map_mul, ← Units.val_mul, inv_mul_cancel]; simp
  rwa [hu, mul_one] at this

theorem lg_inj (hodd : Odd (Module.finrank ℚ L)) {u v : (𝓞 L)ˣ} (hu : NormOne u)
    (hv : NormOne v) (h : lg u = lg v) : u = v := by
  have h0 : lg (u * v⁻¹) = 0 := by rw [lg_mul, lg_inv, h, add_neg_cancel]
  have hn := normOne_mul hu (normOne_inv hv)
  rcases torsion_eq_one_or_neg_one_of_odd_finrank hodd ⟨_, logEmbedding_eq_zero_iff.1 h0⟩
    with e | e
  · exact mul_inv_eq_one.1 e
  · change u * v⁻¹ = -1 at e
    rw [e, NormOne] at hn
    have : Algebra.norm ℚ (-1 : L) = -1 := by
      rw [show (-1 : L) = algebraMap ℚ L (-1) by simp, Algebra.norm_algebraMap, hodd.neg_one_pow]
    have hn' : Algebra.norm ℚ (-1 : L) = 1 := by simpa using hn
    rw [this] at hn'; norm_num at hn'

open scoped Classical in
/-- At least `c |κ| Reg(L)` points of the log space, `r`-separated modulo a subgroup `U` of
the norm-one units with coset representatives `s`. -/
theorem exists_sep (n : ℕ) (r : ℝ) (hr : 0 ≤ r) : ∃ c : ℝ, 0 < c ∧
    ∀ (L : Type) [Field L] [NumberField L], Module.finrank ℚ L = n → Odd n →
      ∀ U : Subgroup (𝓞 L)ˣ, (∀ u ∈ U, NormOne u) →
      ∀ (κ : Type) [Fintype κ] (s : κ → (𝓞 L)ˣ), (∀ i, NormOne (s i)) →
        (∀ i j, (s i)⁻¹ * s j ∈ U → i = j) →
      ∃ P : Finset (logSpace L), c * Fintype.card κ * regulator L ≤ P.card ∧
        ∀ p ∈ P, ∀ q ∈ P, ∀ u ∈ U, (∀ w, |p w - q w - lg u w| ≤ r) → p = q := by
  let R := max r 1
  have hR : 1 ≤ R := le_max_right _ _
  refine ⟨1 / (2 * R) ^ n, by positivity, fun L _ _ hn hodd U hU κ _ s hs hinj ↦ ?_⟩
  subst hn
  have hcard : Fintype.card {w : InfinitePlace L // w ≠ w₀} ≤ Module.finrank ℚ L := by
    refine (Fintype.card_subtype_le _).trans ?_
    rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      ← InfinitePlace.card_add_two_mul_card_eq_rank]
    omega
  let A : AddSubgroup (logSpace L) := U.toAddSubgroup.map (logEmbedding L)
  let φ : κ → U → unitLattice L := fun i w ↦ ⟨lg (s i * w), Additive.ofMul (s i * w), trivial, rfl⟩
  have hφ : Function.Injective fun cw : κ × U ↦ φ cw.1 cw.2 := by
    rintro ⟨i, w⟩ ⟨j, w'⟩ e
    have e' : s i * w = s j * w' := lg_inj hodd (normOne_mul (hs i) (hU _ w.2))
      (normOne_mul (hs j) (hU _ w'.2)) (congrArg Subtype.val e)
    obtain rfl : i = j := hinj i j (by
      have : (s i)⁻¹ * s j = (w : (𝓞 L)ˣ) * (w' : (𝓞 L)ˣ)⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← e', inv_mul_cancel_left]
      rw [this]; exact mul_mem w.2 (inv_mem w'.2))
    rw [Subtype.ext (mul_left_cancel e')]
  obtain ⟨P, hP, hc⟩ := exists_separated_card A (r := r)
    (M := Fintype.card κ * regulator L) (C := (2 * R) ^ Module.finrank ℚ L) hr (by positivity)
    fun P hP ↦ by
      refine (mul_covolume_le (unitLattice L) P hr φ hφ fun i x ↦ ?_).trans ?_
      · obtain ⟨p, hp, _, ⟨u, hu, rfl⟩, h⟩ := hP (x - lg (s i))
        refine ⟨p, hp, ⟨u.toMul, hu⟩, ?_⟩
        change ‖x - lg (s i * u.toMul) - p‖ ≤ r
        rwa [lg_mul, show x - (lg (s i) + lg u.toMul) - p = x - lg (s i) - p - lg u.toMul by abel]
      · gcongr
        calc (2 * r) ^ _ ≤ (2 * R) ^ Fintype.card {w : InfinitePlace L // w ≠ w₀} := by
              gcongr; exact le_max_left _ _
          _ ≤ _ := pow_le_pow_right₀ (by linarith) hcard
  refine ⟨P, by rwa [mul_assoc, one_div_mul_eq_div], fun p hp q hq u hu h ↦ ?_⟩
  by_contra hne
  refine (hP p hp q hq hne _ ⟨Additive.ofMul u, hu, rfl⟩).not_ge ?_
  exact (pi_norm_le_iff_of_nonneg hr).2 h

end

end LayerPart.Sh
