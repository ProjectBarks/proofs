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

public import TernaryKernel.Core.Pre
public import TernaryKernel.Witness.Place
public import TernaryKernel.HasseMinkowski.Meyer
public import TernaryKernel.Quaternion.Approx.Base
public import TernaryKernel.Quaternion.Algebra.Sqrt

/-! # Weak approximation on the quadric `A (x₀² + δ x₁²) + B (x₂² + δ x₃²) = 1`

Stereographic projection. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace TorusLib.Kn

noncomputable section

open TernaryKernel CoreLib OrbitLib Filter Topology
open Full.Algebra (emb pi norm_pi_lt norm_pi_pos pi_ne_zero norm_le_pi_pow_iff exists_sqrt_near)

abbrev V4 (F : Type) := Fin 4 → F

section Alg
variable {F : Type} [Field F] {δ A B : F} {p w : V4 F}

/-- The bilinear form. -/
def bil (δ A B : F) (x y : V4 F) : F :=
  A * (x 0 * y 0 + δ * (x 1 * y 1)) + B * (x 2 * y 2 + δ * (x 3 * y 3))

/-- The reflection of `-p` in `u`. -/
def refl (δ A B : F) (p u : V4 F) : V4 F :=
  fun i ↦ 2 * bil δ A B p u / bil δ A B u u * u i - p i

theorem bil_refl (hp : bil δ A B p p = 1) (u : V4 F) :
    bil δ A B (refl δ A B p u) (refl δ A B p u) = 1 := by
  unfold refl
  generalize hk : 2 * bil δ A B p u / bil δ A B u u = k
  have h : k * (k * bil δ A B u u) = k * (2 * bil δ A B p u) := by
    by_cases h0 : bil δ A B u u = 0
    · rw [← hk, h0]; simp
    · rw [← hk, div_mul_cancel₀ _ h0]
  unfold bil at *
  linear_combination h + hp

theorem refl_add (hp : bil δ A B p p = 1) (hw : bil δ A B w w = 1)
    (hu : bil δ A B (p + w) (p + w) ≠ 0) : refl δ A B p (p + w) = w := by
  have h : 2 * bil δ A B p (p + w) = bil δ A B (p + w) (p + w) := by
    simp only [bil, Pi.add_apply] at *; linear_combination hp - hw
  ext i
  simp only [refl, h, div_self hu, Pi.add_apply]; ring

/-- A circle through `(s, 0, 0, 0)`. -/
def circ (δ s τ : F) : V4 F :=
  ![s * (1 - δ * τ ^ 2) / (1 + δ * τ ^ 2), s * (2 * τ) / (1 + δ * τ ^ 2), 0, 0]

theorem bil_circ {s τ : F} (hs : A * s ^ 2 = 1) (hτ : 1 + δ * τ ^ 2 ≠ 0) :
    bil δ A B (circ δ s τ) (circ δ s τ) = 1 := by
  simp only [bil, circ, Matrix.cons_val]
  field_simp
  linear_combination (1 + δ * τ ^ 2) ^ 2 * hs

theorem exists_circ [CharZero F] {s τ : F} (hδ : δ ≠ 0) (hs : A * s ^ 2 = 1)
    (hp : bil δ A B p p = 1) (hτ0 : τ ≠ 0) (hτ : 1 + δ * τ ^ 2 ≠ 0) :
    ∃ σ ∈ ({0, τ, -τ} : Set F), bil δ A B (p + circ δ s σ) (p + circ δ s σ) ≠ 0 := by
  have key : ∀ σ : F, 1 + δ * σ ^ 2 ≠ 0 → bil δ A B (p + circ δ s σ) (p + circ δ s σ) = 0 →
      1 + δ * σ ^ 2 + A * s * ((1 - δ * σ ^ 2) * p 0 + 2 * δ * σ * p 1) = 0 := by
    intro σ hσ h
    have h1 := bil_circ (B := B) hs hσ
    have h2 : 1 + A * (p 0 * circ δ s σ 0 + δ * (p 1 * circ δ s σ 1)) = 0 := by
      have : bil δ A B (p + circ δ s σ) (p + circ δ s σ) =
          2 + 2 * (A * (p 0 * circ δ s σ 0 + δ * (p 1 * circ δ s σ 1))) := by
        have e2 : circ δ s σ 2 = 0 := rfl
        have e3 : circ δ s σ 3 = 0 := rfl
        simp only [bil, Pi.add_apply, e2, e3] at *
        linear_combination hp + h1
      rw [this] at h; linear_combination h / 2
    simp only [circ, Matrix.cons_val] at h2
    field_simp at h2
    linear_combination h2
  by_contra! H
  have h0 := key 0 (by simp) (H 0 (by simp))
  have h1 := key τ hτ (H τ (by simp))
  have h2 := key (-τ) (by simpa using hτ) (H (-τ) (by simp))
  have : 4 * δ * τ ^ 2 = 0 := by
    linear_combination h1 + h2 - 2 * (1 - δ * τ ^ 2) * h0
  simp [hδ, hτ0] at this

variable {E : Type} [Field E] (f : F →+* E)

theorem map_bil (x y : V4 F) : f (bil δ A B x y) = bil (f δ) (f A) (f B) (f ∘ x) (f ∘ y) := by
  simp [bil]

theorem map_refl (u : V4 F) :
    f ∘ refl δ A B p u = refl (f δ) (f A) (f B) (f ∘ p) (f ∘ u) := by
  ext i; simp [refl, bil, map_ofNat]

end Alg

section Loc
variable {F : Type} [NormedField F] [CharZero F] {δ A B : F} {p : V4 F}

/-- `x` is within `ε` of `(1, 0, 0, 0)`. -/
def Near (ε : ℝ) (x : V4 F) : Prop := ∀ i, ‖x i - (![1, 0, 0, 0] : V4 F) i‖ < ε

theorem continuous_bil : Continuous fun u : V4 F ↦ bil δ A B u u := by unfold bil; fun_prop

theorem continuousAt_refl {u : V4 F} (hu : bil δ A B u u ≠ 0) :
    ContinuousAt (refl δ A B p) u := by
  have h1 : Continuous fun u : V4 F ↦ 2 * bil δ A B p u := by unfold bil; fun_prop
  have h2 := h1.continuousAt.div (continuous_bil (δ := δ) (A := A) (B := B)).continuousAt hu
  exact continuousAt_pi.2 fun i ↦ (h2.mul (continuous_apply i).continuousAt).sub continuousAt_const

theorem eventually_near {X : Type} [TopologicalSpace X] {f : X → V4 F} {x : X} {ε : ℝ}
    (hf : ContinuousAt f x) (h : Near ε (f x)) : ∀ᶠ y in 𝓝 x, Near ε (f y) :=
  eventually_all.2 fun i ↦
    (((continuousAt_pi.1 hf i).sub continuousAt_const).norm).eventually (gt_mem_nhds (h i))

theorem exists_refl_near {s π : F} {ε : ℝ} (hδ : δ ≠ 0) (hs : A * s ^ 2 = 1)
    (hp : bil δ A B p p = 1) (hε : 0 < ε) (hsε : ‖s - 1‖ < ε) (hπ : π ≠ 0) (hπ1 : ‖π‖ < 1) :
    ∃ u, ∀ᶠ u' in 𝓝 u, Near ε (refl δ A B p u') := by
  have hd : Continuous fun τ : F ↦ 1 + δ * τ ^ 2 := by fun_prop
  have hd0 : (1 : F) + δ * 0 ^ 2 ≠ 0 := by simp
  have hc : ContinuousAt (circ δ s) 0 := continuousAt_pi.2 fun i ↦ by
    fin_cases i
    · exact ContinuousAt.div (by fun_prop) hd.continuousAt hd0
    · exact ContinuousAt.div (by fun_prop) hd.continuousAt hd0
    · exact continuousAt_const
    · exact continuousAt_const
  have hn : Near ε (circ δ s 0) := fun i ↦ by fin_cases i <;> simp [circ, hε, hsε]
  have hev : ∀ᶠ τ in 𝓝 (0 : F), 1 + δ * τ ^ 2 ≠ 0 ∧ Near ε (circ δ s τ) :=
    (hd.continuousAt.eventually_ne hd0).and (eventually_near hc hn)
  have hev2 : ∀ᶠ τ in 𝓝 (0 : F), 1 + δ * (-τ) ^ 2 ≠ 0 ∧ Near ε (circ δ s (-τ)) :=
    (continuous_neg.tendsto' (0 : F) 0 neg_zero).eventually hev
  obtain ⟨j, hj1, hj2⟩ := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hπ1).eventually
    (hev.and hev2)).exists
  obtain ⟨σ, hσ, hu⟩ := exists_circ hδ hs hp (pow_ne_zero j hπ) hj1.1
  have hσg : 1 + δ * σ ^ 2 ≠ 0 ∧ Near ε (circ δ s σ) := by
    rcases hσ with rfl | rfl | rfl
    exacts [hev.self_of_nhds, hj1, hj2]
  exact ⟨_, eventually_near (continuousAt_refl hu)
    (by rw [refl_add hp (bil_circ hs hσg.1) hu]; exact hσg.2)⟩

end Loc

/-! ### Global existence -/

theorem bil_nonneg {δ A B : ℚ} (hδ : 0 < δ) (hA : 0 < A) (hB : 0 < B) (x : V4 ℚ) :
    0 ≤ bil δ A B x x := by
  unfold bil; simp only [← sq]; positivity

theorem exists_bil_one {δ A B : ℚ} (hδ : 0 < δ) (hA : 0 < A) (hB : 0 < B) :
    ∃ p : V4 ℚ, bil δ A B p p = 1 := by
  obtain ⟨x, hx, h⟩ := HM.Rat.exists_diagonal_eq_zero_of_indefinite_of_five_le (n := 5) le_rfl
    ![A, A * δ, B, B * δ, -1] ⟨0, by simpa using hA⟩ ⟨4, by simp⟩
  simp [Fin.sum_univ_five] at h
  have hz : bil δ A B ![x 0, x 1, x 2, x 3] ![x 0, x 1, x 2, x 3] = x 4 ^ 2 := by
    simp only [bil, Matrix.cons_val]; linear_combination h
  by_cases h4 : x 4 = 0
  · rw [h4] at hz
    simp only [bil, Matrix.cons_val, ← sq] at hz
    have a0 : 0 ≤ A * x 0 ^ 2 := by positivity
    have a1 : 0 ≤ A * (δ * x 1 ^ 2) := by positivity
    have a2 : 0 ≤ B * x 2 ^ 2 := by positivity
    have a3 : 0 ≤ B * (δ * x 3 ^ 2) := by positivity
    have e0 : A * x 0 ^ 2 = 0 := by nlinarith
    have e1 : A * (δ * x 1 ^ 2) = 0 := by nlinarith
    have e2 : B * x 2 ^ 2 = 0 := by nlinarith
    have e3 : B * (δ * x 3 ^ 2) = 0 := by nlinarith
    simp [hA.ne', hB.ne', hδ.ne'] at e0 e1 e2 e3
    exact absurd (funext fun i ↦ by fin_cases i <;> assumption) hx
  · refine ⟨fun i ↦ (x 4)⁻¹ * (![x 0, x 1, x 2, x 3] : V4 ℚ) i, ?_⟩
    have : bil δ A B (fun i ↦ (x 4)⁻¹ * (![x 0, x 1, x 2, x 3] : V4 ℚ) i)
        (fun i ↦ (x 4)⁻¹ * (![x 0, x 1, x 2, x 3] : V4 ℚ) i) = (x 4)⁻¹ ^ 2 * x 4 ^ 2 := by
      rw [← hz]; unfold bil; ring
    rw [this]; field_simp

/-! ### Approximation -/

theorem vdeep_iff_norm {v : Place} {n : ℕ} {x : Kv v} : VDeep v n x ↔ ‖x‖ ≤ ‖pi v‖ ^ n :=
  norm_le_pi_pow_iff.symm

theorem emb_eq (v : Place) (q : ℚ) : emb v q = (q : Kv v) := eq_ratCast _ _

theorem exists_depth_le (v : Place) {ε : ℝ} (hε : 0 < ε) : ∃ m : ℕ, ‖pi v‖ ^ m < ε :=
  exists_pow_lt_of_lt_one hε (norm_pi_lt v)

/-- Weak approximation for open conditions. -/
theorem weak4 (V : Finset Place) (P : ∀ v, V4 (Kv v) → Prop)
    (h : ∀ v ∈ V, ∃ x, ∀ᶠ y in 𝓝 x, P v y) : ∃ y : V4 ℚ, ∀ v ∈ V, P v (emb v ∘ y) := by
  classical
  choose! x hx using h
  choose! e he hx using fun v hv ↦ Metric.eventually_nhds_iff.1 (hx v hv)
  obtain ⟨ε, hε, hle⟩ : ∃ ε > 0, ∀ v ∈ V, ε < e v := by
    rcases V.eq_empty_or_nonempty with rfl | hV
    · exact ⟨1, one_pos, by simp⟩
    obtain ⟨w, hw, hmin⟩ := V.exists_min_image e hV
    exact ⟨e w / 2, half_pos (he w hw), fun v hv ↦ (half_lt_self (he w hw)).trans_le (hmin v hv)⟩
  choose y hy using fun i : Fin 4 ↦ Full.Approx.weak_k V (fun v ↦ x v i) hε
  exact ⟨y, fun v hv ↦ hx v hv ((dist_pi_lt_iff (he v hv)).2 fun i ↦ by
    rw [dist_eq_norm]; exact (hy i v hv).trans_lt (hle v hv))⟩

/-- A square root of `1/A` near `1`. -/
theorem exists_inv_sqrt (v : Place) {ε : ℝ} (hε : 0 < ε) : ∃ m : ℕ, ∀ A : Kv v,
    VDeep v m (A - 1) → ∃ s : Kv v, A * s ^ 2 = 1 ∧ ‖s - 1‖ < ε := by
  have h2 : 0 < ‖(2 : Kv v)‖ := by simp
  set r : ℝ := min (‖(2 : Kv v)‖ ^ 2) (ε * ‖(2 : Kv v)‖) with hr
  have hr0 : 0 < r := lt_min (by positivity) (by positivity)
  have hev : ∀ᶠ A in 𝓝 (1 : Kv v), A ≠ 0 ∧ ‖1 - A⁻¹‖ < r :=
    (eventually_ne_nhds one_ne_zero).and
      (((continuousAt_const.sub (continuousAt_inv₀ one_ne_zero)).norm).eventually
        (gt_mem_nhds (by simpa using hr0)))
  obtain ⟨η, hη, H⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨m, hm⟩ := exists_depth_le v hη
  refine ⟨m, fun A hA ↦ ?_⟩
  obtain ⟨hA0, hAr⟩ := H (y := A) (by rw [dist_eq_norm]; exact (vdeep_iff_norm.1 hA).trans_lt hm)
  obtain ⟨s, hs, hs'⟩ := exists_sqrt_near (x₀ := (1 : Kv v)) (c := A⁻¹) (by
    rw [one_pow, mul_one]; exact hAr.trans_le (min_le_left _ _))
  rw [one_pow, mul_one] at hs'
  refine ⟨s, by rw [hs, mul_inv_cancel₀ hA0], ?_⟩
  exact lt_of_mul_lt_mul_right (hs'.trans_lt (hAr.trans_le (min_le_right _ _))) h2.le

/-- **Weak approximation on the quadric.** If `A` is close to `1` on `V`, the quadric has a
rational point close to `(1, 0, 0, 0)` on `V`. -/
theorem exists_quad_near (V : Finset Place) (n : ℕ) : ∃ m : ℕ, ∀ δ A B : ℚ,
    0 < δ → 0 < A → 0 < B → (∀ v ∈ V, VDeep v m ((A - 1 : ℚ) : Kv v)) →
    ∃ x : V4 ℚ, bil δ A B x x = 1 ∧
      ∀ v ∈ V, ∀ i, VDeep v n ((x i - (![1, 0, 0, 0] : V4 ℚ) i : ℚ) : Kv v) := by
  choose m hm using fun v : Place ↦ exists_inv_sqrt v (pow_pos (norm_pi_pos v) n)
  refine ⟨V.sup m, fun δ A B hδ hA hB hAV ↦ ?_⟩
  obtain ⟨p, hp⟩ := exists_bil_one hδ hA hB
  obtain ⟨u, hu⟩ := weak4 V (fun v u ↦ Near (‖pi v‖ ^ n)
    (refl (emb v δ) (emb v A) (emb v B) (emb v ∘ p) u)) fun v hv ↦ by
    obtain ⟨s, hs, hsε⟩ := hm v (emb v A) (by
      have := VDeep.mono (hAV v hv) (Int.ofNat_le.2 (Finset.le_sup (f := m) hv))
      simpa [emb_eq] using this)
    exact exists_refl_near ((map_ne_zero _).2 hδ.ne') hs (by rw [← map_bil, hp, map_one])
      (pow_pos (norm_pi_pos v) n) hsε (pi_ne_zero v) (norm_pi_lt v)
  refine ⟨refl δ A B p u, bil_refl hp u, fun v hv i ↦ vdeep_iff_norm.2 ?_⟩
  have := hu v hv i
  rw [← map_refl] at this
  rw [← emb_eq, map_sub]
  refine le_of_lt (lt_of_eq_of_lt ?_ this)
  congr 3
  fin_cases i <;> simp

end

end TorusLib.Kn
