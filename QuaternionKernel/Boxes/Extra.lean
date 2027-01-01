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

public import QuaternionKernel.Boxes.Count
public import QuaternionKernel.Boxes.Mertens

/-!
# Convenience lemmas and the collected statements
-/

@[expose] public section

namespace QuaternionKernel.Boxes

open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Module Finset Real
open IsDedekindDomain

variable {K : Type*} [Field K]

/-- The point of the mixed space with prescribed coordinates (the real part is used at real
places). -/
noncomputable def ofCoord (c : InfinitePlace K → ℂ) : mixedSpace K :=
  (fun w => (c w).re, fun w => c w)

theorem coord_ofCoord {c : InfinitePlace K → ℂ} {w : InfinitePlace K}
    (h : IsReal w → (c w).im = 0) : coord w (ofCoord c) = c w := by
  unfold coord ofCoord; split_ifs with hw
  · exact Complex.ext (by simp) (by simp [h hw])
  · rfl

namespace Box

/-- The box given by complex coordinates of its center. -/
noncomputable def ofCoords (c : InfinitePlace K → ℂ) (r : InfinitePlace K → ℝ)
    (hr : ∀ w, 0 < r w) : Box K := ⟨ofCoord c, r, hr⟩

theorem mem_ofCoords {c : InfinitePlace K → ℂ} {r : InfinitePlace K → ℝ} {hr : ∀ w, 0 < r w}
    (hc : ∀ w, IsReal w → (c w).im = 0) {x : K} :
    (ofCoords c r hr).Mem x ↔ ∀ w, ‖w.embedding x - c w‖ ≤ r w := by
  rw [mem_iff_coord]
  exact forall_congr' fun w => by rw [ofCoords, coord_ofCoord (hc w)]

theorem coord_center_scaled (γ : K) (hγ : γ ≠ 0) (c r : InfinitePlace K → ℝ)
    (hr : ∀ w, 0 < r w) (w : InfinitePlace K) :
    coord w (scaled γ hγ c r hr).center = w.embedding γ * c w := by
  simp [scaled, coord_mul]

variable [NumberField K]

theorem vol_scaled (γ : K) (hγ : γ ≠ 0) (c r : InfinitePlace K → ℝ) (hr : ∀ w, 0 < r w) :
    (scaled γ hγ c r hr).vol = anorm K γ * ∏ w, r w ^ mult w := by
  simp [vol, scaled, mul_pow, prod_mul_distrib, anorm_eq_prod]

theorem size_eq (B : Box K) (I : Ideal (𝓞 K)) :
    B.size I = sizeConst K * (∏ w, B.radius w ^ mult w) / Ideal.absNorm I := rfl

end Box

variable (K) [NumberField K]

/-- The absolute norm of a prime ideal, as a real number. -/
noncomputable def pn {K : Type*} [Field K] [NumberField K] (q : HeightOneSpectrum (𝓞 K)) : ℝ :=
  Ideal.absNorm q.asIdeal

/-- The collected statements of the first half of Section 4. -/
structure Statements : Prop where
  /-- Lemma 7. -/
  count : ∃ E : ℝ, 0 ≤ E ∧ ∀ (B : Box K) (I : Ideal (𝓞 K)) (z₀ : 𝓞 K), I ≠ ⊥ →
    |((B.pts I z₀).card : ℝ) - B.size I| ≤ E * (B.size I ^ (1 - 1 / (finrank ℚ K : ℝ)) + 1)
  /-- Balanced unit multiples. -/
  balance : ∃ C : ℝ, 1 ≤ C ∧ ∀ x : K, x ≠ 0 → ∃ u : (𝓞 K)ˣ, Balanced C ((u : K) * x)
  /-- Balanced generators attached to ideals. -/
  reps : ∃ (C : ℝ) (R : Finset (Ideal (𝓞 K))), 1 ≤ C ∧ (∀ r ∈ R, r ≠ ⊥) ∧
    ∀ n : Ideal (𝓞 K), n ≠ ⊥ → ∃ r ∈ R, ∃ β : 𝓞 K,
      β ≠ 0 ∧ n * r = Ideal.span {β} ∧ Balanced C (β : K)
  /-- The number of ideals of norm at most `y` is `O(y)`. -/
  ideals : ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 1 ≤ y → ((idealsLE K y).card : ℝ) ≤ C * y
  /-- Mertens' estimate on an interval. -/
  mertens : ∃ C : ℝ, ∀ y y' : ℝ, 2 ≤ y → y ≤ y' → ∀ P : Finset (HeightOneSpectrum (𝓞 K)),
    (∀ q ∈ P, y ≤ pn q ∧ pn q ≤ y') →
      ∑ q ∈ P, 1 / pn q ≤ finrank ℚ K * log (log y' / log y) + C
  /-- The mass of a block `[y, y²]` is bounded. -/
  block : ∃ Λ : ℝ, ∀ y : ℝ, 2 ≤ y → ∀ P : Finset (HeightOneSpectrum (𝓞 K)),
    (∀ q ∈ P, y ≤ pn q ∧ pn q ≤ y ^ 2) → ∑ q ∈ P, 2 / pn q ≤ Λ
  /-- Lower bound for Euler products on `[y, y']`. -/
  prod_ge : ∃ c : ℝ, 0 < c ∧ ∀ y y' : ℝ, 5 ≤ y → y ≤ y' → ∀ r : ℕ, r ≤ 2 →
    ∀ (P : Finset (HeightOneSpectrum (𝓞 K))) (g : HeightOneSpectrum (𝓞 K) → ℝ),
      (∀ q ∈ P, y ≤ pn q ∧ pn q ≤ y') → (∀ q ∈ P, 0 ≤ g q ∧ g q ≤ r / pn q) →
        c * (log y / log y') ^ (r * finrank ℚ K) ≤ ∏ q ∈ P, (1 - g q)
  /-- Upper bound for inverse Euler products on `[y, y']`. -/
  prod_inv_le : ∃ C : ℝ, 0 < C ∧ ∀ y y' : ℝ, 5 ≤ y → y ≤ y' → ∀ r : ℕ, r ≤ 2 →
    ∀ (P : Finset (HeightOneSpectrum (𝓞 K))) (g : HeightOneSpectrum (𝓞 K) → ℝ),
      (∀ q ∈ P, y ≤ pn q ∧ pn q ≤ y') → (∀ q ∈ P, 0 ≤ g q ∧ g q ≤ r / pn q) →
        ∏ q ∈ P, (1 - g q)⁻¹ ≤ C * (log y' / log y) ^ (r * finrank ℚ K)
  /-- Upper bound for the Euler product over the primes below `y`. -/
  prod_le : ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 2 ≤ y → ∏ q ∈ primesBelow K y, (1 - 1 / pn q) ≤ C / log y
  /-- The finite Euler product. -/
  euler : ∀ (P : Finset (HeightOneSpectrum (𝓞 K))) (F : Finset (Ideal (𝓞 K))),
    (∀ n ∈ F, ComposedOf P n) →
      ∑ n ∈ F, 1 / (Ideal.absNorm n : ℝ) ≤ ∏ q ∈ P, (1 - 1 / pn q)⁻¹

theorem statements : Statements K where
  count := exists_abs_card_pts_sub_size_le K
  balance := exists_unit_balanced K
  reps := exists_balanced_reps K
  ideals := exists_card_idealsLE_le K
  mertens := ⟨_, fun _ _ hy hyy P hP => sum_inv_primes_le hy hyy P hP⟩
  block := ⟨_, fun _ hy P hP => sum_two_div_primes_le hy P hP⟩
  prod_ge := ⟨_, exp_pos _, fun _ _ hy hyy r hr P g hP hg =>
    le_prod_one_sub hy hyy r hr P g hP hg⟩
  prod_inv_le := ⟨_, exp_pos _, fun _ _ hy hyy r hr P g hP hg =>
    prod_inv_one_sub_le hy hyy r hr P g hP hg⟩
  prod_le := exists_prod_primesBelow_le K
  euler := sum_inv_le_prod

end QuaternionKernel.Boxes
