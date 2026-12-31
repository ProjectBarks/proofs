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

public import RankedDistances.Basic

/-!
# The first-order lemma and the construction

The first-order lemma `realizable_of_first_order` turns a configuration with equal distances and
suitable first-order changes into a realization. `realizable_of_G2` builds such a configuration from
a matrix satisfying `G2`: the points of one group lie on a sphere and those of the other group at
two poles.
-/

@[expose] public section

namespace RankedDistances.Proof

open Finset

/-- The first-order lemma: if all squared distances are `c` and the first-order changes are the entries of `M`,
then a small move realizes the order of `M`. -/
theorem realizable_of_first_order {ι κ E : Type*} [Finite ι] [Finite κ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {d : ℕ} (hE : Module.finrank ℝ E = d) {M : ι → κ → ℝ} (hM : Inj M) (P P' : ι → E)
    (Q Q' : κ → E) (c : ℝ) (h0 : ∀ i j, ‖P i - Q j‖ ^ 2 = c) (h1 : ∀ i j, inner ℝ (P i - Q j) (P' i - Q' j) = M i j) :
    Realizable d M := by
  subst hE
  have key : ∀ (e : ℝ) i j, ‖(P i + e • P' i) - (Q j + e • Q' j)‖ ^ 2
      = c + 2 * e * M i j + e ^ 2 * ‖P' i - Q' j‖ ^ 2 := by
    intro e i j
    have h : (P i + e • P' i) - (Q j + e • Q' j) = (P i - Q j) + e • (P' i - Q' j) := by
      rw [smul_sub]; abel
    rw [h, norm_add_sq_real, inner_smul_right, norm_smul, h0, h1, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have ev : ∀ᶠ e in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ (x y : ι × κ), M x.1 x.2 < M y.1 y.2 →
      c + 2 * e * M x.1 x.2 + e ^ 2 * ‖P' x.1 - Q' x.2‖ ^ 2
        < c + 2 * e * M y.1 y.2 + e ^ 2 * ‖P' y.1 - Q' y.2‖ ^ 2 := by
    rw [Filter.eventually_all]; intro x
    rw [Filter.eventually_all]; intro y
    by_cases hxy : M x.1 x.2 < M y.1 y.2
    · have hcont : Continuous (fun e : ℝ => 2 * (M y.1 y.2 - M x.1 x.2)
          + e * (‖P' y.1 - Q' y.2‖ ^ 2 - ‖P' x.1 - Q' x.2‖ ^ 2)) := by fun_prop
      have hpos : ∀ᶠ e in nhds (0 : ℝ), 0 < 2 * (M y.1 y.2 - M x.1 x.2)
          + e * (‖P' y.1 - Q' y.2‖ ^ 2 - ‖P' x.1 - Q' x.2‖ ^ 2) :=
        hcont.continuousAt.eventually (lt_mem_nhds (by simp; linarith))
      filter_upwards [nhdsWithin_le_nhds hpos, self_mem_nhdsWithin] with e he he0 _
      have he0' : (0 : ℝ) < e := he0
      nlinarith [mul_pos he0' he]
    · exact Filter.Eventually.of_forall fun e h => absurd h hxy
  obtain ⟨e, he⟩ := ev.exists
  let Φ := (stdOrthonormalBasis ℝ E).repr
  have hd : ∀ i j, dist (Φ (P i + e • P' i)) (Φ (Q j + e • Q' j)) ^ 2
      = c + 2 * e * M i j + e ^ 2 * ‖P' i - Q' j‖ ^ 2 := by
    intro i j
    rw [LinearIsometryEquiv.dist_map, dist_eq_norm, key]
  have hlt : ∀ i j k l, M i j < M k l →
      dist (Φ (P i + e • P' i)) (Φ (Q j + e • Q' j)) < dist (Φ (P k + e • P' k)) (Φ (Q l + e • Q' l)) := by
    intro i j k l h
    have h2 := he (i, j) (k, l) h
    rw [← hd, ← hd] at h2
    exact lt_of_pow_lt_pow_left₀ 2 dist_nonneg h2
  refine ⟨fun i => Φ (P i + e • P' i), fun j => Φ (Q j + e • Q' j), ?_⟩
  intro i j k l
  constructor
  · intro h
    by_contra hn
    rcases lt_or_eq_of_le (not_lt.mp hn) with h' | h'
    · exact lt_asymm h (hlt _ _ _ _ h')
    · have h3 := hM (a₁ := (k, l)) (a₂ := (i, j)) h'
      rw [Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl⟩ := h3
      exact lt_irrefl _ h
  · exact hlt i j k l

/-! ### The construction: `G2` gives a realization

`pos i` says that `l i > 0`, `lam i = |l i| / S` with `S` the sum of the positive entries.
In `ℝ^ι` with the standard basis `ε`: `s b = ∑ over pos i = b of √(lam i) ε i` (two orthogonal unit vectors),
`g i = ε i / √(lam i) - s (pos i)`, `t = (s true + s false)/√2`, and everything is orthogonal to `v = s true - s false`.
The `g i` have the inner products `⟪g i, g j⟫ = δ_ij / lam i - [pos i = pos j]` and are orthogonal to `t`.
`g2_abstract` works with these inner products only. -/

/-- The first-order lemma for points in the hyperplane orthogonal to a vector `v ≠ 0`. -/
theorem realizable_of_first_order_orth {ι κ F : Type*} [Finite ι] [Finite κ] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {d : ℕ} (hF : Module.finrank ℝ F = d + 1) (v : F) (hv : v ≠ 0)
    {M : ι → κ → ℝ} (hM : Inj M) (P P' : ι → F) (Q Q' : κ → F) (c : ℝ)
    (hP : ∀ i, inner ℝ v (P i) = 0) (hP' : ∀ i, inner ℝ v (P' i) = 0)
    (hQ : ∀ j, inner ℝ v (Q j) = 0) (hQ' : ∀ j, inner ℝ v (Q' j) = 0)
    (h0 : ∀ i j, ‖P i - Q j‖ ^ 2 = c) (h1 : ∀ i j, inner ℝ (P i - Q j) (P' i - Q' j) = M i j) :
    Realizable d M := by
  have : Fact (Module.finrank ℝ F = d + 1) := ⟨hF⟩
  have hE : Module.finrank ℝ ((Submodule.span ℝ {v})ᗮ : Submodule ℝ F) = d :=
    Submodule.finrank_orthogonal_span_singleton hv
  have mem : ∀ x : F, inner ℝ v x = 0 → x ∈ (Submodule.span ℝ {v})ᗮ := fun x hx =>
    (Submodule.mem_orthogonal_singleton_iff_inner_right).2 hx
  exact realizable_of_first_order hE hM (fun i => ⟨P i, mem _ (hP i)⟩) (fun i => ⟨P' i, mem _ (hP' i)⟩)
    (fun j => ⟨Q j, mem _ (hQ j)⟩) (fun j => ⟨Q' j, mem _ (hQ' j)⟩) c (fun i j => h0 i j) (fun i j => h1 i j)

/-- The construction in an inner product space that contains vectors `g i`, `t` with the right inner products. -/
theorem g2_abstract {ι κ F : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (pos : ι → Bool) (lam : ι → ℝ) (hlam : ∀ i, 0 < lam i)
    (hsum : ∀ b, ∑ i, (if pos i = b then lam i else 0) = 1)
    (hcard : ∀ b, (2 : ℝ) ≤ ∑ i : ι, (if pos i = b then (1 : ℝ) else 0))
    (g : ι → F) (t v : F)
    (hg : ∀ i j, inner ℝ (g i) (g j) = (if i = j then (lam i)⁻¹ else 0) - (if pos i = pos j then 1 else 0))
    (hgt : ∀ i, inner ℝ (g i) t = 0) (htt : inner ℝ t t = 1) (hvg : ∀ i, inner ℝ v (g i) = 0)
    (hvt : inner ℝ v t = 0) (M : ι → κ → ℝ) (w : κ → Bool) (A : Bool → ι → ℝ)
    (hA : ∀ j, ∑ i, (if pos i then lam i else - lam i) * (A (w j) i - M i j) = 0) :
    ∃ (P P' : ι → F) (Q Q' : κ → F) (c : ℝ), (∀ i, inner ℝ v (P i) = 0) ∧ (∀ i, inner ℝ v (P' i) = 0) ∧
      (∀ j, inner ℝ v (Q j) = 0) ∧ (∀ j, inner ℝ v (Q' j) = 0) ∧ (∀ i j, ‖P i - Q j‖ ^ 2 = c) ∧
      ∀ i j, inner ℝ (P i - Q j) (P' i - Q' j) = M i j := by
  -- `n b` is the number of rows in the part `b`
  obtain ⟨n, hn⟩ : ∃ n : Bool → ℝ, ∀ b, n b = ∑ i : ι, (if pos i = b then (1 : ℝ) else 0) := ⟨_, fun _ => rfl⟩
  have hn2 : ∀ b, 2 ≤ n b := fun b => by rw [hn]; exact hcard b
  obtain ⟨θ, hθdef⟩ : ∃ θ : Bool → ℝ, ∀ b, θ b = Real.sqrt ((n true - 1) / (n b - 1)) := ⟨_, fun _ => rfl⟩
  have hθ : ∀ b, θ b ^ 2 * (n b - 1) = n true - 1 := by
    intro b
    have h1 : 0 < n b - 1 := by linarith [hn2 b]
    have h2 : 0 ≤ (n true - 1) / (n b - 1) := div_nonneg (by linarith [hn2 true]) h1.le
    rw [hθdef, Real.sq_sqrt h2]
    field_simp
  have hθpos : ∀ b, 0 < θ b := fun b => by
    rw [hθdef]
    exact Real.sqrt_pos.2 (div_pos (by linarith [hn2 true]) (by linarith [hn2 b]))
  -- inner products with linear combinations of the `g j`
  have hsumg : ∀ (β : ι → ℝ) (i : ι), inner ℝ (g i) (∑ j, β j • g j)
      = β i / lam i - ∑ j, (if pos j = pos i then β j else 0) := by
    intro β i
    rw [inner_sum]
    simp only [real_inner_smul_right, hg, mul_sub, Finset.sum_sub_distrib]
    congr 1
    · simp [div_eq_mul_inv]
    · apply Finset.sum_congr rfl
      intro j _
      by_cases h : pos i = pos j
      · simp [h]
      · have h' : ¬ pos j = pos i := fun h'' => h h''.symm
        simp [h, h']
  have hv_sum : ∀ β : ι → ℝ, inner ℝ v (∑ j, β j • g j) = 0 := by
    intro β
    rw [inner_sum]
    simp [real_inner_smul_right, hvg]
  have hsum_t : ∀ β : ι → ℝ, inner ℝ (∑ j, β j • g j) t = 0 := by
    intro β
    rw [sum_inner]
    simp [real_inner_smul_left, hgt]
  -- the centre `z`
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ι → ℝ, ∀ j, ζ j = θ (pos j) / 2 * (1 - n (pos j) * lam j) := ⟨_, fun _ => rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : F, z = ∑ j, ζ j • g j := ⟨_, rfl⟩
  have hBζ : ∀ b, ∑ j, (if pos j = b then ζ j else 0) = 0 := by
    intro b
    have h : ∀ j, (if pos j = b then ζ j else 0)
        = θ b / 2 * ((if pos j = b then (1 : ℝ) else 0) - n b * (if pos j = b then lam j else 0)) := by
      intro j
      by_cases h : pos j = b
      · subst h
        simp [hζ]
      · simp [h]
    simp_rw [h]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum b, ← hn]
    ring
  have hgz : ∀ i, inner ℝ (g i) z = θ (pos i) / 2 * ((lam i)⁻¹ - n (pos i)) := by
    intro i
    have hl := (hlam i).ne'
    rw [hz, hsumg, hBζ, sub_zero, hζ]
    field_simp
  have hzg : ∀ i, inner ℝ z (g i) = θ (pos i) / 2 * ((lam i)⁻¹ - n (pos i)) := by
    intro i
    rw [real_inner_comm]
    exact hgz i
  have hvz : inner ℝ v z = 0 := by rw [hz]; exact hv_sum _
  have hzt : inner ℝ z t = 0 := by rw [hz]; exact hsum_t _
  obtain ⟨R2, hR2⟩ : ∃ R2 : ℝ, R2 = n true - 1 + inner ℝ z z := ⟨_, rfl⟩
  have hR2pos : 0 < R2 := by
    have h := real_inner_self_nonneg (x := z)
    linarith [hn2 true]
  -- the points `U i` on a sphere
  obtain ⟨U, hU⟩ : ∃ U : ι → F, ∀ i, U i = θ (pos i) • g i - z := ⟨_, fun _ => rfl⟩
  have hUU : ∀ i, inner ℝ (U i) (U i) = R2 := by
    intro i
    rw [hU, hR2]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hg, hgz, hzg,
      ite_true]
    linear_combination hθ (pos i)
  have hUt : ∀ i, inner ℝ (U i) t = 0 := by
    intro i
    rw [hU, inner_sub_left, real_inner_smul_left, hgt, hzt]
    ring
  have htU : ∀ i, inner ℝ t (U i) = 0 := by
    intro i
    rw [real_inner_comm]
    exact hUt i
  have hvU : ∀ i, inner ℝ v (U i) = 0 := by
    intro i
    rw [hU, inner_sub_right, real_inner_smul_right, hvg, hvz]
    ring
  -- the columns
  have col : ∀ j, ∃ (h : F) (sigma : ℝ), inner ℝ v h = 0 ∧ inner ℝ h t = 0 ∧
      ∀ i, inner ℝ (U i) h - sigma = A (w j) i - M i j := by
    intro j
    have hs : ∀ b, ∑ k, (if pos k = b then lam k * (A (w j) k - M k j) else 0)
        = ∑ k, (if pos k = true then lam k * (A (w j) k - M k j) else 0) := by
      intro b
      cases b
      · have h := hA j
        have e : ∑ i, (if pos i then lam i else - lam i) * (A (w j) i - M i j)
            = ∑ k, (if pos k = true then lam k * (A (w j) k - M k j) else 0)
              - ∑ k, (if pos k = false then lam k * (A (w j) k - M k j) else 0) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro k _
          cases pos k <;> simp
        linarith
      · rfl
    have e1 : ∀ i, ∑ k, (if pos k = pos i then lam k * (A (w j) k - M k j) / θ (pos k) else 0)
        = (∑ k, (if pos k = true then lam k * (A (w j) k - M k j) else 0)) / θ (pos i) := by
      intro i
      rw [← hs (pos i), Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k _
      split_ifs with hk
      · rw [hk]
      · simp
    refine ⟨∑ k, (lam k * (A (w j) k - M k j) / θ (pos k)) • g k,
      -(∑ k, (if pos k = true then lam k * (A (w j) k - M k j) else 0)
        + inner ℝ z (∑ k, (lam k * (A (w j) k - M k j) / θ (pos k)) • g k)), hv_sum _, hsum_t _, ?_⟩
    intro i
    have hl := (hlam i).ne'
    have hθi := (hθpos (pos i)).ne'
    rw [hU, inner_sub_left, real_inner_smul_left, hsumg, e1]
    field_simp
    ring
  choose h sigma hvh hht hUh using col
  have hth : ∀ j, inner ℝ t (h j) = 0 := by
    intro j
    rw [real_inner_comm]
    exact hht j
  obtain ⟨ω, hωdef⟩ : ∃ ω : κ → ℝ, ∀ j, ω j = if w j then 1 else -1 := ⟨_, fun _ => rfl⟩
  have hω : ∀ j, ω j * ω j = 1 := by
    intro j
    rw [hωdef]
    cases w j <;> simp
  have hAω : ∀ i j, (A true i + A false i) / 2 - ω j * ((A false i - A true i) / 2) = A (w j) i := by
    intro i j
    rw [hωdef]
    cases w j <;> simp <;> ring
  refine ⟨U, fun i => ((A true i + A false i) / 2 / R2) • U i + ((A false i - A true i) / 2) • t,
    fun j => ω j • t, fun j => h j + (ω j * sigma j) • t, R2 + 1, hvU, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    simp only [inner_add_right, real_inner_smul_right, hvU, hvt]
    ring
  · intro j
    simp only [real_inner_smul_right, hvt]
    ring
  · intro j
    simp only [inner_add_right, real_inner_smul_right, hvh, hvt]
    ring
  · intro i j
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hUU, hUt, htU, htt]
    linear_combination hω j
  · intro i j
    have hR : (A true i + A false i) / 2 / R2 * R2 = (A true i + A false i) / 2 := by
      field_simp
    simp only [inner_sub_left, inner_sub_right, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hUU, hUt, htU, htt, hth]
    linear_combination hR - hUh j i + hAω i j + sigma j * hω j

/-- The construction, with the weights normalized: `lam i > 0`, sum one on each part. -/
theorem g2_core {ι κ : Type*} [Fintype ι] [Finite κ] {d : ℕ} (hd : Fintype.card ι = d + 1) {M : ι → κ → ℝ}
    (hM : Inj M) (pos : ι → Bool) (lam : ι → ℝ) (hlam : ∀ i, 0 < lam i)
    (hsum : ∀ b, ∑ i, (if pos i = b then lam i else 0) = 1)
    (hcard : ∀ b, (2 : ℝ) ≤ ∑ i : ι, (if pos i = b then (1 : ℝ) else 0))
    (w : κ → Bool) (A : Bool → ι → ℝ)
    (hA : ∀ j, ∑ i, (if pos i then lam i else - lam i) * (A (w j) i - M i j) = 0) : Realizable d M := by
  classical
  have hF : Module.finrank ℝ (EuclideanSpace ℝ ι) = d + 1 := by rw [finrank_euclideanSpace, hd]
  obtain ⟨ε, hε⟩ : ∃ ε : ι → EuclideanSpace ℝ ι, ∀ i j, inner ℝ (ε i) (ε j) = if i = j then (1 : ℝ) else 0 :=
    ⟨fun i => EuclideanSpace.basisFun ι ℝ i, orthonormal_iff_ite.1 (EuclideanSpace.basisFun ι ℝ).orthonormal⟩
  obtain ⟨r, hr⟩ : ∃ r : ι → ℝ, ∀ i, r i = Real.sqrt (lam i) := ⟨_, fun _ => rfl⟩
  have hrpos : ∀ i, 0 < r i := fun i => by rw [hr]; exact Real.sqrt_pos.2 (hlam i)
  have hrr : ∀ i, r i * r i = lam i := fun i => by rw [hr]; exact Real.mul_self_sqrt (hlam i).le
  obtain ⟨s, hs⟩ : ∃ s : Bool → EuclideanSpace ℝ ι, ∀ b, s b = ∑ i, (if pos i = b then r i else 0) • ε i :=
    ⟨_, fun _ => rfl⟩
  have I1 : ∀ i b, inner ℝ (ε i) (s b) = if pos i = b then r i else 0 := by
    intro i b
    rw [hs, inner_sum]
    simp only [real_inner_smul_right, hε, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have I1' : ∀ i b, inner ℝ (s b) (ε i) = if pos i = b then r i else 0 := by
    intro i b
    rw [real_inner_comm]
    exact I1 i b
  have I2 : ∀ b b', inner ℝ (s b) (s b') = if b = b' then (1 : ℝ) else 0 := by
    intro b b'
    rw [hs b, sum_inner]
    simp only [real_inner_smul_left, I1]
    by_cases hb : b = b'
    · subst hb
      rw [ite_eq_left rfl, ← hsum b]
      apply Finset.sum_congr rfl
      intro i _
      split_ifs
      · exact hrr i
      · simp
    · rw [ite_eq_right hb]
      apply Finset.sum_eq_zero
      intro i _
      by_cases h1 : pos i = b
      · have h2 : ¬ pos i = b' := by rw [h1]; exact hb
        simp [h2]
      · simp [h1]
  obtain ⟨g, hg⟩ : ∃ g : ι → EuclideanSpace ℝ ι, ∀ i, g i = (r i)⁻¹ • ε i - s (pos i) := ⟨_, fun _ => rfl⟩
  have I3 : ∀ i b, inner ℝ (g i) (s b) = 0 := by
    intro i b
    have hri := (hrpos i).ne'
    rw [hg, inner_sub_left, real_inner_smul_left, I1, I2]
    by_cases h : pos i = b
    · simp [h, hri]
    · simp [h]
  have I3' : ∀ i b, inner ℝ (s b) (g i) = 0 := by
    intro i b
    rw [real_inner_comm]
    exact I3 i b
  have I4 : ∀ i j, inner ℝ (g i) (g j)
      = (if i = j then (lam i)⁻¹ else 0) - (if pos i = pos j then 1 else 0) := by
    intro i j
    have hrj := (hrpos j).ne'
    rw [hg j, inner_sub_right, I3, real_inner_smul_right, hg i, inner_sub_left, real_inner_smul_left, hε, I1',
      sub_zero]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, ← hrr i]
      field_simp
    · rw [ite_eq_right hij, ite_eq_right hij]
      by_cases hp : pos i = pos j
      · rw [ite_eq_left hp, ite_eq_left hp.symm]
        field_simp
        ring
      · have hp' : ¬ pos j = pos i := fun h => hp h.symm
        rw [ite_eq_right hp, ite_eq_right hp']
        ring
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h2' : Real.sqrt 2 ≠ 0 := fun h => by rw [h] at h2; norm_num at h2
  have hv : s true - s false ≠ 0 := by
    intro h0
    have h : inner ℝ (s true - s false) (s true - s false) = 2 := by
      simp only [inner_sub_left, inner_sub_right, I2]
      norm_num
    rw [h0, inner_zero_left] at h
    norm_num at h
  have hgt : ∀ i, inner ℝ (g i) ((Real.sqrt 2)⁻¹ • (s true + s false)) = 0 := by
    intro i
    rw [real_inner_smul_right, inner_add_right, I3, I3]
    ring
  have htt : inner ℝ ((Real.sqrt 2)⁻¹ • (s true + s false)) ((Real.sqrt 2)⁻¹ • (s true + s false)) = 1 := by
    simp only [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right, I2]
    field_simp
    norm_num
  have hvg : ∀ i, inner ℝ (s true - s false) (g i) = 0 := by
    intro i
    rw [inner_sub_left, I3', I3']
    ring
  have hvt : inner ℝ (s true - s false) ((Real.sqrt 2)⁻¹ • (s true + s false)) = 0 := by
    simp only [real_inner_smul_right, inner_sub_left, inner_add_right, I2]
    norm_num
  obtain ⟨P, P', Q, Q', c, hP, hP', hQ, hQ', h0, h1⟩ :=
    g2_abstract pos lam hlam hsum hcard g _ _ I4 hgt htt hvg hvt M w A hA
  exact realizable_of_first_order_orth hF _ hv hM P P' Q Q' c hP hP' hQ hQ' h0 h1

/-- A matrix with `d + 1` rows, different entries and property `G2` is realizable in dimension `d`. -/
theorem realizable_of_G2 {ι κ : Type*} [Fintype ι] [Finite κ] {d : ℕ} (hd : Fintype.card ι = d + 1) {M : ι → κ → ℝ}
    (hM : Inj M) (h : G2 M) : Realizable d M := by
  obtain ⟨l, w, c, hl0, hlne, ⟨i1, i2, hi12, hi1, hi2⟩, ⟨i3, i4, hi34, hi3, hi4⟩, hcol⟩ := h
  obtain ⟨pos, hpos⟩ : ∃ pos : ι → Bool, ∀ i, pos i = decide (0 < l i) := ⟨_, fun _ => rfl⟩
  have hpt : ∀ i, pos i = true ↔ 0 < l i := by
    intro i
    rw [hpos]
    simp
  have hpf : ∀ i, pos i = false ↔ l i < 0 := by
    intro i
    rw [hpos]
    simp only [decide_eq_false_iff_not, not_lt]
    exact ⟨fun h => lt_of_le_of_ne h (hlne i), le_of_lt⟩
  -- `S` is the sum of the positive entries, and of the negative ones
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ i, (if pos i = true then l i else 0) := ⟨_, rfl⟩
  have hSpos : 0 < S := by
    rw [hS]
    refine Finset.sum_pos' (fun i _ => ?_) ⟨i1, Finset.mem_univ _, ?_⟩
    · split_ifs with h
      · exact ((hpt i).1 h).le
      · exact le_rfl
    · rw [ite_eq_left ((hpt i1).2 hi1)]
      exact hi1
  have hS' : S = ∑ i, (if pos i = false then - l i else 0) := by
    have h : ∑ i, l i = ∑ i, (if pos i = true then l i else 0) - ∑ i, (if pos i = false then - l i else 0) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      cases pos i <;> simp
    linarith
  obtain ⟨lam, hlam⟩ : ∃ lam : ι → ℝ, ∀ i, lam i = |l i| / S := ⟨_, fun _ => rfl⟩
  have hlampos : ∀ i, 0 < lam i := fun i => by
    rw [hlam]
    exact div_pos (abs_pos.2 (hlne i)) hSpos
  have hsl : ∀ i, (if pos i then lam i else - lam i) = l i / S := by
    intro i
    rw [hlam]
    cases h : pos i
    · have h' := (hpf i).1 h
      simp [abs_of_neg h']
      ring
    · have h' := (hpt i).1 h
      simp [abs_of_pos h']
  have hsum : ∀ b, ∑ i, (if pos i = b then lam i else 0) = 1 := by
    intro b
    cases b
    · have h : ∀ i, (if pos i = false then lam i else 0) = (if pos i = false then - l i else 0) / S := by
        intro i
        split_ifs with h
        · rw [hlam, abs_of_neg ((hpf i).1 h)]
        · simp
      simp_rw [h]
      rw [← Finset.sum_div, ← hS']
      exact div_self hSpos.ne'
    · have h : ∀ i, (if pos i = true then lam i else 0) = (if pos i = true then l i else 0) / S := by
        intro i
        split_ifs with h
        · rw [hlam, abs_of_pos ((hpt i).1 h)]
        · simp
      simp_rw [h]
      rw [← Finset.sum_div, ← hS]
      exact div_self hSpos.ne'
  have hcard : ∀ b, (2 : ℝ) ≤ ∑ i : ι, (if pos i = b then (1 : ℝ) else 0) := by
    classical
    intro b
    have key : ∀ (a a' : ι), a ≠ a' → pos a = b → pos a' = b →
        (2 : ℝ) ≤ ∑ i : ι, (if pos i = b then (1 : ℝ) else 0) := by
      intro a a' hne ha ha'
      calc (2 : ℝ) = ∑ i ∈ ({a, a'} : Finset ι), (if pos i = b then (1 : ℝ) else 0) := by
            rw [Finset.sum_pair hne, ite_eq_left ha, ite_eq_left ha']
            norm_num
        _ ≤ ∑ i, (if pos i = b then (1 : ℝ) else 0) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun i _ _ => by split_ifs <;> norm_num)
    cases b
    · exact key i3 i4 hi34 ((hpf _).2 hi3) ((hpf _).2 hi4)
    · exact key i1 i2 hi12 ((hpt _).2 hi1) ((hpt _).2 hi2)
  refine g2_core hd hM pos lam hlampos hsum hcard w (fun b i => if pos i = true then c b / S else 0) ?_
  intro j
  simp_rw [hsl]
  have e1 : ∑ i, l i / S * ((if pos i = true then c (w j) / S else 0) - M i j)
      = (c (w j) / S) * (∑ i, (if pos i = true then l i else 0)) / S - (∑ i, l i * M i j) / S := by
    rw [Finset.mul_sum, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> ring
  rw [e1, ← hS, hcol j]
  field_simp
  ring

end RankedDistances.Proof
