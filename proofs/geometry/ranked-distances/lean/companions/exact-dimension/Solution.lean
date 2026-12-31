-- statement: PSChallenge.target
import PS.RankedDistances.ExactDimension
import Mathlib

open Finset

namespace BDO

/-- `M` and `N` put the cells in the same order. -/
def SameOrd {ι κ : Type*} (M N : ι → κ → ℝ) : Prop := ∀ i j k l, M i j < M k l ↔ N i j < N k l

/-- All entries are different. -/
def Inj {ι κ : Type*} (M : ι → κ → ℝ) : Prop := Function.Injective fun x : ι × κ => M x.1 x.2

def tr {ι κ : Type*} (M : ι → κ → ℝ) : κ → ι → ℝ := fun j i => M i j

/-- The order of `M` is the order of the distances of two families of points in dimension `d`. -/
def Realizable {ι κ : Type*} (d : ℕ) (M : ι → κ → ℝ) : Prop :=
  ∃ (p : ι → EuclideanSpace ℝ (Fin d)) (q : κ → EuclideanSpace ℝ (Fin d)),
    ∀ i j k l, dist (p i) (q j) < dist (p k) (q l) ↔ M i j < M k l

/-- Construction F2: `l` has sum zero, no zero entry, two positive and two negative entries, and `l · (column j)` depends
only on the part `w j` of the column. No uniqueness of `l` is asked. -/
def G2 {ι κ : Type*} [Fintype ι] (M : ι → κ → ℝ) : Prop :=
  ∃ (l : ι → ℝ) (w : κ → Bool) (c : Bool → ℝ), ∑ i, l i = 0 ∧ (∀ i, l i ≠ 0) ∧
    (∃ i i', i ≠ i' ∧ 0 < l i ∧ 0 < l i') ∧ (∃ i i', i ≠ i' ∧ l i < 0 ∧ l i' < 0) ∧ ∀ j, ∑ i, l i * M i j = c (w j)

/-- Some matrix in the order of `M`, or its transpose, satisfies `G2`. -/
def Good {ι κ : Type*} [Fintype ι] [Fintype κ] (M : ι → κ → ℝ) : Prop := ∃ N, SameOrd M N ∧ (G2 N ∨ G2 (tr N))

section realizable_of_G2
open Finset














/-- First-order lemma (owner internal). -/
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

-- BEGIN G2 PART (internal). Everything above this line is realizable_of_first_order.lean, unchanged.

/-! ### The construction: `G2` gives a realization (internal)

Plan (board lead.txt, part A). `pos i` says that `l i > 0`, `lam i = |l i| / S` with `S` the sum of the positive entries.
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
      if_true]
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
    simp only [real_inner_smul_right, hε, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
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
      rw [if_pos rfl, ← hsum b]
      apply Finset.sum_congr rfl
      intro i _
      split_ifs
      · exact hrr i
      · simp
    · rw [if_neg hb]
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
      rw [if_pos rfl, if_pos rfl, if_pos rfl, if_pos rfl, ← hrr i]
      field_simp
    · rw [if_neg hij, if_neg hij]
      by_cases hp : pos i = pos j
      · rw [if_pos hp, if_pos hp.symm]
        field_simp
        ring
      · have hp' : ¬ pos j = pos i := fun h => hp h.symm
        rw [if_neg hp, if_neg hp']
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

/-- The construction (owner internal). -/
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
    · rw [if_pos ((hpt i1).2 hi1)]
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
            rw [Finset.sum_pair hne, if_pos ha, if_pos ha']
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


end realizable_of_G2

section good_four
open Finset








namespace Four

/-- Oriented area of the triangle `i j k` of the points `(x, y)`. -/
def ar {R : Type*} [CommRing R] (x y : Fin 4 → R) (i j k : Fin 4) : R :=
  (x j - x i) * (y k - y i) - (y j - y i) * (x k - x i)

/-- Two of the four signed minors are positive and two are negative. -/
def TwoTwo {R : Type*} [CommRing R] [LT R] (x y : Fin 4 → R) : Prop :=
  (0 < ar x y 1 2 3 ∧ 0 < -ar x y 0 2 3 ∧ ar x y 0 1 3 < 0 ∧ -ar x y 0 1 2 < 0) ∨
  (0 < ar x y 1 2 3 ∧ -ar x y 0 2 3 < 0 ∧ 0 < ar x y 0 1 3 ∧ -ar x y 0 1 2 < 0) ∨
  (0 < ar x y 1 2 3 ∧ -ar x y 0 2 3 < 0 ∧ ar x y 0 1 3 < 0 ∧ 0 < -ar x y 0 1 2) ∨
  (ar x y 1 2 3 < 0 ∧ 0 < -ar x y 0 2 3 ∧ 0 < ar x y 0 1 3 ∧ -ar x y 0 1 2 < 0) ∨
  (ar x y 1 2 3 < 0 ∧ 0 < -ar x y 0 2 3 ∧ ar x y 0 1 3 < 0 ∧ 0 < -ar x y 0 1 2) ∨
  (ar x y 1 2 3 < 0 ∧ -ar x y 0 2 3 < 0 ∧ 0 < ar x y 0 1 3 ∧ 0 < -ar x y 0 1 2)

instance (x y : Fin 4 → ℤ) : Decidable (TwoTwo x y) := by unfold TwoTwo; infer_instance

/-- Column pairs: `(a, b), (c, d)` disjoint, or `(a, b), (c, b)` inside a triple. -/
def Pairs (a b c d : Fin 4) : Prop :=
  (∀ j, j = a ∨ j = b ∨ j = c ∨ j = d) ∧ (c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b) ∨
  (d = b ∧ ∃ e, e ≠ a ∧ e ≠ b ∧ e ≠ c ∧ ∀ j, j = a ∨ j = b ∨ j = c ∨ j = e)

instance (a b c d : Fin 4) : Decidable (Pairs a b c d) := by unfold Pairs; infer_instance

lemma exists_weight {x y : Fin 4 → ℝ} (h : TwoTwo x y) : ∃ l : Fin 4 → ℝ,
    l = ![ar x y 1 2 3, -ar x y 0 2 3, ar x y 0 1 3, -ar x y 0 1 2] ∧ (∀ i, l i ≠ 0) ∧
    (∃ i i', i ≠ i' ∧ 0 < l i ∧ 0 < l i') ∧ (∃ i i', i ≠ i' ∧ l i < 0 ∧ l i' < 0) := by
  refine ⟨_, rfl, ?_⟩
  rcases h with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ |
    ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
  · exact ⟨fun i => by fin_cases i; exacts [h0.ne', h1.ne', h2.ne, h3.ne],
      ⟨0, 1, by decide, h0, h1⟩, ⟨2, 3, by decide, h2, h3⟩⟩
  · exact ⟨fun i => by fin_cases i; exacts [h0.ne', h1.ne, h2.ne', h3.ne],
      ⟨0, 2, by decide, h0, h2⟩, ⟨1, 3, by decide, h1, h3⟩⟩
  · exact ⟨fun i => by fin_cases i; exacts [h0.ne', h1.ne, h2.ne, h3.ne'],
      ⟨0, 3, by decide, h0, h3⟩, ⟨1, 2, by decide, h1, h2⟩⟩
  · exact ⟨fun i => by fin_cases i; exacts [h0.ne, h1.ne', h2.ne', h3.ne],
      ⟨1, 2, by decide, h1, h2⟩, ⟨0, 3, by decide, h0, h3⟩⟩
  · exact ⟨fun i => by fin_cases i; exacts [h0.ne, h1.ne', h2.ne, h3.ne'],
      ⟨1, 3, by decide, h1, h3⟩, ⟨0, 2, by decide, h0, h2⟩⟩
  · exact ⟨fun i => by fin_cases i; exacts [h0.ne, h1.ne, h2.ne', h3.ne'],
      ⟨2, 3, by decide, h2, h3⟩, ⟨0, 1, by decide, h0, h1⟩⟩

/-- A matrix whose minors have two signs of each kind satisfies `G2`. -/
theorem g2_of_twoTwo {N : Fin 4 → Fin 4 → ℝ} {a b c d : Fin 4} (hp : Pairs a b c d)
    (h : TwoTwo (fun i => N i a - N i b) (fun i => N i c - N i d)) : G2 N := by
  obtain ⟨l, hl, h0, hpos, hneg⟩ := exists_weight h
  have hs : ∑ i, l i = 0 := by subst hl; simp [Fin.sum_univ_four, ar]; ring
  have hab : ∑ i, l i * N i a = ∑ i, l i * N i b := by
    subst hl; simp [Fin.sum_univ_four, ar]; ring
  have hcd : ∑ i, l i * N i c = ∑ i, l i * N i d := by
    subst hl; simp [Fin.sum_univ_four, ar]; ring
  clear hl h
  rcases hp with ⟨hj, hca, hcb, hda, hdb⟩ | ⟨rfl, e, hea, heb, hec, hj⟩
  · refine ⟨l, fun j => decide (j = a ∨ j = b),
      fun t => if t then ∑ i, l i * N i a else ∑ i, l i * N i c, hs, h0, hpos, hneg, fun j => ?_⟩
    rcases hj j with rfl | rfl | rfl | rfl
    · simp
    · simp [hab]
    · simp [hca, hcb]
    · simp [hda, hdb, hcd]
  · refine ⟨l, fun j => decide (j ≠ e),
      fun t => if t then ∑ i, l i * N i d else ∑ i, l i * N i e, hs, h0, hpos, hneg, fun j => ?_⟩
    rcases hj j with rfl | rfl | rfl | rfl
    · simp [hea.symm, hab]
    · simp [heb.symm]
    · simp [hec.symm, hcd]
    · simp

open Filter Topology

lemma eventually_twoTwo {x y : ℝ → Fin 4 → ℝ} (hx : ∀ i, Continuous fun e => x e i)
    (hy : ∀ i, Continuous fun e => y e i) (h : TwoTwo (x 0) (y 0)) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), TwoTwo (x e) (y e) := by
  have hc : ∀ i j k, Continuous fun e => ar (x e) (y e) i j k := fun i j k => by
    unfold ar; exact (((hx j).sub (hx i)).mul ((hy k).sub (hy i))).sub
      (((hy j).sub (hy i)).mul ((hx k).sub (hx i)))
  have hp : ∀ {f : ℝ → ℝ}, Continuous f → 0 < f 0 → ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < f e :=
    fun hf h => nhdsWithin_le_nhds (hf.continuousAt.eventually (lt_mem_nhds h))
  have hn : ∀ {f : ℝ → ℝ}, Continuous f → f 0 < 0 → ∀ᶠ e in 𝓝[>] (0 : ℝ), f e < 0 :=
    fun hf h => nhdsWithin_le_nhds (hf.continuousAt.eventually (gt_mem_nhds h))
  have c0 := hc 1 2 3
  have c1 := (hc 0 2 3).neg
  have c2 := hc 0 1 3
  have c3 := (hc 0 1 2).neg
  unfold TwoTwo at h ⊢
  rcases h with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ |
    ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
  · filter_upwards [hp c0 h0, hp c1 h1, hn c2 h2, hn c3 h3] with e a b c d
    exact .inl ⟨a, b, c, d⟩
  · filter_upwards [hp c0 h0, hn c1 h1, hp c2 h2, hn c3 h3] with e a b c d
    exact .inr (.inl ⟨a, b, c, d⟩)
  · filter_upwards [hp c0 h0, hn c1 h1, hn c2 h2, hp c3 h3] with e a b c d
    exact .inr (.inr (.inl ⟨a, b, c, d⟩))
  · filter_upwards [hn c0 h0, hp c1 h1, hp c2 h2, hn c3 h3] with e a b c d
    exact .inr (.inr (.inr (.inl ⟨a, b, c, d⟩)))
  · filter_upwards [hn c0 h0, hp c1 h1, hn c2 h2, hp c3 h3] with e a b c d
    exact .inr (.inr (.inr (.inr (.inl ⟨a, b, c, d⟩))))
  · filter_upwards [hn c0 h0, hn c1 h1, hp c2 h2, hp c3 h3] with e a b c d
    exact .inr (.inr (.inr (.inr (.inr ⟨a, b, c, d⟩))))

/-- Scaling `y` by a positive number keeps the signs. -/
lemma twoTwo_smul {x y : Fin 4 → ℝ} {e : ℝ} (he : 0 < e) (h : TwoTwo x y) : TwoTwo x (fun i => e * y i) := by
  have hs : ∀ i j k, ar x (fun i => e * y i) i j k = e * ar x y i j k := fun i j k => by unfold ar; ring
  have hn : ∀ t, e * t < 0 ↔ t < 0 := fun t => by
    rw [← neg_pos, ← mul_neg, mul_pos_iff_of_pos_left he, neg_pos]
  unfold TwoTwo at h ⊢
  simp only [hs, ← mul_neg, mul_pos_iff_of_pos_left he, hn]
  exact h

/-- Type II of Lemma W. -/
theorem typeII {W N : Fin 4 → Fin 4 → ℝ} {a b c d : Fin 4} (hp : Pairs a b c d)
    (h : TwoTwo (fun i => W i a - W i b) (fun i => W i c - W i d)) :
    ∃ e : ℝ, 0 < e ∧ G2 fun i j => W i j + e * N i j := by
  have h1 := eventually_twoTwo (x := fun e i => (W i a + e * N i a) - (W i b + e * N i b))
    (y := fun e i => (W i c + e * N i c) - (W i d + e * N i d)) (fun i => by fun_prop) (fun i => by fun_prop)
    (by simpa using h)
  obtain ⟨e, he, h0⟩ := (h1.and self_mem_nhdsWithin).exists
  exact ⟨e, h0, g2_of_twoTwo hp he⟩

/-- Two equal pairs of values. -/
def Split {R : Type*} (x : Fin 4 → R) : Prop :=
  (x 0 = x 1 ∧ x 2 = x 3 ∧ x 0 ≠ x 2) ∨ (x 0 = x 2 ∧ x 1 = x 3 ∧ x 0 ≠ x 1) ∨ (x 0 = x 3 ∧ x 1 = x 2 ∧ x 0 ≠ x 1)

instance (x : Fin 4 → ℤ) : Decidable (Split x) := by unfold Split; infer_instance

lemma twoTwo_of_split {x y : Fin 4 → ℝ} (hx : Split x) (hy : Function.Injective y) : TwoTwo x y := by
  have hne : ∀ i j, i ≠ j → y j - y i ≠ 0 := fun i j h => sub_ne_zero.2 fun h' => h (hy h').symm
  unfold TwoTwo
  rcases hx with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · have e0 : ar x y 1 2 3 = (x 2 - x 0) * (y 3 - y 2) := by unfold ar; rw [← h1, ← h2]; ring
    have e1 : ar x y 0 2 3 = (x 2 - x 0) * (y 3 - y 2) := by unfold ar; rw [← h2]; ring
    have e2 : ar x y 0 1 3 = (x 2 - x 0) * (y 0 - y 1) := by unfold ar; rw [← h1, ← h2]; ring
    have e3 : ar x y 0 1 2 = (x 2 - x 0) * (y 0 - y 1) := by unfold ar; rw [← h1]; ring
    rw [e0, e1, e2, e3]
    have A := mul_ne_zero (sub_ne_zero.2 h3.symm) (hne 2 3 (by decide))
    have B := mul_ne_zero (sub_ne_zero.2 h3.symm) (hne 1 0 (by decide))
    simp only [neg_pos, neg_lt_zero]
    rcases A.lt_or_gt with A | A <;> rcases B.lt_or_gt with B | B <;> simp [A, B, A.not_gt, B.not_gt]
  · have e0 : ar x y 1 2 3 = (x 1 - x 0) * (y 1 - y 3) := by unfold ar; rw [← h1, ← h2]; ring
    have e1 : ar x y 0 2 3 = (x 1 - x 0) * (y 0 - y 2) := by unfold ar; rw [← h1, ← h2]; ring
    have e2 : ar x y 0 1 3 = (x 1 - x 0) * (y 3 - y 1) := by unfold ar; rw [← h2]; ring
    have e3 : ar x y 0 1 2 = (x 1 - x 0) * (y 2 - y 0) := by unfold ar; rw [← h1]; ring
    have A := mul_ne_zero (sub_ne_zero.2 h3.symm) (hne 3 1 (by decide))
    have B := mul_ne_zero (sub_ne_zero.2 h3.symm) (hne 2 0 (by decide))
    have e2' : ar x y 0 1 3 = -((x 1 - x 0) * (y 1 - y 3)) := by rw [e2]; ring
    have e3' : ar x y 0 1 2 = -((x 1 - x 0) * (y 0 - y 2)) := by rw [e3]; ring
    rw [e0, e1, e2', e3']
    simp only [neg_pos, neg_lt_zero, neg_neg]
    rcases A.lt_or_gt with A | A <;> rcases B.lt_or_gt with B | B <;> simp [A, B, A.not_gt, B.not_gt]
  · have e0 : ar x y 1 2 3 = (x 1 - x 0) * (y 2 - y 1) := by unfold ar; rw [← h1, ← h2]; ring
    have e1 : ar x y 0 2 3 = (x 1 - x 0) * (y 3 - y 0) := by unfold ar; rw [← h1, ← h2]; ring
    have e2 : ar x y 0 1 3 = (x 1 - x 0) * (y 3 - y 0) := by unfold ar; rw [← h1]; ring
    have e3 : ar x y 0 1 2 = (x 1 - x 0) * (y 2 - y 1) := by unfold ar; rw [← h2]; ring
    have A := mul_ne_zero (sub_ne_zero.2 h3.symm) (hne 1 2 (by decide))
    have B := mul_ne_zero (sub_ne_zero.2 h3.symm) (hne 0 3 (by decide))
    rw [e0, e1, e2, e3]
    simp only [neg_pos, neg_lt_zero]
    rcases A.lt_or_gt with A | A <;> rcases B.lt_or_gt with B | B <;> simp [A, B, A.not_gt, B.not_gt]

/-- Type I of Lemma W, for a pair of columns `c, d` on which `W` agrees. -/
theorem typeI {W N : Fin 4 → Fin 4 → ℝ} {a b c d : Fin 4} (hp : Pairs a b c d)
    (h : Split fun i => W i a - W i b) (hW : ∀ i, W i c = W i d) (hN : Function.Injective fun i => N i c - N i d) :
    ∃ e : ℝ, 0 < e ∧ G2 fun i j => W i j + e * N i j := by
  have h1 := eventually_twoTwo (x := fun e i => (W i a + e * N i a) - (W i b + e * N i b))
    (y := fun _ i => N i c - N i d) (fun i => by fun_prop) (fun i => by fun_prop)
    (by simpa using twoTwo_of_split h hN)
  obtain ⟨e, he, h0⟩ := (h1.and self_mem_nhdsWithin).exists
  refine ⟨e, h0, g2_of_twoTwo hp ?_⟩
  convert twoTwo_smul h0 he using 2 with i
  rw [hW i]; ring


/-! ### Reduction of an order to finitely many integer matrices -/

def optII : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  [(0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2), (1, 0, 2, 0), (1, 0, 3, 0), (2, 0, 3, 0), (2, 1, 3, 1)]

def optI : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  [(0, 1, 2, 3), (2, 3, 0, 1), (0, 2, 1, 3), (1, 3, 0, 2), (0, 3, 1, 2), (1, 2, 0, 3)] ++
  [(1, 0, 2, 0), (2, 0, 1, 0), (1, 0, 3, 0), (3, 0, 1, 0), (2, 0, 3, 0), (3, 0, 2, 0),
   (0, 1, 2, 1), (2, 1, 0, 1), (0, 1, 3, 1), (3, 1, 0, 1), (2, 1, 3, 1), (3, 1, 2, 1),
   (0, 2, 1, 2), (1, 2, 0, 2), (0, 2, 3, 2), (3, 2, 0, 2), (1, 2, 3, 2), (3, 2, 1, 2),
   (0, 3, 1, 3), (1, 3, 0, 3), (0, 3, 2, 3), (2, 3, 0, 3), (1, 3, 2, 3), (2, 3, 1, 3)]

def okII (W : Fin 4 → Fin 4 → ℤ) : Prop :=
  ∃ p ∈ optII, TwoTwo (fun i => W i p.1 - W i p.2.1) (fun i => W i p.2.2.1 - W i p.2.2.2)

def okI (W : Fin 4 → Fin 4 → ℤ) : Prop :=
  ∃ p ∈ optI, (∀ i, W i p.2.2.1 = W i p.2.2.2) ∧ Split fun i => W i p.1 - W i p.2.1

instance (W : Fin 4 → Fin 4 → ℤ) : Decidable (okI W) := by unfold okI; infer_instance
instance (W : Fin 4 → Fin 4 → ℤ) : Decidable (okII W) := by unfold okII; infer_instance

/-- `W` or its transpose is of type I or type II. -/
def Ok (W : Fin 4 → Fin 4 → ℤ) : Prop :=
  okI W ∨ okI (fun i j => W j i) ∨ okII W ∨ okII (fun i j => W j i)

instance (W : Fin 4 → Fin 4 → ℤ) : Decidable (Ok W) := by unfold Ok; infer_instance

lemma pairsII : ∀ p ∈ optII, Pairs p.1 p.2.1 p.2.2.1 p.2.2.2 := by decide +kernel
lemma pairsI : ∀ p ∈ optI, Pairs p.1 p.2.1 p.2.2.1 p.2.2.2 ∧ p.2.2.1 ≠ p.2.2.2 := by decide +kernel

lemma twoTwo_cast {x y : Fin 4 → ℤ} (h : TwoTwo x y) : TwoTwo (fun i => (x i : ℝ)) (fun i => (y i : ℝ)) := by
  have e : ∀ i j k, ar (fun i => (x i : ℝ)) (fun i => (y i : ℝ)) i j k = ((ar x y i j k : ℤ) : ℝ) :=
    fun i j k => by unfold ar; push_cast; ring
  unfold TwoTwo at h ⊢
  simp only [e]
  exact_mod_cast h

lemma split_cast {x : Fin 4 → ℤ} (h : Split x) : Split fun i => (x i : ℝ) := by
  unfold Split at h ⊢; beta_reduce; exact_mod_cast h

/-- The sums of two different pairs of four different powers of two are different. -/
lemma pow_pairs {a b c d : ℕ} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) : (2 : ℝ) ^ a + 2 ^ b ≠ 2 ^ c + 2 ^ d := by
  have key : ∀ {p q r s : ℕ}, p ≠ q → p < s → q < s → 2 ^ p + 2 ^ q < 2 ^ r + 2 ^ s := by
    intro p q r s hpq hp hq
    have h0 : 0 < 2 ^ r := by positivity
    have hs : 2 ^ (s - 1) * 2 = 2 ^ s := by rw [← pow_succ]; congr 1; omega
    have h1 : 2 ^ p ≤ 2 ^ (s - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ q ≤ 2 ^ (s - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hN : 2 ^ a + 2 ^ b ≠ 2 ^ c + 2 ^ d := by
    intro h
    by_cases h1 : a < d ∧ b < d
    · have := key (r := c) hab h1.1 h1.2; omega
    by_cases h2 : a < c ∧ b < c
    · have := key (r := d) hab h2.1 h2.2; omega
    by_cases h3 : c < a ∧ d < a
    · have := key (r := b) hcd h3.1 h3.2; omega
    · have := key (r := a) (s := b) hcd (by omega) (by omega); omega
  exact_mod_cast hN

/-- The rank of the cells of a `4 × 4` matrix with different entries. -/
lemma exists_rank {M : Fin 4 → Fin 4 → ℝ} (hM : Inj M) :
    ∃ r : Fin 4 × Fin 4 ≃ Fin 16, ∀ i j k l, M i j < M k l ↔ r (i, j) < r (k, l) := by
  have hc : Fintype.card (Set.range fun x : Fin 4 × Fin 4 => M x.1 x.2) = 16 := by
    rw [Set.card_range_of_injective hM]; rfl
  let o := Fintype.orderIsoFinOfCardEq _ hc
  refine ⟨(Equiv.ofInjective _ hM).trans o.symm.toEquiv, fun i j k l => ?_⟩
  change _ ↔ o.symm _ < o.symm _
  rw [o.symm.lt_iff_lt]
  rfl

/-- Lemma W: a weakly monotone integer matrix of type I or II makes the order good. -/
theorem good_of_ok {M : Fin 4 → Fin 4 → ℝ} {r : Fin 4 × Fin 4 ≃ Fin 16}
    (hr : ∀ i j k l, M i j < M k l ↔ r (i, j) < r (k, l)) {f : Fin 16 → ℤ} (hf : Monotone f)
    (h : Ok fun i j => f (r (i, j))) : Good M := by
  set N : Fin 4 → Fin 4 → ℝ := fun i j => 2 ^ (r (i, j) : ℕ) with hN
  set W : Fin 4 → Fin 4 → ℝ := fun i j => (f (r (i, j)) : ℝ) with hW
  have hord : ∀ e : ℝ, 0 < e → SameOrd M fun i j => W i j + e * N i j := by
    intro e he i j k l
    have hs : StrictMono fun v : Fin 16 => (f v : ℝ) + e * 2 ^ (v : ℕ) := by
      intro u v huv
      have h1 : (f u : ℝ) ≤ f v := by exact_mod_cast hf huv.le
      have h2 : (2 : ℝ) ^ (u : ℕ) < 2 ^ (v : ℕ) := pow_lt_pow_right₀ (by norm_num) huv
      have h3 := mul_lt_mul_of_pos_left h2 he
      simp only; linarith
    rw [hr]; exact (hs.lt_iff_lt).symm
  have hne : ∀ i j k l, (i, j) ≠ (k, l) → ((r (i, j) : Fin 16) : ℕ) ≠ r (k, l) := fun i j k l h h' =>
    h (r.injective (Fin.ext h'))
  have hinj : ∀ c d, c ≠ d → Function.Injective fun i => N i c - N i d := by
    intro c d hcd i k hik
    by_contra hik'
    refine pow_pairs (hne i c k d ?_) (hne i c i d ?_) (hne i c k c ?_) (hne k d i d ?_) (hne k d k c ?_)
      (hne i d k c ?_) (by simp only [hN] at hik; linarith) <;> simp [hcd, hik', Ne.symm hcd, Ne.symm hik']
  have hinj' : ∀ c d, c ≠ d → Function.Injective fun i => N c i - N d i := by
    intro c d hcd i k hik
    by_contra hik'
    refine pow_pairs (hne c i d k ?_) (hne c i d i ?_) (hne c i c k ?_) (hne d k d i ?_) (hne d k c k ?_)
      (hne d i c k ?_) (by simp only [hN] at hik; linarith) <;> simp [hcd, hik', Ne.symm hcd, Ne.symm hik']
  rcases h with ⟨p, hp, h1, h2⟩ | ⟨p, hp, h1, h2⟩ | ⟨p, hp, h1⟩ | ⟨p, hp, h1⟩
  · obtain ⟨e, he, hg⟩ := typeI (W := W) (N := N) (pairsI p hp).1 (by simpa [hW] using split_cast h2)
      (fun i => by simp only [hW]; exact_mod_cast h1 i) (hinj _ _ (pairsI p hp).2)
    exact ⟨_, hord e he, .inl hg⟩
  · obtain ⟨e, he, hg⟩ := typeI (W := tr W) (N := tr N) (pairsI p hp).1
      (by simpa [hW, tr] using split_cast h2)
      (fun i => by simp only [hW, tr]; exact_mod_cast h1 i) (hinj' _ _ (pairsI p hp).2)
    exact ⟨_, hord e he, .inr hg⟩
  · obtain ⟨e, he, hg⟩ := typeII (W := W) (N := N) (pairsII p hp) (by simpa [hW] using twoTwo_cast h1)
    exact ⟨_, hord e he, .inl hg⟩
  · obtain ⟨e, he, hg⟩ := typeII (W := tr W) (N := tr N) (pairsII p hp)
      (by simpa [hW, tr] using twoTwo_cast h1)
    exact ⟨_, hord e he, .inr hg⟩

/-! ### The finite check -/

/-- Two cells in one row or one column. -/
def Line (s t : Fin 4 × Fin 4) : Prop := s.1 = t.1 ∨ s.2 = t.2

instance (s t : Fin 4 × Fin 4) : Decidable (Line s t) := by unfold Line; infer_instance

def w2 (a : ℤ) (s t : Fin 4 × Fin 4) (i j : Fin 4) : ℤ := if (i, j) = s ∨ (i, j) = t then a else 0

def w3 (a : ℤ) (s t u : Fin 4 × Fin 4) (i j : Fin 4) : ℤ := if (i, j) = s ∨ (i, j) = t ∨ (i, j) = u then a else 0

/-- `a` on the first three diagonal cells, `-1` on `s, t, u`, zero elsewhere. -/
def w6 (s t u : Fin 4 × Fin 4) (i j : Fin 4) : ℤ :=
  if i = j ∧ i ≠ 3 then 1 else if (i, j) = s ∨ (i, j) = t ∨ (i, j) = u then -1 else 0

def w7 (a : ℤ) (s t u v : Fin 4 × Fin 4) (i j : Fin 4) : ℤ :=
  if i = j ∧ i ≠ 3 then a else if (i, j) = s ∨ (i, j) = t ∨ (i, j) = u ∨ (i, j) = v then -1 else 0

lemma check2 : ∀ s t, s ≠ t → Line s t → Ok (w2 1 s t) ∧ Ok (w2 (-1) s t) := by decide +kernel

lemma check3 : ∀ u : Fin 4 × Fin 4, u ≠ (0, 0) → u ≠ (1, 1) → (Line u (0, 0) ∨ Line u (1, 1)) →
    Ok (w3 1 (0, 0) (1, 1) u) ∧ Ok (w3 (-1) (0, 0) (1, 1) u) := by decide +kernel

lemma check6 : ∀ s : Fin 4 × Fin 4, ¬ (s.1 = s.2 ∧ s.1 ≠ 3) → ∀ t, ¬ (t.1 = t.2 ∧ t.1 ≠ 3) → ¬ Line s t →
    ∀ u, ¬ (u.1 = u.2 ∧ u.1 ≠ 3) → ¬ Line u s → ¬ Line u t →
    Ok (w6 s t u) ∨ ∀ v, ¬ (v.1 = v.2 ∧ v.1 ≠ 3) → v ≠ s → v ≠ t → v ≠ u →
      Ok (w7 0 s t u v) ∨ Ok (w7 1 s t u v) := by decide +kernel

/-! ### Permutations of rows and columns -/

lemma g2_perm {ι κ : Type*} [Fintype ι] {M : ι → κ → ℝ} (s : Equiv.Perm ι) (t : Equiv.Perm κ) (h : G2 M) :
    G2 fun i j => M (s i) (t j) := by
  obtain ⟨l, w, c, h0, h1, ⟨i, i', hi, hp, hp'⟩, ⟨k, k', hk, hn, hn'⟩, h2⟩ := h
  refine ⟨fun i => l (s i), fun j => w (t j), c, by rw [Equiv.sum_comp s l, h0], fun i => h1 _,
    ⟨s.symm i, s.symm i', by simpa using hi, by simpa using hp, by simpa using hp'⟩,
    ⟨s.symm k, s.symm k', by simpa using hk, by simpa using hn, by simpa using hn'⟩, fun j => ?_⟩
  rw [← h2 (t j)]
  exact Equiv.sum_comp s fun i => l i * M i (t j)

lemma good_perm {ι κ : Type*} [Fintype ι] [Fintype κ] {M : ι → κ → ℝ} (s : Equiv.Perm ι) (t : Equiv.Perm κ)
    (h : Good fun i j => M (s i) (t j)) : Good M := by
  obtain ⟨N, hN, h⟩ := h
  refine ⟨fun i j => N (s.symm i) (t.symm j), fun i j k l => ?_, ?_⟩
  · simpa using hN (s.symm i) (t.symm j) (s.symm k) (t.symm l)
  · rcases h with h | h
    · exact .inl (g2_perm s.symm t.symm h)
    · exact .inr (g2_perm (M := tr N) t.symm s.symm h)

lemma exists_perm : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
    ∃ s : Equiv.Perm (Fin 4), s 0 = a ∧ s 1 = b ∧ s 2 = c := by decide +kernel

/-! ### The base case -/

/-- The integer weights as functions of the rank. -/
def f2 (a : ℤ) (u v x : Fin 16) : ℤ := if x = u ∨ x = v then a else 0
def f3 (a : ℤ) (u v w x : Fin 16) : ℤ := if x = u ∨ x = v ∨ x = w then a else 0
def f6 (v : Fin 16) : ℤ := if v = 15 ∨ v = 14 ∨ v = 13 then 1 else if v = 0 ∨ v = 1 ∨ v = 2 then -1 else 0
def f7 (a : ℤ) (v : Fin 16) : ℤ :=
  if v = 15 ∨ v = 14 ∨ v = 13 then a else if v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 then -1 else 0

lemma exists_perm2 : ∀ a b : Fin 4, a ≠ b → ∃ s : Equiv.Perm (Fin 4), s 0 = a ∧ s 1 = b := by decide +kernel

/-- Three extreme cells `u, v, w` (all largest or all smallest), not pairwise in different lines. -/
lemma good_of_three {M : Fin 4 → Fin 4 → ℝ} {r : Fin 4 × Fin 4 ≃ Fin 16}
    (hr : ∀ i j k l, M i j < M k l ↔ r (i, j) < r (k, l)) {a : ℤ} (ha : a = 1 ∨ a = -1) {u v w : Fin 16}
    (hf : Monotone (f3 a u v w)) (huv : ¬ Line (r.symm u) (r.symm v)) (hwu : w ≠ u) (hwv : w ≠ v)
    (hw : Line (r.symm w) (r.symm u) ∨ Line (r.symm w) (r.symm v)) : Good M := by
  simp only [Line, not_or] at huv
  obtain ⟨s, s0, s1⟩ := exists_perm2 _ _ huv.1
  obtain ⟨t, h0, h1⟩ := exists_perm2 _ _ huv.2
  refine good_perm s t (good_of_ok (f := f3 a u v w) (r := (s.prodCongr t).trans r) (fun i j k l => hr _ _ _ _) hf ?_)
  set r' := (s.prodCongr t).trans r with hr'
  have hu : r'.symm u = (0, 0) := by rw [Equiv.symm_apply_eq]; simp [hr', s0, h0]
  have hv : r'.symm v = (1, 1) := by rw [Equiv.symm_apply_eq]; simp [hr', s1, h1]
  have e : (fun i j => f3 a u v w (r' (i, j))) = w3 a (0, 0) (1, 1) (r'.symm w) := by
    funext i j; simp only [w3, f3, ← hu, ← hv, Equiv.eq_symm_apply]
  have h := check3 (r'.symm w) (fun h => hwu (r'.symm.injective (h.trans hu.symm)))
    (fun h => hwv (r'.symm.injective (h.trans hv.symm))) (by rw [← hu, ← hv]; simpa [hr', Line] using hw)
  rw [e]
  rcases ha with rfl | rfl
  exacts [h.1, h.2]

/-- The case where the three largest cells are the first three diagonal cells. -/
lemma good_of_diag {M : Fin 4 → Fin 4 → ℝ} {r : Fin 4 × Fin 4 ≃ Fin 16}
    (hr : ∀ i j k l, M i j < M k l ↔ r (i, j) < r (k, l)) (h15 : r (0, 0) = 15) (h14 : r (1, 1) = 14)
    (h13 : r (2, 2) = 13) (h01 : ¬ Line (r.symm 0) (r.symm 1)) (h20 : ¬ Line (r.symm 2) (r.symm 0))
    (h21 : ¬ Line (r.symm 2) (r.symm 1)) : Good M := by
  have hdiag : ∀ c : Fin 4 × Fin 4, (c.1 = c.2 ∧ c.1 ≠ 3) ↔ (r c = 15 ∨ r c = 14 ∨ r c = 13) := by
    intro c
    rw [← h15, ← h14, ← h13, r.apply_eq_iff_eq, r.apply_eq_iff_eq, r.apply_eq_iff_eq]
    revert c; decide +kernel
  have hn : ∀ v : Fin 16, v ≠ 15 → v ≠ 14 → v ≠ 13 → ¬ ((r.symm v).1 = (r.symm v).2 ∧ (r.symm v).1 ≠ 3) := by
    intro v h1 h2 h3; rw [hdiag]; simp [h1, h2, h3]
  have hs : ∀ u v : Fin 16, u ≠ v → r.symm u ≠ r.symm v := fun u v h h' => h (r.symm.injective h')
  have e6 : w6 (r.symm 0) (r.symm 1) (r.symm 2) = fun i j => f6 (r (i, j)) := by
    funext i j
    simp only [w6, f6, Equiv.eq_symm_apply, ← hdiag]
  have e7 : ∀ a, w7 a (r.symm 0) (r.symm 1) (r.symm 2) (r.symm 3) = fun i j => f7 a (r (i, j)) := by
    intro a; funext i j
    simp only [w7, f7, Equiv.eq_symm_apply, ← hdiag]
  rcases check6 (r.symm 0) (hn 0 (by decide) (by decide) (by decide)) (r.symm 1)
    (hn 1 (by decide) (by decide) (by decide)) h01 (r.symm 2) (hn 2 (by decide) (by decide) (by decide))
    h20 h21 with h | h
  · rw [e6] at h
    exact good_of_ok (f := f6) hr (by unfold Monotone; decide +kernel) h
  · rcases h (r.symm 3) (hn 3 (by decide) (by decide) (by decide)) (hs _ _ (by decide)) (hs _ _ (by decide))
      (hs _ _ (by decide)) with h | h
    · rw [e7] at h
      exact good_of_ok (f := f7 0) hr (by unfold Monotone; decide +kernel) h
    · rw [e7] at h
      exact good_of_ok (f := f7 1) hr (by unfold Monotone; decide +kernel) h

end Four

/-- The base case `4 × 4`. -/
theorem good_four (M : Fin 4 → Fin 4 → ℝ) (hM : Inj M) : Good M := by
  open Four in
  obtain ⟨r, hr⟩ := exists_rank hM
  have hs : ∀ u v : Fin 16, u ≠ v → r.symm u ≠ r.symm v := fun u v h h' => h (r.symm.injective h')
  have e2 : ∀ a u v, w2 a (r.symm u) (r.symm v) = fun i j => f2 a u v (r (i, j)) := fun a u v => by
    funext i j; simp only [w2, f2, Equiv.eq_symm_apply]
  by_cases t1 : Line (r.symm 15) (r.symm 14)
  · have h := (check2 _ _ (hs _ _ (by decide)) t1).1
    rw [e2] at h
    exact good_of_ok (f := f2 1 15 14) hr (by unfold Monotone; decide +kernel) h
  by_cases t2 : Line (r.symm 13) (r.symm 15) ∨ Line (r.symm 13) (r.symm 14)
  · exact good_of_three hr (.inl rfl) (by unfold Monotone; decide +kernel) t1 (by decide) (by decide) t2
  by_cases b1 : Line (r.symm 0) (r.symm 1)
  · have h := (check2 _ _ (hs _ _ (by decide)) b1).2
    rw [e2] at h
    exact good_of_ok (f := f2 (-1) 0 1) hr (by unfold Monotone; decide +kernel) h
  by_cases b2 : Line (r.symm 2) (r.symm 0) ∨ Line (r.symm 2) (r.symm 1)
  · exact good_of_three hr (.inr rfl) (by unfold Monotone; decide +kernel) b1 (by decide) (by decide) b2
  simp only [Line, not_or] at t1 t2 b1 b2
  obtain ⟨s, s0, s1, s2⟩ := exists_perm _ _ _ t1.1 (Ne.symm t2.1.1) (Ne.symm t2.2.1)
  obtain ⟨t, h0, h1, h2⟩ := exists_perm _ _ _ t1.2 (Ne.symm t2.1.2) (Ne.symm t2.2.2)
  refine good_perm s t (good_of_diag (r := (s.prodCongr t).trans r) (fun i j k l => hr _ _ _ _) ?_ ?_ ?_ ?_ ?_ ?_)
  · simp [s0, h0]
  · simp [s1, h1]
  · simp [s2, h2]
  · simpa [Line] using b1
  · simpa [Line] using b2.1
  · simpa [Line] using b2.2


end good_four

section good_succ
open Finset








open Filter Topology

/-- A strictly monotone function on a finite set of reals extends to all reals. -/
lemma exists_strictMono_ext (S : Finset ℝ) (f : ℝ → ℝ) (hf : StrictMonoOn f S) :
    ∃ g : ℝ → ℝ, StrictMono g ∧ ∀ s ∈ S, g s = f s := by
  induction S using Finset.induction_on_max with
  | empty => exact ⟨id, strictMono_id, by simp⟩
  | insert m S hm ih =>
    obtain ⟨g, hg, hgS⟩ := ih (hf.mono (by simp))
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun x => x + (f m - m), fun x y h => by simpa using h, by simp⟩
    obtain ⟨m₀, h₀, hmax⟩ : ∃ m₀ ∈ S, ∀ s ∈ S, s ≤ m₀ := ⟨S.max' hne, S.max'_mem hne, fun s hs => S.le_max' s hs⟩
    have h1 : m₀ < m := hm _ h₀
    have h2 : f m₀ < f m := hf (by simp [h₀]) (by simp) h1
    have k0 : 0 < (f m - f m₀) / (m - m₀) := div_pos (by linarith) (by linarith)
    obtain ⟨k, hk⟩ : ∃ k, k = (f m - f m₀) / (m - m₀) := ⟨_, rfl⟩
    rw [← hk] at k0
    have km : k * (m - m₀) = f m - f m₀ := by rw [hk]; field_simp [show m - m₀ ≠ 0 by linarith]
    have g0 := hgS m₀ h₀
    refine ⟨fun x => if x ≤ m₀ then g x else f m₀ + k * (x - m₀), fun x y h => ?_, fun s hs => ?_⟩
    · simp only
      split_ifs with hx hy hy
      · exact hg h
      · have := hg.monotone hx
        have := mul_pos k0 (show 0 < y - m₀ by linarith)
        linarith
      · linarith
      · nlinarith
    · rcases Finset.mem_insert.1 hs with rfl | hs
      · simp only [not_le.2 h1, ite_false]; linarith
      · simp only [hmax s hs, ite_true]; exact hgS s hs

/-- Finitely many strict inequalities survive small changes. -/
lemma eventually_sameOrd {α β : Type*} [Finite α] {L : Filter β} {m : α → ℝ} (hm : Function.Injective m) {F : β → α → ℝ}
    (hF : ∀ x, Tendsto (fun b => F b x) L (𝓝 (m x))) : ∀ᶠ b in L, ∀ x y, m x < m y ↔ F b x < F b y := by
  have key : ∀ x y, m x < m y → ∀ᶠ b in L, F b x < F b y := fun x y h => (hF x).eventually_lt (hF y) h
  have : ∀ᶠ b in L, ∀ x y, m x < m y → F b x < F b y := by
    refine eventually_all.2 fun x => eventually_all.2 fun y => ?_
    by_cases h : m x < m y
    · exact (key x y h).mono fun _ hb _ => hb
    · exact .of_forall fun _ h' => absurd h' h
  refine this.mono fun b hb x y => ⟨hb x y, fun h => ?_⟩
  rcases lt_trichotomy (m x) (m y) with h1 | h1 | h1
  · exact h1
  · rw [hm h1] at h; exact absurd h (lt_irrefl _)
  · exact absurd (hb y x h1) h.not_gt

/-- The matrix with old part `N`, new row `A`, new column `B` and corner `z`. -/
def glue {n k : ℕ} (a : Fin (n + 1)) (b : Fin (k + 1)) (N : Fin n → Fin k → ℝ) (A : Fin k → ℝ) (B : Fin n → ℝ) (z : ℝ) :
    Fin (n + 1) → Fin (k + 1) → ℝ :=
  a.insertNth (α := fun _ => Fin (k + 1) → ℝ) (b.insertNth (α := fun _ => ℝ) z A)
    fun i => b.insertNth (α := fun _ => ℝ) (B i) (N i)

section glue
variable {n k : ℕ} (a : Fin (n + 1)) (b : Fin (k + 1)) (N : Fin n → Fin k → ℝ) (A : Fin k → ℝ) (B : Fin n → ℝ) (z : ℝ)
@[simp] lemma glue_ab : glue a b N A B z a b = z := by simp [glue]
@[simp] lemma glue_a (j) : glue a b N A B z a (b.succAbove j) = A j := by simp [glue]
@[simp] lemma glue_b (i) : glue a b N A B z (a.succAbove i) b = B i := by simp [glue]
@[simp] lemma glue_old (i j) : glue a b N A B z (a.succAbove i) (b.succAbove j) = N i j := by simp [glue]
end glue

/-- The cells other than the corner. -/
abbrev Rest (n k : ℕ) := (Fin n × Fin k) ⊕ Fin k ⊕ Fin n

def rest {n k : ℕ} (N : Fin n → Fin k → ℝ) (A : Fin k → ℝ) (B : Fin n → ℝ) : Rest n k → ℝ :=
  Sum.elim (fun x => N x.1 x.2) (Sum.elim A B)

/-- The order of a matrix whose corner is the smallest entry is given by the other cells. -/
lemma sameOrd_glue {n k : ℕ} (a : Fin (n + 1)) (b : Fin (k + 1)) {N N' : Fin n → Fin k → ℝ} {A A' : Fin k → ℝ}
    {B B' : Fin n → ℝ} {z z' : ℝ} (h : ∀ x y, rest N A B x < rest N A B y ↔ rest N' A' B' x < rest N' A' B' y)
    (hz : ∀ x, z < rest N A B x) (hz' : ∀ x, z' < rest N' A' B' x) :
    SameOrd (glue a b N A B z) (glue a b N' A' B' z') := by
  have cell (i : Fin (n + 1)) (j : Fin (k + 1)) :
      (glue a b N A B z i j = z ∧ glue a b N' A' B' z' i j = z') ∨
        ∃ x, glue a b N A B z i j = rest N A B x ∧ glue a b N' A' B' z' i j = rest N' A' B' x := by
    rcases Fin.eq_self_or_eq_succAbove a i with rfl | ⟨i, rfl⟩ <;>
      rcases Fin.eq_self_or_eq_succAbove b j with rfl | ⟨j, rfl⟩
    · left; simp
    · right; exact ⟨.inr (.inl j), by simp [rest]⟩
    · right; exact ⟨.inr (.inr i), by simp [rest]⟩
    · right; exact ⟨.inl (i, j), by simp [rest]⟩
  intro i j i' j'
  rcases cell i j with ⟨e1, e2⟩ | ⟨x, e1, e2⟩ <;> rcases cell i' j' with ⟨e3, e4⟩ | ⟨y, e3, e4⟩ <;> rw [e1, e2, e3, e4]
  · simp
  · simp [hz, hz']
  · simp [(hz x).not_gt, (hz' x).not_gt]
  · exact h x y

lemma SameOrd.trans {ι κ : Type*} {M N K : ι → κ → ℝ} (h : SameOrd M N) (h' : SameOrd N K) : SameOrd M K :=
  fun i j k l => (h i j k l).trans (h' i j k l)

lemma SameOrd.tr {ι κ : Type*} {M N : ι → κ → ℝ} (h : SameOrd M N) : SameOrd (tr M) (tr N) :=
  fun i j k l => h j i l k

/-- The step for the rows: `l` is given, the matrix is adjusted. -/
lemma step {n k : ℕ} (a : Fin (n + 1)) (b : Fin (k + 1)) (N : Fin n → Fin k → ℝ) (A : Fin k → ℝ) (B : Fin n → ℝ)
    (hinj : Function.Injective (rest N A B)) (h : G2 N) :
    ∃ N' A' B' z', (∀ x y, rest N A B x < rest N A B y ↔ rest N' A' B' x < rest N' A' B' y) ∧
      (∀ x, z' < rest N' A' B' x) ∧ G2 (glue a b N' A' B' z') := by
  classical
  obtain ⟨l, w, c, l0, lne, ⟨i0, i1, h01, p0, p1⟩, ⟨i2, i3, h23, p2, p3⟩, hl⟩ := h
  -- the new column can be changed a little so that the corner entry is forced to infinity
  obtain ⟨B₁, hB, hν⟩ : ∃ B₁, (∀ x y, rest N A B x < rest N A B y ↔ rest N A B₁ x < rest N A B₁ y) ∧
      c true - ∑ i, l i * B₁ i ≠ 0 := by
    by_cases hν : c true - ∑ i, l i * B i = 0
    · have T : ∀ x, Tendsto (fun d : ℝ => rest N A (fun i => B i + if i = i0 then d else 0) x) (𝓝[≠] 0)
          (𝓝 (rest N A B x)) := by
        rintro (x | x | x)
        · exact tendsto_const_nhds
        · exact tendsto_const_nhds
        · have : Continuous fun d : ℝ => B x + if x = i0 then d else 0 := by split_ifs <;> fun_prop
          have := this.tendsto 0
          simp only [ite_self, add_zero] at this
          exact this.mono_left nhdsWithin_le_nhds
      obtain ⟨d, hd, hd0⟩ := ((eventually_sameOrd hinj T).and self_mem_nhdsWithin).exists
      refine ⟨_, hd, ?_⟩
      have : ∑ i, l i * (B i + if i = i0 then d else 0) = ∑ i, l i * B i + l i0 * d := by
        simp [mul_add, Finset.sum_add_distrib]
      rw [this]
      have := mul_ne_zero p0.ne' hd0
      intro h; apply this; linarith
    · exact ⟨B, fun _ _ => Iff.rfl, hν⟩
  have hinj₁ : Function.Injective (rest N A B₁) := fun x y e => by
    by_contra hne
    rcases lt_or_gt_of_ne (hinj.ne hne) with h | h
    · exact ((hB _ _).1 h).ne e
    · exact ((hB _ _).1 h).ne' e
  obtain ⟨ν, hν'⟩ : ∃ ν, ν = c true - ∑ i, l i * B₁ i := ⟨_, rfl⟩
  rw [← hν'] at hν
  -- the data for the small number `e = -ν x`
  let e : ℝ → ℝ := fun x => -(ν * x)
  let L : ℝ → Fin n → ℝ := fun x i => l i - if i = i1 then e x else 0
  let N₁ : ℝ → Fin n → Fin k → ℝ := fun x i j => N i j - if i = i0 then e x * (A j - N i1 j) / l i0 else 0
  let z : ℝ → ℝ := fun x => (c true - ∑ i, L x i * B₁ i) / e x
  have zx (x : ℝ) : z x = -(1 - B₁ i1 * x) * x⁻¹ := by
    have : ∑ i, L x i * B₁ i = ∑ i, l i * B₁ i - e x * B₁ i1 := by simp [L, sub_mul, Finset.sum_sub_distrib]
    simp only [z, this]
    rcases eq_or_ne x 0 with rfl | hx
    · simp [e]
    · simp only [e]; field_simp; rw [hν']; ring
  have e0 : Continuous e := by fun_prop
  have T : ∀ y, Tendsto (fun x : ℝ => rest (N₁ x) A B₁ y) (𝓝[>] 0) (𝓝 (rest N A B₁ y)) := by
    rintro (⟨i, j⟩ | y | y)
    · have : Continuous fun x : ℝ => N₁ x i j := by simp only [N₁]; split_ifs <;> fun_prop
      have := this.tendsto 0
      simp only [N₁, e, mul_zero, neg_zero, zero_mul, zero_div, ite_self, sub_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
  have TL : ∀ i, Tendsto (fun x : ℝ => L x i) (𝓝[>] 0) (𝓝 (l i)) := by
    intro i
    have : Continuous fun x : ℝ => L x i := by simp only [L]; split_ifs <;> fun_prop
    have := this.tendsto 0
    simp only [L, e, mul_zero, neg_zero, ite_self, sub_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have Tz : Tendsto z (𝓝[>] 0) atBot := by
    have h1 : Tendsto (fun x : ℝ => -(1 - B₁ i1 * x)) (𝓝[>] 0) (𝓝 (-1)) := by
      have : Continuous fun x : ℝ => -(1 - B₁ i1 * x) := by fun_prop
      have := this.tendsto 0
      simp only [mul_zero, sub_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact (h1.neg_mul_atTop (by norm_num) tendsto_inv_nhdsGT_zero).congr fun x => (zx x).symm
  have Ez : ∀ᶠ x in 𝓝[>] 0, ∀ y, z x < rest (N₁ x) A B₁ y := by
    refine eventually_all.2 fun y => ?_
    filter_upwards [Tz.eventually_lt_atBot (rest N A B₁ y - 1), (T y).eventually_const_lt (show rest N A B₁ y - 1 < _ by linarith)]
      with x h1 h2 using h1.trans h2
  have Ep : ∀ᶠ x in 𝓝[>] 0, ∀ i, (0 < l i → 0 < L x i) ∧ (l i < 0 → L x i < 0) := by
    refine eventually_all.2 fun i => ?_
    rcases lt_or_gt_of_ne (lne i) with h | h
    · filter_upwards [(TL i).eventually_lt_const h] with x hx using ⟨fun h' => absurd h h'.not_gt, fun _ => hx⟩
    · filter_upwards [(TL i).eventually_const_lt h] with x hx using ⟨fun _ => hx, fun h' => absurd h h'.not_gt⟩
  obtain ⟨x, hx1, hx2, hx3, hx0⟩ := ((eventually_sameOrd hinj₁ T).and (Ez.and (Ep.and self_mem_nhdsWithin))).exists
  have hx0 : (0 : ℝ) < x := hx0
  have ex : e x ≠ 0 := by simp only [e]; exact neg_ne_zero.2 (mul_ne_zero hν hx0.ne')
  refine ⟨N₁ x, A, B₁, z x, fun y y' => (hB y y').trans (hx1 y y'), hx2,
    a.insertNth (α := fun _ => ℝ) (e x) (L x), b.insertNth (α := fun _ => Bool) true w, c, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fin.sum_univ_succAbove _ a]
    simp [L, Finset.sum_sub_distrib, l0]
  · intro i
    rcases Fin.eq_self_or_eq_succAbove a i with rfl | ⟨i, rfl⟩
    · simpa using ex
    · simp only [Fin.insertNth_apply_succAbove]
      rcases lt_or_gt_of_ne (lne i) with h | h
      · exact ((hx3 i).2 h).ne
      · exact ((hx3 i).1 h).ne'
  · exact ⟨a.succAbove i0, a.succAbove i1, by simpa using h01, by simpa using (hx3 i0).1 p0, by simpa using (hx3 i1).1 p1⟩
  · exact ⟨a.succAbove i2, a.succAbove i3, by simpa using h23, by simpa using (hx3 i2).2 p2, by simpa using (hx3 i3).2 p3⟩
  · intro j
    rw [Fin.sum_univ_succAbove _ a]
    rcases Fin.eq_self_or_eq_succAbove b j with rfl | ⟨j, rfl⟩
    · simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, glue_ab, glue_b, z]
      field_simp; ring
    · simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, glue_a, glue_old]
      have : ∀ i, L x i * N₁ x i j = l i * N i j - (if i = i1 then e x * N i1 j else 0) -
          if i = i0 then e x * (A j - N i1 j) else 0 := by
        intro i
        simp only [L, N₁]
        by_cases h1 : i = i1
        · subst h1; simp [h01.symm]; ring
        · by_cases h0 : i = i0
          · subst h0; simp [h01]; field_simp [p0.ne']
          · simp [h1, h0]
      simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hl]
      ring

/-- The step with `G2` for the rows of the old part. -/
lemma good_step {n k : ℕ} (M : Fin (n + 1) → Fin (k + 1) → ℝ) (hM : Inj M) (a : Fin (n + 1)) (b : Fin (k + 1))
    (hab : ∀ i j, M a b ≤ M i j) (N : Fin n → Fin k → ℝ) (hN : SameOrd (fun i j => M (a.succAbove i) (b.succAbove j)) N)
    (h : G2 N) : ∃ K, SameOrd M K ∧ G2 K := by
  classical
  -- extend `N` to the new row and column
  obtain ⟨g, hg, hgN⟩ : ∃ g : ℝ → ℝ, StrictMono g ∧ ∀ i j, g (M (a.succAbove i) (b.succAbove j)) = N i j := by
    let m : Fin n × Fin k → ℝ := fun x => M (a.succAbove x.1) (b.succAbove x.2)
    have mi : Function.Injective m := fun x y e => by
      have := hM (a₁ := (a.succAbove x.1, b.succAbove x.2)) (a₂ := (a.succAbove y.1, b.succAbove y.2)) e
      simpa [Prod.ext_iff] using this
    let f : ℝ → ℝ := Function.extend m (fun x => N x.1 x.2) 0
    have fm (x) : f (m x) = N x.1 x.2 := mi.extend_apply _ _ _
    obtain ⟨g, hg, h⟩ := exists_strictMono_ext (Finset.univ.image m) f (by
      intro x hx y hy hxy
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx hy
      obtain ⟨x, rfl⟩ := hx; obtain ⟨y, rfl⟩ := hy
      rw [fm, fm]; exact (hN _ _ _ _).1 hxy)
    exact ⟨g, hg, fun i j => by rw [h _ (by simp [m])]; exact fm (i, j)⟩
  have eM : M = glue a b (fun i j => M (a.succAbove i) (b.succAbove j)) (fun j => M a (b.succAbove j))
      (fun i => M (a.succAbove i) b) (M a b) := by
    ext i j
    rcases Fin.eq_self_or_eq_succAbove a i with rfl | ⟨i, rfl⟩ <;>
      rcases Fin.eq_self_or_eq_succAbove b j with rfl | ⟨j, rfl⟩ <;> simp
  let r : Rest n k → ℝ := rest (fun i j => M (a.succAbove i) (b.succAbove j)) (fun j => M a (b.succAbove j))
    (fun i => M (a.succAbove i) b)
  let pos : Rest n k → Fin (n + 1) × Fin (k + 1) :=
    Sum.elim (fun x => (a.succAbove x.1, b.succAbove x.2)) (Sum.elim (fun j => (a, b.succAbove j)) fun i => (a.succAbove i, b))
  have rp (x) : r x = M (pos x).1 (pos x).2 := by rcases x with x | x | x <;> rfl
  have posi : Function.Injective pos := by
    rintro (x | x | x) (y | y | y) h <;> simp [pos, Prod.ext_iff, Fin.succAbove_ne, (Fin.succAbove_ne _ _).symm] at h ⊢ <;> exact h
  have posn (x) : pos x ≠ (a, b) := by
    rcases x with x | x | x <;> simp [pos, Fin.succAbove_ne]
  have ri : Function.Injective r := fun x y e => posi (hM (by simpa only [rp] using e))
  have e2 (x) : rest N (fun j => g (M a (b.succAbove j))) (fun i => g (M (a.succAbove i) b)) x = g (r x) := by
    rcases x with x | x | x
    · exact (hgN _ _).symm
    · rfl
    · rfl
  obtain ⟨N', A', B', z', h1, h2, h3⟩ := step a b N (fun j => g (M a (b.succAbove j))) (fun i => g (M (a.succAbove i) b))
    (fun x y e => by rw [e2, e2] at e; exact ri (hg.injective e)) h
  refine ⟨_, ?_, h3⟩
  rw [eM]
  refine sameOrd_glue a b (fun x y => ?_) (fun x => ?_) h2
  · rw [← h1, e2, e2]; exact hg.lt_iff_lt.symm
  · change M a b < r x
    rw [rp]
    exact lt_of_le_of_ne (hab _ _) fun e => posn x (hM (a₁ := (a, b)) e).symm

theorem good_succ {n : ℕ} (ih : ∀ M : Fin n → Fin n → ℝ, Inj M → Good M) (M : Fin (n + 1) → Fin (n + 1) → ℝ)
    (hM : Inj M) : Good M := by
  obtain ⟨⟨a, b⟩, hab⟩ := Finite.exists_min fun x : Fin (n + 1) × Fin (n + 1) => M x.1 x.2
  obtain ⟨N, hN, h | h⟩ := ih (fun i j => M (a.succAbove i) (b.succAbove j)) fun x y e => by
    have := hM (a₁ := (a.succAbove x.1, b.succAbove x.2)) (a₂ := (a.succAbove y.1, b.succAbove y.2)) e
    simpa [Prod.ext_iff] using this
  · obtain ⟨K, h1, h2⟩ := good_step M hM a b (fun i j => hab (i, j)) N hN h
    exact ⟨K, h1, .inl h2⟩
  · obtain ⟨K, h1, h2⟩ := good_step (tr M) (fun x y e => by
      have := hM (a₁ := (x.2, x.1)) (a₂ := (y.2, y.1)) e
      simp only [Prod.ext_iff] at this ⊢; exact this.symm) b a (fun i j => hab (j, i)) (tr N) hN.tr h
    exact ⟨tr K, h1.tr, .inr h2⟩


end good_succ

section realizable_two
open Finset










theorem two_of_tr {ι κ : Type*} {d : ℕ} {M : ι → κ → ℝ} (hN : Realizable d (tr M)) : Realizable d M := by
  obtain ⟨p, q, hpq⟩ := hN
  refine ⟨q, p, fun i j k l => ?_⟩
  rw [dist_comm (q i), dist_comm (q k)]
  exact hpq j i l k

theorem two_of_perm {ι κ : Type*} {d : ℕ} {M : ι → κ → ℝ} (s : Equiv.Perm ι) (t : Equiv.Perm κ)
    (hN : Realizable d fun i j => M (s i) (t j)) : Realizable d M := by
  obtain ⟨p, q, hpq⟩ := hN
  refine ⟨p ∘ s.symm, q ∘ t.symm, fun i j k l => ?_⟩
  simpa using hpq (s.symm i) (t.symm j) (s.symm k) (t.symm l)

/-- Points on a line, given by real numbers. -/
theorem two_line {M : Fin 2 → Fin 2 → ℝ} (p q : Fin 2 → ℝ)
    (h : ∀ i j k l, |p i - q j| < |p k - q l| ↔ M i j < M k l) : Realizable 1 M := by
  refine ⟨fun i => WithLp.toLp 2 fun _ => p i, fun j => WithLp.toLp 2 fun _ => q j, fun i j k l => ?_⟩
  simpa [EuclideanSpace.dist_eq, Real.dist_eq, Real.sqrt_sq_eq_abs] using h i j k l

/-- The smallest cell is (0,0) and the cell (0,1) is below (1,0): three places for the cell (1,1). -/
theorem two_aux (M : Fin 2 → Fin 2 → ℝ) (hM : Inj M) (h1 : M 0 0 < M 0 1) (h2 : M 0 1 < M 1 0) (h3 : M 0 0 < M 1 1) :
    Realizable 1 M := by
  have n1 : M 1 1 ≠ M 0 1 := fun h => by simpa using hM (a₁ := (1, 1)) (a₂ := (0, 1)) h
  have n2 : M 1 1 ≠ M 1 0 := fun h => by simpa using hM (a₁ := (1, 1)) (a₂ := (1, 0)) h
  rcases lt_or_gt_of_ne n1 with a | a
  · refine two_line ![0, 3] ![0, 2] fun i j k l => ?_
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> norm_num [abs_of_pos, abs_of_neg] <;> linarith
  rcases lt_or_gt_of_ne n2 with b | b
  · refine two_line ![0, 3] ![0, 1] fun i j k l => ?_
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> norm_num [abs_of_pos, abs_of_neg] <;> linarith
  · refine two_line ![1, 3] ![1, 0] fun i j k l => ?_
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> norm_num [abs_of_pos, abs_of_neg] <;> linarith

theorem two_perm : ∀ i : Fin 2, ∃ s : Equiv.Perm (Fin 2), s 0 = i := by decide

/-- Two points and two points on a line. -/
theorem realizable_two (M : Fin 2 → Fin 2 → ℝ) (hM : Inj M) : Realizable 1 M := by
  obtain ⟨⟨i, j⟩, hmin⟩ := Finite.exists_min fun x : Fin 2 × Fin 2 => M x.1 x.2
  obtain ⟨s, rfl⟩ := two_perm i
  obtain ⟨t, rfl⟩ := two_perm j
  have lt : ∀ a b, (a, b) ≠ ((0 : Fin 2), (0 : Fin 2)) → M (s 0) (t 0) < M (s a) (t b) := by
    intro a b hab
    refine lt_of_le_of_ne (hmin (s a, t b)) fun h => hab ?_
    have := hM (a₁ := (s 0, t 0)) (a₂ := (s a, t b)) h
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at this
    rw [← this.1, ← this.2]
  have hi : Inj fun i j => M (s i) (t j) := by
    intro x y hxy
    have := hM (a₁ := (s x.1, t x.2)) (a₂ := (s y.1, t y.2)) hxy
    simpa [Prod.ext_iff] using this
  apply two_of_perm s t
  have ne : M (s 0) (t 1) ≠ M (s 1) (t 0) := fun h => by simpa using hi (a₁ := (0, 1)) (a₂ := (1, 0)) h
  rcases lt_or_gt_of_ne ne with h | h
  · exact two_aux _ hi (lt 0 1 (by simp)) h (lt 1 1 (by simp))
  · apply two_of_tr
    refine two_aux _ ?_ (lt 1 0 (by simp)) h (lt 1 1 (by simp))
    intro x y hxy
    have := hi (a₁ := (x.2, x.1)) (a₂ := (y.2, y.1)) hxy
    simp only [Prod.mk.injEq] at this
    exact Prod.ext this.2 this.1


end realizable_two

section realizable_three







namespace Three

/-- First-order lemma, proof by internal. -/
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

/-- A matrix whose order is implied by that of `M`, and injective `M`, give the same order. -/
lemma realizable_of_mono {ι κ : Type*} {d : ℕ} {M N : ι → κ → ℝ} (hM : Inj M)
    (h : ∀ i j k l, M i j < M k l → N i j < N k l) (hN : Realizable d N) : Realizable d M := by
  obtain ⟨p, q, hp⟩ := hN
  refine ⟨p, q, fun i j k l => (hp i j k l).trans ⟨fun hn => ?_, h i j k l⟩⟩
  rcases lt_trichotomy (M i j) (M k l) with g | g | g
  · exact g
  · have := @hM (i, j) (k, l) g
    simp only [Prod.mk.injEq] at this
    rw [this.1, this.2] at hn
    exact absurd hn (lt_irrefl _)
  · exact absurd hn (h _ _ _ _ g).not_gt

lemma inj_of_mono {ι κ : Type*} {M N : ι → κ → ℝ} (hM : Inj M) (h : ∀ i j k l, M i j < M k l → N i j < N k l) : Inj N := by
  intro a b hab
  by_contra ne
  rcases lt_or_gt_of_ne (hM.ne ne) with g | g
  · exact (h _ _ _ _ g).ne hab
  · exact (h _ _ _ _ g).ne hab.symm

lemma realizable_tr {ι κ : Type*} {d : ℕ} {M : ι → κ → ℝ} (h : Realizable d fun j i => M i j) : Realizable d M := by
  obtain ⟨p, q, hp⟩ := h
  exact ⟨q, p, fun i j k l => by rw [dist_comm (q i), dist_comm (q k)]; exact hp j i l k⟩

lemma realizable_perm {ι κ : Type*} {d : ℕ} {M : ι → κ → ℝ} (σ : Equiv.Perm ι) (τ : Equiv.Perm κ)
    (h : Realizable d fun i j => M (σ i) (τ j)) : Realizable d M := by
  obtain ⟨p, q, hp⟩ := h
  exact ⟨p ∘ σ.symm, q ∘ τ.symm, fun i j k l => by simpa using hp (σ.symm i) (τ.symm j) (σ.symm k) (τ.symm l)⟩

/-- Construction F3: a minor with `N 0 0 + N 1 1 = N 0 1 + N 1 0`. -/
lemma realizable_of_minor {N : Fin 3 → Fin 3 → ℝ} (hN : Inj N) (h : N 0 0 + N 1 1 = N 0 1 + N 1 0) : Realizable 2 N := by
  let A : Fin 3 → ℝ := ![N 0 0, N 1 0, 0]
  let B : Fin 3 → ℝ := ![N 0 2, N 1 2, N 2 2]
  let C : Fin 3 → ℝ := ![0, N 0 1 - N 0 0, 0]
  let D : Fin 3 → ℝ := ![N 2 0, N 2 1, 0]
  let u : Fin 3 → ℝ := ![1, 1, -1]
  refine realizable_of_first_order (E := EuclideanSpace ℝ (Fin 2)) (by simp) hN (fun i => !₂[u i, 0])
    (fun i => !₂[u i * ((A i + B i) / 2), (B i - A i) / 2]) (fun j => !₂[0, u j])
    (fun j => !₂[(D j - C j) / 2, u j * ((C j + D j) / 2)]) 2 ?_ ?_
  · intro i j
    rw [EuclideanSpace.norm_sq_eq]
    fin_cases i <;> fin_cases j <;> norm_num [u, Fin.sum_univ_two]
  · intro i j
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
    fin_cases i <;> fin_cases j <;> simp [u, A, B, C, D] <;> linarith

/-- The largest and the smallest cell of a minor are opposite. -/
lemma realizable_of_extreme {M : Fin 3 → Fin 3 → ℝ} (hM : Inj M) (h1 : M 0 1 < M 0 0) (h2 : M 1 0 < M 0 0)
    (h3 : M 1 1 < M 0 1) (h4 : M 1 1 < M 1 0) : Realizable 2 M := by
  set b := max (M 0 1) (M 1 0) with hb
  have b0 : b < M 0 0 := max_lt h1 h2
  have b1 : b < M 0 1 + M 1 0 - M 1 1 := max_lt (by linarith) (by linarith)
  let r := (M 0 1 + M 1 0 - M 1 1 - b) / (M 0 0 - b)
  have r0 : 0 < r := div_pos (by linarith) (by linarith)
  let f : ℝ → ℝ := fun x => if x ≤ b then x else b + r * (x - b)
  have f_lt : ∀ x y, x < y → f x < f y := by
    intro x y hxy
    simp only [f]
    split_ifs with g1 g2 g2
    · exact hxy
    · nlinarith [mul_pos r0 (sub_pos.2 (not_le.1 g2))]
    · linarith
    · nlinarith [mul_pos r0 (sub_pos.2 hxy)]
  have mono : ∀ i j k l, M i j < M k l → f (M i j) < f (M k l) := fun _ _ _ _ => f_lt _ _
  refine realizable_of_mono (N := fun i j => f (M i j)) hM mono (realizable_of_minor (inj_of_mono hM mono) ?_)
  have e0 : f (M 0 0) = M 0 1 + M 1 0 - M 1 1 := by
    simp only [f, ite_eq_right (not_le.2 b0), r]
    rw [div_mul_cancel₀ _ (by linarith)]; ring
  have e1 : f (M 0 1) = M 0 1 := ite_eq_left (le_max_left _ _)
  have e2 : f (M 1 0) = M 1 0 := ite_eq_left (le_max_right _ _)
  have e3 : f (M 1 1) = M 1 1 := ite_eq_left (h3.le.trans (le_max_left _ _))
  simp only [e0, e1, e2, e3]; ring

lemma realizable_of_extreme' {M : Fin 3 → Fin 3 → ℝ} (hM : Inj M) (i j k l : Fin 3) (h1 : M i l < M i j)
    (h2 : M k j < M i j) (h3 : M k l < M i l) (h4 : M k l < M k j) : Realizable 2 M := by
  have ex : ∀ i k : Fin 3, i ≠ k → ∃ σ : Equiv.Perm (Fin 3), σ 0 = i ∧ σ 1 = k := by decide
  obtain ⟨σ, s0, s1⟩ := ex i k (by rintro rfl; exact absurd h2 (lt_irrefl _))
  obtain ⟨τ, t0, t1⟩ := ex j l (by rintro rfl; exact absurd h1 (lt_irrefl _))
  refine realizable_perm σ τ (realizable_of_extreme ?_ ?_ ?_ ?_ ?_)
  · intro a b hab
    have := @hM (σ a.1, τ a.2) (σ b.1, τ b.2) hab
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at this
    exact Prod.ext this.1 this.2
  all_goals simpa [s0, s1, t0, t1]

/-- The relation between the columns of `N`, up to the common value. -/
def L (N : Fin 3 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(N 1 1 - N 1 0) * (N 2 2 - N 2 0) - (N 2 1 - N 2 0) * (N 1 2 - N 1 0),
    (N 2 1 - N 2 0) * (N 0 2 - N 0 0) - (N 0 1 - N 0 0) * (N 2 2 - N 2 0),
    (N 0 1 - N 0 0) * (N 1 2 - N 1 0) - (N 1 1 - N 1 0) * (N 0 2 - N 0 0)]

def Tri (N : Fin 3 → Fin 3 → ℝ) : Prop :=
  |L N 0| < |L N 1| + |L N 2| ∧ |L N 1| < |L N 0| + |L N 2| ∧ |L N 2| < |L N 0| + |L N 1|

/-- Construction F1: unit vectors `p i` of the plane with `∑ l i • p i = 0`, and all `q j` near zero. -/
lemma realizable_of_tri {N : Fin 3 → Fin 3 → ℝ} (hN : Inj N) (h : Tri N) : Realizable 2 N := by
  obtain ⟨h0, h1, h2⟩ := h
  have e0 : L N 0 * N 0 0 + L N 1 * N 1 0 + L N 2 * N 2 0 = L N 0 * N 0 1 + L N 1 * N 1 1 + L N 2 * N 2 1 := by simp [L]; ring
  have e1 : L N 0 * N 0 0 + L N 1 * N 1 0 + L N 2 * N 2 0 = L N 0 * N 0 2 + L N 1 * N 1 2 + L N 2 * N 2 2 := by simp [L]; ring
  generalize L N 0 = a at *
  generalize L N 1 = b at *
  generalize L N 2 = c at *
  have a0 : a ≠ 0 := by rintro rfl; simp at *; linarith
  have b0 : b ≠ 0 := by rintro rfl; simp at *; linarith
  have c0 : c ≠ 0 := by rintro rfl; simp at *; linarith
  set x := (c ^ 2 - a ^ 2 - b ^ 2) / (2 * a * b) with hx
  have ex : 2 * a * b * x = c ^ 2 - a ^ 2 - b ^ 2 := by rw [hx]; field_simp
  have x1 : 0 < 1 - x ^ 2 := by
    have her : 0 < 4 * a ^ 2 * b ^ 2 - (c ^ 2 - a ^ 2 - b ^ 2) ^ 2 := by
      have k : 4 * a ^ 2 * b ^ 2 - (c ^ 2 - a ^ 2 - b ^ 2) ^ 2 =
          (|a| + |b| + |c|) * ((|a| + |b| - |c|) * ((|a| + |c| - |b|) * (|b| + |c| - |a|))) := by
        rw [← sq_abs a, ← sq_abs b, ← sq_abs c]; ring
      rw [k]
      have := abs_pos.2 a0
      have := abs_pos.2 b0
      have := abs_pos.2 c0
      exact mul_pos (by linarith) (mul_pos (by linarith) (mul_pos (by linarith) (by linarith)))
    have ab : 0 < 4 * a ^ 2 * b ^ 2 := by positivity
    have : (1 - x ^ 2) * (4 * a ^ 2 * b ^ 2) = 4 * a ^ 2 * b ^ 2 - (c ^ 2 - a ^ 2 - b ^ 2) ^ 2 := by rw [← ex]; ring
    by_contra hn
    nlinarith [mul_nonneg (sub_nonneg.2 (not_lt.1 hn)) ab.le]
  set y := √(1 - x ^ 2) with hy
  have y2 : y ^ 2 = 1 - x ^ 2 := Real.sq_sqrt x1.le
  have y0 : y ≠ 0 := (Real.sqrt_pos.2 x1).ne'
  let p : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![!₂[1, 0], !₂[x, y], !₂[-(a + b * x) / c, -(b * y) / c]]
  let r : Fin 3 → ℝ := ![0, 0, (a * N 0 0 + b * N 1 0 + c * N 2 0) / c]
  refine realizable_of_first_order (E := EuclideanSpace ℝ (Fin 2)) (by simp) hN p (fun i => r i • p i) (fun _ => 0)
    (fun j => !₂[-N 0 j, (x * N 0 j - N 1 j) / y]) 1 ?_ ?_
  · intro i j
    rw [sub_zero, EuclideanSpace.norm_sq_eq]
    fin_cases i
    · simp [p, Fin.sum_univ_two]
    · simp [p, Fin.sum_univ_two, y2]
    · simp only [p, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      simp only [Fin.reduceFinMk, Matrix.cons_val]
      field_simp
      linear_combination b ^ 2 * y2 + ex
  · intro i j
    have key : a * N 0 0 + b * N 1 0 + c * N 2 0 = a * N 0 j + b * N 1 j + c * N 2 j := by
      fin_cases j
      · rfl
      · exact e0
      · exact e1
    rw [sub_zero]
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
    fin_cases i
    · simp [p, r]
    · simp [p, r]; field_simp; ring
    · simp only [p, r, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Fin.reduceFinMk, Matrix.cons_val]
      rw [key]
      field_simp
      linear_combination (a * N 0 j + b * N 1 j + c * N 2 j) * (b ^ 2 * y2 + ex)

/-- It is enough to have F1 for a matrix in the closure of the cone. -/
lemma realizable_of_weak {M W : Fin 3 → Fin 3 → ℝ} (hM : Inj M) (h : ∀ i j k l, M i j < M k l → W i j ≤ W k l) (t : Tri W) :
    Realizable 2 M := by
  let N : ℝ → Fin 3 → Fin 3 → ℝ := fun e i j => W i j + e * M i j
  have N0 : N 0 = W := by funext i j; simp [N]
  have c (i : Fin 3) : Continuous fun e => |L (N e) i| := by
    fin_cases i <;> simp only [L, N] <;> simp <;> fun_prop
  have ev : ∀ᶠ e in nhds (0 : ℝ), Tri (N e) := by
    rw [← N0] at t
    exact ((c 0).continuousAt.eventually_lt ((c 1).add (c 2)).continuousAt t.1).and
      (((c 1).continuousAt.eventually_lt ((c 0).add (c 2)).continuousAt t.2.1).and
        ((c 2).continuousAt.eventually_lt ((c 0).add (c 1)).continuousAt t.2.2))
  obtain ⟨e, he, e0⟩ := ((ev.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))).and self_mem_nhdsWithin).exists
  have mono : ∀ i j k l, M i j < M k l → N e i j < N e k l := fun i j k l g =>
    add_lt_add_of_le_of_lt (h i j k l g) (mul_lt_mul_of_pos_left g e0)
  exact realizable_of_mono hM mono (realizable_of_tri (inj_of_mono hM mono) he)

/-- The place of cell `c` in a table of nine hexadecimal digits. The largest cell has place `0`, and so on. Digit `9` means
that the place is not yet known. -/
def pl (t c : ℕ) : ℕ := Nat.land (Nat.shiftRight t (4 * c)) 15

/-- The cells `(i,j), (i,l), (k,j), (k,l)` of all `2 × 2` minors, the cell `(i,j)` is number `3 i + j`. -/
def quads : List (ℕ × ℕ × ℕ × ℕ) :=
  [(0, 1, 3, 4), (0, 2, 3, 5), (0, 1, 6, 7), (0, 2, 6, 8), (1, 0, 4, 3), (1, 2, 4, 5), (1, 0, 7, 6), (1, 2, 7,
    8), (2, 0, 5, 3), (2, 1, 5, 4), (2, 0, 8, 6), (2, 1, 8, 7), (3, 4, 0, 1), (3, 5, 0, 2), (3, 4, 6, 7), (3, 5,
    6, 8), (4, 3, 1, 0), (4, 5, 1, 2), (4, 3, 7, 6), (4, 5, 7, 8), (5, 3, 2, 0), (5, 4, 2, 1), (5, 3, 8, 6), (5,
    4, 8, 7), (6, 7, 0, 1), (6, 8, 0, 2), (6, 7, 3, 4), (6, 8, 3, 5), (7, 6, 1, 0), (7, 8, 1, 2), (7, 6, 4, 3),
    (7, 8, 4, 5), (8, 6, 2, 0), (8, 7, 2, 1), (8, 6, 5, 3), (8, 7, 5, 4)]

/-- The list decides that the largest and the smallest cell of a minor are opposite. -/
def leafF (R : ℕ → ℕ) : Bool := quads.any fun (x, y, y', z) =>
  Nat.blt (R x) (R y) && (Nat.blt (R x) (R y') && (Nat.blt (R y) (R z) && Nat.blt (R y') (R z)))

def l0 (w : ℕ → ℤ) : ℤ := (w 4 - w 3) * (w 8 - w 6) - (w 7 - w 6) * (w 5 - w 3)
def l1 (w : ℕ → ℤ) : ℤ := (w 7 - w 6) * (w 2 - w 0) - (w 1 - w 0) * (w 8 - w 6)
def l2 (w : ℕ → ℤ) : ℤ := (w 1 - w 0) * (w 5 - w 3) - (w 4 - w 3) * (w 2 - w 0)

def tri (w : ℕ → ℤ) : Bool :=
  Nat.blt (l0 w).natAbs ((l1 w).natAbs + (l2 w).natAbs) && (Nat.blt (l1 w).natAbs ((l0 w).natAbs + (l2 w).natAbs) &&
    Nat.blt (l2 w).natAbs ((l0 w).natAbs + (l1 w).natAbs))

/-- A matrix that is constant on the cells between two places of the list. -/
def wt (R : ℕ → ℕ) (n s : ℕ) (x : ℤ) (c : ℕ) : ℤ := cond (Nat.blt (R c) s) x 0 + cond (Nat.blt (R c) n) 1 0

def leafW (R : ℕ → ℕ) (n : ℕ) : Bool := (List.range n).any fun s => [1, 2].any fun x =>
  tri (wt R n s x) || tri fun c => wt R n s x (3 * (c % 3) + c / 3)

/-- The table with cell `c` put at place `n`. -/
def put (t n c : ℕ) : ℕ := t - (9 - n) * 16 ^ c

/-- The places `0, …, n - 1` are known. Either they decide the case, or every choice of the next cell does. -/
def check : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, n, t => leafF (pl t) || ((Nat.blt 2 n && leafW (pl t) n) || (Nat.blt n 9 &&
      (((List.range 9).any fun a => Nat.beq (pl t a) 9) && (List.range 9).all fun c => Nat.blt (pl t c) 9 || (((List.range 9).all fun a =>
        Nat.beq (pl (put t n c) a) (cond (Nat.beq a c) n (pl t a))) && check f (n + 1) (put t n c)))))

theorem check_all : check 8 1 0x999999990 = true := by decide +kernel


/-- The entry with number `c`. -/
def ent (M : Fin 3 → Fin 3 → ℝ) (c : ℕ) : ℝ := M (Fin.ofNat 3 (c / 3)) (Fin.ofNat 3 c)

/-- The table `R` is correct for `M`: a cell with a smaller place has a larger entry. -/
def Ok (M : Fin 3 → Fin 3 → ℝ) (R : ℕ → ℕ) : Prop := ∀ a < 9, ∀ b < 9, R b < R a → ent M a < ent M b

lemma ent_cell (M : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) : ent M (3 * i + j) = M i j := by
  fin_cases i <;> fin_cases j <;> rfl

lemma leafF_sound {M : Fin 3 → Fin 3 → ℝ} (hM : Inj M) {R : ℕ → ℕ} (hR : Ok M R) (h : leafF R = true) : Realizable 2 M := by
  obtain ⟨⟨x, y, y', z⟩, hq, h⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, Nat.blt_eq] at h
  have all : ∀ q ∈ quads, ∃ i j k l : Fin 3, q = (3 * i.1 + j.1, 3 * i.1 + l.1, 3 * k.1 + j.1, 3 * k.1 + l.1) := by decide +kernel
  obtain ⟨i, j, k, l, e⟩ := all _ hq
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl, rfl⟩ := e
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine realizable_of_extreme' hM i j k l ?_ ?_ ?_ ?_
  · simpa only [ent_cell] using hR _ (by omega) _ (by omega) h1
  · simpa only [ent_cell] using hR _ (by omega) _ (by omega) h2
  · simpa only [ent_cell] using hR _ (by omega) _ (by omega) h3
  · simpa only [ent_cell] using hR _ (by omega) _ (by omega) h4

lemma tri_sound {w : ℕ → ℤ} (h : tri w = true) : Tri fun i j => (w (3 * i.1 + j.1) : ℝ) := by
  simp only [tri, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨h0, h1, h2⟩ := h
  have c (x : ℤ) : |(x : ℝ)| = (x.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
  have e0 : L (fun i j => (w (3 * i.1 + j.1) : ℝ)) 0 = ((l0 w : ℤ) : ℝ) := by simp [L, l0]
  have e1 : L (fun i j => (w (3 * i.1 + j.1) : ℝ)) 1 = ((l1 w : ℤ) : ℝ) := by simp [L, l1]
  have e2 : L (fun i j => (w (3 * i.1 + j.1) : ℝ)) 2 = ((l2 w : ℤ) : ℝ) := by simp [L, l2]
  rw [Tri, e0, e1, e2, c, c, c]
  exact ⟨by exact_mod_cast h0, by exact_mod_cast h1, by exact_mod_cast h2⟩

lemma tri_sound' {w : ℕ → ℤ} (h : tri w = true) {W : Fin 3 → Fin 3 → ℝ} (e : ∀ i j, W i j = (w (3 * i.1 + j.1) : ℝ)) : Tri W := by
  have : W = fun i j => (w (3 * i.1 + j.1) : ℝ) := by funext i j; exact e i j
  rw [this]; exact tri_sound h

lemma beq_ne {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases g : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true g) h

lemma wt_mono {M : Fin 3 → Fin 3 → ℝ} {R : ℕ → ℕ} (hR : Ok M R) (n s : ℕ) {x : ℤ} (hx : 0 ≤ x) (i j k l : Fin 3)
    (h : M i j < M k l) : wt R n s x (3 * i.1 + j.1) ≤ wt R n s x (3 * k.1 + l.1) := by
  have le : R (3 * k.1 + l.1) ≤ R (3 * i.1 + j.1) := by
    by_contra hn
    have := hR _ (by omega) _ (by omega) (not_le.1 hn)
    rw [ent_cell, ent_cell] at this
    exact absurd h this.not_gt
  have one {m : ℕ} {y : ℤ} (hy : 0 ≤ y) : cond (Nat.blt (R (3 * i.1 + j.1)) m) y 0 ≤ cond (Nat.blt (R (3 * k.1 + l.1)) m) y 0 := by
    cases h1 : Nat.blt (R (3 * i.1 + j.1)) m
    · cases Nat.blt (R (3 * k.1 + l.1)) m <;> simp [hy]
    · rw [Nat.blt_eq] at h1
      have h2 : Nat.blt (R (3 * k.1 + l.1)) m = true := by rw [Nat.blt_eq]; exact le.trans_lt h1
      rw [h2]
  exact add_le_add (one hx) (one (by norm_num))

lemma leafW_sound {M : Fin 3 → Fin 3 → ℝ} (hM : Inj M) {R : ℕ → ℕ} (hR : Ok M R) {n : ℕ} (h : leafW R n = true) :
    Realizable 2 M := by
  obtain ⟨s, -, h⟩ := List.any_eq_true.1 h
  obtain ⟨x, hx, h⟩ := List.any_eq_true.1 h
  have x0 : 0 ≤ x := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega
  rcases Bool.or_eq_true _ _ ▸ h with h | h
  · refine realizable_of_weak (W := fun i j => ((wt R n s x (3 * i.1 + j.1) : ℤ) : ℝ)) hM (fun i j k l g => ?_) (tri_sound h)
    exact Int.cast_le.2 (wt_mono hR n s x0 i j k l g)
  · refine realizable_tr (realizable_of_weak (W := fun i j => ((wt R n s x (3 * j.1 + i.1) : ℤ) : ℝ)) ?_
      (fun i j k l g => Int.cast_le.2 (wt_mono hR n s x0 j i l k g)) ?_)
    · intro a b hab
      have := @hM (a.2, a.1) (b.2, b.1) hab
      simp only [Prod.mk.injEq] at this
      exact Prod.ext this.2 this.1
    · refine tri_sound' (w := fun c => wt R n s x (3 * (c % 3) + c / 3)) h fun i j => ?_
      have : 3 * ((3 * i.1 + j.1) % 3) + (3 * i.1 + j.1) / 3 = 3 * j.1 + i.1 := by omega
      simp only [this]

lemma check_sound {M : Fin 3 → Fin 3 → ℝ} (hM : Inj M) : ∀ (f n t : ℕ), Ok M (pl t) → (∀ a < 9, pl t a < n ∨ pl t a = 9) →
    check f n t = true → Realizable 2 M := by
  intro f
  induction f with
  | zero => intro n t _ _ h; simp [check] at h
  | succ f ih =>
    intro n t hR hn h
    simp only [check, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, List.any_eq_true, List.mem_range] at h
    rcases h with h | ⟨-, h⟩ | ⟨n9, hf, h⟩
    · exact leafF_sound hM hR h
    · exact leafW_sound hM hR h
    · obtain ⟨c, hc, mx⟩ := ((Finset.range 9).filter fun a => pl t a = 9).exists_max_image (ent M) (by
        obtain ⟨a, ha, h9⟩ := hf
        exact ⟨a, by simp [ha, Nat.eq_of_beq_eq_true h9]⟩)
      simp only [Finset.mem_filter, Finset.mem_range] at hc mx
      rcases h c hc.1 with h | ⟨hp', h⟩
      · omega
      have hp : ∀ a < 9, pl (put t n c) a = cond (Nat.beq a c) n (pl t a) := fun a ha => Nat.eq_of_beq_eq_true (hp' a ha)
      have ne {a b : ℕ} (ha : a < 9) (hb : b < 9) (hab : a ≠ b) : ent M a ≠ ent M b := by
        intro e
        have := @hM (Fin.ofNat 3 (a / 3), Fin.ofNat 3 a) (Fin.ofNat 3 (b / 3), Fin.ofNat 3 b) e
        simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_ofNat] at this
        omega
      have ok : Ok M (pl (put t n c)) := by
        intro a ha b hb hab
        rw [hp a ha, hp b hb] at hab
        by_cases ac : a = c
        · subst ac
          by_cases bc : b = a
          · subst bc; simp at hab
          · have e1 : Nat.beq a a = true := by simp
            have e2 : Nat.beq b a = false := beq_ne bc
            simp only [e1, e2, Bool.cond_true, Bool.cond_false] at hab
            exact hR a ha b hb (by omega)
        · have e1 : Nat.beq a c = false := beq_ne ac
          by_cases bc : b = c
          · subst bc
            have e2 : Nat.beq b b = true := by simp
            simp only [e1, e2, Bool.cond_true, Bool.cond_false] at hab
            have a9 : pl t a = 9 := by rcases hn a ha with g | g <;> omega
            exact lt_of_le_of_ne (mx a ⟨ha, a9⟩) (ne ha hb ac)
          · have e2 : Nat.beq b c = false := beq_ne bc
            simp only [e1, e2, Bool.cond_false] at hab
            exact hR a ha b hb hab
      refine ih (n + 1) _ ok ?_ h
      intro a ha
      rw [hp a ha]
      cases Nat.beq a c
      · rcases hn a ha with g | g
        · left; simp only [Bool.cond_false]; omega
        · right; simpa using g
      · left; simp

theorem realizable_three_aux (M : Fin 3 → Fin 3 → ℝ) (hM : Inj M) : Realizable 2 M := by
  obtain ⟨⟨i, j⟩, -, mx⟩ := (Finset.univ : Finset (Fin 3 × Fin 3)).exists_max_image (fun x => M x.1 x.2) Finset.univ_nonempty
  refine realizable_perm (Equiv.swap 0 i) (Equiv.swap 0 j) ?_
  have inj : Inj fun a b => M (Equiv.swap 0 i a) (Equiv.swap 0 j b) := by
    intro a b hab
    have := @hM (Equiv.swap 0 i a.1, Equiv.swap 0 j a.2) (Equiv.swap 0 i b.1, Equiv.swap 0 j b.2) hab
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at this
    exact Prod.ext this.1 this.2
  have pl0 : ∀ a < 9, pl 0x999999990 a = if a = 0 then 0 else 9 := by decide +kernel
  refine check_sound inj 8 1 0x999999990 ?_ ?_ check_all
  · intro a ha b hb hab
    rw [pl0 a ha, pl0 b hb] at hab
    have b0 : b = 0 := by by_contra g; rw [ite_eq_right g] at hab; split_ifs at hab <;> omega
    have a0 : a ≠ 0 := by rintro rfl; simp at hab
    subst b0
    refine lt_of_le_of_ne ?_ fun e => ?_
    · simpa [ent] using mx (Equiv.swap 0 i (Fin.ofNat 3 (a / 3)), Equiv.swap 0 j (Fin.ofNat 3 a)) (Finset.mem_univ _)
    · have := @inj (Fin.ofNat 3 (a / 3), Fin.ofNat 3 a) (Fin.ofNat 3 (0 / 3), Fin.ofNat 3 0) e
      simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_ofNat] at this
      omega
  · intro a ha
    rw [pl0 a ha]
    split_ifs <;> simp

end Three

/-- Three points and three points in the plane. -/
theorem realizable_three (M : Fin 3 → Fin 3 → ℝ) (hM : Inj M) : Realizable 2 M := Three.realizable_three_aux M hM


end realizable_three

lemma SameOrd.inj {ι κ : Type*} {M N : ι → κ → ℝ} (h : SameOrd M N) (hM : Inj M) : Inj N := fun x y e => by
  by_contra hne
  rcases lt_or_gt_of_ne (hM.ne hne) with h1 | h1
  · exact ((h _ _ _ _).1 h1).ne e
  · exact ((h _ _ _ _).1 h1).ne' e

lemma Inj.tr {ι κ : Type*} {M : ι → κ → ℝ} (hM : Inj M) : Inj (tr M) := fun x y e => by
  have := hM (a₁ := (x.2, x.1)) (a₂ := (y.2, y.1)) e
  simp only [Prod.ext_iff] at this ⊢; exact this.symm

lemma Realizable.of_sameOrd {ι κ : Type*} {d : ℕ} {M N : ι → κ → ℝ} (h : SameOrd M N) : Realizable d N → Realizable d M
  | ⟨p, q, hpq⟩ => ⟨p, q, fun i j k l => (hpq i j k l).trans (h i j k l).symm⟩

lemma Realizable.of_tr {ι κ : Type*} {d : ℕ} {M : ι → κ → ℝ} : Realizable d (tr M) → Realizable d M
  | ⟨p, q, hpq⟩ => ⟨q, p, fun i j k l => by rw [dist_comm (q i), dist_comm (q k)]; exact hpq j i l k⟩

theorem good_all (n : ℕ) (hn : 4 ≤ n) : ∀ M : Fin n → Fin n → ℝ, Inj M → Good M := by
  induction n, hn using Nat.le_induction with
  | base => exact good_four
  | succ n _ ih => exact good_succ ih

/-- Assembly (owner internal). -/
theorem realizable_all (d : ℕ) (hd : 1 ≤ d) (M : Fin (d + 1) → Fin (d + 1) → ℝ) (hM : Inj M) : Realizable d M := by
  obtain rfl | rfl | h : d = 1 ∨ d = 2 ∨ 4 ≤ d + 1 := by omega
  · exact realizable_two M hM
  · exact realizable_three M hM
  · obtain ⟨N, hN, h | h⟩ := good_all _ h M hM
    · exact .of_sameOrd hN (realizable_of_G2 (by simp) (hN.inj hM) h)
    · exact .of_sameOrd hN (.of_tr (realizable_of_G2 (by simp) (hN.inj hM).tr h))

/-- Every linear order is the order of the entries of a matrix. -/
lemma exists_matrix {ι κ : Type*} [Finite ι] [Finite κ] (r : ι × κ → ι × κ → Prop) [IsStrictTotalOrder (ι × κ) r] :
    ∃ M : ι → κ → ℝ, Inj M ∧ ∀ i j k l, M i j < M k l ↔ r (i, j) (k, l) := by
  classical
  have := Fintype.ofFinite (ι × κ)
  let _ := linearOrderOfSTO r
  let e := Fintype.orderIsoFinOfCardEq (ι × κ) rfl
  refine ⟨fun i j => ((e.symm (i, j) : ℕ) : ℝ), fun x y h => e.symm.injective (Fin.ext (Nat.cast_injective h)), fun i j k l => ?_⟩
  rw [Nat.cast_lt, Fin.val_fin_lt, OrderIso.lt_iff_lt]; rfl


section general_position
open Finset Filter Topology


/-- The points `y i` do not lie on one hyperplane. -/
def NoPlane {α : Type*} {d : ℕ} (y : α → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ (a : EuclideanSpace ℝ (Fin d)) (b : ℝ), (∀ i, inner ℝ a (y i) = b) → a = 0

lemma noPlane_of_det {d : ℕ} (y : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (h : (Matrix.of fun i => Fin.cons (α := fun _ => ℝ) 1 fun k => y i k).det ≠ 0) : NoPlane y := by
  intro a b hab
  have : Matrix.mulVec (Matrix.of fun i => Fin.cons (α := fun _ => ℝ) 1 fun k => y i k)
      (Fin.cons (α := fun _ => ℝ) (-b) fun k => a k) = 0 := by
    ext i
    have := hab i
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at this
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, this]
  have h2 := Matrix.eq_zero_of_mulVec_eq_zero h this
  ext k
  simpa using congrFun h2 k.succ

/-- On a line from any points to points of the moment curve, all but finitely many parameters give general position. -/
lemma eventually_general {σ : Type*} [Finite σ] {d : ℕ} (x : σ → EuclideanSpace ℝ (Fin d)) :
    ∃ y : σ → EuclideanSpace ℝ (Fin d), ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ f : Fin (d + 1) ↪ σ,
      NoPlane fun i => x (f i) + t • (y (f i) - x (f i)) := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin σ
  let v : σ → ℝ := fun s => ((e s : ℕ) : ℝ)
  have hv : Function.Injective v := fun a b h => e.injective (Fin.ext (Nat.cast_injective h))
  let y : σ → EuclideanSpace ℝ (Fin d) := fun s => WithLp.toLp 2 fun k => v s ^ (k + 1 : ℕ)
  refine ⟨y, eventually_all.2 fun f => ?_⟩
  let A : Matrix (Fin (d + 1)) (Fin (d + 1)) (Polynomial ℝ) :=
    Matrix.of fun i => Fin.cons (α := fun _ => Polynomial ℝ) 1 fun k =>
      Polynomial.C (x (f i) k) + Polynomial.X * Polynomial.C (y (f i) k - x (f i) k)
  have hA (t : ℝ) : A.det.eval t =
      (Matrix.of fun i => Fin.cons (α := fun _ => ℝ) 1 fun k => (x (f i) + t • (y (f i) - x (f i))) k).det := by
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i k
    refine Fin.cases ?_ (fun k => ?_) k <;> simp [A]
  have h0 : A.det ≠ 0 := fun h => by
    have h1 := hA 1
    rw [h, Polynomial.eval_zero] at h1
    have e2 : (Matrix.of fun i => Fin.cons (α := fun _ => ℝ) 1 fun k => (x (f i) + (1 : ℝ) • (y (f i) - x (f i))) k) =
        Matrix.vandermonde fun i => v (f i) := by
      ext i k
      refine Fin.cases ?_ (fun k => ?_) k <;> simp [Matrix.vandermonde, y]
    rw [e2] at h1
    exact Matrix.det_vandermonde_ne_zero_iff.2 (hv.comp f.injective) h1.symm
  have : ∀ᶠ t : ℝ in cofinite, A.det.eval t ≠ 0 := by
    refine (A.det.roots.toFinset.finite_toSet).subset fun t ht => ?_
    simpa [h0] using ht
  filter_upwards [nhdsNE_le_cofinite (0 : ℝ) this] with t ht
  exact noPlane_of_det _ (by rwa [← hA])

/-- Every order of distances that occurs also occurs for points in general position. -/
theorem general_position {ι κ : Type*} [Finite ι] [Finite κ] {d : ℕ} {M : ι → κ → ℝ}
    (hM : Function.Injective fun x : ι × κ => M x.1 x.2)
    (h : ∃ (p : ι → EuclideanSpace ℝ (Fin d)) (q : κ → EuclideanSpace ℝ (Fin d)),
      ∀ i j k l, dist (p i) (q j) < dist (p k) (q l) ↔ M i j < M k l) :
    ∃ (p : ι → EuclideanSpace ℝ (Fin d)) (q : κ → EuclideanSpace ℝ (Fin d)),
      (∀ i j k l, dist (p i) (q j) < dist (p k) (q l) ↔ M i j < M k l) ∧
        ∀ f : Fin (d + 1) ↪ ι ⊕ κ, NoPlane fun i => Sum.elim p q (f i) := by
  obtain ⟨p, q, h⟩ := h
  obtain ⟨y, hy⟩ := eventually_general (Sum.elim p q)
  let z : ℝ → ι ⊕ κ → EuclideanSpace ℝ (Fin d) := fun t s => Sum.elim p q s + t • (y s - Sum.elim p q s)
  have key : ∀ x x' : ι × κ, M x.1 x.2 < M x'.1 x'.2 →
      ∀ᶠ t : ℝ in 𝓝[≠] 0, dist (z t (.inl x.1)) (z t (.inr x.2)) < dist (z t (.inl x'.1)) (z t (.inr x'.2)) := by
    intro x x' hx
    have T (x : ι × κ) : Tendsto (fun t => dist (z t (.inl x.1)) (z t (.inr x.2))) (𝓝[≠] 0) (𝓝 (dist (p x.1) (q x.2))) := by
      have : Continuous fun t => dist (z t (.inl x.1)) (z t (.inr x.2)) := by simp only [z]; fun_prop
      have := this.tendsto 0
      simp only [z, zero_smul, add_zero, Sum.elim_inl, Sum.elim_inr] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact (T x).eventually_lt (T x') ((h _ _ _ _).2 hx)
  have ev : ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ x x' : ι × κ, M x.1 x.2 < M x'.1 x'.2 →
      dist (z t (.inl x.1)) (z t (.inr x.2)) < dist (z t (.inl x'.1)) (z t (.inr x'.2)) := by
    refine eventually_all.2 fun x => eventually_all.2 fun x' => ?_
    by_cases hx : M x.1 x.2 < M x'.1 x'.2
    · exact (key x x' hx).mono fun _ hb _ => hb
    · exact .of_forall fun _ h' => absurd h' hx
  obtain ⟨t, h1, h2⟩ := (ev.and hy).exists
  refine ⟨fun i => z t (.inl i), fun j => z t (.inr j), fun i j k l => ⟨fun hlt => ?_, h1 (i, j) (k, l)⟩, fun f => ?_⟩
  · rcases lt_trichotomy (M i j) (M k l) with h3 | h3 | h3
    · exact h3
    · have := hM (a₁ := (i, j)) (a₂ := (k, l)) h3
      simp only [Prod.mk.injEq] at this
      rw [this.1, this.2] at hlt; exact absurd hlt (lt_irrefl _)
    · exact absurd (h1 (k, l) (i, j) h3) hlt.not_gt
  · convert h2 f using 2 with i
    rcases f i with s | s <;> rfl


end general_position

end BDO


namespace LB

section no_cyclic
open Finset


/-- Core. No points in dimension `m ≤ n - 2`, `n = k + 2`, have, in every column `j`, the distances going up along the
cyclic order of the rows that starts at row `j`. `i + 1` is the cyclic successor in `Fin (k + 2)`. -/
theorem no_cyclic {k m : ℕ} (hm : m < k + 1) (p q : Fin (k + 2) → EuclideanSpace ℝ (Fin m))
    (h : ∀ i j : Fin (k + 2), i + 1 ≠ j → dist (p i) (q j) < dist (p (i + 1)) (q j)) : False := by
  -- Step 1: an affine relation of the points `q j`.
  obtain ⟨μ, hμ0, hμsum, hμq⟩ : ∃ μ : Fin (k + 2) → ℝ, μ ≠ 0 ∧ ∑ j, μ j = 0 ∧ ∑ j, μ j • q j = 0 := by
    let f : (Fin (k + 2) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin m) × ℝ) :=
      { toFun := fun μ => (∑ j, μ j • q j, ∑ j, μ j)
        map_add' := by
          intro a b
          simp [add_smul, Finset.sum_add_distrib]
        map_smul' := by
          intro c a
          simp [mul_smul, Finset.smul_sum, Finset.mul_sum] }
    have hlt : Module.finrank ℝ (EuclideanSpace ℝ (Fin m) × ℝ) < Module.finrank ℝ (Fin (k + 2) → ℝ) := by
      rw [Module.finrank_prod, finrank_euclideanSpace, Module.finrank_self, Module.finrank_fin_fun, Fintype.card_fin]
      omega
    obtain ⟨μ, hμker, hμ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (f.ker_ne_bot_of_finrank_lt hlt)
    have h0 : (∑ j, μ j • q j, ∑ j, μ j) = (0 : EuclideanSpace ℝ (Fin m) × ℝ) := LinearMap.mem_ker.1 hμker
    exact ⟨μ, hμ0, (Prod.ext_iff.1 h0).2, (Prod.ext_iff.1 h0).1⟩
  -- Step 2: the squared distances `D i j`; `∑ j, μ j * D i j` is the same for all rows `i`.
  obtain ⟨D, hD⟩ : ∃ D : Fin (k + 2) → Fin (k + 2) → ℝ, ∀ i j, D i j = dist (p i) (q j) ^ 2 :=
    ⟨_, fun _ _ => rfl⟩
  have hK : ∀ i, ∑ j, μ j * D i j = ∑ j, μ j * ‖q j‖ ^ 2 := by
    intro i
    have e : ∀ j, μ j * D i j = μ j * ‖p i‖ ^ 2 - 2 * inner ℝ (p i) (μ j • q j) + μ j * ‖q j‖ ^ 2 := by
      intro j
      rw [hD, dist_eq_norm, norm_sub_sq_real, real_inner_smul_right]
      ring
    simp_rw [e]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hμsum, ← Finset.mul_sum, ← inner_sum, hμq,
      inner_zero_right]
    ring
  have hrow : ∀ i, ∑ j, μ j * (D (i + 1) j - D i j) = 0 := by
    intro i
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, hK, hK, sub_self]
  -- the cyclic sum over the rows
  have hcyc : ∀ j, ∑ i, (D (i + 1) j - D i j) = 0 := by
    intro j
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    exact Equiv.sum_comp (Equiv.addRight (1 : Fin (k + 2))) fun i => D i j
  have hpos : ∀ i j, i + 1 ≠ j → 0 < D (i + 1) j - D i j := by
    intro i j hij
    rw [hD, hD]
    exact sub_pos.2 (pow_lt_pow_left₀ (h i j hij) dist_nonneg (by norm_num))
  -- Step 3: signs
  obtain ⟨sg, hsgdef⟩ : ∃ sg : Fin (k + 2) → ℝ, ∀ j, sg j = if 0 < μ j then 1 else -1 := ⟨_, fun _ => rfl⟩
  have hsg : ∀ j l, μ j * (sg l - sg j) ≤ 0 := by
    intro j l
    rw [hsgdef, hsgdef]
    split_ifs <;> nlinarith
  have hT : ∑ j, ∑ i, μ j * (sg (i + 1) - sg j) * (D (i + 1) j - D i j) = 0 := by
    calc ∑ j, ∑ i, μ j * (sg (i + 1) - sg j) * (D (i + 1) j - D i j)
        = ∑ j, (∑ i, sg (i + 1) * (μ j * (D (i + 1) j - D i j)) - μ j * sg j * ∑ i, (D (i + 1) j - D i j)) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i _
          ring
      _ = ∑ j, ∑ i, sg (i + 1) * (μ j * (D (i + 1) j - D i j)) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [hcyc j]
          ring
      _ = ∑ i, ∑ j, sg (i + 1) * (μ j * (D (i + 1) j - D i j)) := Finset.sum_comm
      _ = 0 := by
          apply Finset.sum_eq_zero
          intro i _
          rw [← Finset.mul_sum, hrow i, mul_zero]
  have hle : ∀ j i, μ j * (sg (i + 1) - sg j) * (D (i + 1) j - D i j) ≤ 0 := by
    intro j i
    by_cases hij : i + 1 = j
    · rw [hij, sub_self, mul_zero, zero_mul]
    · exact mul_nonpos_iff.2 (Or.inr ⟨hsg j (i + 1), (hpos i j hij).le⟩)
  -- a positive and a negative entry of `μ`
  obtain ⟨j0, hj0⟩ : ∃ j, 0 < μ j := by
    by_contra hcon
    simp only [not_exists, not_lt] at hcon
    have h1 := (Finset.sum_eq_zero_iff_of_nonpos fun j _ => hcon j).1 hμsum
    exact hμ0 (funext fun j => h1 j (Finset.mem_univ j))
  obtain ⟨k0, hk0⟩ : ∃ j, μ j < 0 := by
    by_contra hcon
    simp only [not_exists, not_lt] at hcon
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hcon j).1 hμsum
    exact hμ0 (funext fun j => h1 j (Finset.mem_univ j))
  have hne : k0 - 1 + 1 ≠ j0 := by
    rw [sub_add_cancel]
    rintro rfl
    linarith
  have hstrict : μ j0 * (sg (k0 - 1 + 1) - sg j0) * (D (k0 - 1 + 1) j0 - D (k0 - 1) j0) < 0 := by
    have hA := hpos (k0 - 1) j0 hne
    have h1 : sg (k0 - 1 + 1) = -1 := by
      rw [sub_add_cancel, hsgdef, if_neg (not_lt.2 hk0.le)]
    have h2 : sg j0 = 1 := by rw [hsgdef, if_pos hj0]
    rw [h1, h2]
    nlinarith [mul_pos hj0 hA]
  have hneg0 : ∑ i, μ j0 * (sg (i + 1) - sg j0) * (D (i + 1) j0 - D i j0) < 0 := by
    have h1 := Finset.sum_lt_sum (fun i _ => hle j0 i) ⟨k0 - 1, Finset.mem_univ _, hstrict⟩
    simpa using h1
  have hneg : ∑ j, ∑ i, μ j * (sg (i + 1) - sg j) * (D (i + 1) j - D i j) < 0 := by
    have h1 := Finset.sum_lt_sum (fun j _ => Finset.sum_nonpos fun i _ => hle j i)
      ⟨j0, Finset.mem_univ _, hneg0⟩
    simpa using h1
  linarith


end no_cyclic


theorem cyclic_order (k : ℕ) : ∃ r : Fin (k + 2) × Fin (k + 2) → Fin (k + 2) × Fin (k + 2) → Prop,
    IsStrictTotalOrder _ r ∧ ∀ i j : Fin (k + 2), i + 1 ≠ j → r (i, j) (i + 1, j) := by
  let key : Fin (k + 2) × Fin (k + 2) → Lex (Fin (k + 2) × Fin (k + 2)) := fun x => toLex (x.2, x.1 - x.2)
  have hkey : Function.Injective key := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    obtain ⟨rfl, h2⟩ := Prod.mk.inj (toLex.injective h)
    exact Prod.ext (sub_left_injective h2) rfl
  refine ⟨fun x y => key x < key y,
    { irrefl := fun x => lt_irrefl _
      trans := fun x y z => lt_trans
      trichotomous := fun x y h1 h2 => hkey (le_antisymm (not_lt.1 h2) (not_lt.1 h1)) }, fun i j hij => ?_⟩
  refine Prod.Lex.toLex_lt_toLex.2 (.inr ⟨rfl, ?_⟩)
  change i - j < i + 1 - j
  rw [add_sub_right_comm, Fin.lt_add_one_iff, Fin.lt_last_iff_ne_last]
  intro h
  apply hij
  have h1 : i - j + 1 = 0 := by rw [h]; exact Fin.last_add_one _
  rwa [← sub_eq_zero, add_sub_right_comm]


/-- The lower bound: for every `n ≥ 2` one strict total order on `Fin n × Fin n` is induced by no points in any dimension
`m` with `m + 1 < n`. -/
theorem lower_bound : ∀ n : ℕ, 2 ≤ n → ∃ r : Fin n × Fin n → Fin n × Fin n → Prop, IsStrictTotalOrder _ r ∧
    ∀ m : ℕ, m + 1 < n → ¬ ∃ p q : Fin n → EuclideanSpace ℝ (Fin m),
      ∀ i j k l, dist (p i) (q j) < dist (p k) (q l) ↔ r (i, j) (k, l) := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨r, hr, hcyc⟩ := cyclic_order k
  refine ⟨r, hr, ?_⟩
  rintro m hm ⟨p, q, hpq⟩
  exact no_cyclic (by omega) p q fun i j hij => (hpq i j (i + 1) j).2 (hcyc i j hij)

end LB

/-! ## The exact dimension -/

namespace ExactDimension

/-- General position, as in the statement of internal. -/
def GeneralPosition {ι : Type*} {d : ℕ} (x : ι → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ s : Finset ι, s.card = d + 1 → ¬ ∃ (a : EuclideanSpace ℝ (Fin d)) (b : ℝ), a ≠ 0 ∧ ∀ i ∈ s, inner ℝ a (x i) = b

/-- If there are at least `d + 1 ≥ 2` points, general position implies that they are different (internal). -/
theorem injective_of_generalPosition {ι : Type*} [Fintype ι] {d : ℕ} (hd : 1 ≤ d) (hc : d + 1 ≤ Fintype.card ι)
    {x : ι → EuclideanSpace ℝ (Fin d)} (h : GeneralPosition x) : Function.Injective x := by
  classical
  intro i j hij
  by_contra ne
  obtain ⟨s, hs, hsc⟩ := Finset.exists_superset_card_eq (s := {i, j}) (n := d + 1) (by rw [Finset.card_pair ne]; omega) hc
  have hi : i ∈ s := hs (by simp)
  have hj : j ∈ s := hs (by simp)
  let t : Finset (EuclideanSpace ℝ (Fin d)) := ((s.erase i).erase j).image fun k => x k - x i
  have ht : t.card < d := by
    refine Finset.card_image_le.trans_lt ?_
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm ne, hj⟩), Finset.card_erase_of_mem hi]; omega
  have hsp : Submodule.span ℝ (t : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤ := by
    intro e
    have h1 := finrank_span_finset_le_card (R := ℝ) t
    rw [Set.finrank, e, finrank_top, finrank_euclideanSpace_fin] at h1
    omega
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (mt Submodule.orthogonal_eq_bot_iff.1 hsp)
  refine h s hsc ⟨a, inner ℝ a (x i), ha0, fun k hk => ?_⟩
  by_cases hki : k = i
  · rw [hki]
  by_cases hkj : k = j
  · rw [hkj, hij]
  have := (Submodule.mem_orthogonal' _ a).1 ha (x k - x i) (Submodule.subset_span
    (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hkj, Finset.mem_erase.2 ⟨hki, hk⟩⟩))))
  rwa [inner_sub_right, sub_eq_zero] at this

/-- The main theorem (upper bound), as in the frozen target of internal. -/
theorem upper : ∀ d : ℕ, 1 ≤ d → ∀ r : Fin (d + 1) × Fin (d + 1) → Fin (d + 1) × Fin (d + 1) → Prop,
    IsStrictTotalOrder _ r → ∃ p q : Fin (d + 1) → EuclideanSpace ℝ (Fin d),
      GeneralPosition (Sum.elim p q) ∧
        ∀ i j k l, dist (p i) (q j) < dist (p k) (q l) ↔ r (i, j) (k, l) := by
  intro d hd r hr
  obtain ⟨M, hM, hMr⟩ := BDO.exists_matrix r
  obtain ⟨p, q, h, hg⟩ := BDO.general_position hM (BDO.realizable_all d hd M hM)
  refine ⟨p, q, ?_, fun i j k l => (h i j k l).trans (hMr i j k l)⟩
  rintro s hs ⟨a, b, ha, hab⟩
  let f : Fin (d + 1) ↪ Fin (d + 1) ⊕ Fin (d + 1) :=
    (s.equivFinOfCardEq hs).symm.toEmbedding.trans (Function.Embedding.subtype _)
  exact ha (hg f a b fun i => hab _ ((s.equivFinOfCardEq hs).symm i).2)

/-- No dimension below `n - 1` is enough (from the published lower bound). -/
lemma le_of_all {n m : ℕ} (hn : 2 ≤ n)
    (h : ∀ r : Fin n × Fin n → Fin n × Fin n → Prop, IsStrictTotalOrder _ r →
      ∃ p q : Fin n → EuclideanSpace ℝ (Fin m), ∀ i j k l, dist (p i) (q j) < dist (p k) (q l) ↔ r (i, j) (k, l)) :
    n - 1 ≤ m := by
  obtain ⟨r, hr, hnot⟩ := LB.lower_bound n hn
  by_contra hlt
  exact hnot m (by omega) (h r hr)

/-- An extra version, not part of the target: the least dimension is also `n - 1` if the `2 n` points must be in general
position. -/
theorem isLeast_generalPosition (n : ℕ) (hn : 2 ≤ n) :
    IsLeast {m : ℕ | ∀ r : Fin n × Fin n → Fin n × Fin n → Prop, IsStrictTotalOrder _ r →
      ∃ p q : Fin n → EuclideanSpace ℝ (Fin m), GeneralPosition (Sum.elim p q) ∧
        ∀ i j k l, dist (p i) (q j) < dist (p k) (q l) ↔ r (i, j) (k, l)} (n - 1) := by
  refine ⟨?_, fun m h => le_of_all hn fun r hr => ?_⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact fun r hr => upper (d + 1) (by omega) r hr
  · obtain ⟨p, q, -, h'⟩ := h r hr
    exact ⟨p, q, h'⟩

end ExactDimension

namespace OpenMath.PSChallenge.target

theorem solved : type_of% @_root_.PSChallenge.target := by
  intro n hn
  refine ⟨?_, fun m h => ExactDimension.le_of_all hn fun r hr => ?_⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
    intro r hr
    obtain ⟨p, q, hg, h⟩ := ExactDimension.upper (d + 1) (by omega) r hr
    exact ⟨p, q, ExactDimension.injective_of_generalPosition (by omega) (by simp) hg, h⟩
  · obtain ⟨p, q, -, h'⟩ := h r hr
    exact ⟨p, q, h'⟩

end OpenMath.PSChallenge.target
