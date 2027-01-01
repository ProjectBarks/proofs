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

public import OddDegreeKernel.Prelude

/-!
# The distinguished square class

Let `L = K(u)` have odd degree `2r+1` and let `lam : L → K` be a linear form vanishing on
`u^i` for `i < 2r` and not on `u^(2r)`. If the forms `lam (s z z')` and `lam (s u z z')` vanish
on a common `r`-dimensional subspace and the norm of `s` is a square, then `s` is a square.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace LayerPart

open Module Submodule Polynomial

namespace Distinguished

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Multiplication by `a`, as a `K`-linear map. -/
abbrev mulL (a : L) : L →ₗ[K] L := LinearMap.mulLeft K a

/-- The span of `1, u, …, u^(k-1)`. -/
def low (u : L) : ℕ → Submodule K L
  | 0 => ⊥
  | k + 1 => (K ∙ (1 : L)) ⊔ (low u k).map (mulL u)

theorem low_succ (u : L) (k : ℕ) :
    low (K := K) u (k + 1) = (K ∙ (1 : L)) ⊔ (low u k).map (mulL u) := rfl

theorem mul_mem_low {u x : L} {k : ℕ} (hx : x ∈ low (K := K) u k) :
    u * x ∈ low (K := K) u (k + 1) :=
  mem_sup_right ⟨x, hx, rfl⟩

theorem one_mem_low (u : L) (k : ℕ) : (1 : L) ∈ low (K := K) u (k + 1) :=
  mem_sup_left (mem_span_singleton_self _)

theorem low_le_succ (u : L) (k : ℕ) : low (K := K) u k ≤ low u (k + 1) := by
  induction k with
  | zero => exact bot_le
  | succ k ih => exact sup_le_sup_left (map_mono ih) _

theorem low_mono (u : L) : Monotone (low (K := K) u) := monotone_nat_of_le_succ (low_le_succ u)

theorem pow_mem_low (u : L) (k : ℕ) : u ^ k ∈ low (K := K) u (k + 1) := by
  induction k with
  | zero => simpa using one_mem_low (K := K) u 0
  | succ k ih => rw [pow_succ']; exact mul_mem_low ih

theorem low_le {u : L} {k : ℕ} {W : Submodule K L} (h : ∀ i < k, u ^ i ∈ W) :
    low u k ≤ W := by
  induction k generalizing W with
  | zero => exact bot_le
  | succ k ih =>
    refine sup_le ((span_singleton_le_iff_mem _ _).2 (by simpa using h 0 (by omega))) ?_
    rw [map_le_iff_le_comap]
    exact ih fun i hi ↦ by simpa [pow_succ'] using h (i + 1) (by omega)

theorem mem_low_succ {u x : L} {k : ℕ} (hx : x ∈ low (K := K) u (k + 1)) :
    ∃ (a : K), ∃ y ∈ low (K := K) u k, x = algebraMap K L a + u * y := by
  obtain ⟨z, hz, _, ⟨y, hy, rfl⟩, rfl⟩ := mem_sup.1 hx
  obtain ⟨a, rfl⟩ := mem_span_singleton.1 hz
  exact ⟨a, y, hy, by rw [Algebra.smul_def, mul_one]; rfl⟩

theorem finrank_low_le [FiniteDimensional K L] (u : L) (k : ℕ) :
    finrank K (low (K := K) u k) ≤ k := by
  induction k with
  | zero => exact (finrank_bot K L).le
  | succ k ih =>
    rw [low_succ]
    have h1 := finrank_add_le_finrank_add_finrank (K ∙ (1 : L)) ((low u k).map (mulL u))
    have h2 := finrank_map_le (mulL (K := K) u) (low u k)
    rw [finrank_span_singleton one_ne_zero] at h1
    omega

/-- Every element of `low (k+1)` is a multiple of `u^k` plus an element of `low k`. -/
theorem exists_top {u x : L} {k : ℕ} (hx : x ∈ low (K := K) u (k + 1)) :
    ∃ a : K, x - a • u ^ k ∈ low (K := K) u k := by
  induction k generalizing x with
  | zero =>
    obtain ⟨a, y, hy, rfl⟩ := mem_low_succ hx
    obtain rfl : y = 0 := hy
    exact ⟨a, by simp [low, Algebra.algebraMap_eq_smul_one]⟩
  | succ k ih =>
    obtain ⟨a, y, hy, rfl⟩ := mem_low_succ hx
    obtain ⟨b, hb⟩ := ih hy
    refine ⟨b, ?_⟩
    have : algebraMap K L a + u * y - b • u ^ (k + 1) =
        a • (1 : L) + u * (y - b • u ^ k) := by
      rw [mul_sub, mul_smul_comm, ← pow_succ', Algebra.algebraMap_eq_smul_one]; ring
    rw [this]
    exact add_mem (smul_mem _ _ (one_mem_low u k)) (mul_mem_low hb)

theorem finrank_map_mulL {a : L} (ha : a ≠ 0) (W : Submodule K L) :
    finrank K (W.map (mulL a)) = finrank K W :=
  (equivMapOfInjective _ (mul_right_injective₀ ha) W).finrank_eq.symm

/-- The elements `w` with `u^j w ∈ W` for all `j ≤ i`. -/
def desc (u : L) (W : Submodule K L) : ℕ → Submodule K L
  | 0 => W
  | i + 1 => desc u W i ⊓ (desc u W i).comap (mulL u)

theorem desc_succ (u : L) (W : Submodule K L) (i : ℕ) :
    desc u W (i + 1) = desc u W i ⊓ (desc u W i).comap (mulL u) := rfl

theorem pow_mul_mem_of_desc {u w : L} {W : Submodule K L} {i j : ℕ}
    (hw : w ∈ desc u W i) (hj : j ≤ i) : u ^ j * w ∈ W := by
  induction i generalizing j w with
  | zero => obtain rfl : j = 0 := by omega
            simpa [desc] using hw
  | succ i ih =>
    rw [desc_succ] at hw
    cases j with
    | zero => exact ih hw.1 (Nat.zero_le _)
    | succ j =>
      have := ih (w := u * w) hw.2 (j := j) (by omega)
      rwa [pow_succ, mul_assoc]

section Gen

variable [FiniteDimensional K L] {u : L} (hu : low (K := K) u (finrank K L) = ⊤)
include hu

omit [FiniteDimensional K L] in
theorem pow_mul_mem_of_stable {W : Submodule K L} (hW : ∀ w ∈ W, u * w ∈ W) {w : L}
    (hw : w ∈ W) (x : L) : x * w ∈ W := by
  have : low (K := K) u (finrank K L) ≤ W.comap (LinearMap.mulRight K w) := by
    refine low_le fun i _ ↦ ?_
    change u ^ i * w ∈ W
    induction i with
    | zero => simpa using hw
    | succ i ih => rw [pow_succ', mul_assoc]; exact hW _ (ih (by omega))
  exact this (hu ▸ mem_top)

omit [FiniteDimensional K L] in
theorem eq_top_of_stable {W : Submodule K L} (hW : ∀ w ∈ W, u * w ∈ W) (hne : W ≠ ⊥) :
    W = ⊤ := by
  obtain ⟨w, hw, hw0⟩ := exists_mem_ne_zero_of_ne_bot hne
  refine eq_top_iff.2 fun x _ ↦ ?_
  simpa [hw0] using pow_mul_mem_of_stable hu hW hw (x / w)

theorem pow_not_mem_low {k : ℕ} (hk : k < finrank K L) : u ^ k ∉ low (K := K) u k := by
  intro h
  have hst : ∀ w ∈ low (K := K) u k, u * w ∈ low (K := K) u k := by
    have : low (K := K) u k ≤ (low (K := K) u k).comap (mulL u) := by
      refine low_le fun i hi ↦ ?_
      change u * u ^ i ∈ low (K := K) u k
      rw [← pow_succ']
      rcases Nat.lt_or_ge (i + 1) k with h' | h'
      · exact low_mono u h' (pow_mem_low u _)
      · obtain rfl : k = i + 1 := by omega
        exact h
    exact fun w hw ↦ this hw
  have hne : low (K := K) u k ≠ ⊥ := by
    intro h0
    cases k with
    | succ k =>
      have := one_mem_low (K := K) u k
      rw [h0, mem_bot] at this
      exact one_ne_zero this
    | zero =>
      rw [h0, mem_bot, pow_zero] at h
      exact one_ne_zero h
  have := finrank_low_le (K := K) u k
  rw [eq_top_of_stable hu hst hne, finrank_top] at this
  omega

theorem mem_low_of_mul_mem {x : L} {k : ℕ} (hk : k + 1 < finrank K L)
    (hx : x ∈ low (K := K) u (k + 1)) (hux : u * x ∈ low (K := K) u (k + 1)) :
    x ∈ low (K := K) u k := by
  obtain ⟨a, ha⟩ := exists_top hx
  by_cases ha0 : a = 0
  · simpa [ha0] using ha
  exfalso
  have h1 := sub_mem hux (mul_mem_low ha)
  rw [← mul_sub, sub_sub_cancel, mul_smul_comm, ← pow_succ'] at h1
  exact pow_not_mem_low hu hk ((smul_mem_iff _ ha0).1 h1)

end Gen

/-- The bilinear form `(x, y) ↦ lam (x y)`. -/
def form (lam : L →ₗ[K] K) : LinearMap.BilinForm K L :=
  (LinearMap.mul K L).compr₂ lam

@[simp] theorem form_apply (lam : L →ₗ[K] K) (x y : L) : form lam x y = lam (x * y) := rfl

theorem form_nondegenerate {lam : L →ₗ[K] K} {x₀ : L} (h : lam x₀ ≠ 0) :
    (form lam).Nondegenerate := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · by_contra h0
    exact h (by simpa [mul_div_cancel₀ _ h0] using hx (x₀ / x))
  · by_contra h0
    exact h (by simpa [h0] using hx (x₀ / x))

theorem finrank_add_le [FiniteDimensional K L] {lam : L →ₗ[K] K} {x₀ : L} (h : lam x₀ ≠ 0)
    {A B : Submodule K L} (hAB : ∀ a ∈ A, ∀ b ∈ B, lam (a * b) = 0) :
    finrank K A + finrank K B ≤ finrank K L := by
  have h1 := LinearMap.BilinForm.finrank_orthogonal (form_nondegenerate h) A
  have h2 : finrank K B ≤ finrank K ((form lam).orthogonal A) :=
    finrank_mono fun b hb ↦ fun a ha ↦ hAB a ha b hb
  have h3 := finrank_le A
  omega

theorem finrank_desc_succ [FiniteDimensional K L] {u : L} (hu0 : u ≠ 0) (W : Submodule K L)
    (i : ℕ) :
    finrank K (desc u W i ⊔ (desc u W i).map (mulL u) : Submodule K L) +
      finrank K (desc u W (i + 1)) = 2 * finrank K (desc u W i) := by
  have h := finrank_sup_add_finrank_inf_eq (desc u W i) ((desc u W i).map (mulL u))
  have e : (desc u W (i + 1)).map (mulL u) = desc u W i ⊓ (desc u W i).map (mulL u) := by
    ext x
    constructor
    · rintro ⟨w, ⟨hw, hw'⟩, rfl⟩
      exact ⟨hw', w, hw, rfl⟩
    · rintro ⟨hx, w, hw, rfl⟩
      exact ⟨w, ⟨hw, hx⟩, rfl⟩
  rw [finrank_map_mulL hu0, ← e, finrank_map_mulL hu0] at h
  omega

end Distinguished

open Distinguished

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

/-- `u` generates `L` over `K` when its minimal polynomial has full degree. -/
theorem Distinguished.low_eq_top {u : L} (hu : (minpoly K u).natDegree = finrank K L) :
    low (K := K) u (finrank K L) = ⊤ := by
  refine eq_top_of_finrank_eq (le_antisymm (finrank_le _) ?_)
  have hli : LinearIndependent K fun i : Fin (finrank K L) ↦ u ^ (i : ℕ) := by
    rw [← hu]; exact linearIndependent_pow u
  have := finrank_span_eq_card hli
  rw [Fintype.card_fin] at this
  refine this.ge.trans (finrank_mono (span_le.2 ?_))
  rintro _ ⟨i, rfl⟩
  exact low_mono u i.2 (pow_mem_low u i)

/-- Core of the argument: if `lam (s z z')` and `lam (s u z z')` vanish on an `r`-dimensional
subspace, then `s y²` lies in `K` for some `y ≠ 0`. -/
theorem exists_mul_sq_mem_range {r : ℕ} (hr : 1 ≤ r) (hn : finrank K L = 2 * r + 1)
    {u : L} (hu : (minpoly K u).natDegree = finrank K L) (lam : L →ₗ[K] K)
    (hlow : ∀ i < 2 * r, lam (u ^ i) = 0) (htop : lam (u ^ (2 * r)) ≠ 0)
    {s : L} (hs : s ≠ 0) (W : Submodule K L) (hW : finrank K W = r)
    (h0 : ∀ w ∈ W, ∀ w' ∈ W, lam (s * w * w') = 0)
    (h1 : ∀ w ∈ W, ∀ w' ∈ W, lam (s * u * w * w') = 0) :
    ∃ y : L, y ≠ 0 ∧ s * y ^ 2 ∈ Set.range (algebraMap K L) := by
  have hgen := low_eq_top hu
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact htop (by rw [zero_pow (by omega), map_zero])
  have hgrow : ∀ V : Submodule K L, 0 < finrank K V → finrank K V < finrank K L →
      finrank K V < finrank K (V ⊔ V.map (mulL u) : Submodule K L) := by
    intro V hV hV'
    refine finrank_lt_finrank_of_lt (lt_of_le_of_ne le_sup_left fun e ↦ ?_)
    have hne : V ≠ ⊥ := by rintro rfl; simp at hV
    have := eq_top_of_stable hgen (W := V) (fun w hw ↦ by
      rw [e]; exact mem_sup_right ⟨w, hw, rfl⟩) hne
    rw [this, finrank_top] at hV'
    exact lt_irrefl _ hV'
  -- first step
  have hfirst : finrank K (desc u W 1) + 1 = r := by
    have hd := finrank_desc_succ hu0 W 0
    change finrank K (W ⊔ W.map (mulL u) : Submodule K L) + finrank K (desc u W 1) =
      2 * finrank K W at hd
    have hg := hgrow W (by omega) (by omega)
    have hle := finrank_add_le htop (A := W.map (mulL s)) (B := W ⊔ W.map (mulL u)) (by
      rintro _ ⟨w, hw, rfl⟩ b hb
      have : W ⊔ W.map (mulL u) ≤ (LinearMap.ker lam).comap (mulL (s * w)) := by
        refine sup_le (fun w' hw' ↦ h0 w hw w' hw') ?_
        rintro _ ⟨w', hw', rfl⟩
        change lam (s * w * (u * w')) = 0
        rw [← h1 w hw w' hw']; ring_nf
      exact this hb)
    rw [finrank_map_mulL hs] at hle
    omega
  have hdesc : ∀ i, i + 1 ≤ r →
      finrank K (desc u W i) + i = r ∧ finrank K (desc u W (i + 1)) + (i + 1) = r := by
    intro i
    induction i with
    | zero => intro _; exact ⟨hW, hfirst⟩
    | succ i ih =>
      intro hi
      obtain ⟨hp, hd⟩ := ih (by omega)
      refine ⟨hd, ?_⟩
      have hsum := finrank_desc_succ hu0 W (i + 1)
      have hg := hgrow (desc u W (i + 1)) (by omega) (by omega)
      have hle : finrank K (desc u W (i + 1) ⊔ (desc u W (i + 1)).map (mulL u) :
          Submodule K L) ≤ finrank K (desc u W i) :=
        finrank_mono (sup_le inf_le_left (map_le_iff_le_comap.2 inf_le_right))
      omega
  have hone : finrank K (desc u W (r - 1)) = 1 := by
    rcases Nat.eq_or_lt_of_le hr with rfl | hr2
    · exact hW
    · have := (hdesc (r - 2) (by omega)).2
      rw [show r - 2 + 1 = r - 1 by omega] at this
      omega
  obtain ⟨y, hy, hy0⟩ := exists_mem_ne_zero_of_ne_bot (p := desc u W (r - 1)) (by
    intro h; rw [h, finrank_bot] at hone; omega)
  refine ⟨y, hy0, ?_⟩
  have hyW : ∀ j < r, u ^ j * y ∈ W := fun j hj ↦ pow_mul_mem_of_desc hy (by omega)
  set c := s * y ^ 2 with hc
  have hvan : ∀ j < 2 * r, lam (c * u ^ j) = 0 := by
    intro j hj
    by_cases hjr : j < r
    · have := h0 _ (hyW 0 (by omega)) _ (hyW j hjr)
      rw [← this, hc]; ring_nf
    · have := h1 _ (hyW (r - 1) (by omega)) _ (hyW (j - r) (by omega))
      have e : u ^ j = u * u ^ (r - 1) * u ^ (j - r) := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      rw [← this, hc, e]; ring_nf
  have hker : low (K := K) u (2 * r) = LinearMap.ker lam := by
    refine eq_of_le_of_finrank_le (low_le fun i hi ↦ hlow i hi) ?_
    have h1 := LinearMap.finrank_range_add_finrank_ker lam
    have h2 : LinearMap.range lam ≠ ⊥ := fun h ↦
      htop (by simpa using LinearMap.congr_fun (LinearMap.range_eq_bot.1 h) (u ^ (2 * r)))
    have h3 : 0 < finrank K (LinearMap.range lam) :=
      Nat.pos_of_ne_zero fun h ↦ h2 (finrank_eq_zero.1 h)
    have h4 : ∀ k ≤ 2 * r + 1, k ≤ finrank K (low (K := K) u k) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        intro hk
        have := finrank_lt_finrank_of_lt (lt_of_le_of_ne (low_le_succ (K := K) u k)
          fun e ↦ pow_not_mem_low hgen (k := k) (by omega) (e ▸ pow_mem_low u k))
        have := ih (by omega)
        omega
    have := h4 (2 * r) (by omega)
    omega
  have hdown : ∀ k ≤ 2 * r, ∀ x : L, (∀ j < k, lam (x * u ^ j) = 0) →
      x ∈ low (K := K) u (2 * r + 1 - k) := by
    intro k
    induction k with
    | zero => intro _ x _; rw [Nat.sub_zero, ← hn, hgen]; exact mem_top
    | succ k ih =>
      intro hk x hx
      rw [show 2 * r + 1 - (k + 1) = 2 * r - k by omega]
      rcases Nat.eq_zero_or_pos k with rfl | hk1
      · rw [Nat.sub_zero, hker]; simpa using hx 0 (by omega)
      have e : 2 * r + 1 - k = 2 * r - k + 1 := by omega
      rw [e] at ih
      refine mem_low_of_mul_mem hgen (by omega) (ih (by omega) x fun j hj ↦ hx j (by omega))
        (ih (by omega) (u * x) fun j hj ↦ ?_)
      rw [mul_comm u, mul_assoc, ← pow_succ']
      exact hx _ (by omega)
  have hfin := hdown (2 * r) le_rfl c hvan
  rw [show 2 * r + 1 - 2 * r = 0 + 1 by omega] at hfin
  obtain ⟨a, z, hz, hcz⟩ := mem_low_succ hfin
  rw [show z = 0 from hz] at hcz
  exact ⟨a, by rw [hcz]; simp⟩

/-- In odd degree, an element whose norm is a square and which is a square up to a scalar is
itself a square. -/
theorem isSquare_of_mul_sq_mem_range {r : ℕ} (hn : finrank K L = 2 * r + 1) {s y : L}
    (hs : IsSquare (Algebra.norm K s)) (hy : y ≠ 0)
    (hc : s * y ^ 2 ∈ Set.range (algebraMap K L)) : IsSquare s := by
  obtain ⟨c, hc⟩ := hc
  obtain ⟨a, ha⟩ := hs
  have hN := congrArg (Algebra.norm K) hc
  rw [Algebra.norm_algebraMap, hn, map_mul, map_pow, ha] at hN
  by_cases hc0 : c = 0
  · rw [hc0, map_zero, eq_comm, mul_eq_zero] at hc
    rw [hc.resolve_right (pow_ne_zero _ hy)]
    exact ⟨0, by simp⟩
  have hcs : IsSquare c := by
    refine ⟨a * Algebra.norm K y / c ^ r, ?_⟩
    field_simp
    linear_combination hN
  have : s = algebraMap K L c * (y⁻¹ * y⁻¹) := by rw [hc]; field_simp
  rw [this]
  exact (hcs.map (algebraMap K L)).mul ⟨_, rfl⟩

/-- **The distinguished square class.** Let `L = K(u)` have degree `2r+1 ≥ 3` and let `lam` vanish on `u^i` for
`i < 2r` but not on `u^(2r)`. If `s` has square norm and the forms `lam (s z z')` and
`lam (s u z z')` vanish on a common `r`-dimensional subspace, then `s` is a square. -/
theorem isSquare_of_common_isotropic {r : ℕ} (hr : 1 ≤ r) (hn : finrank K L = 2 * r + 1)
    {u : L} (hu : (minpoly K u).natDegree = finrank K L) (lam : L →ₗ[K] K)
    (hlow : ∀ i < 2 * r, lam (u ^ i) = 0) (htop : lam (u ^ (2 * r)) ≠ 0)
    {s : L} (hs : IsSquare (Algebra.norm K s)) (W : Submodule K L) (hW : finrank K W = r)
    (h0 : ∀ w ∈ W, ∀ w' ∈ W, lam (s * w * w') = 0)
    (h1 : ∀ w ∈ W, ∀ w' ∈ W, lam (s * u * w * w') = 0) : IsSquare s := by
  by_cases hs0 : s = 0
  · exact ⟨0, by simp [hs0]⟩
  obtain ⟨y, hy, hc⟩ := exists_mul_sq_mem_range hr hn hu lam hlow htop hs0 W hW h0 h1
  exact isSquare_of_mul_sq_mem_range hn hs hy hc

/-- **The distinguished square class**, second part: if `lam (s z z')` and `lam (s t⁻¹ z z')` vanish on a common
`r`-dimensional subspace, where `t = a + b u` with `b ≠ 0` has square norm, then `s / t` is a
square. -/
theorem isSquare_div_of_common_isotropic {r : ℕ} (hr : 1 ≤ r) (hn : finrank K L = 2 * r + 1)
    {u : L} (hu : (minpoly K u).natDegree = finrank K L) (lam : L →ₗ[K] K)
    (hlow : ∀ i < 2 * r, lam (u ^ i) = 0) (htop : lam (u ^ (2 * r)) ≠ 0)
    (a b : K) (hb : b ≠ 0) {t : L} (ht : t = algebraMap K L a + algebraMap K L b * u)
    {s : L} (hs : IsSquare (Algebra.norm K s)) (ht' : IsSquare (Algebra.norm K t))
    (W : Submodule K L) (hW : finrank K W = r)
    (h0 : ∀ w ∈ W, ∀ w' ∈ W, lam (s * w * w') = 0)
    (h1 : ∀ w ∈ W, ∀ w' ∈ W, lam (s * t⁻¹ * w * w') = 0) : IsSquare (s / t) := by
  by_cases ht0 : t = 0
  · exact ⟨0, by simp [ht0]⟩
  rw [div_eq_mul_inv]
  refine isSquare_of_common_isotropic hr hn hu lam hlow htop
    (by rw [map_mul, Algebra.norm_inv]; exact hs.mul ht'.inv) W hW h1 (fun w hw w' hw' ↦ ?_)
  have e2 : s * w * w' = a • (s * t⁻¹ * w * w') + b • (s * t⁻¹ * u * w * w') := by
    rw [Algebra.smul_def, Algebra.smul_def]
    calc s * w * w' = s * t⁻¹ * w * w' * t := by field_simp
      _ = _ := by linear_combination (s * t⁻¹ * w * w') * ht
  have e3 := h0 w hw w' hw'
  rw [e2, map_add, map_smul, map_smul, h1 w hw w' hw', smul_zero, zero_add, smul_eq_mul] at e3
  exact (mul_eq_zero.1 e3).resolve_left hb

/-- Euler's linear form `z ↦ Tr (z / g'(u))`, `g` the minimal polynomial of `u`. -/
noncomputable def eulerForm (u : L) : L →ₗ[K] K :=
  Algebra.trace K L ∘ₗ mulL (aeval u (derivative (minpoly K u)))⁻¹

theorem eulerForm_apply (u z : L) :
    eulerForm (K := K) u z = Algebra.trace K L (z / aeval u (derivative (minpoly K u))) := by
  simp [eulerForm, div_eq_inv_mul]

/-- Euler's formulas: `Tr (u^i / g'(u))` is `0` for `i < n - 1` and `1` for `i = n - 1`. -/
theorem eulerForm_pow [Algebra.IsSeparable K L] {u : L}
    (hu : (minpoly K u).natDegree = finrank K L) {i : ℕ} (hi : i < finrank K L) :
    eulerForm (K := K) u (u ^ i) = if i + 1 = finrank K L then 1 else 0 := by
  have hli : LinearIndependent K fun i : Fin (finrank K L) ↦ u ^ (i : ℕ) := by
    rw [← hu]; exact linearIndependent_pow u
  have : Nonempty (Fin (finrank K L)) := ⟨⟨i, hi⟩⟩
  let pb : PowerBasis K L :=
    ⟨u, finrank K L, basisOfLinearIndependentOfCardEqFinrank hli (Fintype.card_fin _),
      fun i ↦ by simp⟩
  have hint : IsIntegral K u := IsIntegral.of_finite K u
  have hdeg : (minpolyDiv K u).natDegree = finrank K L - 1 := by
    rw [natDegree_minpolyDiv, hu]
  have htop : (minpolyDiv K u).coeff (finrank K L - 1) = 1 := by
    rw [← hdeg]; exact minpolyDiv_monic hint
  have h := Module.Basis.trace_mul_traceDual pb.basis ⟨i, hi⟩ ⟨finrank K L - 1, by
    change _ < finrank K L; omega⟩
  rw [Module.Basis.traceDual_powerBasis_eq, pb.coe_basis] at h
  change Algebra.trace K L (u ^ i * ((minpolyDiv K u).coeff (finrank K L - 1) /
    aeval u (derivative (minpoly K u)))) = _ at h
  rw [htop] at h
  rw [eulerForm_apply, ← mul_one_div, h]
  simp only [Fin.mk.injEq]
  exact if_congr (by omega) rfl rfl

end LayerPart
