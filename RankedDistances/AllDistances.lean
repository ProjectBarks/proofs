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
# General position and distinct distances

The same small move towards points of the moment curve with parameters `2 ^ i` also makes all
pairwise distances different (`general_position_unique`).
-/

@[expose] public section

namespace RankedDistances.Proof.AllDistances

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

/-- The point of the moment curve with parameter `2 ^ i`. -/
def pt (d i : ℕ) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun k => ((2 : ℝ) ^ i) ^ (k + 1 : ℕ)

lemma gap {i j a b m : ℕ} (hba : b < a) (h : a < i ∧ j < i ∨ a = i ∧ j < b) :
    ((2 : ℝ) ^ a) ^ (m + 1) - (2 ^ b) ^ (m + 1) < (2 ^ i) ^ (m + 1) - (2 ^ j) ^ (m + 1) ∧
      0 ≤ ((2 : ℝ) ^ a) ^ (m + 1) - (2 ^ b) ^ (m + 1) := by
  have mono {x y : ℕ} (hxy : x ≤ y) : ((2 : ℝ) ^ x) ^ (m + 1) ≤ (2 ^ y) ^ (m + 1) :=
    pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hxy) _
  have dbl (x : ℕ) : 2 * ((2 : ℝ) ^ x) ^ (m + 1) ≤ (2 ^ (x + 1)) ^ (m + 1) := by
    rw [pow_succ (2 : ℝ) x, mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_right₀ (one_le_two (α := ℝ)) (Nat.le_add_left 1 m)) (by positivity)
  have pos (x : ℕ) : 0 < ((2 : ℝ) ^ x) ^ (m + 1) := by positivity
  refine ⟨?_, sub_nonneg.2 (mono hba.le)⟩
  rcases h with ⟨h1, h2⟩ | ⟨rfl, h2⟩
  · obtain ⟨c, rfl⟩ : ∃ c, i = c + 1 := ⟨i - 1, by omega⟩
    have := mono (show a ≤ c by omega); have := mono (show j ≤ c by omega)
    linarith [dbl c, pos b]
  · obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    have := mono (show j ≤ c by omega)
    linarith [dbl c, pos c]

lemma dist_pt_lt {d i j a b : ℕ} (hd : 1 ≤ d) (hba : b < a) (h : a < i ∧ j < i ∨ a = i ∧ j < b) :
    dist (pt d a) (pt d b) < dist (pt d i) (pt d j) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  refine Real.sqrt_lt_sqrt (by positivity) (sum_lt_sum_of_nonempty univ_nonempty fun k _ => ?_)
  obtain ⟨h1, h2⟩ := gap (m := k) hba h
  simp only [Real.dist_eq, sq_abs, pt]
  exact pow_lt_pow_left₀ h1 h2 two_ne_zero

/-- The distances between the points `pt d i` are all different. -/
lemma dist_pt_inj {d : ℕ} (hd : 1 ≤ d) {i j a b : ℕ} (hij : i ≠ j) (hab : a ≠ b)
    (h : dist (pt d i) (pt d j) = dist (pt d a) (pt d b)) : i = a ∧ j = b ∨ i = b ∧ j = a := by
  wlog h1 : j < i generalizing i j
  · have := this hij.symm (by rwa [dist_comm]) (by omega); omega
  wlog h2 : b < a generalizing a b
  · have := this hab.symm (by rwa [dist_comm (pt d b)]) (by omega); omega
  by_contra hne
  rcases (by omega : (a < i ∧ j < i ∨ a = i ∧ j < b) ∨ (i < a ∧ b < a ∨ i = a ∧ b < j)) with h3 | h3
  · exact (dist_pt_lt hd h2 h3).ne' h
  · exact (dist_pt_lt hd h1 h3).ne h

/-- If two distances differ at `t = 1`, they differ for all but finitely many points of the line. -/
lemma eventually_dist_ne {d : ℕ} (x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ : EuclideanSpace ℝ (Fin d)) (h : dist y₁ y₂ ≠ dist y₃ y₄) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, dist (x₁ + t • (y₁ - x₁)) (x₂ + t • (y₂ - x₂)) ≠ dist (x₃ + t • (y₃ - x₃)) (x₄ + t • (y₄ - x₄)) := by
  let S (x x' y y' : EuclideanSpace ℝ (Fin d)) : Polynomial ℝ :=
    ∑ k, (Polynomial.C (x k - x' k) + Polynomial.X * Polynomial.C ((y k - x k) - (y' k - x' k))) ^ 2
  have hS (x x' y y' : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
      (S x x' y y').eval t = dist (x + t • (y - x)) (x' + t • (y' - x')) ^ 2 := by
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
    simp only [S, Polynomial.eval_finsetSum, Real.dist_eq, sq_abs]
    refine sum_congr rfl fun k _ => ?_
    simp; ring
  have h0 : S x₁ x₂ y₁ y₂ - S x₃ x₄ y₃ y₄ ≠ 0 := fun h0 => by
    have := congrArg (Polynomial.eval 1) h0
    rw [Polynomial.eval_sub, hS, hS, Polynomial.eval_zero, sub_eq_zero] at this
    simp only [one_smul, add_sub_cancel] at this
    exact h ((sq_eq_sq₀ dist_nonneg dist_nonneg).1 this)
  have : ∀ᶠ t : ℝ in cofinite, (S x₁ x₂ y₁ y₂ - S x₃ x₄ y₃ y₄).eval t ≠ 0 := by
    refine (S x₁ x₂ y₁ y₂ - S x₃ x₄ y₃ y₄).roots.toFinset.finite_toSet.subset fun t ht => ?_
    simpa [h0] using ht
  filter_upwards [nhdsNE_le_cofinite (0 : ℝ) this] with t ht he
  rw [Polynomial.eval_sub, hS, hS, he, sub_self] at ht
  exact ht rfl

/-- On a line from any points to the points `pt d i` of the moment curve, all but finitely many parameters give general position
and different distances. -/
lemma eventually_general {σ : Type*} [Finite σ] {d : ℕ} (hd : 1 ≤ d) (x : σ → EuclideanSpace ℝ (Fin d)) :
    ∃ y : σ → EuclideanSpace ℝ (Fin d), ∀ᶠ t : ℝ in 𝓝[≠] 0, (∀ f : Fin (d + 1) ↪ σ,
      NoPlane fun i => x (f i) + t • (y (f i) - x (f i))) ∧ ∀ s u a b : σ, s ≠ u → a ≠ b →
        dist (x s + t • (y s - x s)) (x u + t • (y u - x u)) = dist (x a + t • (y a - x a)) (x b + t • (y b - x b)) →
          s = a ∧ u = b ∨ s = b ∧ u = a := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin σ
  let v : σ → ℝ := fun s => 2 ^ (e s : ℕ)
  have hv : Function.Injective v := fun a b h =>
    e.injective (Fin.ext (pow_right_injective₀ two_pos (by norm_num) h))
  let y : σ → EuclideanSpace ℝ (Fin d) := fun s => pt d (e s)
  refine ⟨y, (eventually_all.2 fun f => ?_).and (eventually_all.2 fun s => eventually_all.2 fun u => eventually_all.2 fun a =>
    eventually_all.2 fun b => ?_)⟩
  rotate_left
  · by_cases hs : s ≠ u ∧ a ≠ b ∧ ¬(s = a ∧ u = b ∨ s = b ∧ u = a)
    · refine (eventually_dist_ne (x s) (x u) (x a) (x b) (y s) (y u) (y a) (y b) fun h => hs.2.2 ?_).mono
        fun t ht _ _ h => absurd h ht
      have inj {s u : σ} : (e s : ℕ) = e u → s = u := fun h => e.injective (Fin.ext h)
      exact (dist_pt_inj hd (fun h => hs.1 (inj h)) (fun h => hs.2.1 (inj h)) h).imp (.imp inj inj) (.imp inj inj)
    · exact .of_forall fun _ h1 h2 _ => by tauto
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
      refine Fin.cases ?_ (fun k => ?_) k <;> simp [Matrix.vandermonde, y, pt, v]
    rw [e2] at h1
    exact Matrix.det_vandermonde_ne_zero_iff.2 (hv.comp f.injective) h1.symm
  have : ∀ᶠ t : ℝ in cofinite, A.det.eval t ≠ 0 := by
    refine (A.det.roots.toFinset.finite_toSet).subset fun t ht => ?_
    simpa [h0] using ht
  filter_upwards [nhdsNE_le_cofinite (0 : ℝ) this] with t ht
  exact noPlane_of_det _ (by rwa [← hA])

/-- Every order of distances that occurs also occurs for points in general position with different distances. -/
theorem general_position_unique {ι κ : Type*} [Finite ι] [Finite κ] {d : ℕ} (hd : 1 ≤ d) {M : ι → κ → ℝ}
    (hM : Function.Injective fun x : ι × κ => M x.1 x.2)
    (h : ∃ (p : ι → EuclideanSpace ℝ (Fin d)) (q : κ → EuclideanSpace ℝ (Fin d)),
      ∀ i j k l, dist (p i) (q j) < dist (p k) (q l) ↔ M i j < M k l) :
    ∃ (p : ι → EuclideanSpace ℝ (Fin d)) (q : κ → EuclideanSpace ℝ (Fin d)),
      (∀ i j k l, dist (p i) (q j) < dist (p k) (q l) ↔ M i j < M k l) ∧
        (∀ f : Fin (d + 1) ↪ ι ⊕ κ, NoPlane fun i => Sum.elim p q (f i)) ∧
          ∀ s u a b : ι ⊕ κ, s ≠ u → a ≠ b → dist (Sum.elim p q s) (Sum.elim p q u) = dist (Sum.elim p q a) (Sum.elim p q b) →
            s = a ∧ u = b ∨ s = b ∧ u = a := by
  obtain ⟨p, q, h⟩ := h
  obtain ⟨y, hy⟩ := eventually_general hd (Sum.elim p q)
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
  obtain ⟨t, h1, h2, h3⟩ := (ev.and hy).exists
  have hz : Sum.elim (fun i => z t (.inl i)) (fun j => z t (.inr j)) = z t := by ext1 s; cases s <;> rfl
  refine ⟨fun i => z t (.inl i), fun j => z t (.inr j), fun i j k l => ⟨fun hlt => ?_, h1 (i, j) (k, l)⟩, ?_, ?_⟩
  · rcases lt_trichotomy (M i j) (M k l) with h3 | h3 | h3
    · exact h3
    · have := hM (a₁ := (i, j)) (a₂ := (k, l)) h3
      simp only [Prod.mk.injEq] at this
      rw [this.1, this.2] at hlt; exact absurd hlt (lt_irrefl _)
    · exact absurd (h1 (k, l) (i, j) h3) hlt.not_gt
  · rw [hz]; exact h2
  · rw [hz]; exact h3

end RankedDistances.Proof.AllDistances
