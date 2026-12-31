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
# Moving points into general position

A small move of all points towards the moment curve puts them in general position and keeps the
order of the distances (`general_position`).
-/

@[expose] public section

namespace RankedDistances.Proof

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

end RankedDistances.Proof
