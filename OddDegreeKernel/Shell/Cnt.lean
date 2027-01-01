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

public import OddDegreeKernel.Shell.Ref
import all OddDegreeKernel.Shell.Ref

/-! # Orbital count for a cocompact lattice in `SLₙ(ℝ)` -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace LayerPart.Sh

noncomputable section

open Finset

variable {n : ℕ}

/-- The positive diagonal element `exp(a)`. -/
def ex (a : Fin n → ℝ) : SL n := dgm fun i ↦ Real.exp (a i)

theorem isDg_ex {a : Fin n → ℝ} (h : ∑ i, a i = 0) : IsDg (ex a) fun i ↦ Real.exp (a i) :=
  isDg_dgm (by rw [← Real.exp_sum, h, Real.exp_zero])

/-- The radius of the diagonal elements with entries bounded by `S`. -/
def dR (n : ℕ) (S : ℝ) : ℝ := n * n * (S + 1)

theorem IsDg.mem_ball {g : SL n} {d : Fin n → ℝ} (hg : IsDg g d) {S : ℝ} (hS : 0 ≤ S)
    (h : ∀ i, |d i| ≤ S) : g ∈ ball (dR n S) := by
  refine sz_le_of fun i j ↦ ?_
  rw [hg, Matrix.diagonal_apply]
  split_ifs
  exacts [h i, by simpa]

theorem IsDg.ent {g : SL n} {d : Fin n → ℝ} (hg : IsDg g d) {R : ℝ} (h : g ∈ ball R)
    (i : Fin n) : |d i| ≤ R + 1 := by
  have := ent_le h i i
  rwa [hg, Matrix.diagonal_apply_eq] at this

/-- The constants in the orbital count. -/
structure Consts (n : ℕ) (R₀ S C B : ℝ) : Prop where
  le : R₀ ≤ C
  right : ∀ (s g : SL n) (d : Fin n → ℝ), IsDg s d → (∀ i, |d i| ≤ S) → g ∈ ball R₀ →
    s * g⁻¹ ∈ ball C
  B0 : 0 ≤ B
  diff : ∀ g ∈ ball (G := SL n) R₀, ∀ g' ∈ ball R₀, ∀ d, IsDg (g⁻¹ * g') d → ∀ i, |d i| ≤ B

theorem exists_consts (n : ℕ) (R₀ : ℝ) {S : ℝ} (hS : 0 ≤ S) : ∃ C B, Consts n R₀ S C B := by
  obtain ⟨C₁, h1⟩ := exists_ball_inv (G := SL n) R₀
  obtain ⟨C₂, h2⟩ := exists_ball_mul (G := SL n) (dR n S) C₁
  obtain ⟨C₃, h3⟩ := exists_ball_mul (G := SL n) C₁ R₀
  exact ⟨max R₀ C₂, max (C₃ + 1) 0, le_max_left _ _,
    fun s g d hs hd hg ↦ ball_mono (h2 _ (hs.mem_ball hS hd) _ (h1 g hg)) (le_max_right _ _),
    le_max_right _ _, fun g hg g' hg' d hd i ↦
      (hd.ent (h3 _ (h1 g hg) _ hg') i).trans (le_max_left _ _)⟩

theorem IsDg.eq {g g' : SL n} {d d' : Fin n → ℝ} (hg : IsDg g d) (hg' : IsDg g' d')
    (h : ∀ i, d i = d' i) : g = g' := sl_ext (by rw [hg, hg', funext h])

/-- If `exp(-b) diag(d) exp(a)` and its inverse are bounded, `a - b + log d` is bounded. -/
theorem close_of_bdd {a b d : Fin n → ℝ} {g : SL n} {B : ℝ} (ha : ∑ i, a i = 0)
    (hb : ∑ i, b i = 0) (hd : IsDg g d)
    (h1 : ∀ e, IsDg ((ex b)⁻¹ * g * ex a) e → ∀ i, |e i| ≤ B)
    (h2 : ∀ e, IsDg ((ex b)⁻¹ * g * ex a)⁻¹ e → ∀ i, |e i| ≤ B) (i : Fin n) :
    |a i - b i + Real.log (d i)| ≤ B := by
  have H := ((isDg_ex hb).inv.mul hd).mul (isDg_ex ha)
  have e : |(Real.exp (b i))⁻¹ * d i * Real.exp (a i)| =
      Real.exp (a i - b i + Real.log (d i)) := by
    rw [Real.exp_add, Real.exp_log_eq_abs (hd.ne i), sub_eq_add_neg, Real.exp_add, Real.exp_neg]
    simp only [abs_mul, abs_inv, abs_of_pos (Real.exp_pos _)]; ring
  have k1 := h1 _ H i
  have k2 := h2 _ H.inv i
  rw [abs_inv, e, ← Real.exp_neg] at k2
  rw [e] at k1
  exact abs_le.2 ⟨by linarith [Real.add_one_le_exp (-(a i - b i + Real.log (d i)))],
    by linarith [Real.add_one_le_exp (a i - b i + Real.log (d i))]⟩

/-- **Orbital count** for a cocompact lattice in `SLₙ(ℝ)`: points of the log space that are
separated modulo the centralizer give distinct conjugates in `B D B`. -/
theorem orb_count {Γ : Type} [Group Γ] (Λ : Lat (SL n) Γ) {S C B : ℝ}
    (K : Consts n Λ.R S C B) {g : Γ} {h D : SL n} {r e : Fin n → ℝ} (hr : IsDg (dgm r) r)
    (he : IsDg D e) (hg : Λ.ι g * h = h * dgm r) (hS : ∀ i, |r i / e i| ≤ S)
    (P : Finset (Fin n → ℝ)) (hP : ∀ p ∈ P, ∑ i, p i = 0)
    (hsep : ∀ p ∈ P, ∀ q ∈ P, ∀ m : Γ, g * m = m * g →
      (∀ d, IsDg (dgm d) d → Λ.ι m * h = h * dgm d →
        ∀ i, |p i - q i + Real.log (d i)| ≤ B) → p = q) :
    ∃ T : Finset Γ, T.card = P.card ∧ ∀ x ∈ T, (∃ k, k * g * k⁻¹ = x) ∧
      ∃ c₁ ∈ ball C, ∃ c₂ ∈ ball C, Λ.ι x = c₁ * D * c₂ := by
  classical
  let y : (Fin n → ℝ) → SL n := fun p ↦ h * ex p
  choose k hk using fun p : Fin n → ℝ ↦ Λ.cov (y p)
  let cc : (Fin n → ℝ) → SL n := fun p ↦ Λ.ι (k p) * y p
  refine ⟨P.image fun p ↦ k p * g * (k p)⁻¹, card_image_of_injOn fun p hp q hq heq ↦ ?_,
    fun x hx ↦ ?_⟩
  · let m := (k q)⁻¹ * k p
    have hm : g * m = m * g := by
      have : (k p) * g * (k p)⁻¹ = k q * g * (k q)⁻¹ := heq
      calc g * m = (k q)⁻¹ * (k q * g * (k q)⁻¹) * k p := by simp only [m]; group
        _ = m * g := by rw [← this]; simp only [m]; group
    refine hsep p hp q hq m hm fun d hd hmd ↦ ?_
    have hdiff : (cc q)⁻¹ * cc p = (ex q)⁻¹ * dgm d * ex p := by
      calc (cc q)⁻¹ * cc p = (ex q)⁻¹ * h⁻¹ * (Λ.ι m * h) * ex p := by
            simp only [cc, y, m, map_mul, map_inv]; group
        _ = _ := by rw [hmd]; group
    refine close_of_bdd (hP p hp) (hP q hq) hd (fun e he ↦ K.diff _ (hk q) _ (hk p) e ?_)
      fun e he ↦ K.diff _ (hk p) _ (hk q) e ?_
    · exact hdiff ▸ he
    · have : (cc p)⁻¹ * cc q = ((ex q)⁻¹ * dgm d * ex p)⁻¹ := by rw [← hdiff]; group
      exact this ▸ he
  · obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
    have hs : IsDg (D⁻¹ * dgm r) fun i ↦ (e i)⁻¹ * r i := he.inv.mul hr
    have hy : Λ.ι g * y p = y p * dgm r := by
      simp only [y]
      rw [← mul_assoc, hg, mul_assoc, hr.comm (isDg_ex (hP p hp)), mul_assoc]
    refine ⟨⟨k p, rfl⟩, cc p, ball_mono (hk p) K.le, D⁻¹ * dgm r * (cc p)⁻¹,
      K.right _ _ _ hs (fun i ↦ by rw [← div_eq_inv_mul]; exact hS i) (hk p), ?_⟩
    symm
    calc cc p * D * (D⁻¹ * dgm r * (cc p)⁻¹) = Λ.ι (k p) * (y p * dgm r) * (cc p)⁻¹ := by
          simp only [cc]; group
      _ = _ := by rw [← hy]; simp only [cc, map_mul, map_inv]; group

end

end LayerPart.Sh
