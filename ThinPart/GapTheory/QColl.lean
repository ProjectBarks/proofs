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

public import ThinPart.GapTheory.QGauge
public import ThinPart.GapTheory.QOver2
public import ThinPart.GapTheory.QSel

@[expose] public section

set_option linter.all false

/-!
# Counting the collisions of the points attached to labels
-/

set_option linter.all false
set_option linter.style.openClassical false

namespace GapTheory

open Matrix Finset ThinPart OrbitGeom Shared NumberField Module
open GapTheory.QF (nrd trd nrd_mul nrd_star)
open GapTheory.QF.Algebra (Q coord nrd_smul trd_mul_bas)
open scoped Classical

noncomputable section

/-! ### Algebra -/

section Alg

variable {K : Type} [Field K] [NumberField K] {D : ℕ} {c : Bracket D K} (B : QMod c)

/-- The modulus controlling the square classes. -/
def den1 : K := 4 * den0 B.a B.b

theorem den1_ne : den1 B ≠ 0 := mul_ne_zero (by norm_num) (den0_ne B.ha B.hb)

theorem wd_eq (u : B.A) (i : Fin 4) : B.wd u i = QF.Algebra.gram B.a B.b i * coord u i :=
  trd_mul_bas u i

theorem gco_int (ia : IsIntegral ℤ B.a) (ib : IsIntegral ℤ B.b) (i : Fin 4) :
    IsIntegral ℤ (B.gco i) := by
  fin_cases i
  exacts [ia.mul ib, ib.neg, ia.neg, isIntegral_one]

theorem sqCl_nrd (h : Tri c) (ia : IsIntegral ℤ B.a) (ib : IsIntegral ℤ B.b) {u : B.A}
    (hu : nrd u ≠ 0) (hi : ∀ i, IsIntegral ℤ ((8 * B.a * B.b) * B.gau (B.adm u) i)) :
    SqCl (den1 B) (nrd u) := by
  refine ⟨hu, B.wd u, fun i => 8 * B.a * B.b * B.gco i, ?_, fun i =>
    ⟨(((intOfNat 8).mul ia).mul ib).mul (gco_int B ia ib i), ?_⟩⟩
  · have e : ∀ i, 8 * B.a * B.b * B.gco i * B.wd u i ^ 2 =
        8 * B.a * B.b * nrd u * (B.gco i * B.gau (B.adm u) i) := fun i => by
      rw [B.wd_sq h hu]; ring
    simp only [e, ← mul_sum, B.sum_gau h hu, den1, den0]; ring
  · rw [B.wd_sq h hu, show den1 B * (nrd u * B.gau (B.adm u) i) / nrd u =
      4 * B.a * B.b * ((8 * B.a * B.b) * B.gau (B.adm u) i) by
        rw [den1, den0]; field_simp]
    exact (((intOfNat 4).mul ia).mul ib).mul (hi i)

theorem oq_of_gau (h : Tri c) (ia : IsIntegral ℤ B.a) (ib : IsIntegral ℤ B.b) {u : B.A}
    (hu : nrd u = 1) (hi : ∀ i, IsIntegral ℤ ((8 * B.a * B.b) * B.gau (B.adm u) i)) :
    OQ (den0 B.a B.b • u) := oq_den0 ia ib fun i => by
  rw [← wd_eq, B.wd_sq h (by rw [hu]; exact one_ne_zero), hu, one_mul]; exact hi i

theorem ar_gv {g r e L : ℝ} (hg0 : 0 ≤ g) (hg : g ≤ r * e) (hr : r ≤ 2) (he : 0 ≤ e)
    (hL : e ≤ L) (hL0 : 0 < L) : g / L ≤ 4 := by
  rw [div_le_iff₀ hL0]; nlinarith

theorem sz_gv_of_gau (h : Tri c) {l : K} (hl : l ≠ 0) {T : ℕ} (hT : 0 < T) {x₀ u x : B.A}
    (h₀ : Shell l T (nrd x₀)) (hu : nrd u = 1) (hx : Shell l T (nrd x))
    (hg : ∀ i (σ : K →+* ℂ), ‖σ (B.gau (B.adm (star x₀ * (u * x))) i)‖ ≤ ‖σ l‖ ^ 2) :
    sz (gv (l * nrd x₀) (star x₀ * (u * x))) ≤ 2 := by
  have n0 := h₀.ne hT
  have hn : nrd (star x₀ * (u * x)) = nrd x₀ * nrd x := by rw [nrd_mul, nrd_mul, nrd_star, hu,
    one_mul]
  have hn0 : nrd (star x₀ * (u * x)) ≠ 0 := by rw [hn]; exact mul_ne_zero n0 (hx.ne hT)
  refine (sz_le_iff zero_le_two).2 fun i => hs_le_of_emb fun σ => ?_
  have e : gv (l * nrd x₀) (star x₀ * (u * x)) i ^ 2 =
      nrd x / nrd x₀ * B.gau (B.adm (star x₀ * (u * x))) i / l ^ 2 := by
    rw [gv, ← wd_eq, div_pow, B.wd_sq h hn0, hn]; field_simp
  have hr : ‖σ (nrd x / nrd x₀)‖ ≤ 2 := h₀.ratio hl hT hx (InfinitePlace.mk σ)
  have hL : 0 < ‖σ l‖ ^ 2 := pow_pos (norm_pos_iff.2 ((map_ne_zero σ).2 hl)) 2
  have h4 : ‖σ (gv (l * nrd x₀) (star x₀ * (u * x)) i)‖ ^ 2 ≤ 2 ^ 2 := by
    rw [← norm_pow, ← map_pow, e, map_div₀, map_mul, map_pow, norm_div, norm_mul, norm_pow,
      show (2 : ℝ) ^ 2 = 4 by norm_num]
    exact ar_gv (by positivity) (mul_le_mul_of_nonneg_left (hg i σ) (norm_nonneg _)) hr
      hL.le le_rfl hL
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) zero_le_two two_ne_zero).1 h4

/-- The quotient of two elements in one square class, normalized to norm one. -/
def nq {a b : K} (s t₀ t : K) (u₀ u : Q K a b) : Q K a b := (s * t₀ * t)⁻¹ • (star u₀ * u)

theorem nrd_nq {a b s t₀ t : K} {u₀ u : Q K a b} (h₀ : nrd u₀ = s * t₀ ^ 2)
    (h : nrd u = s * t ^ 2) (hs : s * t₀ * t ≠ 0) : nrd (nq s t₀ t u₀ u) = 1 := by
  rw [nq, nrd_smul, nrd_mul, nrd_star, h₀, h, inv_pow, inv_mul_eq_one₀ (pow_ne_zero 2 hs)]; ring

theorem adm_nq {s t₀ t : K} (u₀ u : B.A) (hs : s * t₀ * t ≠ 0) :
    B.adm (nq s t₀ t u₀ u) = B.adm (star u₀) * B.adm u := by
  rw [nq, B.adm_smul (inv_ne_zero hs), B.adm_mul]

theorem adm_star_eq {u : B.A} (hu : nrd u ≠ 0) {M : (Mat D K)ˣ} (h : B.adm u = M) :
    B.adm (star u) = ((M⁻¹ : (Mat D K)ˣ) : Mat D K) := by
  rw [← Matrix.mul_one (B.adm (star u)), ← M.mul_inv, ← Matrix.mul_assoc, ← h,
    B.adm_star_mul hu, Matrix.one_mul]

end Alg

/-! ### Geometry -/

variable {A : Amb} {P : Arith A} {r : Rat P} {x : A.G} {β : (P.k →+* ℂ) → ℝ}

theorem displ_rel (g g' δ x : A.G) : displ (g⁻¹ * δ * g') x = A.dst (g * x) (δ * (g' * x)) := by
  change A.dst x _ = _
  rw [← dst_left g, ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, mul_assoc]

theorem displ_rel2 (g₀ g₁ δ₀ δ₁ x : A.G) :
    displ (g₀⁻¹ * (δ₀⁻¹ * δ₁ * g₁)) x = A.dst (δ₀ * (g₀ * x)) (δ₁ * (g₁ * x)) := by
  rw [← mul_assoc g₀⁻¹, ← mul_assoc g₀⁻¹, ← _root_.mul_inv_rev, displ_rel, mul_assoc]

/-- A lift of an element of the overgroup. -/
structure Lift (Fr : QFrame r x β) (δ : A.G) where
  M : (Mat P.D P.k)ˣ
  hM : IsNormz r M δ
  u : Fr.B.A
  hu : nrd u ≠ 0
  e : Fr.B.adm u = M
  s : P.k
  t : P.k
  hst : s * t ≠ 0
  n : nrd u = s * t ^ 2

theorem exists_lifts (Fr : QFrame r x β) : ∃ C : Finset P.k, (C.card : ℝ) ≤
    2 ^ (finrank ℚ P.k + 1) * nrm (den1 Fr.B) * classNumber P.k ∧
    ∀ δ ∈ r.over, ∃ L : Lift Fr δ, L.s ∈ C := by
  obtain ⟨C, hC, hrep⟩ := exists_sqCl_reps (D := den1 Fr.B)
    ((intOfNat 4).mul (den0_int Fr.ia Fr.ib)) (den1_ne Fr.B)
  refine ⟨C, hC, ?_⟩
  rintro δ ⟨M, hM⟩
  obtain ⟨u, hu, e⟩ := Fr.B.exists_lift hM.1.1
  obtain ⟨s, hs, t, ht, n⟩ := hrep _ (sqCl_nrd Fr.B Fr.tri Fr.ia Fr.ib hu (e ▸ Fr.gau_int M δ hM))
  have hs0 : s ≠ 0 := left_ne_zero_of_mul (n ▸ hu)
  exact ⟨⟨M, hM, u, hu, e, s, t, mul_ne_zero hs0 ht, n⟩, hs⟩

namespace QFrame

variable (Fr : QFrame r x β) {l : P.k} {T : ℕ} {F : Finset Fr.B.A} {g : Fr.B.A → A.G}

theorem card_class_le (hl : l ≠ 0) (hβ : ∀ σ, Real.exp (β σ) ≤ ‖σ l‖ ^ 2) (hT : 0 < T)
    (hF : ∀ y ∈ F, Lab l T y) (hsep : Sep F) (hg : ∀ y ∈ F, P.Realizes (Fr.B.adm y) (g y))
    (L : ∀ δ : r.over, Lift Fr δ) (S : Finset (r.over × F)) {z : A.G}
    (hS : ∀ p ∈ S, A.dst z (p.1 * (g p.2 * x)) ≤ 2) {s : P.k}
    (hs : ∀ p ∈ S, (L p.1).s = s) : (S.card : ℝ) ≤ ovB' Fr.B.a Fr.B.b l T := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · simpa using ovB'_nonneg _ _ _ _
  have h₀ := p₀.2.2
  have nz : ∀ y : F, nrd y.1 ≠ 0 := fun y => (hF y y.2).2.1.ne hT
  obtain ⟨v, hv⟩ : ∃ v : r.over → Fr.B.A,
      v = fun δ => nq s (L p₀.1).t (L δ).t (L p₀.1).u (L δ).u := ⟨_, rfl⟩
  have key : ∀ p ∈ S, nrd (v p.1) = 1 ∧
      Fr.B.adm (v p.1) = (((L p₀.1).M⁻¹ * (L p.1).M : (Mat P.D P.k)ˣ) : Mat P.D P.k) := by
    intro p hp
    have n0 : nrd (L p₀.1).u = s * (L p₀.1).t ^ 2 := by rw [← hs p₀ hp₀]; exact (L _).n
    have n1 : nrd (L p.1).u = s * (L p.1).t ^ 2 := by rw [← hs p hp]; exact (L _).n
    have hst : s * (L p₀.1).t * (L p.1).t ≠ 0 :=
      mul_ne_zero (hs p₀ hp₀ ▸ (L p₀.1).hst) (right_ne_zero_of_mul (L p.1).hst)
    rw [hv]
    exact ⟨nrd_nq n0 n1 hst, by
      rw [adm_nq Fr.B _ _ hst, adm_star_eq Fr.B (L p₀.1).hu (L p₀.1).e, (L p.1).e]; rfl⟩
  have r0 : P.pr.real (Fr.B.adm (star p₀.2.1)) = mat (g p₀.2)⁻¹ :=
    real_inv_eq (a := Fr.B.admU (nz p₀.2)) (hg _ h₀).2
  refine card_coll_le' Fr.B.ha Fr.B.hb Fr.ia Fr.ib hl hT hF hsep h₀ S (fun p => v p.1)
    (fun p => p.2.1) (fun p hp => ?_) fun p hp q hq e1 e2 => ?_
  · have h₁ := p.2.2
    obtain ⟨v1, ev⟩ := key p hp
    have hN := (L p₀.1).hM.inv.mul (L p.1).hM
    refine ⟨h₁, v1, oq_of_gau Fr.B Fr.tri Fr.ia Fr.ib v1 (ev ▸ Fr.gau_int _ _ hN), ?_⟩
    have hw : nrd (star p₀.2.1 * (v p.1 * p.2.1)) ≠ 0 := by
      rw [nrd_mul, nrd_mul, nrd_star, v1, one_mul]; exact mul_ne_zero (nz _) (nz _)
    have hR : P.Realizes (Fr.B.adm (star p₀.2.1 * (v p.1 * p.2.1)))
        ((g p₀.2)⁻¹ * ((p₀.1 : A.G)⁻¹ * p.1 * g p.2)) := ⟨Fr.B.preserves_adm hw, by
      rw [Fr.B.adm_mul, Fr.B.adm_mul, ev, map_mul, map_mul, r0, hN.1.2, (hg _ h₁).2]; rfl⟩
    refine sz_gv_of_gau Fr.B Fr.tri hl hT (hF _ h₀).2.1 v1 (hF _ h₁).2.1 fun i σ =>
      (Fr.gau_le _ _ hR ?_ i σ).trans (hβ σ)
    rw [displ_rel2]
    have := dst_tri ((p₀.1 : A.G) * (g p₀.2 * x)) z (p.1 * (g p.2 * x))
    rw [dst_symm z] at this
    linarith [hS p₀ hp₀, hS p hp]
  · have e3 : (L p.1).M = (L q.1).M := mul_left_cancel (Units.ext
      ((key p hp).2.symm.trans ((congrArg Fr.B.adm e1).trans (key q hq).2)))
    refine Prod.ext (Subtype.ext (mat_injective ?_)) (Subtype.ext e2)
    rw [← (L p.1).hM.1.2, ← (L q.1).hM.1.2, e3]

/-- **Collisions.** -/
theorem card_coll (hl : l ≠ 0) (hβ : ∀ σ, Real.exp (β σ) ≤ ‖σ l‖ ^ 2) (hT : 0 < T)
    (hF : ∀ y ∈ F, Lab l T y) (hsep : Sep F) (hg : ∀ y ∈ F, P.Realizes (Fr.B.adm y) (g y))
    {C : Finset P.k} (hC : ∀ δ ∈ r.over, ∃ L : Lift Fr δ, L.s ∈ C)
    (S : Finset (A.G × F)) {z : A.G}
    (hS : ∀ p ∈ S, p.1 ∈ r.over ∧ A.dst z (p.1 * (g p.2 * x)) ≤ 2) :
    (S.card : ℝ) ≤ C.card * ovB' Fr.B.a Fr.B.b l T := by
  choose L hL using fun δ : r.over => hC δ δ.2
  let S' : Finset (r.over × F) := S.attach.image fun p => (⟨p.1.1, (hS _ p.2).1⟩, p.1.2)
  have hS' : ∀ p ∈ S', ((p.1 : A.G), p.2) ∈ S := fun p hp => by
    obtain ⟨q, -, rfl⟩ := mem_image.1 hp; exact q.2
  have hc : S'.card = S.card := by
    rw [card_image_of_injective, card_attach]
    rintro ⟨⟨a, b⟩, _⟩ ⟨⟨a', b'⟩, _⟩ e
    simpa using e
  rw [← hc]
  exact card_le_fibers S' (fun p => (L p.1).s) (ovB'_nonneg _ _ _ _)
    (Nat.cast_le.2 (card_le_card fun c hc => by
      obtain ⟨p, -, rfl⟩ := mem_image.1 hc; exact hL _))
    fun c _ => Fr.card_class_le hl hβ hT hF hsep hg L _ (fun p hp => (hS _ (hS' p
      (mem_filter.1 hp).1)).2) fun p hp => (mem_filter.1 hp).2

end QFrame

end

end GapTheory
