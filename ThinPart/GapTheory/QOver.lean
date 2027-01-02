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

public import ThinPart.GapTheory.QOrd

@[expose] public section

set_option linter.all false

/-!
# Counting collisions of labels
-/

set_option linter.all false
set_option linter.style.openClassical false

namespace GapTheory

open NumberField Module Finset Matrix GapTheory.QF
open GapTheory.QF.Algebra (Q sc coord coord_smul mul_star_self star_mul_self' sc_one nrd_smul
  star_smul')
open scoped Classical

noncomputable section

variable {K : Type} [Field K] [NumberField K] {a b : K}

/-- The denominator of lifts of norm one. -/
def den0 (a b : K) : K := 8 * a ^ 2 * b ^ 2

theorem den0_ne (ha : a ≠ 0) (hb : b ≠ 0) : den0 a b ≠ 0 := by simp [den0, ha, hb]

theorem den0_int (ha : IsIntegral ℤ a) (hb : IsIntegral ℤ b) : IsIntegral ℤ (den0 a b) :=
  ((intOfNat 8).mul (ha.pow 2)).mul (hb.pow 2)

/-- A lift of norm one with integral gauge is integral up to `den0`. -/
theorem oq_den0 (ia : IsIntegral ℤ a) (ib : IsIntegral ℤ b) {u : Q K a b}
    (h : ∀ i, IsIntegral ℤ ((8 * a * b) * (QF.Algebra.gram a b i * coord u i) ^ 2)) :
    OQ (den0 a b • u) := fun i => by
  rw [coord_smul]
  refine IsIntegral.of_pow two_pos ?_
  have h2 := intOfNat (K := K) 2
  obtain ⟨c, hc, e⟩ : ∃ c : K, IsIntegral ℤ c ∧
      (den0 a b * coord u i) ^ 2 = c * ((8 * a * b) * (QF.Algebra.gram a b i * coord u i) ^ 2) := by
    fin_cases i
    · exact ⟨_, ((h2.mul (ia.pow 3)).mul (ib.pow 3)), by simp [den0, QF.Algebra.gram]; ring⟩
    · exact ⟨_, ((h2.mul ia).mul (ib.pow 3)), by simp [den0, QF.Algebra.gram]; ring⟩
    · exact ⟨_, ((h2.mul (ia.pow 3)).mul ib), by simp [den0, QF.Algebra.gram]; ring⟩
    · exact ⟨_, ((h2.mul ia).mul ib), by simp [den0, QF.Algebra.gram]; ring⟩
  rw [e]; exact hc.mul (h i)

theorem star_mul_of_one {u : Q K a b} (hu : nrd u = 1) : star u * u = 1 := by
  rw [star_mul_self', hu, sc_one]

theorem mul_star_of_one {u : Q K a b} (hu : nrd u = 1) : u * star u = 1 := by
  rw [mul_star_self, hu, sc_one]

/-- The bound for the number of collisions in one class. -/
def ovB (a b l : K) (H : ℝ) (T : ℕ) : ℝ :=
  nrm (den0 a b) ^ 16 * (cnt K (Fin 4) (4 * H + 2) *
    (nrm l ^ 8 * (2 ^ finrank ℚ K * scX K T) ^ 2) / nrm (16 * a ^ 2 * b ^ 2))

theorem ovB_nonneg (a b l : K) {H : ℝ} (hH : 0 ≤ H) (T : ℕ) : 0 ≤ ovB a b l H T := by
  have := cnt_nonneg (K := K) (κ := Fin 4) (r := 4 * H + 2) (by positivity)
  have := nrm_nonneg (den0 a b); have := nrm_nonneg l
  have := nrm_nonneg (16 * a ^ 2 * b ^ 2)
  unfold ovB scX; positivity

theorem Shell.nrm_le {l ν : K} {T : ℕ} (hl : l ≠ 0) (h : Shell l T ν) :
    nrm ν ≤ 2 ^ finrank ℚ K * scX K T * nrm l ^ 2 := by
  refine (h.nrm_bounds hl).2.trans ?_
  rw [scX, ← mul_pow]
  gcongr; nlinarith [sq_nonneg (T : ℝ)]

theorem mul_right_cancel_q {x y w : Q K a b} (hw : nrd w ≠ 0) (h : x * w = y * w) : x = y := by
  have := congrArg (· * QF.Algebra.qinv w) h
  simpa only [mul_assoc, QF.Algebra.mul_qinv hw, mul_one] using this

theorem oq_quot {m : K} (hm0 : m ≠ 0) (ia : IsIntegral ℤ a) (ib : IsIntegral ℤ b)
    {g g' : Q K a b} (h' : nrd g' = 1) (hO : OQ (m ^ 2 • g'))
    (hd : IntV ((m ^ 4)⁻¹ • (coord (m ^ 2 • g) - coord (m ^ 2 • g')))) : OQ (g * star g') := by
  have hd' : OQ ((m ^ 2)⁻¹ • (g - g')) := by
    have : (m ^ 2)⁻¹ • (g - g') = (m ^ 4)⁻¹ • (m ^ 2 • g - m ^ 2 • g') := by
      rw [← smul_sub, smul_smul]; congr 1; field_simp
    rw [OQ, this, coord_smul', coord_sub']; exact hd
  have h3 := (hd'.mul ia ib hO.star).add oq_one
  rwa [star_smul', smul_mul_smul_comm, inv_mul_cancel₀ (pow_ne_zero _ hm0), one_smul,
    sub_mul, mul_star_of_one h', sub_add_cancel] at h3

/-- Collisions with the same product. -/
theorem card_fib_le {α : Type} (ia : IsIntegral ℤ a) (ib : IsIntegral ℤ b) {m : K}
    (hm0 : m ≠ 0) (hmi : IsIntegral ℤ m) {F : Finset (Q K a b)} (hsep : Sep F)
    {u₀ y₀ : Q K a b} (hu₀ : nrd u₀ = 1) (hO₀ : OQ (m • u₀)) (hy₀ : nrd y₀ ≠ 0)
    (S : Finset α) (u x : α → Q K a b)
    (hS : ∀ p ∈ S, x p ∈ F ∧ nrd (u p) = 1 ∧ OQ (m • u p) ∧ u p * x p = u₀ * y₀)
    (hinj : ∀ p ∈ S, ∀ q ∈ S, u p = u q → x p = x q → p = q) :
    (S.card : ℝ) ≤ nrm m ^ 16 := by
  let g : α → Q K a b := fun p => star (u p) * u₀
  have key : ∀ p ∈ S, x p = g p * y₀ ∧ nrd (g p) = 1 ∧ OQ (m ^ 2 • g p) := fun p hp => by
    obtain ⟨-, hu, hO, e'⟩ := hS p hp
    refine ⟨?_, by simp [g, hu, hu₀], ?_⟩
    · simp only [g]; rw [mul_assoc, ← e', ← mul_assoc, star_mul_of_one hu, one_mul]
    · have := hO.star.mul ia ib hO₀
      rwa [star_smul', smul_mul_smul_comm, ← sq] at this
  have := card_le_of_res (κ := Fin 4) (hmi.pow 4) (pow_ne_zero _ hm0) S
    (fun p => coord (m ^ 2 • g p)) (fun p hp => (key p hp).2.2) fun p hp q hq hd => by
      obtain ⟨e1, g1, -⟩ := key p hp
      obtain ⟨e2, g2, gO⟩ := key q hq
      have h3 := oq_quot hm0 ia ib g2 gO hd
      have ex : x q = x p := hsep _ (hS q hq).1 _ (hS p hp).1 _ h3 (by simp [g1, g2]) (by
        rw [e1, e2, mul_assoc (g p), ← mul_assoc (star (g q)), star_mul_of_one g2, one_mul])
      have eg : g p = g q := mul_right_cancel_q hy₀ (by rw [← e1, ← e2, ex])
      have eu : u p = u q := by
        have := congrArg (fun w => star (w * star u₀)) eg
        simpa only [g, mul_assoc, mul_star_of_one hu₀, mul_one, star_star] using this
      exact hinj p hp q hq eu ex.symm
  rw [nrm_pow, ← pow_mul] at this
  simpa using this

theorem card_img_le (ha : a ≠ 0) (hb : b ≠ 0) {l : K} (hl : l ≠ 0) {H : ℝ}
    (hH : hs (den0 a b) ≤ H) {T : ℕ} (hT : 0 < T) {x₀ : Q K a b} (hx₀ : Lab l T x₀)
    (G : Finset (Q K a b))
    (hG : ∀ w ∈ G, OQ (den0 a b • w) ∧ sz (gv (l * nrd x₀) (star x₀ * w)) ≤ 2) :
    (G.card : ℝ) ≤ cnt K (Fin 4) (4 * H + 2) *
      (nrm l ^ 8 * (2 ^ finrank ℚ K * scX K T) ^ 2) / nrm (16 * a ^ 2 * b ^ 2) := by
  have hH0 : 0 ≤ H := (hs_nonneg _).trans hH
  have hm0 : den0 a b ≠ 0 := den0_ne ha hb
  have hn0 : nrd x₀ ≠ 0 := hx₀.2.1.ne hT
  obtain ⟨Z, hZi, hZ, hZs⟩ := hx₀.2.2
  have hL := det_qlat_ne ha hb hl hn0
  let pt : Q K a b → Fin 4 → K := fun w => qlat l x₀ *ᵥ coord (den0 a b • w)
  have hpi : Function.Injective pt := fun v w e => by
    have e' : coord (den0 a b • v) = coord (den0 a b • w) := by
      have := congrArg ((qlat l x₀)⁻¹ *ᵥ ·) e
      simpa only [pt, inv_mulVec hL] using this
    exact (smul_right_injective (Q K a b) hm0) (coord_inj e')
  have hpack := packSub hL hZ hZi kap_pos.le (R := 2 * H) (by positivity)
    (fun i j => (hs_le_sz ((qlat l x₀ * Z)ᵀ j) i).trans (hZs j)) (G.image pt)
    (fun q hq => by
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
      simp only [pt]
      rw [qlat_mulVec, mul_smul_comm, gv_smul, mul_comm (2 : ℝ)]
      exact (sz_smul_le _ _).trans (mul_le_mul hH (hG p hp).2 (sz_nonneg _) hH0))
    fun q hq q' hq' => by
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
      obtain ⟨p', hp', rfl⟩ := mem_image.1 hq'
      simp only [pt]; rw [← mulVec_sub, inv_mulVec hL]; exact IntV.sub (v := coord (den0 a b • p)) (w := coord (den0 a b • p')) (hG p hp).1 (hG p' hp').1
  rw [card_image_of_injective _ hpi] at hpack
  have hG0 : 0 < nrm (16 * a ^ 2 * b ^ 2) := nrm_pos (by simp [ha, hb])
  have hl0 := nrm_pos hl
  have hn := nrm_pos hn0
  rw [nrm_det_qlat ha hb l hn0, ← mul_div_assoc, div_le_iff₀ (by positivity)] at hpack
  have hc : cnt K (Fin 4) (2 * (2 * H + cell K (Fin 4) * kap K)) ≤ cnt K (Fin 4) (4 * H + 2) :=
    cnt_mono (by have := cell_nonneg (K := K) (κ := Fin 4); have := kap_pos (K := K); positivity)
      (by linarith [cell_mul_kap_le (K := K)])
  have hc0 := cnt_nonneg (K := K) (κ := Fin 4) (r := 4 * H + 2) (by positivity)
  have hnl := hx₀.2.1.nrm_le hl
  rw [le_div_iff₀ hG0]
  refine hpack.trans ?_
  calc _ ≤ cnt K (Fin 4) (4 * H + 2) *
        (nrm l ^ 4 * (2 ^ finrank ℚ K * scX K T * nrm l ^ 2) ^ 2) :=
      mul_le_mul hc (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn.le hnl 2) (by positivity))
        (by positivity) hc0
    _ = _ := by ring

/-- **Collisions inside one square class.** -/
theorem card_coll_le {α : Type} (ha : a ≠ 0) (hb : b ≠ 0) (ia : IsIntegral ℤ a)
    (ib : IsIntegral ℤ b) {l : K} (hl : l ≠ 0) {H : ℝ} (hH : hs (den0 a b) ≤ H) {T : ℕ}
    (hT : 0 < T) {F : Finset (Q K a b)}
    (hF : ∀ x ∈ F, Lab l T x) (hsep : Sep F) {x₀ : Q K a b} (hx₀ : x₀ ∈ F)
    (S : Finset α) (u x : α → Q K a b)
    (hS : ∀ p ∈ S, x p ∈ F ∧ nrd (u p) = 1 ∧ OQ (den0 a b • u p) ∧
      sz (gv (l * nrd x₀) (star x₀ * (u p * x p))) ≤ 2)
    (hinj : ∀ p ∈ S, ∀ q ∈ S, u p = u q → x p = x q → p = q) :
    (S.card : ℝ) ≤ ovB a b l H T := by
  let f : α → Q K a b := fun p => u p * x p
  have h1 := card_img_le ha hb hl hH hT (hF x₀ hx₀) (S.image f) fun w hw => by
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hw
    refine ⟨?_, (hS p hp).2.2.2⟩
    simp only [f]; rw [← smul_mul_assoc]
    exact (hS p hp).2.2.1.mul ia ib (hF _ (hS p hp).1).1
  have hfib : ∀ q ∈ S.image f, ((S.filter fun p => f p = q).card : ℝ) ≤ nrm (den0 a b) ^ 16 := by
    intro q hq
    obtain ⟨p₀, hp₀, rfl⟩ := mem_image.1 hq
    obtain ⟨hx0, hu0, hO0, -⟩ := hS p₀ hp₀
    exact card_fib_le ia ib (den0_ne ha hb) (den0_int ia ib) hsep hu0 hO0
      ((hF _ hx0).2.1.ne hT) _ u x
      (fun p hp => by
        obtain ⟨hp, e⟩ := mem_filter.1 hp
        exact ⟨(hS p hp).1, (hS p hp).2.1, (hS p hp).2.2.1, e⟩)
      fun p hp q hq => hinj p (mem_filter.1 hp).1 q (mem_filter.1 hq).1
  have hcard : (S.card : ℝ) ≤ nrm (den0 a b) ^ 16 * (S.image f).card := by
    rw [card_eq_sum_card_image f S, Nat.cast_sum, mul_comm, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum hfib
  exact hcard.trans (mul_le_mul_of_nonneg_left h1 (by have := nrm_nonneg (den0 a b); positivity))

end

end GapTheory
