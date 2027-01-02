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

public import ThinPart.GapTheory.QOver
public import ThinPart.GapTheory.QSup

@[expose] public section

set_option linter.all false

/-!
# Counting collisions with a loss depending only on absolute norms
-/

set_option linter.all false
set_option linter.style.openClassical false

namespace GapTheory

open NumberField Module Finset Matrix GapTheory.QF
open GapTheory.QF.Algebra (Q sc coord coord_smul)
open scoped Classical

noncomputable section

variable {K : Type} [Field K] [NumberField K] {a b : K}

/-- Counting through residue classes of integral vectors. -/
theorem card_le_of_classes {α κ : Type} [Fintype κ] {m : K} (hm : IsIntegral ℤ m) (hm0 : m ≠ 0)
    (F : Finset α) (f : α → κ → K) (hf : ∀ x ∈ F, IntV (f x)) {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ G ⊆ F, (∀ x ∈ G, ∀ y ∈ G, IntV (m⁻¹ • (f x - f y))) → (G.card : ℝ) ≤ D) :
    (F.card : ℝ) ≤ nrm m ^ Fintype.card κ * D := by
  let R : α → α → Prop := fun x y => IntV (m⁻¹ • (f x - f y))
  have refl : ∀ x, R x x := fun x => by simp only [R, sub_self, smul_zero]; exact IntV.zero
  have trans : ∀ x y z, R x y → R y z → R x z := fun x y z h1 h2 => by
    have := h1.add h2
    rwa [← smul_add, sub_add_sub_cancel] at this
  have symm : ∀ x y, R x y → R y x := fun x y h => by
    have := IntV.zero.sub h
    rwa [zero_sub, ← smul_neg, neg_sub] at this
  let r : α → α := fun x => if h : x ∈ F then (⟨x, h, refl x⟩ : ∃ y ∈ F, R x y).choose else x
  have hr : ∀ x ∈ F, r x ∈ F ∧ R x (r x) := fun x hx => by
    simp only [r, dif_pos hx]; exact Exists.choose_spec (⟨x, hx, refl x⟩ : ∃ y ∈ F, R x y)
  have hrr : ∀ x ∈ F, ∀ y ∈ F, R x y → r x = r y := fun x hx y hy h => by
    have e : (fun z => z ∈ F ∧ R x z) = fun z => z ∈ F ∧ R y z := funext fun z =>
      propext (and_congr_right fun _ => ⟨trans y x z (symm x y h), trans x y z h⟩)
    simp only [r, dif_pos hx, dif_pos hy]
    have key : ∀ (P Q' : α → Prop) (hP : ∃ z, P z) (hQ : ∃ z, Q' z), P = Q' →
        hP.choose = hQ.choose := by rintro P _ _ _ rfl; rfl
    exact key _ _ _ _ e
  have hsub : F.image r ⊆ F := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy; exact (hr x hx).1
  refine card_le_fibers F r hD0 (card_le_of_res hm hm0 _ f (fun y hy => hf y (hsub hy))
    fun y hy z hz h => ?_) fun c _ => hD _ (filter_subset _ _) fun x hx w hw => ?_
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hz
    exact hrr x hx w hw (trans _ _ _ (hr x hx).2 (trans _ _ _ h (symm _ _ (hr w hw).2)))
  · obtain ⟨hx, e1⟩ := mem_filter.1 hx
    obtain ⟨hw, e2⟩ := mem_filter.1 hw
    have := (hr w hw).2
    exact trans _ _ _ (hr x hx).2 (symm _ _ (by rw [e1, ← e2]; exact (hr w hw).2))

/-- The bound for the number of distinct products. -/
def imgB (a b l : K) (T : ℕ) : ℝ :=
  cnt K (Fin 4) 6 * (nrm l ^ 8 * (2 ^ finrank ℚ K * scX K T) ^ 2) / nrm (16 * a ^ 2 * b ^ 2)

/-- The bound for the number of collisions in one class. -/
def ovB' (a b l : K) (T : ℕ) : ℝ := nrm (den0 a b) ^ 20 * imgB a b l T

theorem imgB_nonneg (a b l : K) (T : ℕ) : 0 ≤ imgB a b l T := by
  have := cnt_nonneg (K := K) (κ := Fin 4) (r := 6) (by norm_num)
  have := nrm_nonneg l
  have := nrm_nonneg (16 * a ^ 2 * b ^ 2)
  unfold imgB scX; positivity

theorem ovB'_nonneg (a b l : K) (T : ℕ) : 0 ≤ ovB' a b l T :=
  mul_nonneg (pow_nonneg (nrm_nonneg _) _) (imgB_nonneg a b l T)

theorem card_coset_le (ha : a ≠ 0) (hb : b ≠ 0) {l : K} (hl : l ≠ 0) {T : ℕ} (hT : 0 < T)
    {x₀ : Q K a b} (hx₀ : Lab l T x₀) (G : Finset (Q K a b))
    (hG : ∀ w ∈ G, sz (gv (l * nrd x₀) (star x₀ * w)) ≤ 2)
    (hd : ∀ w ∈ G, ∀ w' ∈ G, OQ (w - w')) : (G.card : ℝ) ≤ imgB a b l T := by
  have hn0 : nrd x₀ ≠ 0 := hx₀.2.1.ne hT
  obtain ⟨Z, hZi, hZ, hZs⟩ := hx₀.2.2
  have hL := det_qlat_ne ha hb hl hn0
  let pt : Q K a b → Fin 4 → K := fun w => qlat l x₀ *ᵥ coord w
  have hpi : Function.Injective pt := fun v w e => by
    have e' : coord v = coord w := by
      have := congrArg ((qlat l x₀)⁻¹ *ᵥ ·) e
      simpa only [pt, inv_mulVec hL] using this
    exact coord_inj e'
  have hpack := packSub hL hZ hZi kap_pos.le (R := 2) (by norm_num)
    (fun i j => (hs_le_sz ((qlat l x₀ * Z)ᵀ j) i).trans (hZs j)) (G.image pt)
    (fun q hq => by
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
      simp only [pt]; rw [qlat_mulVec]; exact hG p hp)
    fun q hq q' hq' => by
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
      obtain ⟨p', hp', rfl⟩ := mem_image.1 hq'
      simp only [pt]; rw [← mulVec_sub, inv_mulVec hL, ← coord_sub']; exact hd p hp p' hp'
  rw [card_image_of_injective _ hpi] at hpack
  have hG0 : 0 < nrm (16 * a ^ 2 * b ^ 2) := nrm_pos (by simp [ha, hb])
  have hl0 := nrm_pos hl
  have hn := nrm_pos hn0
  rw [nrm_det_qlat ha hb l hn0, ← mul_div_assoc, div_le_iff₀ (by positivity)] at hpack
  have hc : cnt K (Fin 4) (2 * (2 + cell K (Fin 4) * kap K)) ≤ cnt K (Fin 4) 6 :=
    cnt_mono (by have := cell_nonneg (K := K) (κ := Fin 4); have := kap_pos (K := K); positivity)
      (by linarith [cell_mul_kap_le (K := K)])
  have hc0 := cnt_nonneg (K := K) (κ := Fin 4) (r := 6) (by norm_num)
  have hnl := hx₀.2.1.nrm_le hl
  rw [imgB, le_div_iff₀ hG0]
  refine hpack.trans ?_
  calc _ ≤ cnt K (Fin 4) 6 *
        (nrm l ^ 4 * (2 ^ finrank ℚ K * scX K T * nrm l ^ 2) ^ 2) :=
      mul_le_mul hc (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn.le hnl 2) (by positivity))
        (by positivity) hc0
    _ = _ := by ring

/-- **Collisions inside one square class**, with a loss depending only on absolute norms. -/
theorem card_coll_le' {α : Type} (ha : a ≠ 0) (hb : b ≠ 0) (ia : IsIntegral ℤ a)
    (ib : IsIntegral ℤ b) {l : K} (hl : l ≠ 0) {T : ℕ}
    (hT : 0 < T) {F : Finset (Q K a b)}
    (hF : ∀ x ∈ F, Lab l T x) (hsep : Sep F) {x₀ : Q K a b} (hx₀ : x₀ ∈ F)
    (S : Finset α) (u x : α → Q K a b)
    (hS : ∀ p ∈ S, x p ∈ F ∧ nrd (u p) = 1 ∧ OQ (den0 a b • u p) ∧
      sz (gv (l * nrd x₀) (star x₀ * (u p * x p))) ≤ 2)
    (hinj : ∀ p ∈ S, ∀ q ∈ S, u p = u q → x p = x q → p = q) :
    (S.card : ℝ) ≤ ovB' a b l T := by
  let f : α → Q K a b := fun p => u p * x p
  have hm0 := den0_ne ha hb
  have h1 := card_le_of_classes (den0_int ia ib) hm0 (S.image f)
    (fun w => coord (den0 a b • w)) (fun w hw => by
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hw
      change OQ _
      simp only [f]; rw [← smul_mul_assoc]
      exact (hS p hp).2.2.1.mul ia ib (hF _ (hS p hp).1).1) (imgB_nonneg a b l T)
    fun G hG hd => card_coset_le ha hb hl hT (hF x₀ hx₀) G (fun w hw => by
      obtain ⟨p, hp, rfl⟩ := mem_image.1 (hG hw); exact (hS p hp).2.2.2) fun w hw w' hw' => by
        have := hd w hw w' hw'
        rwa [← coord_sub', ← smul_sub, ← coord_smul', inv_smul_smul₀ hm0] at this
  have hfib : ∀ q ∈ S.image f, ((S.filter fun p => f p = q).card : ℝ) ≤ nrm (den0 a b) ^ 16 := by
    intro q hq
    obtain ⟨p₀, hp₀, rfl⟩ := mem_image.1 hq
    obtain ⟨hx0, hu0, hO0, -⟩ := hS p₀ hp₀
    exact card_fib_le ia ib hm0 (den0_int ia ib) hsep hu0 hO0
      ((hF _ hx0).2.1.ne hT) _ u x
      (fun p hp => by
        obtain ⟨hp, e⟩ := mem_filter.1 hp
        exact ⟨(hS p hp).1, (hS p hp).2.1, (hS p hp).2.2.1, e⟩)
      fun p hp q hq => hinj p (mem_filter.1 hp).1 q (mem_filter.1 hq).1
  have := card_le_fibers S f (pow_nonneg (nrm_nonneg _) _) h1 hfib
  rw [Fintype.card_fin] at this
  exact this.trans (le_of_eq (by rw [ovB']; ring))

end

end GapTheory
