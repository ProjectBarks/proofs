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

public import OddDegreeKernel.Lattice.Mix
public import OddDegreeKernel.Lattice.Surj
public import OddDegreeKernel.Shell.Ref
import all OddDegreeKernel.Lattice.Mix
import all OddDegreeKernel.Lattice.Surj
import all OddDegreeKernel.Shell.Ref

/-! # Translated bumps and the kernel count -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace DirectPart.K

open MeasureTheory Matrix Finset Filter LayerPart.Sh Inputs Inputs.BB

noncomputable section

variable {n : ℕ}

/-- The sum of two left translates of `a`. -/
def bump2 (a : GR n → ℝ) (p₁ p₂ : GR n) (x : GR n) : ℝ := a (p₁⁻¹ * x) + a (p₂ * x)

theorem cc_bump2 {a : GR n → ℝ} (ha : Cc a) (p₁ p₂ : GR n) : Cc (bump2 a p₁ p₂) :=
  (ha.shiftL _).add (ha.shiftL _)

theorem bump2_nonneg {a : GR n → ℝ} (ha : ∀ x, 0 ≤ a x) (p₁ p₂ x : GR n) :
    0 ≤ bump2 a p₁ p₂ x := add_nonneg (ha _) (ha _)

theorem int_ker {a b : GR n → ℝ} (ha : Cc a) (hb : Continuous b) (m z : GR n) :
    Integrable (fun x ↦ a x * b (z⁻¹ * x * m)) haar :=
  (ha.mul_right (hb.comp ((continuous_const.mul continuous_id).mul continuous_const))).int

theorem ker_shift (a : GR n → ℝ) (u v m z : GR n) :
    ∫ x, a (u * x) * a (v * (z⁻¹ * x * m)) ∂haar = ker a m (u * z * v⁻¹) := by
  rw [LayerPart.Sh.ker, ← integral_left u fun x ↦ a x * a ((u * z * v⁻¹)⁻¹ * x * m)]
  congr 1; funext x; congr 2; group

theorem ker_le_bump2 {a : GR n → ℝ} (ha : Cc a) (ha0 : ∀ x, 0 ≤ a x) (p₁ p₂ m z : GR n) :
    ker a m (p₁⁻¹ * z * p₂⁻¹) ≤ ker (bump2 a p₁ p₂) m z := by
  rw [← ker_shift]
  refine integral_mono (int_ker (ha.shiftL _) (ha.shiftL _).cont m z)
    (int_ker (cc_bump2 ha p₁ p₂) (cc_bump2 ha p₁ p₂).cont m z) fun x ↦ ?_
  exact mul_le_mul (le_add_of_nonneg_right (ha0 _)) (le_add_of_nonneg_left (ha0 _)) (ha0 _)
    (bump2_nonneg ha0 _ _ _)

theorem kavg_le_bump2 {Φ : Flow (GR n)} (T : Shift Φ) {a : GR n → ℝ} (ha : Cc a)
    (ha0 : ∀ x, 0 ≤ a x) (p₁ p₂ z : GR n) :
    kavg T a (p₁⁻¹ * z * p₂⁻¹) ≤ kavg T (bump2 a p₁ p₂) z :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ ↦ sum_le_sum fun _ _ ↦
    ker_le_bump2 ha ha0 _ _ _ _) (sq_nonneg _)

theorem integral_bump2 {a : GR n → ℝ} (ha : Cc a) (p₁ p₂ : GR n) :
    ∫ x, bump2 a p₁ p₂ x ∂haar = 2 * ∫ x, a x ∂haar := by
  unfold bump2
  rw [integral_add (ha.shiftL _).int (ha.shiftL _).int, integral_left, integral_left, two_mul]

/-- `g` and its inverse have entries bounded by `t`. -/
def Bd2 (t : ℝ) (g : GR n) : Prop := Bd t (mt g) ∧ Bd t (mt g⁻¹)

theorem Bd2.mono {t t' : ℝ} {g : GR n} (h : Bd2 t g) (ht : t ≤ t') : Bd2 t' g :=
  ⟨h.1.mono ht, h.2.mono ht⟩

theorem Bd2.inv {t : ℝ} {g : GR n} (h : Bd2 t g) : Bd2 t g⁻¹ := ⟨h.2, by simpa using h.1⟩

theorem Bd2.mul {s t : ℝ} {g h : GR n} (hg : Bd2 s g) (hh : Bd2 t h) :
    Bd2 (n * (s * t)) (g * h) :=
  ⟨hg.1.mul hh.1, by rw [_root_.mul_inv_rev, mul_comm s t]; exact hh.2.mul hg.2⟩

theorem exists_bd2 (r : ℝ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ g ∈ ball (G := GR n) r, Bd2 c g := by
  obtain ⟨r', hr'⟩ := exists_ball_inv (G := GR n) r
  refine ⟨max 0 (max r r' + 1), le_max_left _ _, fun g hg ↦ ⟨?_, ?_⟩⟩
  · exact Bd.mono (bd_of_ball hg) (le_max_of_le_right (by linarith [le_max_left r r']))
  · exact Bd.mono (bd_of_ball (hr' g hg)) (le_max_of_le_right (by linarith [le_max_right r r']))

/-- Overlap of a bump translated by elements of size `t`. -/
theorem exists_overlap {a : GR n → ℝ} (ha : Cc a) : ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 1 ≤ t →
    ∀ p₁ p₂ : GR n, Bd2 t p₁ → Bd2 t p₂ → ∀ (x : GR n) (T : Finset (GZ n)),
      (∀ γ ∈ T, bump2 a p₁ p₂ ((inc γ)⁻¹ * x) ≠ 0) → (T.card : ℝ) ≤ K * t ^ (2 * (n * n)) := by
  classical
  obtain ⟨r, hr⟩ := ha.supp
  obtain ⟨c, hc, hcb⟩ := exists_bd2 (n := n) r
  set k : ℝ := n * (n * (1 * c) * (n * (1 * c)))
  have hk : 0 ≤ k := by positivity
  refine ⟨(2 * k + 3) ^ (n * n), by positivity, fun t ht p₁ p₂ h₁ h₂ x T hT ↦ ?_⟩
  have hb : ∀ γ ∈ T, Bd2 (n * (t * c)) ((inc γ)⁻¹ * x) := fun γ hγ ↦ by
    by_cases h : a (p₁⁻¹ * ((inc γ)⁻¹ * x)) = 0
    · have h' := hcb _ (hr (p₂ * ((inc γ)⁻¹ * x)) fun h' ↦ hT γ hγ (by simp [bump2, h, h']))
      simpa using h₂.inv.mul h'
    · simpa using h₁.mul (hcb _ (hr _ h))
  rcases T.eq_empty_or_nonempty with rfl | ⟨γ₀, h₀⟩
  · simp only [card_empty, Nat.cast_zero]; positivity
  set B : ℝ := k * t ^ 2
  have hB : 0 ≤ B := by positivity
  have h1 := card_le_of_bnd ⌈B⌉₊ (T.image (γ₀⁻¹ * ·)) fun δ hδ i j ↦ by
    obtain ⟨γ, hγ, rfl⟩ := mem_image.1 hδ
    have := ((hb γ₀ h₀).mul (hb γ hγ).inv).1
    rw [show (inc γ₀)⁻¹ * x * ((inc γ)⁻¹ * x)⁻¹ = inc (γ₀⁻¹ * γ) by
      rw [map_mul, map_inv]; group] at this
    have e : (n : ℝ) * (n * (t * c) * (n * (t * c))) = B := by simp only [B, k]; ring
    rw [e] at this
    exact (this i j).trans (Nat.le_ceil B)
  rw [card_image_of_injective _ (mul_right_injective _)] at h1
  have h2 : (T.card : ℝ) ≤ (2 * ⌈B⌉₊ + 1) ^ (n * n) := by exact_mod_cast h1
  rw [pow_mul t, ← mul_pow]
  refine h2.trans (pow_le_pow_left₀ (by positivity) ?_ _)
  have h3 := Nat.ceil_lt_add_one hB
  have h4 : 1 ≤ t ^ 2 := one_le_pow₀ ht
  simp only [B] at h3
  linarith

/-- The share of `Ev` in `SL_n(ℤ/q)`. -/
def dens {q : ℕ} (Ev : Set (GQ n q)) : ℝ := (Nat.card Ev : ℝ) / Nat.card (GQ n q)

theorem dens_nonneg {q : ℕ} (Ev : Set (GQ n q)) : 0 ≤ dens Ev := by unfold dens; positivity

/-- **The kernel count** for one shift. -/
theorem ker_count {Φ : Flow (GR n)} (T : Shift Φ) {a : GR n → ℝ} (ha : Cc a)
    (ha0 : ∀ x, 0 ≤ a x) {M : ℝ} (hM : ∀ x, a x ≤ M) (q : ℕ) [NeZero q] (Ev : Set (GQ n q))
    (p₁ p₂ : GR n) {N : ℝ}
    (hN : ∀ (x : GR n) (S : Finset (GZ n)),
      (∀ γ ∈ S, bump2 a p₁ p₂ ((inc γ)⁻¹ * x) ≠ 0) → (S.card : ℝ) ≤ N)
    (S : Finset (GZ n)) (hS : ∀ γ ∈ S, red q γ ∈ Ev) :
    ∑ γ ∈ S, kavg T a (p₁⁻¹ * inc γ * p₂⁻¹) ≤
      dens Ev * ((2 * ∫ x, a x ∂haar) ^ 2 / (lat (n := n)).I fun _ ↦ 1) +
        2 * (Fintype.card (GQ n q) * (N * (M + M)) * (2 * ∫ x, a x ∂haar)) / T.m := by
  classical
  set b := bump2 a p₁ p₂
  have hb := cc_bump2 ha p₁ p₂
  have hb0 := bump2_nonneg ha0 p₁ p₂
  have hbM : ∀ x, b x ≤ M + M := fun x ↦ add_le_add (hM _) (hM _)
  have hM0 : 0 ≤ M + M := (hb0 1).trans (hbM 1)
  have hper : ∀ x, b x ≠ 0 → (lat (n := n)).per b x ≤ N * (M + M) := fun x _ ↦ by
    obtain ⟨U, hU⟩ := (lat (n := n)).fin_at hb x
    rw [(lat (n := n)).per_eq hU]
    have h1 := hN x (U.filter fun γ ↦ b (((lat (n := n)).ι γ)⁻¹ * x) ≠ 0)
      fun γ hγ ↦ (mem_filter.1 hγ).2
    rw [← sum_filter_ne_zero]
    refine (sum_le_card_nsmul _ _ (M + M) fun γ _ ↦ hbM _).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right h1 hM0
  have hpr := red_surj (n := n) (NeZero.ne q)
  obtain ⟨U, hU⟩ := Lt.exists_suppF T hb
  have key := Lt.sum_kavg T hb hpr Ev (U := U ∪ S) fun i hi j hj γ hγ ↦
    hU i hi j hj γ fun h ↦ hγ (mem_union_left _ h)
  have h1 : ∑ γ ∈ S, kavg T a (p₁⁻¹ * inc γ * p₂⁻¹) ≤
      ∑ γ ∈ U ∪ S, ind Ev (red q γ) * kavg T b ((lat (n := n)).ι γ) := by
    refine le_trans (sum_le_sum fun γ hγ ↦ ?_) (sum_le_sum_of_subset_of_nonneg
      subset_union_right fun γ _ _ ↦ mul_nonneg (ind_nonneg _ _) (kavg_nonneg T hb0 _))
    rw [ind_mem (hS γ hγ), one_mul]
    exact kavg_le_bump2 T ha ha0 p₁ p₂ _
  have h2 := Lt.sip_psec_le (pr := red q) hb hb0 (ind_nonneg {1}) (ind_le _) hper
  have h3 := Lt.sip_psec_le (pr := red q) hb hb0 (ind_nonneg Ev) (ind_le _) hper
  rw [integral_bump2 ha] at key h2 h3
  have hd : (2 * ∫ x, a x ∂haar) * (Nat.card Ev * (2 * ∫ x, a x ∂haar)) /
      Lt.vol (lat (n := n)) (GQ n q) =
      dens Ev * ((2 * ∫ x, a x ∂haar) ^ 2 / (lat (n := n)).I fun _ ↦ 1) := by
    rw [dens, Lt.vol, Nat.card_eq_fintype_card (α := GQ n q)]; ring
  rw [hd] at key
  refine h1.trans (key.trans (add_le_add le_rfl ?_))
  gcongr
  linarith

end

end DirectPart.K
