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

public import QuaternionKernel.Criterion.Unfold

/-!
# Sections built from one profile

`sec φ c x = ∑_g φ(g⁻¹ x) • c g`. With `c g = σ g v` on `H` and `0` outside, this is an
equivariant section of the bundle induced from `σ`.
-/

@[expose] public section

namespace QuaternionKernel.Criterion

open MeasureTheory Finset Crit Filter

noncomputable section

set_option linter.unusedSectionVars false

variable {Γ X : Type} [Group Γ] [MulAction Γ X] [MeasurableSpace X]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem wv_congr {ν : Measure X} {p : X → ℝ} {Ψ Φ : X → E} (h : ∀ x, p x ≠ 0 → Ψ x = Φ x) :
    wv ν p Ψ = wv ν p Φ :=
  integral_congr_ae (ae_of_all _ fun x => by
    by_cases hx : p x = 0
    · simp [hx]
    · simp [h x hx])

open Classical in
/-- Coefficients of the section started at `v`. -/
def coef {H : Subgroup Γ} (σ : URep H E) (v : E) (g : Γ) : E :=
  if h : g ∈ H then σ ⟨g, h⟩ v else 0

theorem coef_coe {H : Subgroup Γ} (σ : URep H E) (v : E) (h : H) : coef σ v h = σ h v := by
  simp [coef]

theorem coef_of_notMem {H : Subgroup Γ} (σ : URep H E) (v : E) {g : Γ} (h : g ∉ H) :
    coef σ v g = 0 := by simp [coef, h]

theorem coef_mul {H : Subgroup Γ} (σ : URep H E) (v : E) (h : H) (g : Γ) :
    coef σ v (h * g) = σ h (coef σ v g) := by
  by_cases hg : g ∈ H
  · rw [show (h * g : Γ) = ((h * ⟨g, hg⟩ : H) : Γ) from rfl, coef_coe,
      show coef σ v g = σ ⟨g, hg⟩ v from coef_coe σ v ⟨g, hg⟩, map_mul]; rfl
  · rw [coef_of_notMem σ v hg, coef_of_notMem σ v (by rwa [H.mul_mem_cancel_left h.2]), map_zero]

theorem norm_coef_le {H : Subgroup Γ} (σ : URep H E) (v : E) (g : Γ) : ‖coef σ v g‖ ≤ ‖v‖ := by
  unfold coef; split_ifs <;> simp

namespace Space

/-- A finite combination of translates of `φ`. -/
def comb (B : Finset Γ) (φ : X → ℝ) (c : Γ → E) (x : X) : E := ∑ g ∈ B, tr g φ x • c g

/-- The section with profile `φ` and coefficients `c`. -/
def sec (φ : X → ℝ) (c : Γ → E) (x : X) : E := ∑ᶠ g : Γ, tr g φ x • c g

theorem sec_eq {B : Finset Γ} {φ : X → ℝ} (c : Γ → E) {x : X}
    (hB : ∀ g, tr g φ x ≠ 0 → g ∈ B) : sec φ c x = comb B φ c x :=
  finsum_eq_sum_of_support_subset _ fun g hg => hB g fun h0 => hg (by simp [h0])

variable (Z : Space Γ X)

theorem wv_tr (g : Γ) (p : X → ℝ) (Ψ : X → E) : wv Z.ν (tr g p) Ψ = wv Z.ν p fun x => Ψ (g • x) := by
  rw [wv, wv, ← Z.integral_smul' g]
  simp [tr]

variable {Z}

theorem Tame.bdd_comb {φ : X → ℝ} (hφ : Z.Tame φ) (B : Finset Γ) (c : Γ → E) :
    Bdd (comb B φ c) :=
  Bdd.sum B fun g _ => (Z.bdd_tr hφ.bdd' g).comp (φ := fun r : ℝ => r • c g) (by fun_prop)
    fun C => ⟨C * ‖c g‖, fun r hr => by rw [norm_smul]; gcongr⟩

theorem Tame.wv_comb {φ p : X → ℝ} (hφ : Z.Tame φ) (hp : Wt Z.ν p) (B : Finset Γ) (c : Γ → E) :
    wv Z.ν p (comb B φ c) = ∑ g ∈ B, wm Z.ν p (tr g φ) • c g := by
  simp only [wv, comb, smul_sum, smul_smul]
  rw [integral_finsetSum B fun g _ => (hp.mul (Z.bdd_tr hφ.bdd' g)).smul_const _]
  exact sum_congr rfl fun g _ => integral_smul_const _ _

/-- Weighted means of a section against a weight supported in a ball. -/
theorem Tame.wv_sec {φ p : X → ℝ} (hφ : Z.Tame φ) (hp : Wt Z.ν p) {z : X} {R : ℝ}
    (hR : ∀ x, p x ≠ 0 → Z.d z x ≤ R) (c : Γ → E) :
    ∃ B : Finset Γ, (∀ g x, p x ≠ 0 → tr g φ x ≠ 0 → g ∈ B) ∧
      wv Z.ν p (sec φ c) = ∑ g ∈ B, wm Z.ν p (tr g φ) • c g := by
  obtain ⟨B, hB⟩ := hφ.local_fin z R
  exact ⟨B, fun g x hx => hB g x (hR x hx),
    (wv_congr fun x hx => sec_eq c fun g => hB g x (hR x hx)).trans (hφ.wv_comb hp B c)⟩

theorem Tame.norm_sec_le {φ : X → ℝ} (hφ : Z.Tame φ) (c : Γ → E) {B : Finset Γ} {x : X} (hB : ∀ g, tr g φ x ≠ 0 → g ∈ B) :
    ‖sec φ c x‖ ≤ ∑ g ∈ B, tr g φ x * ‖c g‖ := by
  rw [sec_eq c hB]
  refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun g _ => ?_)
  rw [norm_smul, tr, Real.norm_of_nonneg (hφ.wt.nonneg _)]

theorem Tame.bdd_sec {φ : X → ℝ} (hφ : Z.Tame φ) {c : Γ → E} {M : ℝ} (hM : 0 ≤ M)
    (hc : ∀ g, ‖c g‖ ≤ M) : Bdd (sec φ c) := by
  obtain ⟨S, hS⟩ := hφ.supp
  obtain ⟨C, -, hC⟩ := hφ.per_le
  refine ⟨stronglyMeasurable_of_tendsto atTop
    (f := fun n : ℕ => comb (Z.near Z.o n) φ c)
    (fun n => (hφ.bdd_comb _ c).meas) (tendsto_pi_nhds.2 fun x => ?_), C * M, fun x => ?_⟩
  · obtain ⟨n₀, hn₀⟩ := exists_nat_ge (S + Z.d Z.o x)
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop n₀).mono fun n hn => ?_)
    exact sec_eq c fun g hg => Z.mem_near.2
      ((Z.d_le' (Tame.tr_supp hS hg) le_rfl).trans (hn₀.trans (Nat.cast_le.2 hn)))
  · refine (hφ.norm_sec_le c (B := Z.near x S) fun g hg =>
      Z.mem_near.2 (Tame.tr_supp hS hg)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hC (Z.near x S) x) hM)
    rw [sum_mul]
    exact sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (hc g) (hφ.wt.nonneg _)

theorem Tame.sec_smul {φ : X → ℝ} (hφ : Z.Tame φ) {c : Γ → E} (h : Γ) (L : E ≃ₗᵢ[ℂ] E)
    (hc : ∀ g, c (h * g) = L (c g)) (x : X) : sec φ c (h • x) = L (sec φ c x) := by
  classical
  have et : ∀ g, tr (h * g) φ (h • x) = tr g φ x := fun g => by simp [tr, mul_smul]
  set B := (hφ.finite x).toFinset
  have hB : ∀ g, tr g φ x ≠ 0 → g ∈ B := fun g hg => (hφ.finite x).mem_toFinset.2 hg
  rw [sec_eq c hB, sec_eq c (B := B.image (h * ·)) fun g hg =>
    mem_image.2 ⟨h⁻¹ * g, hB _ (by rwa [← et, mul_inv_cancel_left]), mul_inv_cancel_left _ _⟩]
  simp only [comb, sum_image (mul_right_injective h).injOn, map_sum, et, hc]
  exact sum_congr rfl fun g _ => (L.map_smul_of_tower _ _).symm

/-- One step on sections. -/
theorem Tame.wv_k_sec {φ : X → ℝ} (hφ : Z.Tame φ) (c : Γ → E) (x : X) :
    wv Z.ν (Z.k x) (sec φ c) = sec (Z.step φ) c x := by
  obtain ⟨B, hB, e⟩ := hφ.wv_sec (Z.wt_k x) (Z.k_supp x) c
  rw [e, sec_eq c (B := B) fun g hg => ?_]
  · simp only [comb, ← Z.step_tr]; rfl
  · rw [← Z.step_tr] at hg
    obtain ⟨y, hk, hy⟩ := Z.exists_of_step_ne hg
    exact hB g y hk hy

end Space

end

end QuaternionKernel.Criterion
