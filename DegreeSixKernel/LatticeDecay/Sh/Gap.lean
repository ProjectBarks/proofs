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

public import DegreeSixKernel.Imports
public import DegreeSixKernel.LatticeDecay.Sh.Per
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # A qualitative spectral gap for sections -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace LatticeDecay.Sh

noncomputable section

open MeasureTheory Filter Topology Finset

variable {G : Type} [Amb G]

/-- Squared distance in the fibre. -/
def d2 {Q : Type} [Fintype Q] (u v : Q → ℝ) : ℝ := dot (u - v) (u - v)

theorem d2_nonneg {Q : Type} [Fintype Q] (u v : Q → ℝ) : 0 ≤ d2 u v := dot_self_nonneg _

theorem d2_tri {Q : Type} [Fintype Q] (u v w : Q → ℝ) : d2 u w ≤ 2 * d2 u v + 2 * d2 w v := by
  have h := dot_self_nonneg ((u - v) + (w - v))
  have e : u - w = (u - v) - (w - v) := by abel
  rw [dot_add_left, dot_add_right, dot_add_right, dot_comm (w - v) (u - v)] at h
  rw [d2, e, dot_self_sub, d2, d2]; linarith

theorem cont_d2 {Q X : Type} [Fintype Q] [TopologicalSpace X] {f g : X → Q → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x ↦ d2 (f x) (g x) :=
  cont_dot (hf.sub hg) (hf.sub hg)

/-- A bump that is constant on `ball r`. -/
def plat (r : ℝ) (g : G) : ℝ := min (tent (r + 1) g) 1

theorem plat_eq {r : ℝ} {g : G} (h : g ∈ ball r) : plat r g = 1 := by
  have h' : nrm g ≤ r := h
  exact min_eq_right (le_max_of_le_left (by linarith))

theorem plat_nonneg (r : ℝ) (g : G) : 0 ≤ plat r g := le_min (tent_nonneg _ _) zero_le_one

theorem cc_plat (r : ℝ) : Cc (plat (G := G) r) :=
  ⟨(cont_tent _).min continuous_const, r + 1, fun g h ↦ tent_supp fun h0 ↦ h (by simp [plat, h0])⟩

namespace Lat

variable {Γ : Type} [Group Γ] {Λ : Lat G Γ} {Q : Type} [Fintype Q] {F : Fib Γ Q}

/-- Total squared displacement of `v` against `u` over `S`. -/
def wd (F : Fib Γ Q) (S : Finset Γ) (u v : Q → ℝ) : ℝ := ∑ δ ∈ S, d2 (F.act δ v) u

theorem cont_wd (S : Finset Γ) {X : Type} [TopologicalSpace X] {f g : X → Q → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x ↦ wd F S (f x) (g x) :=
  continuous_finsetSum _ fun δ _ ↦ cont_d2 ((F.cont_act δ).comp hg) hf

/-- `F` has no almost invariant vectors among those satisfying `P`. -/
def Rigid (F : Fib Γ Q) (P : (Q → ℝ) → Prop) : Prop :=
  ∃ (S : Finset Γ) (κ : ℝ), 0 < κ ∧ ∀ u v, P u → P v → κ * dot v v ≤ wd F S u v

theorem dsp_sec (g : G) (f : Λ.sec F) :
    (rep Λ F).dsp g f = Λ.I fun x ↦ d2 (f.1 (x * g)) (f.1 x) := rfl

theorem sum_le_per {f : G → ℝ} (hf : Cc f) (h0 : ∀ y, 0 ≤ f y) (S : Finset Γ) (y : G) :
    ∑ γ ∈ S, f ((Λ.ι γ)⁻¹ * y) ≤ Λ.per f y := by
  classical
  obtain ⟨T, hT⟩ := exists_fin_at (Λ := Λ) hf y
  rw [Λ.per_eq (T := T ∪ S) fun γ h ↦ mem_union_left _ (hT γ h)]
  exact sum_le_sum_of_subset_of_nonneg subset_union_right fun _ _ _ ↦ h0 _

theorem exists_bump (S : Finset Γ) : ∃ (b : G → ℝ) (c : ℝ), Cc b ∧ (∀ g, 0 ≤ b g) ∧
    ∫ g, b g ∂haar = 1 ∧ 0 < c ∧
      ∀ x y, Λ.chi x ≠ 0 → Λ.chi y ≠ 0 → ∀ δ ∈ S, c ≤ b (x⁻¹ * (Λ.ι δ * y)) := by
  obtain ⟨r1, h1⟩ := exists_ball_inv (G := G) (Λ.R + 1)
  obtain ⟨R, hR⟩ := Finite.exists_le fun δ : S ↦ nrm (Λ.ι δ)
  obtain ⟨r2, h2⟩ := exists_ball_mul (G := G) R (Λ.R + 1)
  obtain ⟨r3, h3⟩ := exists_ball_mul (G := G) r1 r2
  set r := max r3 0
  have hpos : 0 < ∫ g : G, plat r g ∂haar :=
    (cc_plat r).cont.integral_pos_of_hasCompactSupport_nonneg_nonzero (cc_plat r).hasSupp
      (plat_nonneg r) (x := 1)
      (by rw [plat_eq (show nrm (1 : G) ≤ r by rw [nrm_one]; exact le_max_right _ _)]; simp)
  set s := (∫ g : G, plat r g ∂haar)⁻¹
  have hs : 0 < s := inv_pos.2 hpos
  refine ⟨_, s, (cc_plat r).mul_left continuous_const, fun g ↦ mul_nonneg hs.le (plat_nonneg _ _),
    ?_, hs, fun x y hx hy δ hδ ↦ ?_⟩
  · rw [integral_const_mul]; exact inv_mul_cancel₀ hpos.ne'
  · rw [plat_eq (le_trans (α := ℝ) (h3 _ (h1 _ (Λ.chi_supp hx)) _
      (h2 _ (hR ⟨δ, hδ⟩) _ (Λ.chi_supp hy))) (le_max_left _ _)), mul_one]

theorem avg_ge {S : Finset Γ} {b : G → ℝ} (hb : Cc b) (hb0 : ∀ g, 0 ≤ b g) {c : ℝ}
    (hc : ∀ x y, Λ.chi x ≠ 0 → Λ.chi y ≠ 0 → ∀ δ ∈ S, c ≤ b (x⁻¹ * (Λ.ι δ * y)))
    (f : Λ.sec F) {x : G} (hx : Λ.chi x ≠ 0) :
    c * Λ.I (fun y ↦ wd F S (f.1 x) (f.1 y)) ≤ ∫ g, b g * d2 (f.1 (x * g)) (f.1 x) ∂haar := by
  classical
  have hD : Continuous fun y ↦ d2 (f.1 y) (f.1 x) := cont_d2 (sec_cont f) continuous_const
  have hcc : Cc fun y ↦ b (x⁻¹ * y) * d2 (f.1 y) (f.1 x) := (hb.shiftL _).mul_right hD
  have e : ∫ g, b g * d2 (f.1 (x * g)) (f.1 x) ∂haar =
      Λ.I (Λ.per fun y ↦ b (x⁻¹ * y) * d2 (f.1 y) (f.1 x)) := by
    rw [Λ.I_per hcc, ← integral_left x fun y ↦ b (x⁻¹ * y) * d2 (f.1 y) (f.1 x)]
    simp
  rw [e, ← I_cmul]
  refine Λ.I_mono (continuous_const.mul (cont_wd S continuous_const (sec_cont f)))
    (Λ.cont_per hcc) fun y hy ↦ ?_
  refine le_trans ?_ (sum_le_per hcc (fun _ ↦ mul_nonneg (hb0 _) (d2_nonneg _ _))
    (S.image (·⁻¹)) y)
  rw [sum_image fun _ _ _ _ h ↦ inv_injective h, wd, mul_sum]
  refine sum_le_sum fun δ hδ ↦ ?_
  rw [map_inv, inv_inv, sec_equiv]
  exact mul_le_mul_of_nonneg_right (hc x y hx hy δ hδ) (d2_nonneg _ _)

/-- Almost invariant sections with values satisfying a rigid condition are small. -/
theorem exists_gap' (P : Λ.sec F → Prop) (S : Finset Γ) {κ : ℝ} (hκ : 0 < κ)
    (hS : ∀ f, P f → ∀ x, κ * sip f f ≤ Λ.I fun y ↦ wd F S (f.1 x) (f.1 y)) :
    ∃ (K : Set G) (C : ℝ), IsCompact K ∧
    ∀ (f : Λ.sec F) (ε : ℝ), P f → (∀ g ∈ K, (rep Λ F).dsp g f ≤ ε) →
      (rep Λ F).n2 f ≤ C * ε := by
  obtain ⟨b, c, hb, hb0, hb1, hc0, hc⟩ := exists_bump (Λ := Λ) S
  obtain ⟨r, hr⟩ := hb.supp
  have hθ : 0 < c * κ * Λ.I fun _ ↦ 1 := mul_pos (mul_pos hc0 hκ) Λ.vol_pos
  refine ⟨ball r, 1 / (c * κ * Λ.I fun _ ↦ 1), isCompact_ball r, fun f ε hf hε ↦ ?_⟩
  have hF : Continuous (Function.uncurry fun x g ↦ d2 (f.1 (x * g)) (f.1 x)) :=
    cont_d2 ((sec_cont f).comp (continuous_fst.mul continuous_snd))
      ((sec_cont f).comp continuous_fst)
  have hcont : Continuous fun g ↦ (rep Λ F).dsp g f :=
    Λ.cont_I (F := fun g x ↦ d2 (f.1 (x * g)) (f.1 x))
      (cont_d2 ((sec_cont f).comp (continuous_snd.mul continuous_fst))
        ((sec_cont f).comp continuous_snd))
  have h1 : ∫ g, b g * (rep Λ F).dsp g f ∂haar ≤ ∫ g, b g * ε ∂haar := by
    refine integral_mono (hb.mul_right hcont).int (hb.int.mul_const _) fun g ↦ ?_
    by_cases hg : b g = 0
    · simp [hg]
    exact mul_le_mul_of_nonneg_left (hε g (hr g hg)) (hb0 g)
  rw [integral_mul_const, hb1, one_mul] at h1
  simp only [dsp_sec] at h1
  rw [← Λ.I_param hb hF] at h1
  have h2 : Λ.I (fun _ ↦ c * (κ * sip f f)) ≤ _ := Λ.I_mono continuous_const
    (cont_param hb hF) fun x hx ↦ le_trans (mul_le_mul_of_nonneg_left (hS f hf x) hc0.le)
      (avg_ge hb hb0 hc f hx)
  rw [I_const] at h2
  change sip f f ≤ _
  rw [one_div_mul_eq_div, le_div_iff₀ hθ]
  linarith

theorem exists_gap {P : (Q → ℝ) → Prop} (hP : Rigid F P) : ∃ (K : Set G) (C : ℝ), IsCompact K ∧
    ∀ (f : Λ.sec F) (ε : ℝ), (∀ x, P (f.1 x)) → (∀ g ∈ K, (rep Λ F).dsp g f ≤ ε) →
      (rep Λ F).n2 f ≤ C * ε := by
  obtain ⟨S, κ, hκ, hS⟩ := hP
  refine exists_gap' _ S hκ fun f hf x ↦ ?_
  rw [sip, ← I_cmul]
  exact Λ.I_mono (continuous_const.mul (cont_prod f f))
    (cont_wd S continuous_const (sec_cont f)) fun y _ ↦ hS _ _ (hf x) (hf y)

end Lat

end

end LatticeDecay.Sh
end
