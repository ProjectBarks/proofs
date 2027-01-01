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
public import DegreeSixKernel.LatticeDecay.Sh.Haar
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Cocompact lattices and cutoffs -/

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

/-- A cocompact lattice in `G`. -/
structure Lat (G Γ : Type) [Amb G] [Group Γ] where
  ι : Γ →* G
  fin : ∀ r : ℝ, {γ | ι γ ∈ ball r}.Finite
  R : ℝ
  cov : ∀ x : G, ∃ γ, ι γ * x ∈ ball R

/-- A continuous function supported in a ball. -/
structure Cc (f : G → ℝ) : Prop where
  cont : Continuous f
  supp : ∃ r, ∀ x, f x ≠ 0 → x ∈ ball r

theorem Cc.hasSupp {f : G → ℝ} (h : Cc f) : HasCompactSupport f :=
  supp_of_ball h.supp

theorem Cc.int {f : G → ℝ} (h : Cc f) : Integrable f haar := int_of h.cont h.hasSupp

theorem Cc.mul_right {f g : G → ℝ} (h : Cc f) (hg : Continuous g) : Cc fun x ↦ f x * g x :=
  ⟨h.cont.mul hg, h.supp.imp fun _ h x hx ↦ h x (left_ne_zero_of_mul hx)⟩

theorem Cc.mul_left {f g : G → ℝ} (h : Cc f) (hg : Continuous g) : Cc fun x ↦ g x * f x :=
  ⟨hg.mul h.cont, h.supp.imp fun _ h x hx ↦ h x (right_ne_zero_of_mul hx)⟩

theorem Cc.add {f g : G → ℝ} (h : Cc f) (h' : Cc g) : Cc fun x ↦ f x + g x := by
  obtain ⟨r, hr⟩ := h.supp
  obtain ⟨s, hs⟩ := h'.supp
  refine ⟨h.cont.add h'.cont, max r s, fun x hx ↦ ?_⟩
  by_cases h0 : f x = 0
  · exact le_trans (α := ℝ) (hs x (by simpa [h0] using hx)) (le_max_right _ _)
  · exact le_trans (α := ℝ) (hr x h0) (le_max_left _ _)

theorem Cc.sub {f g : G → ℝ} (h : Cc f) (h' : Cc g) : Cc fun x ↦ f x - g x := by
  obtain ⟨r, hr⟩ := h.supp
  obtain ⟨s, hs⟩ := h'.supp
  refine ⟨h.cont.sub h'.cont, max r s, fun x hx ↦ ?_⟩
  by_cases h0 : f x = 0
  · exact le_trans (α := ℝ) (hs x (by simpa [h0] using hx)) (le_max_right _ _)
  · exact le_trans (α := ℝ) (hr x h0) (le_max_left _ _)

theorem cc_tent (r : ℝ) : Cc (tent (G := G) r) := ⟨cont_tent r, r, fun _ ↦ tent_supp⟩

theorem cc_sum {ι : Type*} (s : Finset ι) {f : ι → G → ℝ} (h : ∀ i ∈ s, Cc (f i)) :
    Cc fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using continuous_const, 0, by simp⟩
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj ↦ h j (mem_insert_of_mem hj))

theorem exists_ball_mul (r s : ℝ) : ∃ t, ∀ x ∈ ball (G := G) r, ∀ y ∈ ball s, x * y ∈ ball t := by
  obtain ⟨t, ht⟩ := exists_ball (((isCompact_ball (G := G) r).prod (isCompact_ball s)).image
    (continuous_fst.mul continuous_snd))
  exact ⟨t, fun x hx y hy ↦ ht ⟨(x, y), ⟨hx, hy⟩, rfl⟩⟩

theorem exists_ball_inv (r : ℝ) : ∃ t, ∀ x ∈ ball (G := G) r, x⁻¹ ∈ ball t := by
  obtain ⟨t, ht⟩ := exists_ball ((isCompact_ball (G := G) r).image continuous_inv)
  exact ⟨t, fun x hx ↦ ht ⟨x, hx, rfl⟩⟩

theorem Cc.shiftL {f : G → ℝ} (h : Cc f) (g : G) : Cc fun x ↦ f (g * x) := by
  obtain ⟨r, hr⟩ := h.supp
  obtain ⟨t, ht⟩ := exists_ball_mul (G := G) (nrm g⁻¹) r
  exact ⟨h.cont.comp (continuous_const_mul g), t, fun x hx ↦ by
    simpa using ht _ (le_refl (nrm g⁻¹)) _ (hr _ hx)⟩

theorem Cc.shiftR {f : G → ℝ} (h : Cc f) (g : G) : Cc fun x ↦ f (x * g) := by
  obtain ⟨r, hr⟩ := h.supp
  obtain ⟨t, ht⟩ := exists_ball_mul (G := G) r (nrm g⁻¹)
  exact ⟨h.cont.comp (continuous_mul_const g), t, fun x hx ↦ by
    simpa using ht _ (hr _ hx) _ (le_refl (nrm g⁻¹))⟩

namespace Lat

variable {Γ : Type} [Group Γ] (Λ : Lat G Γ)

/-- The lattice points in a ball. -/
def pts (r : ℝ) : Finset Γ := (Λ.fin r).toFinset

theorem mem_pts {r : ℝ} {γ : Γ} : γ ∈ Λ.pts r ↔ Λ.ι γ ∈ ball r := Set.Finite.mem_toFinset _

/-- Periodization. -/
def per (f : G → ℝ) (x : G) : ℝ := ∑ᶠ γ, f ((Λ.ι γ)⁻¹ * x)

theorem per_inv (f : G → ℝ) (δ : Γ) (x : G) : Λ.per f (Λ.ι δ * x) = Λ.per f x := by
  unfold per
  rw [← finsum_comp_equiv (Equiv.mulLeft δ)]
  simp [mul_assoc]

/-- Uniformly finite support of the periodization on a ball. -/
theorem exists_fin {f : G → ℝ} (hf : Cc f) (s : ℝ) :
    ∃ T : Finset Γ, ∀ x ∈ ball s, ∀ γ, f ((Λ.ι γ)⁻¹ * x) ≠ 0 → γ ∈ T := by
  obtain ⟨r, hr⟩ := hf.supp
  obtain ⟨r', hr'⟩ := exists_ball_inv (G := G) r
  obtain ⟨t, ht⟩ := exists_ball_mul (G := G) s r'
  exact ⟨Λ.pts t, fun x hx γ h ↦ Λ.mem_pts.2 (by simpa using ht x hx _ (hr' _ (hr _ h)))⟩

theorem per_eq {f : G → ℝ} {x : G} {T : Finset Γ} (h : ∀ γ, f ((Λ.ι γ)⁻¹ * x) ≠ 0 → γ ∈ T) :
    Λ.per f x = ∑ γ ∈ T, f ((Λ.ι γ)⁻¹ * x) :=
  finsum_eq_sum_of_support_subset _ fun γ hγ ↦ h γ hγ

theorem cont_per {f : G → ℝ} (hf : Cc f) : Continuous (Λ.per f) := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  obtain ⟨T, hT⟩ := Λ.exists_fin hf (nrm x + 1)
  have : Continuous fun y ↦ ∑ γ ∈ T, f ((Λ.ι γ)⁻¹ * y) :=
    continuous_finsetSum _ fun γ _ ↦ (hf.shiftL _).cont
  refine this.continuousAt.congr ?_
  filter_upwards [(isOpen_lt cont_nrm continuous_const).mem_nhds
    (show nrm x < nrm x + 1 by linarith)] with y hy
  exact (Λ.per_eq (hT y (le_of_lt (α := ℝ) hy))).symm

theorem per_nonneg {f : G → ℝ} (hf : ∀ x, 0 ≤ f x) (x : G) : 0 ≤ Λ.per f x :=
  finsum_nonneg fun _ ↦ hf _

theorem per_pos (x : G) : 0 < Λ.per (tent (Λ.R + 1)) x := by
  obtain ⟨γ, hγ⟩ := Λ.cov x
  obtain ⟨T, hT⟩ := Λ.exists_fin (cc_tent (Λ.R + 1)) (nrm x)
  have hT := hT x (le_refl (nrm x))
  rw [Λ.per_eq hT]
  have h : 0 < tent (Λ.R + 1) ((Λ.ι γ⁻¹)⁻¹ * x) := by
    rw [map_inv, inv_inv]; exact tent_pos (lt_of_le_of_lt hγ (by linarith))
  exact sum_pos' (fun _ _ ↦ tent_nonneg _ _) ⟨_, hT _ h.ne', h⟩

/-- The cutoff. -/
def chi (x : G) : ℝ := tent (Λ.R + 1) x / Λ.per (tent (Λ.R + 1)) x

theorem chi_nonneg (x : G) : 0 ≤ Λ.chi x := div_nonneg (tent_nonneg _ _) (Λ.per_pos x).le

theorem chi_supp {x : G} (h : Λ.chi x ≠ 0) : x ∈ ball (Λ.R + 1) :=
  tent_supp fun h0 ↦ h (by rw [chi, h0, zero_div])

theorem cc_chi : Cc Λ.chi :=
  ⟨(cont_tent _).div (Λ.cont_per (cc_tent _)) fun x ↦ (Λ.per_pos x).ne', _, fun _ ↦ Λ.chi_supp⟩

theorem per_chi (x : G) : Λ.per Λ.chi x = 1 := by
  have : ∀ γ, Λ.chi ((Λ.ι γ)⁻¹ * x) =
      tent (Λ.R + 1) ((Λ.ι γ)⁻¹ * x) * (Λ.per (tent (Λ.R + 1)) x)⁻¹ := fun γ ↦ by
    rw [chi, ← map_inv, per_inv, map_inv, div_eq_mul_inv]
  conv_lhs => rw [per]
  simp only [this]
  rw [← finsum_mul]
  exact mul_inv_cancel₀ (Λ.per_pos x).ne'

/-- The integral over the quotient. -/
def I (f : G → ℝ) : ℝ := ∫ x, Λ.chi x * f x ∂haar

theorem int_I {f : G → ℝ} (hf : Continuous f) : Integrable (fun x ↦ Λ.chi x * f x) haar :=
  (Λ.cc_chi.mul_right hf).int

/-- Invariance under `Γ`. -/
def Inv (f : G → ℝ) : Prop := ∀ γ x, f (Λ.ι γ * x) = f x

/-- Unfolding. -/
theorem I_per {f : G → ℝ} (hf : Cc f) : Λ.I (Λ.per f) = ∫ x, f x ∂haar := by
  obtain ⟨T, hT⟩ := Λ.exists_fin hf (Λ.R + 1)
  obtain ⟨S, hS⟩ : ∃ S : Finset Γ, ∀ x, f x ≠ 0 → ∀ γ, Λ.chi (Λ.ι γ * x) ≠ 0 → γ ∈ S := by
    obtain ⟨r, hr⟩ := hf.supp
    obtain ⟨r', hr'⟩ := exists_ball_inv (G := G) r
    obtain ⟨t, ht⟩ := exists_ball_mul (G := G) (Λ.R + 1) r'
    exact ⟨Λ.pts t, fun x hx γ h ↦ Λ.mem_pts.2 (by
      simpa using ht _ (Λ.chi_supp h) _ (hr' _ (hr _ hx)))⟩
  classical
  have e1 : ∀ x, Λ.chi x * Λ.per f x = ∑ γ ∈ T ∪ S, Λ.chi x * f ((Λ.ι γ)⁻¹ * x) := fun x ↦ by
    by_cases hx : Λ.chi x = 0
    · simp [hx]
    · rw [← mul_sum, Λ.per_eq fun γ h ↦ mem_union_left _ (hT x (Λ.chi_supp hx) γ h)]
  have e2 : ∀ x, f x = ∑ γ ∈ T ∪ S, Λ.chi (Λ.ι γ * x) * f x := fun x ↦ by
    by_cases hx : f x = 0
    · simp [hx]
    · rw [← sum_mul]
      have := Λ.per_chi x
      rw [per, ← finsum_comp_equiv (Equiv.inv Γ)] at this
      simp only [Equiv.inv_apply, map_inv, inv_inv] at this
      rw [finsum_eq_sum_of_support_subset _ (s := T ∪ S) fun γ h ↦
        mem_union_right _ (hS x hx γ h)] at this
      rw [this, one_mul]
  rw [I]
  simp only [e1]
  rw [integral_finsetSum _ fun γ _ ↦ Λ.int_I (hf.shiftL _).cont]
  conv_rhs => rw [funext e2]
  rw [integral_finsetSum _ fun γ _ ↦ ((Λ.cc_chi.shiftL _).mul_right hf.cont).int]
  refine sum_congr rfl fun γ _ ↦ ?_
  rw [← integral_left (Λ.ι γ)]
  simp

theorem I_right {f : G → ℝ} (hf : Continuous f) (hi : Λ.Inv f) (g : G) :
    Λ.I (fun x ↦ f (x * g)) = Λ.I f := by
  have hc : Cc fun x ↦ Λ.chi (x * g⁻¹) * f x := (Λ.cc_chi.shiftR _).mul_right hf
  have e : (fun x ↦ f (x * g)) = Λ.per fun x ↦ Λ.chi x * f (x * g) := by
    funext x
    have : ∀ γ, Λ.chi ((Λ.ι γ)⁻¹ * x) * f ((Λ.ι γ)⁻¹ * x * g) =
        Λ.chi ((Λ.ι γ)⁻¹ * x) * f (x * g) := fun γ ↦ by rw [mul_assoc, ← map_inv, hi]
    simp only [per, this]
    rw [← finsum_mul, ← per, per_chi, one_mul]
  have e' : f = Λ.per fun x ↦ Λ.chi (x * g⁻¹) * f x := by
    funext x
    have : ∀ γ, Λ.chi ((Λ.ι γ)⁻¹ * x * g⁻¹) * f ((Λ.ι γ)⁻¹ * x) =
        Λ.chi ((Λ.ι γ)⁻¹ * (x * g⁻¹)) * f x := fun γ ↦ by rw [mul_assoc, ← map_inv, hi]
    simp only [per, this]
    rw [← finsum_mul, ← per, per_chi, one_mul]
  rw [e, Λ.I_per (Λ.cc_chi.mul_right (g := fun x ↦ f (x * g)) (hf.comp (continuous_mul_const g)))]
  conv_rhs => rw [e']
  rw [Λ.I_per hc, ← integral_right g fun x ↦ Λ.chi (x * g⁻¹) * f x]
  simp

/-- A finite-index subgroup of a cocompact lattice is one. -/
theorem exists_sub (H : Subgroup Γ) [H.FiniteIndex] :
    ∃ Λ' : Lat G H, Λ'.ι = Λ.ι.comp H.subtype := by
  obtain ⟨R, hR⟩ := Finite.exists_le fun q : Γ ⧸ H ↦ nrm (Λ.ι q.out)⁻¹
  obtain ⟨t, ht⟩ := exists_ball_mul (G := G) R Λ.R
  refine ⟨⟨Λ.ι.comp H.subtype, fun r ↦
    Set.Finite.preimage (f := fun h : H ↦ (h : Γ)) Subtype.val_injective.injOn (Λ.fin r), t,
    fun x ↦ ?_⟩, rfl⟩
  obtain ⟨γ, hγ⟩ := Λ.cov x
  let q : Γ ⧸ H := (γ : Γ ⧸ H)
  have hq : q.out⁻¹ * γ ∈ H := QuotientGroup.eq.1 (QuotientGroup.out_eq' q)
  refine ⟨⟨_, hq⟩, ?_⟩
  have := ht _ (hR q) _ hγ
  simpa [mul_assoc] using this

end Lat

end

end LatticeDecay.Sh
end
