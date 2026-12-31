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

public import Fried.NormalForm.Compare
public import Fried.NormalForm.Shear
public import Fried.NormalForm.Split

/-! `TwistUnique` follows from a statement about one lifted strip: the deck transformation of a
core curve is well behaved, and a lifted strip of any annulus in the same class cuts the
universal cover in the same way far from the strips. -/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Fried.NormalForm

open Set Filter Topology
open Fried.Growth (core coe_int exists_loopLift_of_homotopic)
open Fried.Invariance (Cov Deck pr pr_smul smul_inj above pr_above lift_unique LoopLift)

noncomputable section

/-- The deck transformation of every core curve has infinite order and generates a root-closed
cyclic group. -/
def CoreGood : Prop :=
  ∀ (a b : ℕ) (Q : Type) (G : HalfGluing (Fin a) (Fin b) Q) (S : Surface)
    (R : HalfRealization G S) (v : Fin a ⊕ Fin b) (M : LStrip (annulus R v)), DeckGood M.γ

/-- A lifted strip of an arbitrary annulus advancing like a lifted cylinder of the gluing cuts
the cover in the same way outside a periodic neighborhood of the cylinder. -/
def SidesAgree : Prop :=
  ∀ (a b : ℕ) (Q : Type) (G : HalfGluing (Fin a) (Fin b) Q) (S : Surface)
    (R : HalfRealization G S) (v : Fin a ⊕ Fin b) (M : LStrip (annulus R v)) (N : Annulus S)
    (L : LStrip N) (r : Bool) (η η' : Cov S → ℝ), Aligned M L r → M.IsEta η → L.IsEta η' →
    ∃ C : Set (Cov S), IsCompact C ∧ ∀ u, u ∉ zone M.γ C → sd (η u) = sd (nrm r (η' u))

variable {S : Surface}

lemma exists_aligned {N N' : Annulus S} (M : LStrip N) (h : SameClass N.core N'.core) :
    ∃ (L : LStrip N') (r : Bool), Aligned M L r := by
  rcases h with h | h
  · obtain ⟨q, hq⟩ := exists_loopLift_of_homotopic h M.loopLift_core
    obtain ⟨L, hL⟩ := LStrip.exists_of N' 0 (1 / 2) (q 0) (by
      rw [hq.proj 0 (by norm_num), Ann.core_eq_circle, Ann.circle_apply])
    have e := lift_unique (g₁ := fun t : unitInterval => q t)
      (g₂ := fun t => L.f t (1 / 2)) (hq.cont.comp continuous_subtype_val) (by fun_prop)
      (fun t => by rw [hq.proj t t.2, L.proj, Ann.core_eq_circle, Ann.circle_apply]) 0 hL.symm
    have e1 : q 1 = L.f 1 (1 / 2) := congrFun e 1
    refine ⟨L, false, smul_inj (u := q 0) ?_⟩
    change L.γ • q 0 = _
    rw [← hq.close, e1, ← hL, ← L.per, zero_add]
  · obtain ⟨q, hq⟩ := exists_loopLift_of_homotopic h M.loopLift_core
    have hp : ∀ t ∈ Icc (0 : ℝ) 1, pr (q t) = Ann.P N' (-t) (1 / 2) := fun t ht => by
      rw [hq.proj t ht, Loop.rev_apply, ← AddCircle.coe_neg, Ann.core_eq_circle, Ann.circle_apply]
    obtain ⟨L, hL⟩ := LStrip.exists_of N' 0 (1 / 2) (q 0) (by simpa using hp 0 (by norm_num))
    have e := lift_unique (g₁ := fun t : unitInterval => q t)
      (g₂ := fun t => L.f (-t) (1 / 2)) (hq.cont.comp continuous_subtype_val) (by fun_prop)
      (fun t => by rw [hp t t.2, L.proj]) 0 (by simpa using hL.symm)
    have e1 : q 1 = L.f (-1) (1 / 2) := congrFun e 1
    refine ⟨L, true, smul_inj (u := q 0) ?_⟩
    change L.γ⁻¹ • q 0 = _
    rw [← hq.close, e1, ← hL, inv_smul_eq_iff, ← L.per]; norm_num

lemma homotopic_rtwist_of {N : Annulus S} {pos : Bool} {τ : ℝ → ℝ} (hτ : Profile (sgn pos) τ)
    {f : S ≃ₜ S} (hf : Ann.IsTwistIn N τ f) : (toC f).Homotopic (rtwist N (sg pos)) :=
  Ann.homotopic_of_isTwistIn (g := rtwist N (sg pos)) (coe_int (sg pos)) (coe_sg pos ▸ hτ)
    (profile_rprof _) hf ⟨fun θ _ ht => Ann.shift_P N (profile_rprof _) (coe_int _) θ ht,
      fun _ h => Ann.shift_out N _ h⟩

/-- **Reduction of `TwistUnique`.** -/
theorem twistUnique_of (hG : CoreGood) (hS : SidesAgree) : TwistUnique := by
  intro a b Q G S R v c f t _ hc hf ht
  obtain ⟨N, τ, hcN, -, hτ, hf⟩ := exists_isTwistIn hf
  obtain ⟨M, -⟩ := LStrip.exists_of (annulus R v) 0 0 _ (pr_above _)
  obtain ⟨L, r, hr⟩ := exists_aligned (N' := N) M (hc.symm.trans hcN)
  obtain ⟨η, hη⟩ := M.exists_isEta
  obtain ⟨η', hη'⟩ := L.exists_isEta
  have hγ := hG a b Q G S R v M
  obtain ⟨C, hC, hag⟩ := hS a b Q G S R v M N L r η η' hr hη hη'
  have := noncompact_cov hγ.inf
  have h1 := homotopic_rtwist_of hτ hf
  have h2 := homotopic_rtwist_of (profile_lin _)
    (f := t) (by rw [eq_shear ht]; exact isTwistIn_shear R v)
  refine h1.trans (ContinuousMap.Homotopic.trans ?_ h2.symm)
  refine (homotopic_rtwist M L hr hη hη' hγ (hC.union L.isCompact_cell) (fun u hu => ?_)
    (fun u hu => hag u fun h => hu (zone_mono subset_union_left h)) _
    (homotopic_of_push_eq R fillsCubes)).symm
  obtain ⟨θ, rfl⟩ := hη'.half_iff.1 hu
  rw [← hr, zone_gen]
  exact zone_mono subset_union_right (L.half_mem_zone θ)

end
end Fried.NormalForm
