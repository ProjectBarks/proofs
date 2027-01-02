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

public import HomologyGrowth.ReductionTheory.ICob
public import HomologyGrowth.AcyclicityTheory.Subdiv

@[expose] public section

/-!
# Brown's criterion and finitely many orbits from a thickening map
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ReductionTheory.IC

open Matrix Shared Topology

noncomputable section

variable {n a : ℕ}

/-- `g` carries the standard form to within `c` of `F`. -/
def Fit (c : ℝ) (F : Fr n) (g : GQ n) : Prop :=
  ∀ v, nsq v ≤ c * F.q (mr (gm g) *ᵥ v) ∧ F.q (mr (gm g) *ᵥ v) ≤ c * nsq v

theorem Fit.trans {c K : ℝ} {F G : Fr n} {g : GQ n} (hc : 0 ≤ c) (hK : 0 ≤ K) (h : Fit c F g)
    (H : Cmp K F G) : Fit (c * K) G g := fun v => by
  constructor
  · rw [mul_assoc]; exact (h v).1.trans (mul_le_mul_of_nonneg_left (H.1 _) hc)
  · rw [mul_comm c, mul_assoc]
    exact (H.2 _).trans (mul_le_mul_of_nonneg_left (h v).2 hK)

theorem mv_mul (g h : GQ n) (v : VR n) : mr (gm (g * h)) *ᵥ v = mr (gm g) *ᵥ mr (gm h) *ᵥ v := by
  rw [gm_mul, mr_mul, mulVec_mulVec]

variable (D : IDat n a)

theorem finite_bd (c : ℝ) : {g : D.Γ | ∀ v, nsq (mr (gm g.1) *ᵥ v) ≤ c * nsq v}.Finite := by
  let f : D.Γ → Fin n → VQ n := fun g j => gm g.1 *ᵥ Pi.single j 1
  have hf : Function.Injective f := fun g h e => by
    refine Subtype.ext (Units.ext (Matrix.ext fun i j => ?_))
    have := congrFun e j
    simp only [f, col_eq] at this
    exact congrFun this i
  refine Set.Finite.of_finite_image (f := f) ((finite_pi' ((finite_ball c).image
    zq)).subset ?_) hf.injOn
  rintro _ ⟨g, hg, rfl⟩ j
  have h1 : gm g.1 *ᵥ Pi.single j 1 ∈ im g.1 L0 := mv_mem_im.2 (single_mem j)
  rw [g.2.2] at h1
  obtain ⟨z, hz⟩ := exists_zq h1
  refine ⟨z, ?_, hz⟩
  change nsq (zr z) ≤ _
  have h3 := hg (Pi.single j 1)
  rw [nsq_single, mul_one, ← qr_single, ← qr_mulVec] at h3
  rwa [← qr_zq, hz]

variable {D}

theorem barFilt (Q : D.Push) : BarFilt D.Γ := by
  have : Countable (MQ n) := inferInstanceAs (Countable (Fin n → Fin n → ℚ))
  have : Countable (GQ n) := Units.val_injective.countable
  obtain ⟨c, T, hc, hT, H⟩ := classes D Q.one_le (· = L0)
  have hK : 0 ≤ Q.K := zero_le_one.trans Q.one_le
  have hcK : 0 ≤ c * Q.K := mul_nonneg hc hK
  let near : PV n → D.Γ → Prop := fun x g => ∃ k : D.Γ, Fit c (Q.Φ (Q.act k x)) (k * g).1
  have fit : ∀ x ∈ Q.C, ∀ g, near x g → Fit (c * Q.K) (Q.Φ x) g.1 := by
    rintro x hx g ⟨k, h⟩
    refine Fit.trans hc hK (fun v => ?_) (Q.eqv k x hx)
    have := h v
    rw [Subgroup.coe_mul, mv_mul] at this
    rwa [Fr.q_mul]
  refine AcyclicityTheory.Iso.Labeled.barFilt (V := PV n)
    { C := Q.C, cv := Q.cv, act := Q.act, x0 := Q.x0
      mem := fun g => Q.act_mem g _ Q.x0_mem
      mul := fun g h => Q.act_mul g h _ Q.x0_mem
      near := near
      eqv := fun γ x g hx => ?_
      cov := fun x hx => ?_
      D := {g | ∀ v, nsq (mr (gm g.1) *ᵥ v) ≤ c * Q.K * (Q.K * (c * Q.K)) * nsq v}
      fin := finite_bd D _
      loc := fun x hx => ?_ }
  · constructor
    · rintro ⟨k, h⟩
      exact ⟨k * γ, by rwa [Q.act_mul k γ x hx, mul_assoc]⟩
    · rintro ⟨k, h⟩
      refine ⟨k * γ⁻¹, ?_⟩
      rwa [← Q.act_mul _ _ x hx, inv_mul_cancel_right, mul_assoc, inv_mul_cancel_left]
  · obtain ⟨g, hg, p, hp, e, h⟩ := H L0 _ rfl D.good0 (Q.thick x hx)
    rw [hT p hp] at e
    exact ⟨⟨g, hg, e⟩, 1, by rwa [Q.act_one x hx, one_mul]⟩
  · obtain ⟨W, hW, HW⟩ := Q.loc x hx
    refine ⟨W, hW, fun y hy hyC g h hg hh v => ?_⟩
    have h1 := (fit x hx g hg (mr (gm (g⁻¹ * h).1) *ᵥ v)).1
    rw [← mv_mul, ← Subgroup.coe_mul, mul_inv_cancel_left] at h1
    have h2 := (HW y hy hyC).1 (mr (gm h.1) *ᵥ v)
    have h3 := (fit y hyC h hh v).2
    exact (h1.trans (mul_le_mul_of_nonneg_left
      (h2.trans (mul_le_mul_of_nonneg_left h3 hK)) hcK)).trans_eq (by ring)


end

end ReductionTheory.IC

open Shared ReductionTheory.IC in
/-- Coboundedness and finiteness of orbits for the rational model. -/
theorem ReductionTheory.cobC : CobC := fun n a D Q => by
  refine ⟨barFilt Q, ?_⟩
  obtain ⟨c, T, hc, hT, H⟩
 := classes D Q.one_le fun _ => True
  refine ⟨T, fun L hL => ?_⟩
  obtain ⟨F, hF⟩ := Q.ex L hL
  obtain ⟨g, hg, p, hp, e, -⟩ := H L F trivial hL hF
  exact ⟨g, hg, p, hp, e⟩
