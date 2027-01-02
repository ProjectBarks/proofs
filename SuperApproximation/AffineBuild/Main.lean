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

public import SuperApproximation.Expansion.Down
public import SuperApproximation.AffineBuild.Final

/-!
# Construction of a model for a perfect group
-/

@[expose] public section

set_option linter.all false

open SuperApproximation Shared
open ModelSetup.AdSys (Dense)

namespace ModelSetup

namespace AB

/-- The conclusion of `AffBuildC` for given generators. -/
def BuildAt {d : ℕ} (q₀ : ℕ) (Ω' : Finset (GL (Fin d) ℚ)) : Prop :=
  (∃ (M : Model q₀ d Ω') (c B : ℕ) (J : ℕ → Subgroup (gen Ω')), Linked M c B J) ∨ LinkAt q₀ Ω'

theorem exists_build {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} (hT : TransferDownC) (hI : InnerC)
    (hV : Valid q₀ Ω) (hc : ConnPerfect (gen Ω)) (hne : lieQ (gen Ω) ≠ ⊥) :
    ∃ Ω' : Finset (GL (Fin d) ℚ), Valid q₀ Ω' ∧ Dense (gen Ω) (gen Ω') ∧ BuildAt q₀ Ω' := by
  obtain ⟨Z⟩ := nonempty_semi (L := lieQ (gen Ω)) (fun _ hx _ hy => brQ_mem hx hy)
    (lieQ_le_brSpan hc)
  by_cases hZ : Z.R = ⊥
  · obtain ⟨S⟩ := nonempty_adSys hc (Z.trivRad_of_bot hZ) hne
    obtain ⟨Ω₁, hV₁, h₁, hin⟩ := S.exists_inner hT hI hV (dense_self _)
    obtain ⟨Ω₂, hV₂, h₂, M, c, B, J, hL, _⟩ := S.exists_setup hT hV₁ h₁ hin
    exact ⟨Ω₂, hV₂, h₂, .inl ⟨M, c, B, J, hL⟩⟩
  · obtain ⟨Y⟩ := nonempty_sys hc Z hZ
    obtain ⟨Ω₁, hV₁, h₁, hL⟩ := Y.exists_aff hT hI hV (dense_self _)
      fun g => Expansion.gen_le hV.2.1 g.2
    exact ⟨Ω₁, hV₁, h₁, .inr hL⟩

end AB

/-- The constructive part of the affine setup. -/
theorem affBuild (hT : TransferDownC) (hI : InnerC) : AffBuildC := by
  intro q₀ d Ω hV hinf hp
  have hfin := finiteIndex_comp0Pre (gen Ω)
  have hle : comp0Pre (gen Ω) ≤ gen Ω := inf_le_left
  obtain ⟨Ω₀, hV₀, e⟩ := (hT q₀ d Ω hV).1 _ hle hfin
  have hc : ConnPerfect (gen Ω₀) := by
    unfold ConnPerfect; rw [e, zariskiGroup_eq, zclG_comp0Pre]
    exact ⟨idComp_of_zirr _ (zirr_comp _), hp⟩
  obtain ⟨Ω₁, hV₁, h₁, hB⟩ := AB.exists_build hT hI hV₀ hc
    (by rw [e, lieQ_comp0Pre]; exact lieQ_ne_bot hinf)
  have hle₀ : gen Ω₀ ≤ gen Ω := e ▸ hle
  have hfin₀ : ((gen Ω₀).subgroupOf (gen Ω)).FiniteIndex := e ▸ hfin
  exact ⟨Ω₁, hV₁, ⟨h₁.le.trans hle₀, relIndex_ne_zero_trans h₁.le hle₀ h₁.fin hfin₀⟩, hB⟩

/-- `AffBuildC` with its hypotheses discharged. -/
theorem affBuild' : Shared.AffBuildC := affBuild Expansion.transferDown StrongApprox.inner

end ModelSetup
