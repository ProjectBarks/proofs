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

public import CubicKernel.Base
public import CubicKernel.Embed.Br
public import CubicKernel.Embed.Poly

@[expose] public section

/-! # Local-global principle for `3`-torsion Brauer classes -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace CubicKernel.Layers.EM

open TauCeti TauCeti.ClassFieldTheory NumberField IsDedekindDomain
open scoped AdicCompletionExtension

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem inf_eq_zero (w : InfinitePlace K) (x : Br K) (hx : 3 • x = 0) :
    brBaseChange K w.Completion x = 0 := by
  rw [← infiniteInvAt_eq_zero_iff]
  have h2 : (2 : ℤ) • infiniteInvAt K w x = 0 := infiniteInvAt_mem_torsionBy_two K w x
  have h3 : 3 • infiniteInvAt K w x = 0 := by rw [← map_nsmul, hx, map_zero]
  rw [two_zsmul] at h2
  rw [succ_nsmul, two_nsmul, h2, zero_add] at h3
  exact h3

theorem loc_eq_zero (x : Br K) (hx : 3 • x = 0)
    (h : ∀ v : HeightOneSpectrum (𝓞 K), brBaseChange K (v.adicCompletion K) x = 0) :
    brLocalization K x = 0 := by
  refine Prod.ext (DFinsupp.ext fun w ↦ ?_) (funext fun w ↦ ?_)
  · rw [brLocalization_fst_apply, h]; rfl
  · rw [brLocalization_snd_apply, inf_eq_zero w x hx]; rfl

/-- A `3`-torsion class dies everywhere locally over `L` if at each place of `K` it either dies
or `L` has local degree divisible by `3`. -/
theorem loc_bc_eq_zero (x : Br K) (hx : 3 • x = 0) {a b c : ℤ} {θ : L} (hθ : ev a b c θ = 0)
    (h : ∀ v : HeightOneSpectrum (𝓞 K), brBaseChange K (v.adicCompletion K) x = 0 ∨
      ∀ z : v.adicCompletion K, ev a b c z ≠ 0) :
    brLocalization L (brBaseChange K L x) = 0 := by
  refine loc_eq_zero _ (by rw [← map_nsmul, hx, map_zero]) fun w ↦ ?_
  let v := w.under (𝓞 K)
  rw [brBaseChange_brBaseChange K L (w.adicCompletion L),
    ← brBaseChange_brBaseChange K (v.adicCompletion K) (w.adicCompletion L)]
  rcases h v with h | h
  · rw [h, map_zero]
  · refine brBaseChange_eq_zero_of_dvd_finrank _ _ (three_dvd h (θ := algebraMap L _ θ) ?_) _
      (by rw [← map_nsmul, hx, map_zero])
    rw [← map_ev, hθ, map_zero]

end

end CubicKernel.Layers.EM
