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
public import DegreeSixKernel.LayerExclusion.L.Pts
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Covers with a constant independent of the site -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false

namespace LayerExclusion.L

noncomputable section
open DegreeSixKernel KernelCore Filter Topology

variable {Z : Setup}

namespace Site
variable {W : Ctx Z} {m : Lev} (S : Site W m)

/-- A cover of `Bc` by cosets of `VL k` from a cover outside `v`. -/
theorem exists_cover_of {T₀ : Finset W.X.A}
    (hT₀ : ∀ x ∈ W.K1, ∃ t ∈ T₀, t⁻¹ * x ∈ W.sym (W.K S.lv)) (k : ℕ) : ∃ T : Finset W.Bc,
    T.card ≤ 2 * T₀.card * (S.v.prime ^ k) ^ 36 ∧ ∀ x : W.Bc, ∃ t ∈ T, ((t⁻¹ * x : W.Bc) : W.Ec) ∈ S.VL k := by
  classical
  obtain ⟨z, -, hz⟩ := W.exists_zc
  obtain ⟨T₁, hT₁, -, hcov⟩ := exists_cover_Cg (v := S.v) k
  let T : Finset W.Ec := (T₀ ×ˢ T₁ ×ˢ ({1, z} : Finset W.Ec)).image fun p =>
    W.cen2.lf (S.F.inc W p.2.1 * W.out S.v p.1) * p.2.2
  obtain ⟨T', hT', h⟩ := exists_cover_sub W.Bc (S.VL k) T fun x hx => by
    obtain ⟨t, ht, htx⟩ := hT₀ _ hx.1
    obtain ⟨g, hg, hgx⟩ := hcov _ (S.F.cmp_mem hx.1)
    set y := S.F.inc W g * W.out S.v t
    have hy : y⁻¹ * W.π x ∈ S.Vs k := S.mem_Vs_of (by simpa [y] using hgx) (by
      rw [map_mul, map_inv, map_mul, Frame.out_inc, one_mul, out_out, ← map_inv, ← map_mul]
      exact ⟨W.out_mem_K htx.1 _, show W.cA _ ∈ W.K S.lv by
        rw [W.cA_out]; exact W.out_mem_K htx.2 _⟩)
    obtain ⟨w, hw, e⟩ := Cen2.exists_of_eq (π := W.π) (b := W.cen2.lf y)
      (b' := x * (W.spl.sg (y⁻¹ * W.π x))⁻¹) (by simp)
    refine ⟨_, Finset.mem_image.2 ⟨(t, g, w), ?_, rfl⟩, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨ht, hg, hz w hw⟩
    · change (W.cen2.lf y * w)⁻¹ * x ∈ _
      rw [← e, mul_inv_rev, inv_inv, inv_mul_cancel_right]
      exact W.sg_mem_sgS (S.Vs_le k) hy
  refine ⟨T', hT'.trans (Finset.card_image_le.trans ?_), h⟩
  rw [Finset.card_product, Finset.card_product]
  calc _ ≤ T₀.card * ((S.v.prime ^ k) ^ 36 * 2) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hT₁ Finset.card_le_two)
    _ = _ := by ring

end Site

/-- Windows at every allowed site, with a constant independent of the site. -/
theorem Ctx.false_of_sites' (W : Ctx Z) {N : Subgroup W.X.E} (hN : W.X.IsLayer N)
    (hc : ¬ W.X.Central N) (m : Lev) (excl : Finset ℕ) (b : ℕ) {r : ℝ} (hr : 0 < r)
    (hr1 : r < 1)
    (h : ∀ v (hv : (W.datum hN hc m excl).Allowed W.I v), ∀ c₀ : ℕ,
      (∀ k, ∃ T : Finset W.Bc, T.card ≤ c₀ * (v.prime ^ k) ^ 36 ∧
        ∀ x : W.Bc, ∃ t ∈ T, ((t⁻¹ * x : W.Bc) : W.Ec) ∈ (W.site hN hc m excl hv).VL k) →
      ∀ n, 1 ≤ n → RawWin v.prime c₀ b r (W.site hN hc m excl hv).good' n) : False := by
  obtain ⟨T₀, hT₀⟩ := W.exists_cover_K (W.spl.n.mul m)
  exact W.false_of_sites hN hc m excl (2 * T₀.card) b hr hr1 fun v hv =>
    h v hv _ ((W.site hN hc m excl hv).exists_cover_of hT₀)

end

end LayerExclusion.L
end
