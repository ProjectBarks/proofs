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

public import ThinPart.GapTheory.BrAct
public import ThinPart.GapTheory.LocalSolve

@[expose] public section

set_option linter.all false

/-!
# Local rigidity of semisimple Lie brackets
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace GapTheory

open Matrix Finset ThinPart OrbitGeom Filter Topology

variable {n : ℕ}

theorem sOut_one (c : Bracket n ℝ) : sOut 1 c = c := br_ext fun x y => by rw [br_sOut, one_mulVec]
theorem sIn1_one (c : Bracket n ℝ) : sIn1 1 c = c := br_ext fun x y => by rw [br_sIn1, one_mulVec]
theorem sIn2_one (c : Bracket n ℝ) : sIn2 1 c = c := br_ext fun x y => by rw [br_sIn2, one_mulVec]

theorem isHom_of_sOut_eq {g : Mat n ℝ} {d e : Bracket n ℝ} (h : sOut g d = sIn1 g (sIn2 g e)) :
    IsHom d e g := fun x y => by rw [← br_sOut, h, br_sIn1, br_sIn2]

theorem sOut_eq_of_isHom {g : Mat n ℝ} {d e : Bracket n ℝ} (h : IsHom d e g) :
    sOut g d = sIn1 g (sIn2 g e) := br_ext fun x y => by rw [br_sOut, br_sIn1, br_sIn2, h]

theorem eventually_isUnit_det {E : Type*} [TopologicalSpace E] {f : E → Mat n ℝ}
    (hf : Continuous f) {x : E} (hx : f x = 1) : ∀ᶠ y in 𝓝 x, IsUnit (f y).det := by
  have : ∀ᶠ y in 𝓝 x, (f y).det ≠ 0 :=
    hf.matrix_det.continuousAt.eventually_ne (by simp [hx])
  exact this.mono fun y hy => hy.isUnit

/-- **Local rigidity.**  Every Lie bracket close to a semisimple bracket `c` is isomorphic
to `c`. -/
theorem eventually_iso {c : Bracket n ℝ} (hc : IsSemisimple c) :
    ∀ᶠ d in 𝓝 c, IsLie d → ∃ g : Mat n ℝ, IsUnit g.det ∧ IsHom d c g := by
  obtain ⟨G, hG⟩ := exists_ginv (cob c)
  let Q : Bracket n ℝ →ₗ[ℝ] Bracket n ℝ := LinearMap.id - cob c ∘ₗ G
  have hQ : ∀ z, Q z = z - cob c (G z) := fun _ => rfl
  let O := sOut ∘ₗ G
  let I1 := sIn1 ∘ₗ G
  let I2 := sIn2 ∘ₗ G
  let z : Bracket n ℝ × Bracket n ℝ →ₗ[ℝ] Bracket n ℝ := LinearMap.fst ℝ _ _
  let y : Bracket n ℝ × Bracket n ℝ →ₗ[ℝ] Bracket n ℝ := LinearMap.snd ℝ _ _
  have hd := (D0.const (E := Bracket n ℝ × Bracket n ℝ) c).add (D0.lin y)
  have he := (D0.const (E := Bracket n ℝ × Bracket n ℝ) c).add (D0.lin (Q ∘ₗ z))
  have hz := D0.lin z
  have hl := hd.add (D0.bil O hz hd)
  have hr2 := he.add (D0.bil I2 hz he)
  have hr := hr2.add (D0.bil I1 hz hr2)
  let f : Bracket n ℝ × Bracket n ℝ → Bracket n ℝ := fun p =>
    sOut (1 + G p.1) (c + p.2) - sIn1 (1 + G p.1) (sIn2 (1 + G p.1) (c + Q p.1))
  have hf : D0 f fun v => v.2 - v.1 := by
    refine (hl.sub hr).congr (fun p => ?_) fun v => ?_
    · have e : ∀ (S : Mat n ℝ →ₗ[ℝ] Bracket n ℝ →ₗ[ℝ] Bracket n ℝ) (A : Mat n ℝ)
          (h : ∀ b, S 1 b = b) (b : Bracket n ℝ), S (1 + A) b = b + S A b := fun S A h b => by
        rw [map_add, LinearMap.add_apply, h]
      simp only [f, e _ _ sOut_one, e _ _ sIn1_one, e _ _ sIn2_one]; rfl
    · simp only [O, I1, I2, z, y, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply,
        map_zero, LinearMap.zero_apply, add_zero, zero_add, hQ]
      refine br_ext fun a b => ?_
      simp only [br_sub, br_add, br_sOut, br_sIn1, br_sIn2, br_cob]
      abel
  have hf0 : f 0 = 0 := by simp [f, sOut_one, sIn1_one, sIn2_one]
  have hsmall : ∀ᶠ w in 𝓝 (0 : Bracket n ℝ), IsUnit (1 + G w).det ∧
      (Q w = Q (rem c (Q w) (Q w)) → Q w = 0) := by
    have h1 := eventually_isUnit_det (f := fun w => 1 + G w)
      (continuous_const.add G.continuous_of_finiteDimensional) (x := 0) (by simp)
    have h2 := eventually_eq_zero_of_quad ((rem c).compr₂ Q)
    exact h1.and ((Q.continuous_of_finiteDimensional.tendsto' 0 0 (map_zero Q)).eventually h2)
  have hsol := eventually_solve hf0 hf hsmall
  have ht : Tendsto (fun d : Bracket n ℝ => d - c) (𝓝 c) (𝓝 0) :=
    (continuous_id.sub continuous_const).tendsto' c 0 (sub_self c)
  filter_upwards [ht.eventually hsol] with d ⟨w, ⟨hu, hw⟩, hfw⟩ hd
  have hhom : IsHom d (c + Q w) (1 + G w) := by
    apply isHom_of_sOut_eq
    simpa [f, sub_eq_zero] using hfw
  have hlie := hhom.isLie (mul_nonsing_inv _ hu) hd
  have h0 : Q w = 0 := by
    refine hw ?_
    rw [← sub_cob_hmt hc hlie, map_sub]
    have : Q (cob c (hmt c (Q w))) = 0 := by rw [hQ, hG, sub_self]
    rw [this, sub_zero, hQ w, map_sub]
    have : Q (cob c (G w)) = 0 := by rw [hQ, hG, sub_self]
    rw [this, sub_zero, hQ]
  rw [h0, add_zero] at hhom
  exact ⟨_, hu, hhom⟩

end GapTheory
