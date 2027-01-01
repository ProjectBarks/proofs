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
public import CubicKernel.Quotients.Real

@[expose] public section

/-! # Finite generation of Gamma and Margulis-Platonov -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace CubicKernel.Core.MPf

noncomputable section

open CubicKernel.Defs CubicKernel.Arith

variable {Z : Setup}

/-- Elements of `O` of bounded nonzero norm fall into finitely many `Γ`-orbits. -/
theorem exists_orbits (C : ℕ) : ∃ R : Set Z.D, R.Finite ∧ (∀ r ∈ R, r ≠ 0) ∧
    ∀ y ∈ Z.O, y ≠ 0 → |nrdQ y| ≤ C → ∃ r ∈ R, ∃ γ : Z.Gamma, Z.elt γ * r = y := by
  classical
  have hM : C.factorial ≠ 0 := Nat.factorial_ne_zero C
  obtain ⟨β, _, f, hf⟩ := exists_classes_on (Z := Z) (fun _ ↦ True) hM
  let P : Z.D → Prop := fun y ↦ y ∈ Z.O ∧ y ≠ 0 ∧ |nrdQ y| ≤ C
  have hint : ∀ y, P y → ∃ z : ℤ, (z : ℚ) = nrdQ y ∧ z ≠ 0 ∧ z.natAbs ≤ C := fun y hy ↦ by
    obtain ⟨z, hz⟩ := exists_int_of_vdeep (q := nrdQ y) fun v ↦ (at_of_mem hy.1).nrd
    have := hy.2.2
    rw [← hz, ← Int.cast_abs, Int.abs_eq_natAbs] at this
    exact ⟨z, hz, fun e ↦ hy.2.1 (nrdQ_eq_zero.1 (by rw [← hz, e]; simp)), by exact_mod_cast this⟩
  choose z hz hz0 hzC using fun y : {y // P y} ↦ hint y y.2
  let col : {y // P y} → Finset.Icc (-(C : ℤ)) C × β := fun y ↦
    (⟨z y, by have := hzC y; rw [Finset.mem_Icc]; omega⟩, f y)
  let rep : Set.range col → {y // P y} := fun r ↦ r.2.choose
  refine ⟨Set.range fun r ↦ (rep r).1, Set.finite_range _, ?_, fun y hy hy0 hyC ↦ ?_⟩
  · rintro _ ⟨r, rfl⟩; exact (rep r).2.2.1
  let y' : {y // P y} := ⟨y, hy, hy0, hyC⟩
  let k : Set.range col := ⟨col y', y', rfl⟩
  have e : col (rep k) = col y' := k.2.choose_spec
  have hk : (rep k).1 ∈ Set.range fun r ↦ (rep r).1 := ⟨k, rfl⟩
  generalize rep k = r' at e hk
  refine ⟨_, hk, ?_⟩
  have hn : nrdQ y = nrdQ r'.1 := by
    rw [← hz y', ← hz r', show z r' = z y' from congrArg (fun c ↦ c.1.1) e]
  have hz0 := hz0 r'
  have hzC := hzC r'
  have hz := hz r'
  generalize z r' = z at hz hz0 hzC
  obtain ⟨r, hr⟩ := r'
  dsimp only at hn hz ⊢
  have hm : z.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hz0
  have hd : z.natAbs ∣ C.factorial := Nat.dvd_factorial (Nat.pos_of_ne_zero hm) hzC
  have habs : |nrdQ r| = z.natAbs := by
    rw [← hz, ← Int.cast_abs, Int.abs_eq_natAbs]; simp
  have h0 := nrdQ_eq_zero.not.2 hr.2.1
  refine ⟨⟨mkG (y * r⁻¹) (by rw [map_mul, nrdQ_inv hr.2.1, hn, mul_inv_cancel₀ h0]),
    (mem_gamma' _).2 (mem_O_iff_dp.2 fun v ↦ at_mul_inv hm (at_of_mem hr.1) habs
      ((hf y r (fun _ _ ↦ at_of_mem hy) (fun _ _ ↦ at_of_mem hr.1)
        (congrArg Prod.snd e).symm v trivial).of_dvd hM hd))⟩, ?_⟩
  exact inv_mul_cancel_right₀ hr.2.1 y

theorem bd_inv (C : ℝ) : ∃ C', ∀ g : SL3 ℝ, sz Z g ≤ C → sz Z (g⁻¹ : SL3 ℝ) ≤ C' := by
  obtain ⟨C', h⟩ := bd_sz' (Z := Z) Matrix.adjugate (Continuous.matrix_adjugate continuous_id) C
  exact ⟨C', fun g hg ↦ h _ hg⟩

theorem exists_cobounded : ∃ C : ℝ, ∀ g : SL3 ℝ, ∃ γ : Z.Gamma, sz Z (toSL Z γ * g : SL3 ℝ) ≤ C := by
  obtain ⟨B, hB⟩ := bd_sz (Z := Z) Matrix.det (Continuous.matrix_det continuous_id) 2
  obtain ⟨C, hC⟩ := exists_nat_ge B
  obtain ⟨R, hR, hR0, h⟩ := exists_orbits (Z := Z) C
  have := hR.fintype
  choose b hb using fun r : R ↦ bd_sz' (Z := Z) (fun A : M3 ℝ ↦ A * toR Z r.1⁻¹)
    (continuous_id.matrix_mul continuous_const) 2
  obtain ⟨B', hB'⟩ := Finite.exists_le b
  obtain ⟨B'', hB''⟩ := bd_inv (Z := Z) B'
  refine ⟨B'', fun g ↦ ?_⟩
  obtain ⟨y, hy, hy0, hs⟩ := exists_short_lat (Z := Z) g⁻¹
  have hn : |nrdQ y| ≤ C := by
    have := (hB _ hs).trans hC
    rw [Matrix.det_mul, (g⁻¹).2, one_mul, det_rep', Real.norm_eq_abs] at this
    have : ((|nrdQ y| : ℚ) : ℝ) ≤ C := by simpa using this
    exact_mod_cast this
  obtain ⟨r, hr, γ, rfl⟩ := h y hy hy0 hn
  refine ⟨γ⁻¹, ?_⟩
  have h1 := (hb ⟨r, hr⟩ _ hs).trans (hB' _)
  dsimp only at h1
  rw [mul_assoc, ← map_mul, mul_inv_cancel_right₀ (hR0 r hr)] at h1
  have := hB'' (g⁻¹ * toSL Z γ) h1
  rwa [mul_inv_rev, inv_inv, ← map_inv] at this

instance fg_gamma : Group.FG Z.Gamma := by
  obtain ⟨C, hC⟩ := exists_cobounded (Z := Z)
  obtain ⟨s, hs⟩ := exists_gen (Z := Z)
  choose c hc using hC
  refine fg_of_cobounded (toSL Z) (fun a g ↦ sz Z g ≤ a) (fun h h' ↦ h'.trans h)
    (fun a b ↦ (bd_mul a b).imp fun _ h x y ↦ h x y) bd_inv (fun a ↦ ?_) c hc hs
  refine Set.Finite.of_finite_image (f := Z.elt) ((finite_sz (Z := Z) a).subset ?_)
    fun g _ h _ e ↦ Subtype.ext (Subtype.ext (Units.ext e))
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨(mem_gamma' _).1 g.2, hg⟩

/-- **Margulis–Platonov** for finite quotients of `SL₁(D)`. -/
theorem mp (Z : Setup) : MP Z := mp_of_fg

end

end CubicKernel.Core.MPf
