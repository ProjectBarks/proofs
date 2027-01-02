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

public import HomologyGrowth.FormTheory.Form

@[expose] public section

/-!
# Generic vectors for hermitian forms in characteristic zero
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.openClassical false

namespace AcyclicityTheory

noncomputable section
open Classical Module Submodule FormTheory

variable {D V : Type*} [DivisionRing D] [AddCommGroup V] [Module D V] [Module.Finite D V] [CharZero D]

/-- A nonzero nondegenerate subspace for a hermitian form contains a nonisotropic vector. -/
theorem exists_noniso {F : Form D V} (hε : F.ε = 1) {W : Submodule D V} (hW : F.Nondeg W) (h0 : W ≠ ⊥) :
    ∃ x ∈ W, F.h x x ≠ 0 := by
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff W).1 h0
  by_contra hcon
  push Not at hcon
  apply hx0
  refine F.nondeg_iff.1 hW x hx fun y hy => ?_
  by_contra hxy
  have h1 := hcon ((F.h x y)⁻¹ • x + y) (add_mem (smul_mem _ _ hx) hy)
  rw [F.add_left, F.add_right, F.add_right, F.smul_left, F.smul_left, F.smul_right, hcon x hx,
    hcon y hy, inv_mul_cancel₀ hxy, F.symm ((F.h x y)⁻¹ • x) y, F.smul_left, inv_mul_cancel₀ hxy, hε] at h1
  norm_num at h1

/-- The orthogonal projection onto `Uᗮ` along a nondegenerate `U`. -/
def proj {F : Form D V} {U : Submodule D V} (hU : F.Nondeg U) : V →ₗ[D] V :=
  (F.perp U).subtype ∘ₗ (F.perp U).projectionOnto U hU.isCompl.symm

theorem proj_mem {F : Form D V} {U : Submodule D V} (hU : F.Nondeg U) (x : V) : proj hU x ∈ F.perp U :=
  Subtype.prop _

theorem sub_proj_mem {F : Form D V} {U : Submodule D V} (hU : F.Nondeg U) (x : V) : x - proj hU x ∈ U :=
  Submodule.sub_projection_mem hU.isCompl.symm x

theorem proj_of_mem {F : Form D V} {U : Submodule D V} (hU : F.Nondeg U) {x : V} (hx : x ∈ F.perp U) :
    proj hU x = x := by
  have := sub_proj_mem hU x
  exact (sub_eq_zero.1 (Submodule.disjoint_def.1 hU _ this (sub_mem hx (proj_mem hU x)))).symm

theorem proj_of_mem' {F : Form D V} {U : Submodule D V} (hU : F.Nondeg U) {x : V} (hx : x ∈ U) :
    proj hU x = 0 := by
  have := sub_mem hx (sub_proj_mem hU x)
  rw [sub_sub_cancel] at this
  exact Submodule.disjoint_def.1 hU _ this (proj_mem hU x)

theorem nondeg_sup_span {F : Form D V} {U : Submodule D V} (hU : F.Nondeg U) {x : V}
    (hx : F.h (proj hU x) (proj hU x) ≠ 0) : F.Nondeg (U ⊔ D ∙ x) := by
  have e : U ⊔ D ∙ x = U ⊔ D ∙ proj hU x := by
    apply le_antisymm <;> refine sup_le le_sup_left ((span_singleton_le_iff_mem _ _).2 ?_)
    · have := add_mem (mem_sup_left (sub_proj_mem hU x)) (mem_sup_right (mem_span_singleton_self (proj hU x)))
      rwa [sub_add_cancel] at this
    · have := sub_mem (mem_sup_right (mem_span_singleton_self x)) (mem_sup_left (sub_proj_mem hU x))
      rwa [sub_sub_cancel] at this
  rw [e]
  exact F.nondeg_sup hU (F.nondeg_span_singleton hx) ((span_singleton_le_iff_mem _ _).2 (proj_mem hU x))

theorem exists_proj_noniso {F : Form D V} (hε : F.ε = 1) {B C U : Submodule D V} (hU : F.Nondeg U)
    (hBC : F.Nondeg (B ⊔ C)) (hCU : C ≤ U) (hlt : U < B ⊔ C) :
    ∃ x ∈ B, F.h (proj hU x) (proj hU x) ≠ 0 := by
  have h0 : (B ⊔ C) ⊓ F.perp U ≠ ⊥ := fun e => hlt.ne (by simpa [e] using hU.sup_inf_perp hlt.le)
  obtain ⟨z, hz, hzz⟩ := exists_noniso hε (hU.inf_perp hBC hlt.le) h0
  obtain ⟨b, hb, c, hc, rfl⟩ := mem_sup.1 hz.1
  refine ⟨b, hb, ?_⟩
  rwa [← proj_of_mem hU hz.2, map_add, proj_of_mem' hU (hCU hc), add_zero] at hzz

/-- A quadratic function of a natural number that is not identically zero has finitely many zeros. -/
theorem finite_quad_zeros (a b c : D) (h : a ≠ 0 ∨ c ≠ 0) :
    {n : ℕ | a + (n : ℤ) • b + ((n : ℤ) * n) • c = 0}.Finite := by
  by_contra hinf
  obtain ⟨i, hi⟩ := Set.Infinite.nonempty hinf
  obtain ⟨j, hj, hij⟩ := Set.Infinite.exists_gt hinf i
  obtain ⟨k, hk, hjk⟩ := Set.Infinite.exists_gt hinf j
  simp only [Set.mem_ofPred_eq] at hi hj hk
  have nz : ∀ m : ℤ, m ≠ 0 → ∀ d : D, m • d = 0 → d = 0 := fun m hm d hd => by
    rw [zsmul_eq_mul, mul_eq_zero] at hd; exact hd.resolve_left (by exact_mod_cast hm)
  have hc : c = 0 := by
    refine nz (((j : ℤ) - i) * ((k : ℤ) - i) * ((k : ℤ) - j)) (by
      exact mul_ne_zero (mul_ne_zero (by omega) (by omega)) (by omega)) c ?_
    calc _ = ((k : ℤ) - j) • (a + (i : ℤ) • b + ((i : ℤ) * i) • c) + ((i : ℤ) - k) • (a + (j : ℤ) • b + ((j : ℤ) * j) • c)
          + ((j : ℤ) - i) • (a + (k : ℤ) • b + ((k : ℤ) * k) • c) := by module
      _ = 0 := by rw [hi, hj, hk]; simp
  subst hc
  simp only [smul_zero, add_zero] at hi hj
  have hb : b = 0 := by
    refine nz ((j : ℤ) - i) (by omega) b ?_
    calc _ = (a + (j : ℤ) • b) - (a + (i : ℤ) • b) := by module
      _ = 0 := by rw [hi, hj]; simp
  subst hb
  simp at hi h; exact h hi

theorem finite_line_zeros (F : Form D V) (π : V →ₗ[D] V) (x y : V)
    (h : F.h (π x) (π x) ≠ 0 ∨ F.h (π y) (π y) ≠ 0) :
    {n : ℕ | F.h (π (x + (n : D) • y)) (π (x + (n : D) • y)) = 0}.Finite := by
  convert finite_quad_zeros (F.h (π x) (π x)) (F.h (π x) (π y) + F.h (π y) (π x)) (F.h (π y) (π y)) h using 3 with n
  have e : (n : D) • y = (n : ℤ) • y := by rw [natCast_zsmul, Nat.cast_smul_eq_nsmul]
  have hl : ∀ (m : ℤ) (u w : V), F.h (m • u) w = m • F.h u w := fun m u w =>
    map_zsmul (AddMonoidHom.mk' (fun u => F.h u w) fun u u' => F.add_left u u' w) m u
  have hr : ∀ (m : ℤ) (u w : V), F.h u (m • w) = m • F.h u w := fun m u w =>
    map_zsmul (AddMonoidHom.mk' (fun w => F.h u w) fun w w' => F.add_right u w w') m w
  rw [e, map_add, map_zsmul, F.add_left, F.add_right, F.add_right, hl, hl, hr, hr, smul_add, mul_smul]
  abel_nf

/-- Finitely many conditions, each nonempty on `B` and failing at only finitely many points of
any line through a point satisfying it, hold simultaneously at some point of `B`. -/
theorem exists_common {ι : Type*} (B : Submodule D V) (P : ι → V → Prop) (s : Finset ι)
    (hex : ∀ i ∈ s, ∃ x ∈ B, P i x)
    (hfin : ∀ i ∈ s, ∀ x y, P i x ∨ P i y → {n : ℕ | ¬ P i (x + (n : D) • y)}.Finite) :
    ∃ x ∈ B, ∀ i ∈ s, P i x := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, zero_mem _, by simp⟩
  | insert i s hi ih =>
    obtain ⟨x, hx, hPx⟩ := ih (fun j hj => hex j (Finset.mem_insert_of_mem hj))
      fun j hj => hfin j (Finset.mem_insert_of_mem hj)
    obtain ⟨y, hy, hPy⟩ := hex i (Finset.mem_insert_self _ _)
    have : (⋃ j ∈ insert i s, {n : ℕ | ¬ P j (x + (n : D) • y)}).Finite :=
      (insert i s).finite_toSet.biUnion fun j hj => hfin j hj x y
        ((Finset.mem_insert.1 hj).imp (fun e => e ▸ hPy) (hPx j) |>.symm)
    obtain ⟨n, hn⟩ := this.infinite_compl.nonempty
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not] at hn
    exact ⟨_, add_mem hx (smul_mem _ _ hy), hn⟩

end
end AcyclicityTheory
