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
public import CubicKernel.Approx.Fin

@[expose] public section

/-! # Conjugating an integral element into the order at finitely many places -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace CubicKernel.Layers.OR

open CubicKernel.Defs CubicKernel.Core CubicKernel.Arith WithZero

noncomputable section

variable {Z : Setup} {v : Place}

/-- The right ideal `M₃(ℤ_v) + U M₃(ℤ_v) + U² M₃(ℤ_v)`. -/
def InJ (U A : M3 (Kv v)) : Prop :=
  ∃ A₀ A₁ A₂ : M3 (Kv v), MDp v 0 A₀ ∧ MDp v 0 A₁ ∧ MDp v 0 A₂ ∧ A = A₀ + U * A₁ + U ^ 2 * A₂

theorem inJ_of {U A : M3 (Kv v)} (h : MDp v 0 A) : InJ U A :=
  ⟨A, 0, 0, h, mdp_zero _, mdp_zero _, by simp⟩

theorem InJ.sub {U A B : M3 (Kv v)} (hA : InJ U A) (hB : InJ U B) {r : Kv v}
    (hr : VDeep v 0 r) : InJ U (A - r • B) := by
  obtain ⟨A₀, A₁, A₂, h₀, h₁, h₂, rfl⟩ := hA
  obtain ⟨B₀, B₁, B₂, k₀, k₁, k₂, rfl⟩ := hB
  refine ⟨_, _, _, h₀.sub (k₀.smul' hr), h₁.sub (k₁.smul' hr), h₂.sub (k₂.smul' hr), ?_⟩
  simp only [mul_sub, Matrix.mul_smul, smul_add]; abel

theorem InJ.mul {U A : M3 (Kv v)} {a b c : Kv v} (ha : VDeep v 0 a) (hb : VDeep v 0 b)
    (hc : VDeep v 0 c) (hU : U ^ 3 = a • U ^ 2 - b • U + c • 1) (hA : InJ U A) :
    InJ U (U * A) := by
  obtain ⟨A₀, A₁, A₂, h₀, h₁, h₂, rfl⟩ := hA
  refine ⟨_, _, _, h₂.smul' hc, h₀.sub (h₂.smul' hb), h₁.add (h₂.smul' ha), ?_⟩
  rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← sq, ← pow_succ', hU]
  simp only [mul_sub, mul_add, sub_mul, add_mul, Matrix.mul_smul, Matrix.smul_mul, one_mul]
  abel

theorem exists_inJ_bd (U : M3 (Kv v)) : ∃ k : ℕ, ∀ A, InJ U A → MDp v (-k) A := by
  obtain ⟨k, hk⟩ := exists_mdp U
  obtain ⟨l, hl⟩ := exists_mdp (U ^ 2)
  refine ⟨k + l, ?_⟩
  rintro _ ⟨A₀, A₁, A₂, h₀, h₁, h₂, rfl⟩
  exact ((h₀.mono (by omega)).add ((hk.mul h₁).mono (by omega))).add ((hl.mul h₂).mono (by omega))

/-- A matrix with integral characteristic polynomial is conjugate to an integral matrix. -/
theorem exists_conj_mdp {U : M3 (Kv v)} {a b c : Kv v} (ha : VDeep v 0 a) (hb : VDeep v 0 b)
    (hc : VDeep v 0 c) (hU : U ^ 3 = a • U ^ 2 - b • U + c • 1) :
    ∃ g g' : M3 (Kv v), g * g' = 1 ∧ g' * g = 1 ∧ MDp v 0 (g' * U * g) := by
  let col : M3 (Kv v) → Fin 3 → Kv v := fun x i ↦ x i 0
  obtain ⟨C, h1⟩ := exists_inJ_bd U
  have hsing : ∀ i, InJ U (Matrix.single i 0 (1 : Kv v)) := fun i ↦ inJ_of fun k l ↦ by
    rw [Matrix.single_apply]; split_ifs
    exacts [vdeep_one, vdeep_zero _]
  have hbd : ∀ x, InJ U x → ∀ i, VDeep v (-C) (col x i) := fun x hx i ↦ h1 x hx i 0
  have csub : ∀ (x y : M3 (Kv v)) (r : Kv v) i, col (x - r • y) i = col x i - r * col y i := by
    intro x y r i; simp [col]
  obtain ⟨u, hu, hu0, humax⟩ := exists_max_valued (InJ U) (fun x ↦ col x 0)
    (fun x hx ↦ hbd x hx 0) (hsing 0) (by simp [col])
  obtain ⟨w, ⟨hw, hw0⟩, hw1, hwmax⟩ := exists_max_valued (fun x ↦ InJ U x ∧ col x 0 = 0)
    (fun x ↦ col x 1) (fun x hx ↦ hbd x hx.1 1) (x₀ := Matrix.single 1 0 1)
    ⟨hsing 1, by simp [col]⟩ (by simp [col])
  obtain ⟨y, ⟨hy, hy0, hy1⟩, hy2, hymax⟩ := exists_max_valued
    (fun x ↦ InJ U x ∧ col x 0 = 0 ∧ col x 1 = 0)
    (fun x ↦ col x 2) (fun x hx ↦ hbd x hx.1 2) (x₀ := Matrix.single 2 0 1)
    ⟨hsing 2, by simp [col], by simp [col]⟩ (by simp [col])
  obtain ⟨g, g', hgg, hgg', hg, hform⟩ := exists_tri_change (col u 0) (col u 1) (col u 2)
    (col w 1) (col w 2) (col y 2) hu0 hw1 hy2
  have hcoord : ∀ x, InJ U x → ∀ i, VDeep v 0 (g'.mulVec (col x) i) := by
    intro x hx
    have s0 := vdeep_div hu0 (humax x hx)
    set s := col x 0 / col u 0 with hs
    have x1 : InJ U (x - s • u) := hx.sub hu s0
    have x10 : col (x - s • u) 0 = 0 := by rw [csub, hs, div_mul_cancel₀ _ hu0, sub_self]
    have t0 := vdeep_div hw1 (hwmax _ ⟨x1, x10⟩)
    rw [csub] at t0
    set t := (col x 1 - s * col u 1) / col w 1 with ht
    have r0 := vdeep_div hy2 (hymax _ ⟨x1.sub hw t0,
      by rw [csub, x10, hw0]; simp, by rw [csub, csub, ht, div_mul_cancel₀ _ hw1, sub_self]⟩)
    rw [csub, csub] at r0
    rw [hform]
    intro i; fin_cases i
    exacts [s0, t0, r0]
  refine ⟨g, g', hgg, hgg', fun i j ↦ ?_⟩
  have key : ∀ z, InJ U z → (fun i ↦ g i j) = col z → VDeep v 0 ((g' * U * g) i j) := by
    intro z hz hcz
    have := hcoord _ (hz.mul ha hb hc hU) i
    have e1 : col (U * z) = U.mulVec (col z) := rfl
    rw [e1, ← hcz, Matrix.mulVec_mulVec] at this
    exact this
  fin_cases j
  · exact key u hu (by ext i; fin_cases i <;> simp [hg])
  · exact key w hw (by ext i; fin_cases i <;> simp [hg, hw0])
  · exact key y hy (by ext i; fin_cases i <;> simp [hg, hy0, hy1])

/-- Locally, every integral element is conjugate into the order. -/
theorem exists_loc_conj {x : Z.D} (hx : IsIntegral ℤ x) :
    ∃ g h : Z.Dv v, g * h = 1 ∧ h * g = 1 ∧ Dp v 0 (h * Z.loc v x * g) := by
  obtain ⟨a, b, c, ha, hb, hc⟩ := exists_chi_int hx
  have ha' : VDeep v 0 (trdB (Z.loc v x)) := by rw [trdB_loc, ← ha]; exact_mod_cast vdeep_intCast a
  have hb' : VDeep v 0 (midB (Z.loc v x)) := by rw [midB_loc, ← hb]; exact_mod_cast vdeep_intCast b
  have hc' : VDeep v 0 (nrdB (Z.loc v x)) := by rw [nrdB_loc, ← hc]; exact_mod_cast vdeep_intCast c
  by_cases hv : Z.Ram v
  · exact ⟨1, 1, by simp, by simp, by simpa using dp_of_inR hv hc'⟩
  obtain ⟨e⟩ := not_isEmpty_iff.1 hv
  obtain ⟨ψ, hψ⟩ := exists_model_equiv e
  obtain ⟨g, g', h1, h2, h3⟩ := exists_conj_mdp (U := ψ (Z.loc v x)) ha' hb' hc' (by
    rw [← map_pow, cube_eq_B, Algebra.algebraMap_eq_smul_one]
    simp only [map_add, map_sub, map_smul, map_pow, map_one])
  refine ⟨ψ.symm g, ψ.symm g', by rw [← map_mul, h1, map_one], by rw [← map_mul, h2, map_one], ?_⟩
  have := (hψ 0 (ψ.symm g' * Z.loc v x * ψ.symm g)).2
  simp only [map_mul, AlgEquiv.apply_symm_apply, Nat.cast_zero] at this
  exact this h3

/-- Every global element close enough to a suitable local element conjugates `x` into the
local order. -/
theorem exists_near_conj {x : Z.D} (hx : IsIntegral ℤ x) :
    ∃ (g : Z.Dv v) (n : ℕ), ∀ y : Z.D, Dp v n (g - Z.loc v y) →
      y ≠ 0 ∧ At v (y⁻¹ * x * y) := by
  obtain ⟨g, h, hgh, hhg, hdp⟩ := exists_loc_conj (v := v) hx
  obtain ⟨l, hl⟩ := exists_dp h
  obtain ⟨c, hc⟩ := exists_coeffs_cont (Z := Z) (v := v)
  refine ⟨g, c + 1 + l, fun y hy ↦ ?_⟩
  have hw1 : Dp v (c + 1 : ℕ) (h * Z.loc v y - 1) := by
    have := (hl.mul hy).neg
    rw [← mul_neg, neg_sub, mul_sub, hhg] at this
    exact this.mono (by omega)
  have hw0 : Dp v 0 (h * Z.loc v y) := Dp.of_near dp_one hw1
  have hn : Valued.v (nrdB (h * Z.loc v y)) = exp (-0) := by
    refine valued_eq_of_near (x := 1) (by simp) ?_
    have := (hc (c + 1) 1 _ dp_one hw1).2
    rw [map_one] at this
    exact VDeep.mono this (by omega)
  set w := h * Z.loc v y with hw
  have hinv : Dp v 0 ((nrdB w)⁻¹ • adjB w) := hw0.adj.smul0 (vdeep_inv (by simpa using hn))
  have hn0 : nrdB w ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hn; exact exp_ne_zero hn.symm
  have hy0 : y ≠ 0 := fun h0 ↦ hn0 (by rw [hw, h0, map_zero, mul_zero, nrdB_zero])
  have e2 : ((nrdB w)⁻¹ • adjB w) * w = 1 := by
    rw [smul_mul_assoc, adjB_mul, Algebra.algebraMap_eq_smul_one, inv_smul_smul₀ hn0]
  have e5 : x * y = y * (y⁻¹ * x * y) := by simp [mul_assoc, hy0]
  have e4 : (h * Z.loc v x * g) * w = w * Z.loc v (y⁻¹ * x * y) := by
    have e6 : Z.loc v y * Z.loc v (y⁻¹ * x * y) = Z.loc v x * Z.loc v y := by
      rw [← map_mul, ← e5, map_mul]
    rw [hw, mul_assoc h (Z.loc v y), e6, mul_assoc (h * Z.loc v x), ← mul_assoc g, hgh, one_mul,
      mul_assoc]
  have e3 : Z.loc v (y⁻¹ * x * y) = ((nrdB w)⁻¹ • adjB w) * (h * Z.loc v x * g) * w := by
    rw [mul_assoc ((nrdB w)⁻¹ • adjB w), e4, ← mul_assoc, e2, one_mul]
  refine ⟨hy0, ?_⟩
  rw [At, e3]
  exact (hinv.mul' hdp).mul' hw0

/-- Simultaneous approximation of arbitrary local elements. -/
theorem exists_approx_rat (V : Finset Place) (g : ∀ v : Place, Z.Dv v) (n : Place → ℕ) :
    ∃ y : Z.D, ∀ v ∈ V, Dp v (n v) (g v - Z.loc v y) := by
  obtain ⟨j, hj⟩ := exists_common V (fun v (j : ℕ) ↦ Dp v (-j) (g v))
    (fun v a b h h' ↦ Dp.mono h' (by omega)) fun v _ ↦ exists_dp _
  set m := modV V ^ j with hm
  have hm0 : m ≠ 0 := pow_ne_zero _ (modV_ne V)
  obtain ⟨y, -, hy⟩ := exists_approx V (fun v ↦ (m : Kv v) • g v) (fun v hv ↦ by
    have h1 : VDeep v j (m : Kv v) :=
      (vdeep_natCast_iff _ _).2 (pow_dvd_pow_of_dvd (dvd_modV.2 hv) j)
    simpa using Dp.smul h1 (hj v hv)) fun v ↦ m.factorization v.prime + n v
  refine ⟨(m : ℚ)⁻¹ • y, fun v hv i ↦ ?_⟩
  refine (vdeep_mul_of_eq (valued_natCast hm0)).1 ?_
  have := hy v hv i
  rw [Nat.cast_add] at this
  have e : (m : Kv v) • (g v - Z.loc v ((m : ℚ)⁻¹ • y)) = (m : Kv v) • g v - Z.loc v y := by
    rw [smul_sub, loc_smul, smul_smul]; simp [hm0]
  rw [← e, map_smul] at this
  exact this

/-- Some global conjugate of an integral element is integral at every place of `V`. -/
theorem exists_base (V : Finset Place) {x : Z.D} (hx : IsIntegral ℤ x) :
    ∃ g : Z.Dˣ, ∀ v ∈ V, At v (((g⁻¹ : Z.Dˣ) : Z.D) * x * (g : Z.D)) := by
  choose g n hn using fun v : Place ↦ exists_near_conj (v := v) hx
  obtain ⟨y, hy⟩ := exists_approx_rat V g n
  by_cases h0 : y = 0
  · exact ⟨1, fun v hv ↦ absurd h0 (hn v y (hy v hv)).1⟩
  · exact ⟨Units.mk0 y h0, fun v hv ↦ by simpa using (hn v y (hy v hv)).2⟩

end

end CubicKernel.Layers.OR
