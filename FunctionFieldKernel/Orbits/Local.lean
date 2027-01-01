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

public import FunctionFieldKernel.Algebra.SplitOrd

/-!
# Right ideals of a maximal order at one finite place are principal
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

namespace OrbitCount

open KernelCore

open KernelCore.Algebra Matrix

variable {K : Type} [Field K] [FFld K] {v : FP K} {a b : Kv v}

/-- `g` generates the right ideal `J` of `O`. -/
def Gen (O J : Submodule (Ov v) (Q (Kv v) a b)) (g : Q (Kv v) a b) : Prop :=
  g ∈ J ∧ nrd g ≠ 0 ∧ ∀ x ∈ J, qinv g * x ∈ O

/-- An element of a local order with unit norm is a unit of the order. -/
theorem qinv_mem {O : Submodule (Ov v) (Q (Kv v) a b)} (hO : Algebra.IsOrder O)
    {u : Q (Kv v) a b} (hu : u ∈ O) (hn : ‖nrd u‖ = 1) : qinv u ∈ O :=
  lsmul (by rw [norm_inv, hn, inv_one]) (hO.lstar hu)

theorem norm_nrd_one_add {z : Q (Kv v) a b} (h1 : ‖trd z‖ < 1) (h2 : ‖nrd z‖ < 1) :
    ‖nrd (1 + z)‖ = 1 := by
  have e : nrd (1 + z) = 1 + (trd z + nrd z) := by
    have := nrd_sc_add (1 : Kv v) z
    rw [Algebra.sc_one] at this; rw [this]; ring
  rw [e, nadd_eq_left (by rw [norm_one]; exact (nadd_le _ _).trans_lt (max_lt h1 h2)), norm_one]

/-- Elements of `J` close to a generator are generators. -/
theorem Gen.near {O J : Submodule (Ov v) (Q (Kv v) a b)} (hO : Algebra.IsOrder O)
    {g : Q (Kv v) a b} (hg : Gen O J g) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ g' ∈ J, Bd ε (g' - g) → Gen O J g' := by
  obtain ⟨C, hC, hin⟩ := hO.nbhd
  obtain ⟨B, hB, hbg⟩ := exists_bd (qinv g)
  have hm : 0 < mulC a b := one_pos.trans_le one_le_mulC
  set r := min C (min 1 (mulC a b)⁻¹) * ‖pi v‖
  have hr : 0 < r := mul_pos (lt_min hC (lt_min one_pos (inv_pos.2 hm))) (norm_pi_pos v)
  have hrlt : ∀ c, min C (min 1 (mulC a b)⁻¹) ≤ c → r < c := fun c hc =>
    (mul_lt_of_lt_one_right (lt_min hC (lt_min one_pos (inv_pos.2 hm))) (norm_pi_lt v)).trans_le hc
  have hr1 : r < 1 := hrlt 1 (min_le_of_right_le (min_le_left _ _))
  have hrm : mulC a b * r ≤ 1 := by
    have : r < (mulC a b)⁻¹ := hrlt _ (min_le_of_right_le (min_le_right _ _))
    calc mulC a b * r ≤ mulC a b * (mulC a b)⁻¹ := mul_le_mul_of_nonneg_left this.le hm.le
      _ = 1 := mul_inv_cancel₀ hm.ne'
  set D := mulC a b * (B + 1)
  have hD : 0 < D := by positivity
  refine ⟨r / D, div_pos hr hD, fun g' hg' hbd => ?_⟩
  set z := qinv g * (g' - g)
  have hz : Bd r z := by
    have := (hbg.mono (le_add_of_nonneg_right zero_le_one)).mul hbd
    rwa [mul_div_cancel₀ _ hD.ne'] at this
  have hzO : z ∈ O := hin z (hz.mono (hrlt C (min_le_left _ _)).le)
  have hn : ‖nrd (1 + z)‖ = 1 := norm_nrd_one_add (hz.trd.trans_lt hr1)
    (hz.nrd.trans_lt ((mul_le_of_le_one_left hr.le hrm).trans_lt hr1))
  have hu : qinv g * g' = 1 + z := by
    simp only [z, mul_sub, qinv_mul hg.2.1]; abel
  rw [← hu] at hn
  have hgu : g * (qinv g * g') = g' := by rw [← mul_assoc, mul_qinv hg.2.1, one_mul]
  have hn0 : nrd (qinv g * g') ≠ 0 := fun h => by rw [h, norm_zero] at hn; exact zero_ne_one hn
  have hg'0 : nrd g' ≠ 0 := by rw [← hgu, nrd_mul]; exact mul_ne_zero hg.2.1 hn0
  refine ⟨hg', hg'0, fun x hx => ?_⟩
  have e : qinv g' = qinv (qinv g * g') * qinv g := by
    calc qinv g' = qinv g' * (g * (qinv g * g') * (qinv (qinv g * g') * qinv g)) := by
          rw [mul_assoc g, ← mul_assoc (qinv g * g'), mul_qinv hn0, one_mul, mul_qinv hg.2.1,
            mul_one]
      _ = _ := by rw [hgu, ← mul_assoc, qinv_mul hg'0, one_mul]
  rw [e, mul_assoc]
  exact hO.mul_mem (qinv_mem hO (hg.2.2 _ hg') hn) (hg.2.2 x hx)

/-- Ramified case. -/
theorem exists_gen_ram {O J : Submodule (Ov v) (Q (Kv v) a b)} (hO : ∀ x, x ∈ O ↔ ‖nrd x‖ ≤ 1) (hJ : IsLat J) :
    ∃ g, Gen O J g := by
  obtain ⟨C, -, hC⟩ := hJ.bdd
  obtain ⟨r, hr, hrJ⟩ := hJ.full 1
  have h0 : nrd (algebraMap (Ov v) (Kv v) r • (1 : Q (Kv v) a b)) ≠ 0 := by simpa using hr
  obtain ⟨g, hg, hg0, hmax⟩ := exists_max_norm (J : Set _) nrd (fun x hx => (hC x hx).nrd) hrJ h0
  refine ⟨g, hg, hg0, fun x hx => (hO _).2 ?_⟩
  rw [nrd_mul, nrd_qinv, norm_mul, norm_inv, ← div_eq_inv_mul]
  exact (div_le_one (norm_pos_iff.2 hg0)).2 (hmax x hx)

/-- The inverse of a triangular change of basis. -/
theorem tri_inv {F : Type} [Field F] (p q r : F) (hp : p ≠ 0) (hr : r ≠ 0) :
    ∃ G' : M2 F, G' * !![p, 0; q, r] = 1 ∧ !![p, 0; q, r] * G' = 1 ∧ ∀ (m : M2 F) j,
      (G' * m) 0 j = m 0 j / p ∧ (G' * m) 1 j = (m 1 j - m 0 j / p * q) / r := by
  refine ⟨!![p⁻¹, 0; -(q / (p * r)), r⁻¹], ?_, ?_, fun m j => ⟨?_, ?_⟩⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hp, hr] <;> field_simp <;> ring
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hp, hr] <;> field_simp <;> ring
  · simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  · simp [Matrix.mul_apply, Fin.sum_univ_two]; field_simp; ring

/-- Split case. -/
theorem exists_gen_split (e : Q (Kv v) a b ≃ₐ[Kv v] M2 (Kv v))
    {O J : Submodule (Ov v) (Q (Kv v) a b)} (hO : ∀ x, x ∈ O ↔ MInt (e x)) (hJ : IsLat J)
    (hR : ∀ x ∈ J, ∀ y ∈ O, x * y ∈ J) : ∃ g, Gen O J g := by
  let col : Q (Kv v) a b → Fin 2 → Kv v := fun x i => e x i 0
  obtain ⟨c, hc, -, hin, hout⟩ := hJ.balls
  obtain ⟨C, hC, h1⟩ := exists_bd_toM e.toLinearMap
  obtain ⟨D, hD, h2⟩ := exists_bd_ofM e.symm.toLinearMap
  obtain ⟨n, hn⟩ := exists_pi_pow_le (v := v) (div_pos (norm_pos_iff.2 hc) hD)
  set d := pi v ^ n
  have hd : d ≠ 0 := pow_ne_zero _ (pi_ne_zero v)
  have hsing : ∀ i, e.symm (single i 0 d) ∈ J := fun i => hin _ (by
    have := h2 ‖d‖ (single i 0 d) (norm_nonneg _) fun k l => by
      rw [single_apply]; split_ifs <;> simp
    exact this.mono ((le_div_iff₀ hD).1 hn))
  have hbd : ∀ x ∈ J, ∀ i, ‖col x i‖ ≤ ‖c‖⁻¹ * C := fun x hx i => h1 _ x (hout x hx) i 0
  obtain ⟨u, hu, hu0, humax⟩ := exists_max_norm (J : Set _) (fun x => col x 0) (hbd · · 0)
    (hsing 0) (by simpa [col] using hd)
  obtain ⟨w, ⟨hw, hw0⟩, hw1, hwmax⟩ := exists_max_norm {x | x ∈ J ∧ col x 0 = 0}
    (fun x => col x 1) (fun x hx => hbd x hx.1 1) (x₀ := e.symm (single 1 0 d))
    ⟨hsing 1, by simp [col]⟩ (by simpa [col] using hd)
  have hdiv : ∀ {s t : Kv v}, t ≠ 0 → ‖s‖ ≤ ‖t‖ → ‖s / t‖ ≤ 1 := fun ht hst => by
    rw [norm_div]; exact (div_le_one (norm_pos_iff.2 ht)).2 hst
  have hcoord : ∀ x ∈ J, ‖col x 0 / col u 0‖ ≤ 1 ∧
      ‖(col x 1 - col x 0 / col u 0 * col u 1) / col w 1‖ ≤ 1 := fun x hx => by
    have hs := hdiv hu0 (humax x hx)
    refine ⟨hs, hdiv hw1 (hwmax (x - (col x 0 / col u 0) • u) ⟨J.sub_mem hx (lsmul hs hu), ?_⟩
      |> fun h => by simpa [col] using h)⟩
    simp [col, div_mul_cancel₀ _ hu0]
  have hsO : ∀ i j, e.symm (single i j 1) ∈ O := fun i j => (hO _).2 fun k l => by
    rw [AlgEquiv.apply_symm_apply, single_apply]; split_ifs <;> simp
  set p := col u 0
  set q := col u 1
  set r := col w 1
  obtain ⟨G', hGG, hG3, hrow⟩ := tri_inv p q r hu0 hw1
  set G : M2 (Kv v) := !![p, 0; q, r] with hGdef
  have hG : e.symm G = u * e.symm (single 0 0 1) + w * e.symm (single 0 1 1) := by
    apply e.injective
    simp only [map_add, map_mul, AlgEquiv.apply_symm_apply]
    have hw0' : e w 0 0 = 0 := hw0
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [G, p, q, r, col, Matrix.mul_apply, Fin.sum_univ_two, single_apply, hw0']
  have h0 : nrd (e.symm G) ≠ 0 :=
    isUnit_iff_nrd.1 ⟨⟨e.symm G, e.symm G', by rw [← map_mul, hG3, map_one],
      by rw [← map_mul, hGG, map_one]⟩, rfl⟩
  have hinv : e (qinv (e.symm G)) = G' := by
    have := congrArg e (qinv_mul h0)
    rw [map_mul, AlgEquiv.apply_symm_apply, map_one] at this
    rw [← mul_one (e (qinv (e.symm G))), ← hG3, ← mul_assoc, this, one_mul]
  refine ⟨e.symm G, hG ▸ J.add_mem (hR _ hu _ (hsO 0 0)) (hR _ hw _ (hsO 0 1)), h0,
    fun x hx => (hO _).2 ?_⟩
  have hcol : ∀ j, ‖e x 0 j / p‖ ≤ 1 ∧ ‖(e x 1 j - e x 0 j / p * q) / r‖ ≤ 1 := fun j => by
    have := hcoord _ (hR x hx _ (hsO j 0))
    simpa [col, Matrix.mul_apply, Fin.sum_univ_two, single_apply] using this
  rw [map_mul, hinv]
  intro i j
  fin_cases i
  · exact (congrArg (‖·‖ ≤ 1) (hrow (e x) j).1).mpr (hcol j).1
  · exact (congrArg (‖·‖ ≤ 1) (hrow (e x) j).2).mpr (hcol j).2

theorem exists_gen (ha : a ≠ 0) (hb : b ≠ 0) {O J : Submodule (Ov v) (Q (Kv v) a b)}
    (hO : Algebra.IsMaxOrder O) (hJ : IsLat J) (hR : ∀ x ∈ J, ∀ y ∈ O, x * y ∈ J) :
    ∃ g, Gen O J g := by
  by_cases h : Splits a b
  · obtain ⟨e, he⟩ := exists_equiv_matOrd ha hb h hO
    exact exists_gen_split e he hJ hR
  · exact exists_gen_ram ((isMaxOrder_iff_ram (ha := ha) (hb := hb) (h := h)).1 hO) hJ

end OrbitCount
