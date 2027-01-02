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

public import ThinPart.GapTheory.HeightGap

@[expose] public section

set_option linter.all false

/-!
# Corollary 2.9 from the arithmetic Margulis lemma

The envelopes are taken in the representation `lawRep F ρ n`, which linearizes the almost law.
All constants depend only on `n`, `dB` (a bound for the dimension of the ambient algebra), `s`,
`c₀`, `c₁`, `r` and `δ`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace GapTheory

open NumberField InfinitePlace Module Real MeasureTheory Set Submodule
open scoped Pointwise ENNReal TensorProduct

theorem dst_nonneg' {X : Type*} [PDist X] (x y : X) : 0 ≤ dst x y := by
  have := dst_triangle x y x
  rw [dst_self, dst_comm y x] at this; linarith

/-- The displacement of a point as a length function. -/
def dispLen {Γ X : Type*} [Group Γ] [PDist X] [MulAction Γ X]
    (hiso : ∀ (g : Γ) (x y : X), dst (g • x) (g • y) = dst x y) (x : X) : WLen Γ where
  len g := dst x (g • x)
  nonneg g := dst_nonneg' _ _
  one := by simp
  inv g := dst_smul_inv hiso g x
  mul g h := dst_smul_mul_le hiso g h x

variable (F) in
/-- The representation in which envelopes are taken for Corollary 2.9. -/
noncomputable def lawRep {Γ B : Type*} [Field F] [Group Γ] [Ring B] [Algebra F B] (ρ : Γ →* B)
    (n : ℕ) : Γ →* ⨂[F] _ : Fin ((lawFor n).len + 1), Slot F B := wordRep F ρ _

/-- The height of these envelopes. -/
noncomputable def lawDim (n dB : ℕ) : ℕ := wordDim dB ((lawFor n).len + 1)

/-- The scale `η` of Corollary 2.9. -/
noncomputable def lawScale (n dB : ℕ) (s c₀ c₁ δ : ℝ) : ℝ :=
  1 / (4 * (gapConst n s c₀ c₁ + 1) * (lawDim n dB + 1) * redConst (lawDim n dB) (lawDim n dB) δ)

/-- The degree beyond which the gap applies. -/
noncomputable def lawDeg (n : ℕ) (s c₀ c₁ : ℝ) : ℝ := 2 * gapConst n s c₀ c₁ + 1

/-- The exponent `c` of Corollary 2.9. -/
noncomputable def lawExp (n dB : ℕ) (s c₀ c₁ r δ : ℝ) : ℝ := redExp r δ * lawScale n dB s c₀ c₁ δ

/-- The constant `C` of Corollary 2.9. -/
noncomputable def lawConst (n dB : ℕ) (s c₀ c₁ r δ : ℝ) : ℝ :=
  redConst (lawDim n dB) (lawDim n dB) δ + exp (lawExp n dB s c₀ c₁ r δ * lawDeg n s c₀ c₁)

theorem lawScale_pos (n dB : ℕ) {s : ℝ} (hs : 0 ≤ s) (c₀ c₁ δ : ℝ) :
    0 < lawScale n dB s c₀ c₁ δ := by
  have := gapConst_nonneg n hs c₀ c₁
  have := redConst_pos (lawDim n dB) (lawDim n dB) δ
  unfold lawScale; positivity

theorem lawExp_pos (n dB : ℕ) {s r δ : ℝ} (hs : 0 ≤ s) (c₀ c₁ : ℝ) (hr : 0 ≤ r) (hδ : 0 < δ) :
    0 < lawExp n dB s c₀ c₁ r δ := mul_pos (redExp_pos hr hδ) (lawScale_pos n dB hs c₀ c₁ δ)

theorem lawConst_nonneg (n dB : ℕ) (s c₀ c₁ r δ : ℝ) : 0 ≤ lawConst n dB s c₀ c₁ r δ := by
  have := redConst_pos (lawDim n dB) (lawDim n dB) δ
  unfold lawConst; positivity

variable {F K Γ B X : Type*} [Field F] [Field K] [NumberField K] [Group Γ] [Ring B] [Algebra F B]
  [FiniteDimensional F B] [PDist X] [MeasurableSpace X] [MulAction Γ X] [Countable Γ] [NbhdMeas X]

/-- If elements moving `x` by at most `R` generate the full envelope, the degree is bounded
linearly in `R`. -/
theorem ArithTrace.degree_le_of_env_eq_top {n dB : ℕ} (D : ArithTrace K Γ n)
    (hiso : ∀ (g : Γ) (x y : X), dst (g • x) (g • y) = dst x y)
    (ρ : Γ →* B) (hdB : finrank F B ≤ dB) (tr : B →ₗ[F] F) (e : K →+* F)
    (htr : ∀ g, tr (ρ g) = e (D.tr g)) (hwit : ∃ v, (lawFor n).defect D.tr v ≠ 0)
    {s c₀ c₁ R : ℝ} (hS : ((∑ w ∈ D.S, mult w : ℕ) : ℝ) ≤ s) (hR : 0 ≤ R) (x : X)
    (hbd : ∀ w ∈ D.S, ∀ g, w (D.tr g : K) ≤ exp (c₀ + c₁ * dst x (g • x)))
    (htop : env F (lawRep F ρ n) (short Γ R x) = envTop F (lawRep F ρ n)) :
    (finrank ℚ K : ℝ) ≤ gapConst n s c₀ c₁ * (1 + lawDim n dB * R) := by
  have hmap := map_defect (lawFor n) (MonoidHom.id Γ) D.tr (fun g => tr (ρ g))
    (fun z => e (z : K)) (fun a b => by simp) htr
  simp only [MonoidHom.id_apply] at hmap
  obtain ⟨v₀, h₀⟩ := hwit
  have hJ : finrank F (envTop F (lawRep F ρ n)) ≤ lawDim n dB := finrank_wordRep_le ρ hdB _
  have h1 := one_mem_short (Γ := Γ) hR x
  obtain ⟨v, hv, hne⟩ := exists_defect_ne_of_span ρ tr (lawFor n) le_rfl
    (T := short Γ R x ^ lawDim n dB) (Set.one_mem_pow h1)
    (fun g => by
      have := mem_envTop (F := F) (ρ := lawRep F ρ n) g
      rwa [← htop, env_eq_span_pow h1 hJ] at this)
    ⟨v₀, by rw [hmap]; exact (map_ne_zero e).2 (RingOfIntegers.coe_ne_zero_iff.2 h₀)⟩
  rw [hmap] at hne
  refine D.degree_le (dispLen hiso x) hS (by positivity) hbd
    (fun i => dst_smul_pow_le hiso (fun _ h => h) _ _ (hv i)) fun h => hne ?_
  rw [h]; simp

/-- **Corollary 2.9** through the almost law. -/
theorem ArithTrace.degree_bound {n dB : ℕ} (D : ArithTrace K Γ n) {ν : Measure X}
    (hν : ν univ ≠ ∞)
    (hiso : ∀ (g : Γ) (x y : X), dst (g • x) (g • y) = dst x y)
    (hmeas : ∀ g : Γ, Measurable fun x : X => dst x (g • x))
    (hfin : ∀ (R : ℝ) (x : X), (short Γ R x).Finite)
    (ρ : Γ →* B) (hdB : finrank F B ≤ dB) (tr : B →ₗ[F] F) (e : K →+* F)
    (htr : ∀ g, tr (ρ g) = e (D.tr g)) (hwit : ∃ v, (lawFor n).defect D.tr v ≠ 0)
    {s c₀ c₁ r δ : ℝ} (hS : ((∑ w ∈ D.S, mult w : ℕ) : ℝ) ≤ s)
    (hbd : ∀ x : X, ∀ w ∈ D.S, ∀ g, w (D.tr g : K) ≤ exp (c₀ + c₁ * dst x (g • x)))
    (hr : 0 ≤ r) (hδ : 0 < δ)
    (Kop : GapOp Γ ν (envelopes (lawRep F ρ n) (lawDim n dB)
      (finrank_wordRep_le ρ hdB _)).Proper r (ENNReal.ofReal (exp (-δ)))) :
    ν (thinSet Γ (lawScale n dB s c₀ c₁ δ * finrank ℚ K)) ≤
      ENNReal.ofReal (lawConst n dB s c₀ c₁ r δ *
        exp (-lawExp n dB s c₀ c₁ r δ * finrank ℚ K)) * ν univ := by
  have hs : 0 ≤ s := le_trans (Nat.cast_nonneg _) hS
  have hC := gapConst_nonneg n hs c₀ c₁
  have hη := lawScale_pos n dB hs c₀ c₁ δ
  have hc := lawExp_pos n dB hs c₀ c₁ hr hδ
  set J := lawDim n dB with hJdef
  set C := gapConst n s c₀ c₁ with hCdef
  set η := lawScale n dB s c₀ c₁ δ with hηdef
  set c := lawExp n dB s c₀ c₁ r δ with hcdef
  set d : ℝ := (finrank ℚ K : ℝ) with hddef
  set RC := redConst J J δ with hRC
  have hRC1 : 1 ≤ RC := one_le_redConst J J δ
  have hd : 0 < d := by rw [hddef]; exact_mod_cast finrank_pos
  by_cases hsmall : d ≤ lawDeg n s c₀ c₁
  · calc ν (thinSet Γ (η * d)) ≤ ν univ := measure_mono (subset_univ _)
      _ = 1 * ν univ := (one_mul _).symm
      _ ≤ _ := by
        gcongr
        rw [← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        calc (1 : ℝ) ≤ exp (c * lawDeg n s c₀ c₁) * exp (-c * d) := by
              rw [← exp_add]; exact one_le_exp (by nlinarith)
          _ ≤ _ := by
              gcongr
              change _ ≤ RC + _
              linarith
  push Not at hsmall
  have hL : 0 < η * d := by positivity
  have := reduction_exp ν hν (envelopes (lawRep F ρ n) J (finrank_wordRep_le ρ hdB _)) hiso hmeas
    hfin hr hδ Kop hL.le hL (n := J) (W := ∅) ?_
  · rw [trace_empty, zero_add] at this
    refine this.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    change RC * exp (-redExp r δ * (η * d)) ≤ (RC + _) * exp (-(redExp r δ * η) * d)
    rw [show -(redExp r δ * η) * d = -redExp r δ * (η * d) by ring]
    gcongr
    exact le_add_of_nonneg_right (exp_pos _).le
  intro x hx
  exfalso
  have hle := D.degree_le_of_env_eq_top (dB := dB) hiso ρ hdB tr e htr hwit hS
    (R := η * d + 4 * J * (η * d)) (by positivity) x (hbd x) (envelopes_env_eq_top.1 hx)
  rw [← hCdef, ← hddef, ← hJdef] at hle
  have hsc : (J : ℝ) * (η * d + 4 * J * (η * d)) ≤ RC * (η * d + η * d) :=
    scale_le_redConst J J δ hL.le hL.le
  have hη' : η * (4 * (C + 1) * (J + 1) * RC) = 1 := by
    rw [hηdef, lawScale]; exact one_div_mul_cancel (by positivity)
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  have h2 : C * (RC * (η * d + η * d)) ≤ d / 2 := by
    have : C * RC * η ≤ 1 / 4 := by
      have hpos : 0 ≤ RC * η := by positivity
      nlinarith [mul_nonneg hpos hJ0, mul_nonneg (mul_nonneg hpos hJ0) hC]
    nlinarith
  have h3 : C * (J * (η * d + 4 * J * (η * d))) ≤ C * (RC * (η * d + η * d)) := by gcongr
  have h4 : 2 * C + 1 < d := hsmall
  nlinarith

end GapTheory
