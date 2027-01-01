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

public import QuaternionKernel.Local.Assemble
public import QuaternionKernel.Local.Topo

/-!
# The local input for Proposition 3.2

In `SL₂(k_v)` there is a fixed noncentral `α ∈ K` such that every congruence subgroup
contains a nonempty open set of regular semisimple elements `g` with split centralizer,
each of which commutes with some `b` having `b ^ N` close to `α`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

noncomputable section

namespace Centrality

open QuaternionKernel QuaternionKernel.Local Filter Topology Matrix

section Abs

variable {F : Type} [Field F] [LField F]

/-- The traceless part `g - g⁻¹`. -/
def dif (g : G F) : M2 F := mat g - mat g⁻¹

/-- The discriminant of `g`. -/
def dsc (g : G F) : F := trc g ^ 2 - 4

/-- `diag(s, -s)`. -/
def jd (s : F) : M2 F := diagonal ![s, -s]

/-- The Cayley transform `(1 + Y) / (1 - Y)` of a traceless matrix, written as
`(1 + Y)² / det (1 + Y)`. -/
def cay (Y : M2 F) : M2 F := ((1 + Y).det)⁻¹ • ((1 + Y) * (1 + Y))

theorem det_cay {Y : M2 F} (h : (1 + Y).det ≠ 0) : (cay Y).det = 1 := by
  rw [cay, det_smul, det_mul, Fintype.card_fin]; field_simp

theorem commute_cay (l : F) (g : G F) : Commute (cay (l • dif g)) (mat g) := by
  have h1 : Commute (mat g⁻¹) (mat g) := by
    rw [Commute, SemiconjBy, mat_inv_mul, mat_mul_inv]
  have h2 : Commute (1 + l • dif g) (mat g) :=
    (Commute.one_left _).add_left (((Commute.refl _).sub_left h1).smul_left l)
  exact (h2.mul_left h2).smul_left _

theorem mat_dg (u : Fˣ) : mat (dg u) = diagonal ![(u : F), (u : F)⁻¹] := by
  ext i j; fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · rfl
  · exact dg_11 u

theorem dif_dg (u : Fˣ) : dif (dg u) = jd ((u : F) - (u : F)⁻¹) := by
  rw [dif, ← map_inv, mat_dg, mat_dg, jd, diagonal_sub]
  congr 1; ext i; fin_cases i <;> simp

theorem smul_jd (l s : F) : l • jd s = jd (l * s) := by
  rw [jd, jd, ← diagonal_smul]; congr 1; ext i; fin_cases i <;> simp

theorem one_add_jd (s : F) : 1 + jd s = diagonal ![1 + s, 1 - s] := by
  rw [jd, ← diagonal_one, diagonal_add]; congr 1; ext i; fin_cases i <;> simp [sub_eq_add_neg]

theorem det_jd (s : F) : (1 + jd s).det = (1 + s) * (1 - s) := by
  rw [one_add_jd, det_diagonal, Fin.prod_univ_two]; rfl

theorem aux_cay {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b)⁻¹ * (a * a) = a / b := by field_simp

theorem aux_cay' {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b)⁻¹ * (b * b) = (a / b)⁻¹ := by field_simp

theorem cay_jd (s : F) (w : Fˣ) (hw : (w : F) = (1 + s) / (1 - s)) (h1 : 1 + s ≠ 0)
    (h2 : 1 - s ≠ 0) : cay (jd s) = mat (dg w) := by
  rw [cay, det_jd, one_add_jd, diagonal_mul_diagonal, ← diagonal_smul, mat_dg]
  congr 1; ext i; fin_cases i
  · rw [hw]; exact aux_cay h1 h2
  · rw [hw]; exact aux_cay' h1 h2

/-- The natural number `p ^ (k + 1)`, `p` the residue characteristic. -/
def pn (F : Type) [Field F] [LField F] (k : ℕ) : ℕ := rc F ^ (k + 1)

theorem two_le_pn (k : ℕ) : 2 ≤ pn F k :=
  (Fact.out : (rc F).Prime).two_le.trans (Nat.le_self_pow (Nat.succ_ne_zero k) _)

theorem sm_pn (k : ℕ) : Sm ((k : ℤ) + 1) (pn F k : F) := by
  simpa [pn] using (sm_rc (F := F)).pow (k + 1)

/-- `1 + p ^ (k + 1)`. -/
def ru (k : ℕ) : Fˣ := Units.mk0 ((pn F k + 1 : ℕ) : F) (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _))

theorem ru_mem (k : ℕ) : dg (ru (F := F) k) ∈ cong F k := by
  have h : Sm ((k : ℤ) + 1) ((ru (F := F) k : F) - 1) := by simpa [ru] using sm_pn (F := F) k
  exact dg_mem_cong (h.mono (by omega)) (unit_of_sm_sub_one (h.mono (by omega)))

theorem ru_sub_ne (k : ℕ) : (ru (F := F) k : F) - (ru (F := F) k : F)⁻¹ ≠ 0 := by
  intro h
  have h1 : (ru (F := F) k : F) * (ru (F := F) k : F) = 1 := by
    nth_rw 2 [sub_eq_zero.1 h]; exact mul_inv_cancel₀ (Units.ne_zero _)
  have h1' : (((pn F k + 1) * (pn F k + 1) : ℕ) : F) = ((1 : ℕ) : F) := by
    rw [Nat.cast_mul, Nat.cast_one]; exact h1
  have h2 := Nat.cast_injective h1'
  have := two_le_pn (F := F) k
  nlinarith

/-- The ratio `(1 + p) / (1 - p)`. -/
theorem ratio_facts : (1 + (pn F 0 : F)) ≠ 0 ∧ (1 - (pn F 0 : F)) ≠ 0 ∧
    ∀ n : ℕ, n ≠ 0 → ((1 + (pn F 0 : F)) / (1 - (pn F 0 : F))) ^ n ≠ 1 := by
  have hp := two_le_pn (F := F) 0
  have h1 : (1 + (pn F 0 : F)) ≠ 0 := ne_zero_of_unit (unit_of_sm_sub_one (by simpa using sm_pn 0))
  have h2 : (1 - (pn F 0 : F)) ≠ 0 :=
    ne_zero_of_unit (unit_of_sm_sub_one (by simpa using (sm_pn (F := F) 0).neg))
  refine ⟨h1, h2, fun n hn h => h2 ?_⟩
  rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ h2)] at h
  have h3 : ((1 + pn F 0 : ℤ)) ^ n = (1 - pn F 0 : ℤ) ^ n := by exact_mod_cast h
  have h4 := congrArg Int.natAbs h3
  rw [Int.natAbs_pow, Int.natAbs_pow] at h4
  have h5 := Nat.pow_left_injective hn h4
  omega

end Abs

variable {k : Type} [Field k] [NumberField k] (v : Place k)

theorem exists_cong_of_eventually {γ : SLv v} {P : SLv v → Prop} (h : ∀ᶠ g in 𝓝 γ, P g) :
    ∃ n : ℕ, ∀ g, γ⁻¹ * g ∈ cong (Kv v) n → P g := by
  have hc : Continuous fun x : SLv v => γ * x := continuous_const.mul continuous_id
  obtain ⟨n, hn⟩ := exists_cong_subset v (U := (fun x => γ * x) ⁻¹' {g | P g})
    (hc.continuousAt.preimage_mem_nhds (by rwa [mul_one]))
  exact ⟨n, fun g hg => by simpa using hn hg⟩

theorem continuous_dif : Continuous (dif (F := Kv v)) :=
  (continuous_mat v).sub ((continuous_mat v).comp continuous_inv)

theorem continuous_dsc : Continuous (dsc (F := Kv v)) :=
  ((((continuous_mat v).matrix_elem 0 0).add ((continuous_mat v).matrix_elem 1 1)).pow 2).sub
    continuous_const

/-- **Local input.** -/
theorem exists_local {N : ℕ} (hN : N ≠ 0) :
    ∃ α ∈ K (Kv v), α * α ≠ 1 ∧ ∀ m n : ℕ, ∃ γ ∈ cong (Kv v) m, ∃ l : ℕ,
      ∀ g, γ⁻¹ * g ∈ cong (Kv v) l → (∃ z ≠ 0, z ^ 2 = dsc g) ∧
        ∃ b : SLv v, Commute (mat b) (mat g) ∧ α⁻¹ * b ^ N ∈ cong (Kv v) n := by
  obtain ⟨h1, h2, h3⟩ := ratio_facts (F := Kv v)
  set y : Kv v := (pn (Kv v) 0 : Kv v) with hy
  let r : (Kv v)ˣ := Units.mk0 ((1 + y) / (1 - y)) (div_ne_zero h1 h2)
  have hr : vl (r : Kv v) = 1 := by
    have u1 : vl (1 + y) = 1 := unit_of_sm_sub_one (by simpa [hy] using sm_pn (F := Kv v) 0)
    have u2 : vl (1 - y) = 1 :=
      unit_of_sm_sub_one (by simpa [hy] using (sm_pn (F := Kv v) 0).neg)
    change vl ((1 + y) / (1 - y)) = 1
    rw [div_eq_mul_inv]; exact unit_mul u1 (unit_inv u2)
  let β : SLv v := dg r
  have hβ : cay (jd y) = mat β := cay_jd y r rfl h1 h2
  have hαK : β ^ N ∈ K (Kv v) := by
    rw [← map_pow]; refine dg_mem_K ?_
    rw [Units.val_pow_eq_pow_val]
    exact unit_pow hr N
  refine ⟨β ^ N, hαK, fun h => h3 (N * 2) (by omega) ?_, fun m n => ?_⟩
  · have := congrArg (fun g : SLv v => g 0 0) h
    simp only [β, ← map_pow, ← pow_two, ← pow_mul, dg_00, one_00,
      Units.val_pow_eq_pow_val] at this
    exact this
  let u : (Kv v)ˣ := ru m
  set s : Kv v := (u : Kv v) - (u : Kv v)⁻¹ with hs
  have hs0 : s ≠ 0 := ru_sub_ne m
  let l : Kv v := y / s
  have hl : l • dif (dg u) = jd y := by rw [dif_dg, smul_jd, div_mul_cancel₀ _ hs0]
  have hdsc : dsc (dg u) = s ^ 2 := by rw [dsc, trc_dg, disc_eq]
  have hdet : (1 + l • dif (dg u)).det ≠ 0 := by rw [hl, det_jd]; exact mul_ne_zero h1 h2
  have hY : Continuous fun g : SLv v => 1 + l • dif g :=
    continuous_const.add ((continuous_dif v).const_smul l)
  have hD : Continuous fun g : SLv v => (1 + l • dif g).det := hY.matrix_det
  have hC : ContinuousAt (fun g : SLv v => cay (l • dif g) ^ N - mat (β ^ N)) (dg u) :=
    (((hD.continuousAt.inv₀ hdet).smul (hY.mul hY).continuousAt).pow N).sub continuousAt_const
  have h4 : (4 : Kv v) * s ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hs0)
  have e1 : ∀ᶠ g in 𝓝 (dg u), (1 + l • dif g).det ≠ 0 := hD.continuousAt.eventually_ne hdet
  have e2 : ∀ᶠ g in 𝓝 (dg u), MSm n (cay (l • dif g) ^ N - mat (β ^ N)) :=
    hC.eventually_mem ((isOpen_msm v n).mem_nhds (by
      change MSm n (cay (l • dif (dg u)) ^ N - mat (β ^ N))
      rw [hl, hβ, mat_pow, sub_self]; exact MSm.zero _))
  have e3 : ∀ᶠ g in 𝓝 (dg u), Sm (ord (4 * s ^ 2) + 1) (dsc g - s ^ 2) := by
    have hc : Continuous fun g : SLv v => dsc g - s ^ 2 :=
      (continuous_dsc v).sub continuous_const
    refine ((isOpen_sm v _).preimage hc).mem_nhds ?_
    change Sm _ (dsc (dg u) - s ^ 2); rw [hdsc, sub_self]; exact Sm.zero _
  obtain ⟨j, hj⟩ := exists_cong_of_eventually v (e1.and (e2.and (e3.and
    ((continuous_dsc v).continuousAt.eventually_ne (hdsc ▸ pow_ne_zero 2 hs0)))))
  refine ⟨dg u, ru_mem m, j, fun g hg => ?_⟩
  obtain ⟨g1, g2, g3, g4⟩ := hj g hg
  have hlt := (vl_lt_iff_sm h4).2 g3
  obtain ⟨z, hz⟩ := exists_sqrt_congr hlt ⟨s, rfl⟩
  let b : SLv v := ⟨cay (l • dif g), det_cay g1⟩
  have hb : (β ^ N)⁻¹ * b ^ N ∈ cong (Kv v) n := inv_mul_mem_cong_of (h := b ^ N) hαK g2
  exact ⟨⟨z, fun h0 => g4 (by rw [← hz, h0]; simp), hz⟩, b, commute_cay l g, hb⟩

end Centrality

end
