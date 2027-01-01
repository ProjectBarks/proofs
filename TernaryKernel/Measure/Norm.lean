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

public import TernaryKernel.Measure.Cong

/-! # A normal form for double cosets of `diag(1, SL₂)` in `SL₃` -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace ShellLib.Sh

open ShellLib.Dc ShellLib.Dc.Loc Matrix

noncomputable section

variable {F : Type*} [Field F]

/-- The subgroup `diag(1, SL₂)`. -/
def Hp (F : Type*) [Field F] : Subgroup (SL3 F) where
  carrier := {g | ∀ i, mat g i 0 = (1 : M3 F) i 0 ∧ mat g 0 i = (1 : M3 F) 0 i}
  one_mem' _ := ⟨rfl, rfl⟩
  mul_mem' {g h} hg hh i := by
    constructor
    · rw [mat_mul, Matrix.mul_apply]
      simp only [(hh _).1]
      rw [← Matrix.mul_apply, mul_one, (hg i).1]
    · rw [mat_mul, Matrix.mul_apply]
      simp only [(hg _).2]
      rw [← Matrix.mul_apply, one_mul, (hh i).2]
  inv_mem' {g} hg i := by
    constructor
    · have := congrFun (congrFun (mat_inv_mul g) i) 0
      rw [Matrix.mul_apply] at this
      simp only [(hg _).1] at this
      rwa [← Matrix.mul_apply, mul_one] at this
    · have := congrFun (congrFun (mat_mul_inv g) 0) i
      rw [Matrix.mul_apply] at this
      simp only [(hg _).2] at this
      rwa [← Matrix.mul_apply, one_mul] at this

/-- `diag(1, [[p, q], [r, s]])`. -/
def hE (p q r s : F) (h : p * s - q * r = 1) : SL3 F :=
  ⟨!![1, 0, 0; 0, p, q; 0, r, s], by simpa [det_fin_three] using h⟩

theorem hE_mem {p q r s : F} (h : p * s - q * r = 1) : hE p q r s h ∈ Hp F := fun i ↦ by
  fin_cases i <;> exact ⟨rfl, rfl⟩

theorem mat_hE {p q r s : F} (h : p * s - q * r = 1) :
    mat (hE p q r s h) = !![1, 0, 0; 0, p, q; 0, r, s] := rfl

/-- `[[p, q, 0], [r, s, 0], [0, 0, 1]]`. -/
def tE (p q r s : F) (h : p * s - q * r = 1) : SL3 F :=
  ⟨!![p, q, 0; r, s, 0; 0, 0, 1], by simpa [det_fin_three] using h⟩

theorem mat_tE {p q r s : F} (h : p * s - q * r = 1) :
    mat (tE p q r s h) = !![p, q, 0; r, s, 0; 0, 0, 1] := rfl

theorem inv_tE {p q r s : F} (h : p * s - q * r = 1) :
    mat (tE p q r s h)⁻¹ = !![s, -q, 0; -r, p, 0; 0, 0, 1] := by
  refine mat_inv_eq ?_
  rw [mat_tE, mul_fin_three]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> first | ring1 | linear_combination h

theorem row_col (g : SL3 F) :
    mat g⁻¹ 0 1 * mat g 1 0 + mat g⁻¹ 0 2 * mat g 2 0 = 1 - mat g 0 0 * mat g⁻¹ 0 0 := by
  have := congrFun (congrFun (mat_inv_mul g) 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_three, one_apply_eq] at this
  linear_combination this

theorem mem_Hp_of {g m : SL3 F} (hc : ∀ i, mat g i 0 = mat m i 0)
    (hr : ∀ i, mat g⁻¹ 0 i = mat m⁻¹ 0 i) : g⁻¹ * m ∈ Hp F := fun i ↦ by
  constructor
  · have := congrFun (congrFun (mat_inv_mul g) i) 0
    rw [Matrix.mul_apply] at this
    rw [mat_mul, Matrix.mul_apply]
    simpa only [hc] using this
  · have := congrFun (congrFun (mat_inv_mul m) 0) i
    rw [Matrix.mul_apply] at this
    rw [mat_mul, Matrix.mul_apply]
    simpa only [hr] using this

/-- Two elements with the same invariants `(g₀₀, (g⁻¹)₀₀)` of product `≠ 1` lie in one double
coset of `Hp`. -/
theorem exists_hp {g m : SL3 F} (h1 : mat g 0 0 = mat m 0 0) (h2 : mat g⁻¹ 0 0 = mat m⁻¹ 0 0)
    (hn : 1 - mat g 0 0 * mat g⁻¹ 0 0 ≠ 0) :
    ∃ x ∈ Hp F, ∃ y ∈ Hp F, x * g * y = m := by
  have eg := row_col g
  have em := row_col m
  rw [← h1, ← h2] at em
  set n := 1 - mat g 0 0 * mat g⁻¹ 0 0
  set a := mat g 1 0
  set b := mat g 2 0
  set c := mat g⁻¹ 0 1
  set d := mat g⁻¹ 0 2
  set a' := mat m 1 0
  set b' := mat m 2 0
  set c' := mat m⁻¹ 0 1
  set d' := mat m⁻¹ 0 2
  have hdet : (a' * c + d' * b) / n * ((b' * d + c' * a) / n) -
      (a' * d - d' * a) / n * ((b' * c - c' * b) / n) = 1 := by
    field_simp
    linear_combination (c' * a' + d' * b') * eg + n * em
  set x := hE _ _ _ _ hdet
  have hx : x ∈ Hp F := hE_mem hdet
  have hcol : ∀ i, mat (x * g) i 0 = mat m i 0 := fun i ↦ by
    rw [mat_mul, mat_hE, Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i
    · simpa using h1
    · change 0 * _ + _ * a + _ * b = a'
      simp; field_simp; linear_combination a' * eg
    · change 0 * _ + _ * a + _ * b = b'
      simp; field_simp; linear_combination b' * eg
  have hxi : mat x⁻¹ = !![1, 0, 0; 0, (b' * d + c' * a) / n, -((a' * d - d' * a) / n);
      0, -((b' * c - c' * b) / n), (a' * c + d' * b) / n] := by
    refine mat_inv_eq ?_
    rw [mat_hE, mul_fin_three]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> first | ring1 | linear_combination hdet
  have hrow : ∀ i, mat (x * g)⁻¹ 0 i = mat m⁻¹ 0 i := fun i ↦ by
    rw [_root_.mul_inv_rev, mat_mul, hxi, Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i
    · simpa using h2
    · change _ * 0 + c * _ + d * _ = c'
      simp; field_simp; linear_combination c' * eg
    · change _ * 0 + c * _ + d * _ = d'
      simp; field_simp; linear_combination d' * eg
  exact ⟨x, hx, _, mem_Hp_of hcol hrow, by group⟩

/-! ### Factorization of the normal form -/

variable {K : Loc F}

theorem mb_of {i : ℤ} {a b c d e f g h k : F} (ha : a ∈ K.ball i) (hb : b ∈ K.ball i)
    (hc : c ∈ K.ball i) (hd : d ∈ K.ball i) (he : e ∈ K.ball i) (hf : f ∈ K.ball i)
    (hg : g ∈ K.ball i) (hh : h ∈ K.ball i) (hk : k ∈ K.ball i) :
    MB K i !![a, b, c; d, e, f; g, h, k] := by
  intro r s
  fin_cases r <;> fin_cases s <;> assumption

theorem bd0_of {g : SL3 F} {a b c d e f h k l : F} (e' : mat g = !![a, b, c; d, e, f; h, k, l])
    (ha : a ∈ K.O) (hb : b ∈ K.O) (hc : c ∈ K.O) (hd : d ∈ K.O) (he : e ∈ K.O) (hf : f ∈ K.O)
    (hh : h ∈ K.O) (hk : k ∈ K.O) (hl : l ∈ K.O) : Bd K 0 g := by
  refine bd_zero_of ?_
  rw [e']
  simp only [← mem_ball_zero (K := K)] at *
  exact mb_of ha hb hc hd he hf hh hk hl

/-- Every double coset of `Hp` whose invariants lie in `p^{-J} O` and have product `≠ 1`
meets `SL₃(O) diag(p^{-J}, 1, p^J) SL₃(O)`. -/
theorem exists_normal (J : ℕ) {g : SL3 F} {u w : F} (hu : u ∈ K.O) (hw : w ∈ K.O)
    (h1 : mat g 0 0 = u * K.pw (-J)) (h2 : mat g⁻¹ 0 0 = w * K.pw (-J))
    (hn : 1 - mat g 0 0 * mat g⁻¹ 0 0 ≠ 0) :
    ∃ x ∈ Hp F, ∃ y ∈ Hp F, ∃ c₁ c₂, Bd K 0 c₁ ∧ Bd K 0 c₂ ∧ x * g * y = c₁ * dil K J * c₂ := by
  set A := K.pw J with hA
  have hA0 : A ≠ 0 := K.pw_ne J
  have hAi : K.pw (-J) = A⁻¹ := pw_neg _ _
  have hAO : A ∈ K.O := K.pw_mem J
  rw [hAi] at h1 h2
  have hd : u * A⁻¹ * (w * A⁻¹) - A⁻¹ * ((u * w - A * A) * A⁻¹) = 1 := by field_simp; ring
  obtain ⟨x, hx, y, hy, e⟩ := exists_hp (m := tE _ _ _ _ hd) h1 (by rw [inv_tE]; simpa using h2) hn
  have o := one_mem K.O
  have z := zero_mem K.O
  have mo := neg_mem o
  let l₁ : SL3 F := ⟨!![1, 0, 0; w, 1, 0; 0, 0, 1], by simp [det_fin_three]⟩
  let l₂ : SL3 F := ⟨!![1, 0, 0; 0, 0, -1; 0, 1, 0], by simp [det_fin_three]⟩
  let r₁ : SL3 F := ⟨!![0, 1, 0; 0, 0, 1; 1, 0, 0], by simp [det_fin_three]⟩
  let r₂ : SL3 F := ⟨!![1, 0, 0; u, 1, 0; 0, 0, 1], by simp [det_fin_three]⟩
  refine ⟨x, hx, y, hy, l₁ * l₂, r₁ * r₂, (bd0_of rfl o z z hw o z z z o).mul
    (bd0_of rfl o z z z z mo z o z), (bd0_of rfl z o z z z o o z z).mul
    (bd0_of rfl o z z hu o z z z o), ?_⟩
  rw [e]
  apply sl_ext
  have hD : mat (dil K J) = !![A⁻¹, 0, 0; 0, 1, 0; 0, 0, A] := by
    rw [mat_dil, hA, pw_nat, inv_pow]
  rw [mat_mul, mat_mul, mat_mul, mat_mul, hD, mat_tE]
  change _ = !![1, 0, 0; w, 1, 0; 0, 0, 1] * !![1, 0, 0; 0, 0, -1; 0, 1, 0] * _ *
    (!![0, 1, 0; 0, 0, 1; 1, 0, 0] * !![1, 0, 0; u, 1, 0; 0, 0, 1])
  simp only [mul_fin_three]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> first | ring1 | (field_simp; ring)

end

end ShellLib.Sh
