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

public import FunctionFieldKernel.Algebra.LocOrd

/-!
# Maximal orders at split places are conjugate to `M₂(O_v)`
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option linter.unusedSectionVars false

noncomputable section

namespace KernelCore.Algebra

open NumberField Submodule Matrix

variable {Fc : Type} [Field Fc] [FFld Fc] {v : FP Fc} {a b : Kv v}

/-- A bounded set of values in `k_v` containing a nonzero value has a largest norm. -/
theorem exists_max_norm {α : Type} (S : Set α) (f : α → Kv v) {C : ℝ}
    (hC : ∀ x ∈ S, ‖f x‖ ≤ C) {x₀ : α} (hx₀ : x₀ ∈ S) (h0 : f x₀ ≠ 0) :
    ∃ x ∈ S, f x ≠ 0 ∧ ∀ y ∈ S, ‖f y‖ ≤ ‖f x‖ := by
  have hp := norm_pi_pos v
  have hlt := norm_pi_lt v
  have key : ∀ x, f x ≠ 0 → ∃ n : ℤ, ‖f x‖ = ‖pi v‖ ^ n := fun x hx =>
    let ⟨n, hn⟩ := exists_norm_eq_zpow hx; ⟨n, by rw [hn, norm_zpow]⟩
  obtain ⟨n₀, hn₀⟩ := key x₀ h0
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt C ((one_lt_inv₀ hp).2 hlt)
  have hbdd : ∀ x ∈ S, ∀ n : ℤ, ‖f x‖ = ‖pi v‖ ^ n → -(m : ℤ) ≤ n := fun x hx n hn => by
    by_contra hc
    have h1 : ‖pi v‖ ^ (-(m : ℤ)) ≤ ‖pi v‖ ^ n :=
      zpow_le_zpow_right_of_le_one₀ hp hlt.le (not_le.1 hc).le
    rw [_root_.zpow_neg, zpow_natCast, ← inv_pow, ← hn] at h1
    exact hm.not_ge (h1.trans (hC x hx))
  obtain ⟨n, ⟨x, hx, hx0, hn⟩, hmin⟩ := Int.exists_least_of_bdd
    (P := fun n => ∃ x ∈ S, f x ≠ 0 ∧ ‖f x‖ = ‖pi v‖ ^ n)
    ⟨-(m : ℤ), fun n ⟨x, hx, _, hn⟩ => hbdd x hx n hn⟩ ⟨n₀, x₀, hx₀, h0, hn₀⟩
  refine ⟨x, hx, hx0, fun y hy => ?_⟩
  by_cases hy0 : f y = 0
  · rw [hy0, norm_zero]; exact norm_nonneg _
  obtain ⟨k, hk⟩ := key y hy0
  rw [hn, hk]
  exact zpow_le_zpow_right_of_le_one₀ hp hlt.le (hmin k ⟨y, hy, hy0, hk⟩)

/-- Matrices with integral entries. -/
def MInt (m : M2 (Kv v)) : Prop := ∀ i j, ‖m i j‖ ≤ 1

/-- Matrices with entries of norm at most `C`. -/
def MBd (C : ℝ) (m : M2 (Kv v)) : Prop := ∀ i j, ‖m i j‖ ≤ C

theorem MBd.add {C : ℝ} {m n : M2 (Kv v)} (hm : MBd C m) (hn : MBd C n) : MBd C (m + n) :=
  fun i j => nadd_le_of (hm i j) (hn i j)
theorem MBd.smul {C : ℝ} {m : M2 (Kv v)} (hm : MBd C m) (c : Kv v) : MBd (‖c‖ * C) (c • m) :=
  fun i j => nmul_le le_rfl (hm i j)
theorem MBd.mono {C D : ℝ} {m : M2 (Kv v)} (hm : MBd C m) (h : C ≤ D) : MBd D m :=
  fun i j => (hm i j).trans h
theorem MBd.mul {C D : ℝ} {m n : M2 (Kv v)} (hm : MBd C m) (hn : MBd D n) :
    MBd (C * D) (m * n) := fun i j => by
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  exact nadd_le_of (nmul_le (hm i 0) (hn 0 j)) (nmul_le (hm i 1) (hn 1 j))
theorem mbd_one : MBd 1 (1 : M2 (Kv v)) := fun i j => by
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem exists_mbd (m : M2 (Kv v)) : ∃ C, 0 ≤ C ∧ MBd C m :=
  ⟨max (max ‖m 0 0‖ ‖m 0 1‖) (max ‖m 1 0‖ ‖m 1 1‖), le_max_of_le_left (le_max_of_le_left
    (norm_nonneg _)), fun i j => by fin_cases i <;> fin_cases j <;> simp⟩

theorem exists_common_bd {ι : Type} [Fintype ι] (c : ι → ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ i, c i ≤ C :=
  ⟨‖c‖ + 1, by positivity, fun i => ((le_abs_self _).trans (norm_le_pi_norm c i)).trans
    (le_add_of_nonneg_right zero_le_one)⟩

/-- Linear maps out of `D_v` are bounded. -/
theorem exists_bd_toM (f : Q (Kv v) a b →ₗ[Kv v] M2 (Kv v)) :
    ∃ C : ℝ, 0 < C ∧ ∀ D x, Bd D x → MBd (D * C) (f x) := by
  choose c hc0 hc using fun i : Fin 4 => exists_mbd (f (bas i))
  obtain ⟨S, hS, hle⟩ := exists_common_bd c
  refine ⟨S, hS, fun D x hx => ?_⟩
  have hD : 0 ≤ D := (norm_nonneg _).trans (hx 0)
  have key : ∀ i, MBd (D * S) (coord x i • f (bas i)) := fun i =>
    ((hc i).smul _).mono (mul_le_mul (hx i) (hle i) (hc0 i) hD)
  rw [← sum_bas x, Fin.sum_univ_four]
  simp only [map_add, map_smul]
  exact (((key 0).add (key 1)).add (key 2)).add (key 3)

theorem exists_bd_ofM (f : M2 (Kv v) →ₗ[Kv v] Q (Kv v) a b) :
    ∃ C : ℝ, 0 < C ∧ ∀ D m, 0 ≤ D → MBd D m → Bd (D * C) (f m) := by
  choose c hc0 hc using fun p : Fin 2 × Fin 2 => exists_bd (f (single p.1 p.2 1))
  obtain ⟨S, hS, hle⟩ := exists_common_bd c
  refine ⟨S, hS, fun D m hD hm => ?_⟩
  have key : ∀ i j, Bd (D * S) (m i j • f (single i j 1)) := fun i j =>
    ((hc (i, j)).smul _).mono (mul_le_mul (hm i j) (hle _) (hc0 _) hD)
  have e : m = m 0 0 • single 0 0 1 + m 0 1 • single 0 1 1 + m 1 0 • single 1 0 1 +
      m 1 1 • single 1 1 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [e]; simp only [map_add, map_smul]
  exact (((key 0 0).add (key 0 1)).add (key 1 0)).add (key 1 1)

/-- The preimage of `M₂(O_v)`. -/
def matOrd (e : Q (Kv v) a b ≃ₐ[Kv v] M2 (Kv v)) : Submodule (Ov v) (Q (Kv v) a b) where
  carrier := {x | MInt (e x)}
  add_mem' hx hy := by rw [Set.mem_ofPred_eq, map_add]; exact MBd.add hx hy
  zero_mem' i j := by simp
  smul_mem' r x hx := by
    rw [Set.mem_ofPred_eq, rsmul r, map_smul]
    exact (MBd.smul hx _).mono (by rw [mul_one]; exact mem_Ov.1 r.2)

theorem mem_matOrd {e : Q (Kv v) a b ≃ₐ[Kv v] M2 (Kv v)} {x : Q (Kv v) a b} :
    x ∈ matOrd e ↔ MInt (e x) := Iff.rfl

theorem mem_scale_matOrd {e : Q (Kv v) a b ≃ₐ[Kv v] M2 (Kv v)} {c : Kv v} (hc : c ≠ 0)
    {x : Q (Kv v) a b} : x ∈ scale c (matOrd e) ↔ MBd ‖c‖ (e x) := by
  have h0 := norm_pos_iff.2 hc
  rw [mem_scale_iff hc, mem_matOrd, map_smul]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv, ← div_eq_inv_mul, div_le_one h0]

theorem isOrder_matOrd (e : Q (Kv v) a b ≃ₐ[Kv v] M2 (Kv v)) : IsOrder (matOrd e) := by
  obtain ⟨C, hC, h1⟩ := exists_bd_toM e.toLinearMap
  obtain ⟨D, hD, h2⟩ := exists_bd_ofM e.symm.toLinearMap
  refine ⟨isLat_of_balls (inv_pos.2 hC) (C := D) (fun x hx => (h1 _ x hx).mono ?_)
    fun x hx => ?_, ?_, fun x y hx hy => ?_⟩
  · rw [inv_mul_cancel₀ hC.ne']
  · have := h2 1 (e x) zero_le_one hx
    simpa using this
  · rw [mem_matOrd, map_one]; exact mbd_one
  · rw [mem_matOrd, map_mul]; simpa [MInt, MBd] using MBd.mul hx hy

/-! ### Conjugation -/

/-- Conjugation by an invertible matrix. -/
def conjM {F : Type} [Field F] (g h : M2 F) (hgh : g * h = 1) (hhg : h * g = 1) :
    M2 F ≃ₐ[F] M2 F where
  toFun m := h * m * g
  invFun m := g * m * h
  left_inv m := by
    change g * (h * m * g) * h = m
    rw [mul_assoc g, mul_assoc, hgh, mul_one, ← mul_assoc, hgh, one_mul]
  right_inv m := by
    change h * (g * m * h) * g = m
    rw [mul_assoc h, mul_assoc, hhg, mul_one, ← mul_assoc, hhg, one_mul]
  map_mul' m n := by
    rw [show h * m * g * (h * n * g) = h * m * (g * h) * n * g by simp only [mul_assoc], hgh,
      mul_one]; simp only [mul_assoc]
  map_add' m n := by rw [mul_add, add_mul]
  commutes' r := by
    rw [← _root_.Algebra.commutes, mul_assoc, hhg, mul_one]

/-- Change of basis to the columns `(p, q)` and `(0, r)`. -/
theorem exists_tri_change {F : Type} [Field F] (p q r : F) (hp : p ≠ 0) (hr : r ≠ 0) :
    ∃ g g' : M2 F, g * g' = 1 ∧ g' * g = 1 ∧ ∀ m : M2 F, g' * m * g =
      !![(m 0 0 * p + m 0 1 * q) / p, (m 0 0 * 0 + m 0 1 * r) / p;
        ((m 1 0 * p + m 1 1 * q) - (m 0 0 * p + m 0 1 * q) / p * q) / r,
        ((m 1 0 * 0 + m 1 1 * r) - (m 0 0 * 0 + m 0 1 * r) / p * q) / r] := by
  refine ⟨!![p, 0; q, r], !![p⁻¹, 0; -(q / (p * r)), r⁻¹], ?_, ?_, fun m => ?_⟩ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;>
    field_simp <;> ring

/-- Every order at a split place lies in the preimage of `M₂(O_v)` under some isomorphism. -/
theorem exists_le_matOrd (e : Q (Kv v) a b ≃ₐ[Kv v] M2 (Kv v))
    {O : Submodule (Ov v) (Q (Kv v) a b)} (hO : IsOrder O) :
    ∃ e' : Q (Kv v) a b ≃ₐ[Kv v] M2 (Kv v), O ≤ matOrd e' := by
  -- the lattice of first columns
  let col : Q (Kv v) a b → Fin 2 → Kv v := fun x i => e x i 0
  obtain ⟨c, hc, -, hin, hout⟩ := hO.balls
  obtain ⟨C, hC, h1⟩ := exists_bd_toM e.toLinearMap
  obtain ⟨D, hD, h2⟩ := exists_bd_ofM e.symm.toLinearMap
  obtain ⟨n, hn⟩ := exists_pi_pow_le (v := v) (div_pos (norm_pos_iff.2 hc) hD)
  set d := pi v ^ n
  have hd : d ≠ 0 := pow_ne_zero _ (pi_ne_zero v)
  have hsing : ∀ i, e.symm (single i 0 d) ∈ O := fun i => hin _ (by
    have := h2 ‖d‖ (single i 0 d) (norm_nonneg _) fun k l => by
      rw [single_apply]; split_ifs <;> simp
    exact this.mono ((le_div_iff₀ hD).1 hn))
  have hbd : ∀ x ∈ O, ∀ i, ‖col x i‖ ≤ ‖c‖⁻¹ * C := fun x hx i => h1 _ x (hout x hx) i 0
  obtain ⟨u, hu, hu0, humax⟩ := exists_max_norm (O : Set _) (fun x => col x 0) (hbd · · 0)
    (hsing 0) (by simpa [col] using hd)
  obtain ⟨w, ⟨hw, hw0⟩, hw1, hwmax⟩ := exists_max_norm {x | x ∈ O ∧ col x 0 = 0}
    (fun x => col x 1) (fun x hx => hbd x hx.1 1) (x₀ := e.symm (single 1 0 d))
    ⟨hsing 1, by simp [col]⟩ (by simpa [col] using hd)
  have hdiv : ∀ {s t : Kv v}, t ≠ 0 → ‖s‖ ≤ ‖t‖ → ‖s / t‖ ≤ 1 := fun ht hst => by
    rw [norm_div]; exact (div_le_one (norm_pos_iff.2 ht)).2 hst
  -- coordinates in the basis `col u`, `col w`
  have hcoord : ∀ x ∈ O, ‖col x 0 / col u 0‖ ≤ 1 ∧
      ‖(col x 1 - col x 0 / col u 0 * col u 1) / col w 1‖ ≤ 1 := fun x hx => by
    have hs := hdiv hu0 (humax x hx)
    refine ⟨hs, hdiv hw1 (hwmax (x - (col x 0 / col u 0) • u) ⟨O.sub_mem hx (lsmul hs hu), ?_⟩
      |> fun h => by simpa [col] using h)⟩
    simp [col, div_mul_cancel₀ _ hu0]
  obtain ⟨g, g', hgg, hgg', hform⟩ := exists_tri_change (col u 0) (col u 1) (col w 1) hu0 hw1
  refine ⟨e.trans (conjM g g' hgg hgg'), fun x hx => ?_⟩
  change MInt (g' * e x * g)
  have hcol : ∀ y ∈ O, ‖col (x * y) 0 / col u 0‖ ≤ 1 ∧
      ‖(col (x * y) 1 - col (x * y) 0 / col u 0 * col u 1) / col w 1‖ ≤ 1 :=
    fun y hy => hcoord _ (hO.mul_mem hx hy)
  have e1 : ∀ (y : Q (Kv v) a b) i, col (x * y) i = e x i 0 * col y 0 + e x i 1 * col y 1 :=
    fun y i => by simp only [col, map_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have ku := hcol u hu
  have kw := hcol w hw
  simp only [e1, hw0] at ku kw
  rw [hform]
  intro i j
  fin_cases i <;> fin_cases j
  exacts [ku.1, kw.1, ku.2, kw.2]

/-- A maximal order at a split place is `M₂(O_v)`. -/
theorem exists_equiv_matOrd (ha : a ≠ 0) (hb : b ≠ 0) (h : Splits a b)
    {O : Submodule (Ov v) (Q (Kv v) a b)} (hO : IsMaxOrder O) :
    ∃ e : Q (Kv v) a b ≃ₐ[Kv v] M2 (Kv v), ∀ x, x ∈ O ↔ MInt (e x) := by
  obtain ⟨e⟩ := (splits_iff_equiv ha hb).1 h
  obtain ⟨e', he'⟩ := exists_le_matOrd e hO.1
  exact ⟨e', fun x => by rw [hO.eq_of_le (isOrder_matOrd e') he']; rfl⟩

theorem exists_lmaxOrder' (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ O : Submodule (Ov v) (Q (Kv v) a b), IsMaxOrder O :=
  let ⟨_, hO⟩ := exists_order (R := Ov v) (a := a) (b := b); let ⟨M, _, hM⟩ := exists_lmaxOrder ha hb hO; ⟨M, hM⟩

/-- Conjugation corresponds to the adjugate. -/
theorem equiv_star {F : Type} [Field F] [NeZero (2 : F)] {a b : F} (e : Q F a b ≃ₐ[F] M2 F)
    (x : Q F a b) : e (star x) = (e x).adjugate := by
  rw [star_eq_sub, map_sub, sc_eq, AlgEquiv.commutes, ← equiv_trace e x,
    Matrix.adjugate_fin_two, Matrix.trace_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_eq_diagonal]

end KernelCore.Algebra

end
