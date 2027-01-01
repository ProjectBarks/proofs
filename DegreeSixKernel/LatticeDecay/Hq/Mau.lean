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
public import DegreeSixKernel.LatticeDecay.Hq.Top
public import DegreeSixKernel.LatticeDecay.Sh.Flow
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # The Mautner phenomenon and shear data in `SL₃(ℍ)` -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace LatticeDecay.Hq

open Matrix TauCeti Quaternion Filter Topology LatticeDecay.Sh
open scoped Quaternion commutatorElement

noncomputable section

/-! ### Identities between elementary matrices -/

/-- Action on column vectors. -/
def hv (g : SLH) (w : Fin 3 → ℍ) : Fin 3 → ℍ := mt g *ᵥ w

@[simp] theorem hv_mul (g h : SLH) (w : Fin 3 → ℍ) : hv (g * h) w = hv g (hv h w) :=
  (mulVec_mulVec w _ _).symm

theorem hv_ext {g h : SLH} (H : ∀ w r, hv g w r = hv h w r) : g = h :=
  ext_mt (ext_iff_mulVec.2 fun w ↦ funext (H w))

theorem hv_tv {i j : Fin 3} (h : i ≠ j) (c : ℍ) (w : Fin 3 → ℍ) (r : Fin 3) :
    hv (tv h c) w r = if r = i then w r + c * w j else w r := mv_tv h c w r

theorem IsDg.hv {g : SLH} {d : Fin 3 → ℝ} (hg : IsDg g d) (w : Fin 3 → ℍ) (r : Fin 3) :
    hv g w r = d r • w r := by
  rw [LatticeDecay.Hq.hv, hg, rdiag, mulVec_diagonal, coe_mul_eq_smul]

theorem tv_commute {i j k l : Fin 3} (hij : i ≠ j) (hkl : k ≠ l) (hjk : j ≠ k) (hli : l ≠ i)
    (c d : ℍ) : Commute (tv hij c) (tv hkl d) :=
  coe_inj (commute_transvectionUnit hij hkl hjk hli c d).eq

theorem tv_comm {i j l : Fin 3} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (c d : ℍ) :
    tv hij c * tv hjl d = tv hjl d * tv hij c * tv hil (c * d) :=
  coe_inj (transvectionUnit_mul_transvectionUnit_eq_mul_mul hij hjl hil c d)

theorem h10 : (1 : Fin 3) ≠ 0 := by decide
theorem h12 : (1 : Fin 3) ≠ 2 := by decide
theorem h02 : (0 : Fin 3) ≠ 2 := by decide

/-- The entries `(X, 1, 1/X)`. -/
def dv (X : ℝ) : Fin 3 → ℝ := ![X, 1, X⁻¹]

/-- The reference element `diag(X, 1, 1/X)`. -/
def dX (X : ℝ) : SLH := dgm (dv X)

theorem isDg_dX {X : ℝ} (hX : X ≠ 0) : IsDg (dX X) (dv X) :=
  isDg_dgm (by simp [dv, Fin.prod_univ_three, hX])

/-- The entries `(1/3, 3, 1)`. -/
def dd : Fin 3 → ℝ := ![1 / 3, 3, 1]

theorem isDg_dd : IsDg (dgm dd) dd := isDg_dgm (by simp [dd, Fin.prod_univ_three])

/-- Real elementary matrix. -/
def tr {i j : Fin 3} (h : i ≠ j) (c : ℝ) : SLH := tv h c

theorem hv_tr {i j : Fin 3} (h : i ≠ j) (c : ℝ) (w : Fin 3 → ℍ) (r : Fin 3) :
    hv (tr h c) w r = if r = i then w r + c • w j else w r := by
  rw [tr, hv_tv, coe_mul_eq_smul]

theorem dd_factor {e : ℝ} (he : e ≠ 0) :
    dgm dd = tr h10 (2 / e) * tr h10.symm e * tr h10 (-(2 / 3) / e) * tr h10.symm (-(3 * e)) := by
  refine hv_ext fun w r ↦ ?_
  simp only [hv_mul, hv_tr, isDg_dd.hv]
  fin_cases r
  · simp [dd, smul_add, smul_smul]
    match_scalars <;> field_simp <;> ring
  · simp [dd, smul_add, smul_smul]
    match_scalars <;> field_simp <;> ring
  · simp [dd]

/-! ### Seminorms -/

/-- The kernel of a seminorm. -/
def nuKer {G : Type} [Group G] (ν : GroupSeminorm G) : Subgroup G where
  carrier := {g | ν g = 0}
  one_mem' := map_one_eq_zero ν
  mul_mem' {a b} ha hb := le_antisymm ((map_mul_le_add ν a b).trans (by
    rw [show ν a = 0 from ha, show ν b = 0 from hb, add_zero])) (apply_nonneg ..)
  inv_mem' {a} ha := (map_inv_eq_map ν a).trans ha

section
variable {G : Type} [Group G] {ν : GroupSeminorm G}

theorem nu_sandwich {u v : G} (a : ν u = 0) (b : ν v = 0) (g : G) : ν (u * g * v) = ν g := by
  have k : ∀ {u v : G}, ν u = 0 → ν v = 0 → ∀ g, ν (u * g * v) ≤ ν g := fun {u v} a b g ↦ by
    linarith [map_mul_le_add ν (u * g) v, map_mul_le_add ν u g]
  exact (k a b g).antisymm (by simpa [mul_assoc] using k (u := u⁻¹) (v := v⁻¹) (by simpa) (by simpa) (u * g * v))

theorem nu_conj {g u v : G} (z : ν g = 0) (e : g * u = v * g) : ν v = ν u := by
  rw [eq_mul_inv_of_mul_eq e.symm, nu_sandwich z (by simpa)]

/-- Contraction. -/
theorem nu_contract (u : ℍ → G) (hu : Tendsto (fun c ↦ ν (u c)) (𝓝 0) (𝓝 0))
    {r : ℝ} (hr : |r| < 1) (k : ∀ c, ν (u (r • c)) = ν (u c)) (c : ℍ) : ν (u c) = 0 := by
  have s : Tendsto (fun m : ℕ ↦ r ^ m • c) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr).smul_const c
  refine tendsto_const_nhds_iff.1 ((hu.comp s).congr fun m ↦ ?_)
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← ih]; simp only [Function.comp_apply]; rw [← k (r ^ m • c), smul_smul, pow_succ']

end

section
variable {ν : GroupSeminorm SLH} (cont : Tendsto ν (𝓝 1) (𝓝 0))
include cont

theorem tendsto_nu {i j : Fin 3} (h : i ≠ j) : Tendsto (fun c ↦ ν (tv h c)) (𝓝 0) (𝓝 0) :=
  cont.comp ((cont_tv h).tendsto' _ _ (tv_zero h))

theorem nu_dd (z : ∀ t, ν (tr h10 t) = 0) : ν (dgm dd) = 0 := by
  have t : Tendsto (fun c : ℝ ↦ ν (tr h10.symm c)) (𝓝 0) (𝓝 0) :=
    (tendsto_nu cont h10.symm).comp (continuous_coe.tendsto' _ _ coe_zero)
  have s : Tendsto (fun e : ℝ ↦ -(3 * e)) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have t2 : Tendsto (fun e : ℝ ↦ ν (tr h10.symm e) + ν (tr h10.symm (-(3 * e)))) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (t.add (t.comp s)).mono_left nhdsWithin_le_nhds
  refine le_antisymm (ge_of_tendsto t2 ?_) (apply_nonneg ..)
  filter_upwards [self_mem_nhdsWithin] with e (he : e ≠ 0)
  rw [dd_factor he]
  refine (map_mul_le_add ..).trans_eq ?_
  rw [nu_sandwich (z _) (z _)]

omit cont in
theorem dd_pos (i : Fin 3) : 0 < dd i := by fin_cases i <;> simp [dd]

omit cont in
theorem dd_ne {i j : Fin 3} (h : i ≠ j) : dd i ≠ dd j := by
  fin_cases i <;> fin_cases j <;> simp_all [dd] <;> norm_num

/-- **Mautner phenomenon** in `SL₃(ℍ)`. -/
theorem mautner (z : ∀ t, ν (tr h10 t) = 0) (g : SLH) : ν g = 0 := by
  have zd := nu_dd cont z
  refine mem_of_tv (nuKer ν) (fun i j h c ↦ ?_) g
  have hi := dd_pos i
  have hj := dd_pos j
  have k : ∀ c, ν (tv h ((dd i / dd j) • c)) = ν (tv h c) := fun c ↦
    nu_conj zd (isDg_dd.mul_tv h (by rw [smul_smul, mul_div_cancel₀ _ hj.ne']))
  change ν _ = 0
  rcases (dd_ne h).lt_or_gt with lt | lt
  · exact nu_contract (tv h) (tendsto_nu cont h)
      (by rw [abs_of_pos (by positivity), div_lt_one hj]; exact lt) k c
  · refine nu_contract (tv h) (tendsto_nu cont h) (r := dd j / dd i)
      (by rw [abs_of_pos (by positivity), div_lt_one hi]; exact lt) (fun c ↦ ?_) c
    rw [← k, smul_smul, show dd i / dd j * (dd j / dd i) = 1 by field_simp, one_smul]

end

/-! ### Shear data -/

/-- `1 + a E₁₀ + b E₁₂`. -/
def un (a b : ℝ) : SLH := tr h10 a * tr h12 b

theorem hv_un (a b : ℝ) (w : Fin 3 → ℍ) (r : Fin 3) :
    hv (un a b) w r = if r = 1 then w 1 + a • w 0 + b • w 2 else w r := by
  simp only [un, hv_mul, hv_tr]
  fin_cases r
  · simp
  · simp; abel
  · simp

theorem un_zero : un 0 0 = 1 := by simp [un, tr]

theorem un_left (a : ℝ) : un a 0 = tr h10 a := by simp [un, tr]

theorem un_add (a b c d : ℝ) : un (a + c) (b + d) = un a b * un c d := by
  refine hv_ext fun w r ↦ ?_
  simp only [hv_mul, hv_un]
  fin_cases r
  · simp
  · simp [add_smul]; abel
  · simp

theorem un_s₀ (s a b : ℝ) : un a b * tr h02 s = tr h02 s * un a (b + s * a) := by
  refine hv_ext fun w r ↦ ?_
  simp only [hv_mul, hv_un, hv_tr]
  fin_cases r
  · simp
  · simp [add_smul, smul_add, smul_smul, mul_comm a s]; abel
  · simp

theorem un_s₁ (s a b : ℝ) : un a b * tr h02.symm s = tr h02.symm s * un (a + s * b) b := by
  refine hv_ext fun w r ↦ ?_
  simp only [hv_mul, hv_un, hv_tr]
  fin_cases r
  · simp
  · simp [add_smul, smul_add, smul_smul, mul_comm b s]; abel
  · simp

theorem un_dX {X : ℝ} (hX : X ≠ 0) (a b : ℝ) :
    un a b * dX X = dX X * un (X * a) (X⁻¹ * b) := by
  refine hv_ext fun w r ↦ ?_
  simp only [hv_mul, hv_un, (isDg_dX hX).hv]
  fin_cases r
  · simp
  · simp [dv, smul_smul, mul_comm X, mul_comm X⁻¹]
  · simp

theorem cont_tr {i j : Fin 3} (h : i ≠ j) : Continuous (tr h) := (cont_tv h).comp continuous_coe

/-- The shear data in `SL₃(ℍ)`. -/
def flow : Flow SLH where
  v :=
    { toFun := fun w ↦ un (w.toAdd 0) (w.toAdd 1)
      map_one' := un_zero
      map_mul' := fun _ _ ↦ un_add _ _ _ _ }
  s₀ := tr h02
  s₁ := tr h02.symm
  h₀ := un_s₀
  h₁ := un_s₁
  cont := ((cont_tr h10).comp cont_c0).mul ((cont_tr h12).comp cont_c1)
  mautner ν cont z := mautner cont fun t ↦ by
    rw [← un_left]; exact z (.ofAdd (pt t 0))

/-- The scale `⌊√(X/3)⌋`. -/
def mX (X : ℝ) : ℕ := ⌊√(X / 3)⌋₊

theorem mX_spec {X : ℝ} (hX : 400 ≤ X) :
    0 < mX X ∧ X ^ (1 / 2 : ℝ) / 2 ≤ mX X ∧ (3 * (mX X : ℝ) ^ 2) ^ 2 ≤ X ^ 2 := by
  have hX0 : 0 < X := by linarith
  rw [mX, ← Real.sqrt_eq_rpow]
  have h8 : 20 ≤ √X := Real.le_sqrt_of_sq_le (by linarith)
  have hsqX := Real.sq_sqrt hX0.le
  have hsqY := Real.sq_sqrt (show 0 ≤ X / 3 by linarith)
  have hY0 := Real.sqrt_nonneg (X / 3)
  have hrel : 11 / 20 * √X ≤ √(X / 3) := Real.le_sqrt_of_sq_le (by nlinarith)
  have hle : (⌊√(X / 3)⌋₊ : ℝ) ≤ √(X / 3) := Nat.floor_le hY0
  have hlt : √(X / 3) < ⌊√(X / 3)⌋₊ + 1 := Nat.lt_floor_add_one _
  have hsq : 3 * (⌊√(X / 3)⌋₊ : ℝ) ^ 2 ≤ X := by
    have := (pow_le_pow_left₀ (by positivity) hle 2).trans hsqY.le
    linarith
  exact ⟨Nat.floor_pos.2 (by linarith), by linarith, pow_le_pow_left₀ (by positivity) hsq 2⟩

/-- The shift along `diag(X, 1, 1/X)`. -/
def shiftX (X : ℝ) : Shift flow where
  m := mX (max X 400)
  d := dX (max X 400)
  α := max X 400
  β := (max X 400)⁻¹
  pos := (mX_spec (le_max_right X 400)).1
  sep := by
    have h0 : 0 < max X 400 := lt_max_of_lt_right (by norm_num)
    rw [abs_of_pos h0, abs_inv, abs_of_pos h0, ← div_eq_mul_inv, div_le_iff₀ h0, ← sq]
    exact (mX_spec (le_max_right X 400)).2.2
  ne := (lt_max_of_lt_right (by norm_num) : 0 < max X 400).ne'
  hd := un_dX (lt_max_of_lt_right (by norm_num) : 0 < max X 400).ne'

theorem shiftX_d {X : ℝ} (hX : 400 ≤ X) : (shiftX X).d = dX X := by
  change dX (max X 400) = _; rw [max_eq_left hX]

theorem shiftX_m : ∀ᶠ X in atTop, X ^ (1 / 2 : ℝ) / 2 ≤ (shiftX X).m := by
  filter_upwards [eventually_ge_atTop (400 : ℝ)] with X hX
  change _ ≤ (mX (max X 400) : ℝ)
  rw [max_eq_left hX]; exact (mX_spec hX).2.1

end

end LatticeDecay.Hq
end
