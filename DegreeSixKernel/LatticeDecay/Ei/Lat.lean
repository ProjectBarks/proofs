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
public import DegreeSixKernel.LatticeDecay.Ei.Span
public import DegreeSixKernel.LatticeDecay.Ei.Norm
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Coordinate lattices in a cubic algebra. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.deprecated false

namespace LatticeDecay.Ei

open LatticeDecay.Ei.BN Module NumberField WithZero
open scoped Quaternion

noncomputable section
section Scal
variable {K : Type} [Field K] [NumberField K] {m : ℕ}

theorem sm_div_iff {c x : K} (hc : c ≠ 0) : Sm m 0 (x / c) ↔ ∀ v, Abv m v → vl v x ≤ vl v c :=
  forall₂_congr fun v _ ↦ by
    rw [map_div₀, pow_zero, div_le_one₀ (zero_lt_iff.2 (vl_ne_zero v hc))]

theorem sm_of_mul_pow {k : ℕ} {x : K} (h : Sm m 0 x) : Sm m k ((m : K) ^ k * x) :=
  (sm_pow_self m k).mul h

theorem sm_mul_pow_iff (hm : m ≠ 0) {k : ℕ} {x : K} : Sm m k ((m : K) ^ k * x) ↔ Sm m 0 x := by
  rw [sm_iff_div hm, mul_div_cancel_left₀ _ (natCast_pow_ne_zero hm k)]

theorem eq_mul_div_pow (hm : m ≠ 0) (k : ℕ) (x : K) : x = (m : K) ^ k * (x / (m : K) ^ k) :=
  (mul_div_cancel₀ _ (natCast_pow_ne_zero hm k)).symm

/-- Shift a level-zero implication. -/
theorem sm_shift (hm : m ≠ 0) {b : ℕ} (f : K → K) (hf : ∀ (k : ℕ) x, f ((m : K) ^ k * x) = (m : K) ^ k * f x)
    (h : ∀ x, Sm m 0 x → Sm m 0 ((m : K) ^ b * f x)) {k : ℕ} {x : K} (hx : Sm m (k + b) x) :
    Sm m k (f x) := by
  have := sm_of_mul_pow (k := k) (h _ ((sm_iff_div hm).1 hx))
  rwa [← mul_assoc, ← pow_add, ← hf, ← eq_mul_div_pow hm] at this

/-- An integer close to a locally integral element. -/
theorem exists_int_near_sm (hm : m ≠ 0) {x : K} (hx : Sm m 0 x) (k : ℕ) :
    ∃ a : 𝓞 K, Sm m k (x - a) := by
  classical
  obtain ⟨j, hj⟩ := exists_bound (abvSet K m) (fun v j ↦ exp (-(j : ℤ)) ≤ vl v (m : K) ^ k)
    (fun v a b h h' ↦ le_trans (exp_le_exp.2 (by omega)) h')
    fun v _ ↦ exists_exp_neg_le (pow_ne_zero _ (vl_natCast_ne_zero v hm))
  obtain ⟨a, ha⟩ := IsDedekindDomain.HeightOneSpectrum.exists_forall_valued_sub_le (K := K)
    (abvSet K m) (fun v ↦ if h : Abv m v then ⟨algebraMap K _ x, by
      rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers, valued_alg]
      exact hx.le_one h⟩ else 0) fun _ ↦ j
  refine ⟨a, fun v hv ↦ ?_⟩
  have := ha v ((mem_abvSet hm).2 hv)
  rw [dite_eq_left hv] at this
  change Valued.v (algebraMap K _ x - algebraMap (𝓞 K) _ a) ≤ _ at this
  rw [IsScalarTower.algebraMap_apply (𝓞 K) K, ← map_sub, valued_alg] at this
  exact this.trans (hj v ((mem_abvSet hm).2 hv))

open Classical in
/-- Weights making a combination of `z` of maximal valuation above `m`. -/
theorem exists_weights (hm : m ≠ 0) (hne : ∃ v : Pl K, Abv m v) {n : ℕ} (z : Fin (n + 1) → K)
    (hz : ∃ i, z i ≠ 0) :
    ∃ a : Fin (n + 1) → 𝓞 K, (∑ i, (a i : K) * z i) ≠ 0 ∧
      ∀ i, Sm m 0 (z i / ∑ l, (a l : K) * z l) := by
  choose i hi using fun v : Pl K ↦ Finite.exists_max fun i ↦ vl v (z i)
  choose t ht using fun l : Fin (n + 1) ↦ IsDedekindDomain.exists_forall_sub_mem_ideal
    (s := abvSet K m) (fun v ↦ v.asIdeal) (fun _ ↦ 1) (fun v _ ↦ v.prime)
    (fun _ _ _ _ h e ↦ h (IsDedekindDomain.HeightOneSpectrum.ext e))
    fun v ↦ if i v = l then 1 else 0
  have ht' : ∀ v, Abv m v → ∀ l, t l - (if i v = l then 1 else 0) ∈ v.asIdeal := fun v hv l ↦ by
    simpa using ht l v ((mem_abvSet hm).2 hv)
  obtain ⟨i0, hi0⟩ := hz
  have key : ∀ v, Abv m v → vl v (∑ l, (t l : K) * z l) = vl v (z (i v)) ∧ z (i v) ≠ 0 :=
    fun v hv ↦ by
    have hpos : 0 < vl v (z (i v)) := (zero_lt_iff.2 (vl_ne_zero v hi0)).trans_le (hi v i0)
    refine ⟨?_, fun e ↦ by simp [e] at hpos⟩
    have h1 : vl v (t (i v) : K) = 1 := by
      have := ht' v hv (i v)
      rw [ite_eq_left rfl] at this
      refine (v.valuation_eq_one_iff_notMem (K := K)).2 fun h ↦ v.isPrime.ne_top ?_
      exact (Ideal.eq_top_iff_one _).2 (by simpa using sub_mem h this)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (i v)),
      Valuation.map_add_eq_of_lt_left _ ?_, map_mul, h1, one_mul]
    rw [map_mul, h1, one_mul]
    refine Valuation.map_sum_lt _ hpos.ne' fun l hl ↦ ?_
    have := ht' v hv l
    rw [ite_eq_right (Finset.ne_of_mem_erase hl).symm, sub_zero] at this
    have h2 : vl v (t l : K) < 1 := (v.valuation_lt_one_iff_mem (K := K) _).2 this
    rw [map_mul]
    calc vl v (t l : K) * vl v (z l) ≤ vl v (t l : K) * vl v (z (i v)) := mul_le_mul' le_rfl (hi v l)
      _ < 1 * vl v (z (i v)) := mul_lt_mul_of_pos_right h2 hpos
      _ = _ := one_mul _
  have hs : (∑ l, (t l : K) * z l) ≠ 0 := fun e ↦ by
    obtain ⟨v, hv⟩ := hne
    have := (key v hv).1
    rw [e, map_zero] at this
    exact vl_ne_zero v (key v hv).2 this.symm
  exact ⟨t, hs, fun l ↦ (sm_div_iff hs).2 fun v hv ↦ (key v hv).1 ▸ hi v l⟩

end Scal

section Lat
variable {F A : Type} [Field F] [NumberField F] [DivisionRing A] [Algebra F A] [IsCub F A]

variable (F) in
/-- Coordinates. -/
def co (i : Fin 9) (x : A) : F := (ob F A).repr x i

theorem co_smul (i : Fin 9) (c : F) (x : A) : co F i (c • x) = c * co F i x := by simp [co]

theorem sum_co (x : A) : ∑ i, co F i x • ob F A i = x := (ob F A).sum_repr x

variable (F) in
/-- All coordinates have depth `k`. -/
def Co (m k : ℕ) (x : A) : Prop := ∀ i, Sm m k (co F i x)

variable {m k j : ℕ} {x y : A}

theorem Co.mono (h : Co F m k x) (hjk : j ≤ k) : Co F m j x := fun i ↦ (h i).mono hjk
theorem co_zero : Co F m k (0 : A) := fun i ↦ by simpa [co] using sm_zero (K := F) m k
theorem Co.add (hx : Co F m k x) (hy : Co F m k y) : Co F m k (x + y) := fun i ↦ by
  simpa [co] using (hx i).add (hy i)
theorem Co.neg (hx : Co F m k x) : Co F m k (-x) := fun i ↦ by simpa [co] using (hx i).neg
theorem Co.sub (hx : Co F m k x) (hy : Co F m k y) : Co F m k (x - y) := fun i ↦ by
  simpa [co] using (hx i).sub (hy i)
theorem Co.smul {c : F} (hc : Sm m j c) (hx : Co F m k x) : Co F m (j + k) (c • x) := fun i ↦ by
  rw [co_smul]; exact hc.mul (hx i)
theorem Co.smul0 {c : F} (hc : Sm m 0 c) (hx : Co F m k x) : Co F m k (c • x) := fun i ↦ by
  rw [co_smul]; exact hc.mul_left (hx i)
theorem co_sum {ι : Type} (s : Finset ι) {f : ι → A} (h : ∀ i ∈ s, Co F m k (f i)) :
    Co F m k (∑ i ∈ s, f i) :=
  Finset.sum_induction f (Co F m k) (fun _ _ ↦ Co.add) co_zero h
theorem co_ob (i : Fin 9) : Co F m 0 (ob F A i) := fun l ↦ by
  simp only [co, Basis.repr_self, Finsupp.single_apply]
  split_ifs
  exacts [sm_one, sm_zero _ _]

theorem co_iff_div (hm : m ≠ 0) : Co F m k x ↔ Co F m 0 (((m : F) ^ k)⁻¹ • x) :=
  forall_congr' fun i ↦ by rw [co_smul, sm_iff_div hm, div_eq_inv_mul]

theorem co_pow_smul_iff (hm : m ≠ 0) : Co F m (k + j) ((m : F) ^ k • x) ↔ Co F m j x := by
  rw [co_iff_div hm, co_iff_div hm (k := j), smul_smul, pow_add, mul_inv, mul_comm ((m : F) ^ k)⁻¹,
    inv_mul_cancel_right₀ (natCast_pow_ne_zero hm k)]

theorem exists_unscale (hm : m ≠ 0) (h : Co F m k x) : ∃ w, Co F m 0 w ∧ x = (m : F) ^ k • w :=
  ⟨_, (co_iff_div hm).1 h, (smul_inv_smul₀ (natCast_pow_ne_zero hm k) x).symm⟩

theorem co_scale (h : Co F m 0 x) (k : ℕ) : Co F m k ((m : F) ^ k • x) :=
  Co.smul (sm_pow_self m k) h

theorem exists_co_bd (hm : m ≠ 0) (x : A) : ∃ b : ℕ, Co F m 0 ((m : F) ^ b • x) :=
  (exists_sm_mul_all hm fun i ↦ co F i x).imp fun b h i ↦ by rw [co_smul]; exact h i

theorem Co.bd_mono {b c : ℕ} (h : Co F m 0 ((m : F) ^ b • x)) (hbc : b ≤ c) :
    Co F m 0 ((m : F) ^ c • x) := fun i ↦ by
  have := h i
  rw [co_smul] at this ⊢
  exact BN.bd_mono this hbc

theorem exists_co_bd_all {ι : Type} [Fintype ι] (hm : m ≠ 0) (f : ι → A) :
    ∃ b : ℕ, ∀ i, Co F m 0 ((m : F) ^ b • f i) :=
  (exists_bound Finset.univ (fun i b ↦ Co F m 0 ((m : F) ^ b • f i))
    (fun _ _ _ h h' ↦ Co.bd_mono h' h) fun i _ ↦ exists_co_bd hm (f i)).imp
    fun _ h i ↦ h i (Finset.mem_univ i)

/-- Shift a bound for a linear map out of `A`. -/
theorem shift_out (hm : m ≠ 0) {b : ℕ} (f : A →ₗ[F] F)
    (h : ∀ x, Co F m 0 x → Sm m 0 ((m : F) ^ b * f x)) (hx : Co F m (k + b) x) : Sm m k (f x) := by
  obtain ⟨w, hw, rfl⟩ := exists_unscale hm hx
  rw [map_smul, smul_eq_mul, pow_add, mul_assoc]
  exact sm_of_mul_pow (h w hw)

theorem shift_in (hm : m ≠ 0) {b : ℕ} (f : F →ₗ[F] A)
    (h : ∀ c, Sm m 0 c → Co F m 0 ((m : F) ^ b • f c)) {c : F} (hc : Sm m (k + b) c) :
    Co F m k (f c) := by
  have := co_scale (h _ ((sm_iff_div hm).1 hc)) k
  rwa [smul_smul, ← pow_add, ← map_smul, smul_eq_mul, ← eq_mul_div_pow hm] at this

theorem shift_end (hm : m ≠ 0) {b : ℕ} (f : A →ₗ[F] A)
    (h : ∀ x, Co F m 0 x → Co F m 0 ((m : F) ^ b • f x)) (hx : Co F m (k + b) x) :
    Co F m k (f x) := by
  obtain ⟨w, hw, rfl⟩ := exists_unscale hm hx
  rw [map_smul, pow_add, mul_smul]
  exact co_scale (h w hw) k

theorem exists_bd_out (hm : m ≠ 0) (f : A →ₗ[F] F) :
    ∃ b : ℕ, ∀ x, Co F m 0 x → Sm m 0 ((m : F) ^ b * f x) :=
  (exists_sm_mul_all hm fun i ↦ f (ob F A i)).imp fun b h x hx ↦ by
    rw [← sum_co (F := F) x, map_sum, Finset.mul_sum]
    exact sm_sum _ _ fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_left_comm]; exact (hx i).mul (h i)

theorem exists_bd_end (hm : m ≠ 0) (f : A →ₗ[F] A) :
    ∃ b : ℕ, ∀ x, Co F m 0 x → Co F m 0 ((m : F) ^ b • f x) :=
  (exists_co_bd_all (F := F) hm fun i ↦ f (ob F A i)).imp fun b h x hx ↦ by
    rw [← sum_co (F := F) x, map_sum, Finset.smul_sum]
    exact co_sum _ fun i _ ↦ by rw [map_smul, smul_comm]; exact (h i).smul0 (hx i)

theorem exists_bd_mul (hm : m ≠ 0) :
    ∃ b : ℕ, ∀ x y : A, Co F m 0 x → Co F m 0 y → Co F m 0 ((m : F) ^ b • (x * y)) :=
  (exists_co_bd_all (F := F) hm fun p : Fin 9 × Fin 9 ↦ ob F A p.1 * ob F A p.2).imp
    fun b h x y hx hy ↦ by
    rw [← sum_co (F := F) x, ← sum_co (F := F) y, Finset.sum_mul_sum, Finset.smul_sum]
    refine co_sum _ fun i _ ↦ ?_
    rw [Finset.smul_sum]
    refine co_sum _ fun l _ ↦ ?_
    rw [smul_mul_smul_comm, smul_comm]
    exact (h (i, l)).smul0 ((hx i).mul (hy l))

end Lat

end

end LatticeDecay.Ei
end
