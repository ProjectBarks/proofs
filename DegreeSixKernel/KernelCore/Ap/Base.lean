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
public import DegreeSixKernel.KernelCore.Ord.Level
public import DegreeSixKernel.KernelCore.Ap.Reduce
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # The system of local groups and simultaneous approximation in `D` -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace KernelCore.Ap

open DegreeSixKernel NumberField TensorProduct Module WithZero KernelCore KernelCore.Ord

noncomputable section
variable {Z : Setup} {v : Place}

/-! ## The system of local groups -/

theorem exists_conj_Ksub (g : Z.Gv v) (n : ℕ) :
    ∃ n', ∀ u ∈ Ksub Z v n', g⁻¹ * u * g ∈ Ksub Z v n := by
  obtain ⟨k, hk⟩ := exists_dp_linear' (LinearMap.mulLeftRight (Kv v) (Z.lval g⁻¹, Z.lval g))
  refine ⟨n + k, fun u hu ↦ ?_⟩
  have := hk _ _ (mem_Ksub.1 hu)
  rw [show ((n + k : ℕ) : ℤ) - k = n by push_cast; ring] at this
  change Dp v n _
  convert this using 1
  simp only [lval_mul, LinearMap.mulLeftRight_apply, mul_sub, sub_mul, mul_one,
    lval_inv_mul]

theorem finite_not_Ksub (x : Z.G) : {v : Place | Z.toLoc v x ∉ Ksub Z v 0}.Finite :=
  (finite_not_dp (val x)).subset fun v hv h ↦ hv (mem_Ksub0.2 h)

variable (Z) in
/-- `G(k)` inside the product of the `G_v`. -/
def sys : Sys Place Z.G Z.Gv where
  f := Z.toLoc
  K := Ksub Z
  anti _ _ _ h := Ksub_anti h
  conj _ := exists_conj_Ksub
  ae := finite_not_Ksub

/-! ## Inverses near `1` -/

theorem loc_inj : Function.Injective (Z.loc v) := Algebra.TensorProduct.includeRight_injective (algebraMap ℚ (Kv v)).injective

theorem dp_swap {n : ℤ} {x y : Z.Dv v} (h : Dp v n (x - y)) : Dp v n (y - x) := by
  simpa using h.neg

theorem not_dp_one : ¬ Dp v 1 (1 : Z.Dv v) := fun h ↦ by
  have : ∀ n : ℕ, Dp v n (1 : Z.Dv v) := fun n ↦ by
    induction n with
    | zero => exact dp_one
    | succ n ih => simpa using ih.mul h
  exact one_ne_zero (loc_inj (Z := Z) (v := v) (by rw [map_one, map_zero]; exact eq_zero_of_forall_dp this))

/-- The inverse of an element congruent to `1` is integral. -/
theorem dp_inv_of_near {x y : Z.Dv v} (hx : Dp v 1 (x - 1)) (h : x * y = 1) : Dp v 0 y := by
  obtain ⟨j, hj⟩ := exists_dp y
  have e : y = 1 - (x - 1) * y := by rw [sub_mul, h, one_mul, sub_sub_cancel]
  induction j with
  | zero => simpa using hj
  | succ j ih =>
    refine ih ?_
    rw [e]
    exact (dp_one.mono (by omega)).sub ((hx.mul hj).mono (by push_cast; omega))

theorem nrdQ_inv (x : Z.D) : nrdQ x⁻¹ = (nrdQ x)⁻¹ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · exact eq_inv_of_mul_eq_one_right (by rw [← map_mul, mul_inv_cancel₀ hx, map_one])

theorem val_ne (g : Z.G) : val g ≠ 0 := (g : Z.Dˣ).ne_zero

theorem val_pow (g : Z.G) (n : ℕ) : val (g ^ n) = val g ^ n := Units.val_pow_eq_pow_val _ _

theorem G_ext {g h : Z.G} (e : val g = val h) : g = h := Subtype.ext (Units.ext e)

/-! ## Simultaneous approximation -/

/-- An integer deep at `v` and a unit elsewhere. -/
theorem exists_idem (v : Place) (n : ℕ) :
    ∃ s : 𝓞 ℚ, VDeep v n (kv v s) ∧ ∀ w : Place, w ≠ v → Valued.v (kv w s) = 1 :=
  let ⟨s, _, hs, hw⟩ := exists_only_at v n
  ⟨s, hs, fun w h ↦ valued_of_notMem (hw w h)⟩

open Classical in
/-- Simultaneous approximation of integral elements. -/
theorem exists_approx (T : Finset Place) (x : ∀ v, Z.Dv v) (hx : ∀ v ∈ T, Dp v 0 (x v))
    (n : ℕ) : ∃ y ∈ Z.O, ∀ v ∈ T, Dp v n (x v - Z.loc v y) := by
  choose s hs hs' using fun v : Place ↦ exists_idem v n
  let t : Place → 𝓞 ℚ := fun v ↦ ∏ w ∈ T.erase v, s w
  have ht : ∀ v : Place, Valued.v (kv v (t v : ℚ)) = 1 := fun v ↦ by
    simp only [t, kv_coe, map_prod]
    exact Finset.prod_eq_one fun w hw ↦ hs' w v (Finset.ne_of_mem_erase hw).symm
  have ht0 : ∀ v : Place, kv v (t v : ℚ) ≠ 0 := fun v h ↦ by
    have := ht v; rw [h, map_zero] at this; exact zero_ne_one this
  have htw : ∀ v w : Place, w ∈ T → w ≠ v → VDeep w n (kv w (t v : ℚ)) := fun v w hw hne ↦ by
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem s (Finset.mem_erase.2 ⟨hne, hw⟩)
    simp only [t, hc, Ord.coe_mul, kv_mul]
    exact vd_mul0' (hs w) (vdeep_int c)
  have key : ∀ v : Place, ∃ y ∈ Z.O, v ∈ T → Dp v n (x v - Z.loc v ((t v : ℚ) • y)) := fun v ↦ by
    by_cases hv : v ∈ T
    · obtain ⟨y, hy, h⟩ := exists_near ((hx v hv).smul0 (vdeep_inv (ht v))) n
      refine ⟨y, hy, fun _ ↦ ?_⟩
      have := h.smul0 (vdeep_int (v := v) (t v))
      rwa [smul_sub, smul_inv_smul₀ (ht0 v), ← loc_smul] at this
    · exact ⟨0, Z.O.zero_mem, fun h ↦ absurd h hv⟩
  choose y hy hy' using key
  refine ⟨∑ w ∈ T, (t w : ℚ) • y w, Z.O.sum_mem fun w _ ↦ int_smul_mem _ (hy w),
    fun v hv ↦ ?_⟩
  rw [← Finset.add_sum_erase T _ hv, map_add, ← sub_sub, map_sum]
  refine (hy' v hv).sub (dp_sum _ fun w hw ↦ ?_)
  rw [loc_smul]
  exact dp_gen (htw w v hv (Finset.ne_of_mem_erase hw).symm) (hy w)

/-- Simultaneous approximation of arbitrary elements. -/
theorem exists_approx_k (T : Finset Place) (x : ∀ v, Z.Dv v) (n : ℕ) :
    ∃ y : Z.D, ∀ v ∈ T, Dp v n (x v - Z.loc v y) := by
  obtain ⟨j, hj⟩ := exists_common T (fun v (j : ℕ) ↦ Dp v (-j) (x v))
    (fun v a b h h' ↦ Dp.mono h' (by omega)) fun v _ ↦ exists_dp _
  let m : ℕ := ∏ v ∈ T, nv v ^ j
  have hm : m ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ ↦ pow_ne_zero _ (nv_ne_zero v)
  have hmv : ∀ v ∈ T, j ≤ ordN v m := fun v hv ↦ by
    obtain ⟨c, hc⟩ : nv v ^ j ∣ m := Finset.dvd_prod_of_mem _ hv
    rw [hc] at hm ⊢
    rw [ordN_mul (left_ne_zero_of_mul hm) (right_ne_zero_of_mul hm)]
    exact (le_ordN_nv_pow v j).trans (Nat.le_add_right _ _)
  obtain ⟨N, hN⟩ : ∃ N, ∀ v ∈ T, ordN v m ≤ N := ⟨T.sup fun v ↦ ordN v m,
    fun v hv ↦ Finset.le_sup (f := fun v ↦ ordN v m) hv⟩
  obtain ⟨y, -, hy⟩ := exists_approx T (fun v ↦ (m : Kv v) • x v) (fun v hv ↦
    ((hj v hv).smul (vdeep_self (valued_natCast hm))).mono (by have := hmv v hv; dsimp only [ordN] at this; omega))
    (n + N)
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
  refine ⟨(m : ℚ)⁻¹ • y, fun v hv ↦ (dp_smul_of_eq (valued_natCast hm)).1 ?_⟩
  rw [smul_sub, ← kv_nat, ← loc_smul, smul_inv_smul₀ hm0, kv_nat]
  have := hN v hv
  dsimp only [ordN] at this
  exact (hy v hv).mono (by omega)

end

end KernelCore.Ap
end
