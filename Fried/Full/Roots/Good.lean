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

public import Fried.Full.Roots.Basic
public import Fried.Full.Roots.Poly

/-! The ring `𝒪` of any `Roots` is discrete and its rational span is dense. -/

@[expose] public section


namespace Fried.Full.Roots

open Finset

noncomputable section

variable (R : Roots)

/-- The combination of the first powers with given coefficients. -/
def vand : (Fin (Fintype.card R.Θ) → ℂ) →ₗ[ℂ] R.E :=
  Fintype.linearCombination ℂ fun l : Fin (Fintype.card R.Θ) => R.pw (l : ℕ)

theorem vand_apply (c : Fin (Fintype.card R.Θ) → ℂ) (θ : R.Θ) :
    vand R c θ = ∑ l : Fin (Fintype.card R.Θ), c l * R.b θ ^ (l : ℕ) := by
  simp [vand, Fintype.linearCombination_apply, pw]

theorem vand_surj : Function.Surjective (vand R) := fun f => by
  obtain ⟨c, hc⟩ := Core.Build.vander R.b R.inj f
  exact ⟨c, funext fun θ => (vand_apply R c θ).trans (hc θ)⟩

theorem vand_inj : Function.Injective (vand R) :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).2 (vand_surj R)

theorem exists_of_mem_O {f : R.E} (hf : f ∈ R.O) :
    ∃ c : Fin (Fintype.card R.Θ) → ℤ, vand R (fun l => c l) = f := by
  have hle : ∀ k, R.pw k ∈ powSpan R.b (Fintype.card R.Θ) := fun k => mem_powSpan.2 (R.basis k)
  have hmul : ∀ g ∈ powSpan R.b (Fintype.card R.Θ), ∀ f ∈ powSpan R.b (Fintype.card R.Θ),
      g * f ∈ powSpan R.b (Fintype.card R.Θ) := fun g hg f hf =>
    mul_mem_powSpan (fun l _ => by
      rw [mul_comm]
      refine mul_mem_powSpan (fun l' _ => ?_) hg
      convert hle ((l + l' : ℕ) : ℤ) using 1
      ext θ; simp only [pw, Pi.mul_apply, zpow_natCast, pow_add]) hf
  have : f ∈ powSpan R.b (Fintype.card R.Θ) := by
    induction hf using Subring.closure_induction with
    | mem x hx => obtain ⟨k, rfl⟩ := hx; exact hle k
    | zero => exact zero_mem _
    | one => rw [← pw_zero]; exact hle 0
    | add x y _ _ hx hy => exact add_mem hx hy
    | neg x _ hx => exact neg_mem hx
    | mul x y _ _ hx hy => exact hmul _ hx _ hy
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 this
  exact ⟨c, funext fun θ => by simp [vand_apply]⟩

theorem vand_int_mem (c : Fin (Fintype.card R.Θ) → ℤ) : vand R (fun l => c l) ∈ R.O := by
  rw [vand, Fintype.linearCombination_apply]
  refine sum_mem fun l _ => ?_
  rw [Int.cast_smul_eq_zsmul]
  exact zsmul_mem (pw_mem R _) _

theorem finite_O (B : ℝ) : {f | f ∈ R.O ∧ ‖f‖ ≤ B}.Finite := by
  obtain ⟨g, hg⟩ := (vand R).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (vand_inj R))
  let G := LinearMap.toContinuousLinearMap g
  obtain ⟨N, hN⟩ := exists_int_gt (‖G‖ * B)
  refine ((Set.Finite.pi (t := fun _ => Set.Icc (-N) N) fun _ => Set.finite_Icc (-N) N).image
    fun c : Fin (Fintype.card R.Θ) → ℤ => vand R fun l => c l).subset ?_
  rintro f ⟨hf, hB⟩
  obtain ⟨c, rfl⟩ := exists_of_mem_O R hf
  refine ⟨c, fun l _ => ?_, rfl⟩
  have h1 : G (vand R fun l => c l) = fun l => (c l : ℂ) := LinearMap.congr_fun hg _
  have h2 : ‖(c l : ℂ)‖ ≤ N := by
    refine le_trans ?_ hN.le
    refine (norm_le_pi_norm (fun l => (c l : ℂ)) l).trans ?_
    rw [← h1]
    exact G.le_of_opNorm_le_of_le le_rfl hB
  rw [Complex.norm_intCast] at h2
  exact abs_le.1 (by exact_mod_cast h2)

theorem dense_O (f : R.E) (hf : Sym R.cj f) (ε : ℝ) (hε : 0 < ε) :
    ∃ g ∈ R.O, ∃ k : ℕ, 0 < k ∧ ‖((k : ℂ))⁻¹ • g - f‖ < ε := by
  obtain ⟨c, rfl⟩ := vand_surj R f
  let g : Fin (Fintype.card R.Θ) → R.E := fun l => R.pw (l : ℕ)
  have hre : Core.Build.rcomb g (fun l => (c l).re) = vand R c :=
    (Core.Build.rcomb_re g (fun l => sym_pw R _) c).trans (Core.Build.symm_of_sym hf)
  obtain ⟨M, hM⟩ : ∃ M, M = ∑ l, ‖g l‖ := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := hM ▸ sum_nonneg fun _ _ => norm_nonneg _
  obtain ⟨k, hk⟩ := exists_nat_gt (M / ε)
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (k + 1 : ℕ) := ⟨_, rfl⟩
  have hk0 : 0 < K := by rw [hK]; positivity
  have hKc : (((k + 1 : ℕ) : ℂ)) = K := by simp [hK]
  let n : Fin (Fintype.card R.Θ) → ℤ := fun l => round ((c l).re * K)
  refine ⟨_, vand_int_mem R n, k + 1, k.succ_pos, ?_⟩
  rw [← hre]
  have : (((k + 1 : ℕ) : ℂ))⁻¹ • vand R (fun l => (n l : ℂ)) -
      Core.Build.rcomb g (fun l => (c l).re) =
      ∑ l, (((n l / K - (c l).re : ℝ) : ℂ)) • g l := by
    rw [vand, Fintype.linearCombination_apply, Core.Build.rcomb, smul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun l _ => ?_
    rw [smul_smul, ← sub_smul, hKc]
    congr 1
    push_cast; ring
  rw [this]
  calc _ ≤ ∑ l, ‖(((n l / K - (c l).re : ℝ) : ℂ)) • g l‖ := norm_sum_le _ _
    _ ≤ ∑ l, K⁻¹ * ‖g l‖ := sum_le_sum fun l _ => by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have h := abs_sub_round ((c l).re * K)
      rw [show (n l / K - (c l).re : ℝ) = (round ((c l).re * K) - (c l).re * K) / K by
        simp only [n]; field_simp, abs_div, abs_of_pos hk0, abs_sub_comm, div_le_iff₀ hk0,
        inv_mul_cancel₀ hk0.ne']
      linarith
    _ = M / K := by rw [← mul_sum, hM, div_eq_inv_mul]
    _ < ε := by
      rw [div_lt_iff₀ hk0]
      rw [div_lt_iff₀ hε] at hk
      rw [hK]; push_cast; nlinarith

theorem good : R.Good := ⟨finite_O R, dense_O R⟩

end

end Fried.Full.Roots
