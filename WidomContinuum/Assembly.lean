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

public import WidomContinuum.Reduction
public import WidomContinuum.Duality
public import WidomContinuum.Green
public import WidomContinuum.Kernel

@[expose] public section

/-! # Assembly of the main theorem from its parts -/

namespace WidomContinuum.Proof.Core

open Finset Polynomial Real

/-- Uniform bound for the Chebyshev numbers of lemniscates of capacity one. -/
lemma lemniscate_bound (hD : DistortionC) (hG : GreenC) (hK : KernelC) (hU : DualC) :
    ∃ C D : ℝ, 0 < C ∧ 1 ≤ D ∧ ∀ E : Setting,
      (∀ a ∈ E.L, ∀ c ∈ E.L, ‖a - c‖ ≤ D) ∧
      ∀ n : ℕ, 1 ≤ n → ∃ p : ℂ[X], p.Monic ∧ p.natDegree = n ∧ ∀ z ∈ E.L, ‖p.eval z‖ ≤ C := by
  obtain ⟨Cd, D, b, -, hD1, hD⟩ := hD
  obtain ⟨l, Ck, hl, hK⟩ := hK Cd b
  obtain ⟨J, hW⟩ := Glue.weightC' Cd D
  obtain ⟨Cg, hG⟩ := hG D J
  obtain ⟨Cw, hW⟩ := hW Cg
  obtain ⟨Cu, hU⟩ := hU Ck Cd Cw (2 * l)
  refine ⟨max Cu (D ^ (2 * l)), D, lt_max_of_lt_right (by positivity), hD1,
    fun E => ⟨(hD E).1, fun n hn => ?_⟩⟩
  obtain ⟨hdiam, hD⟩ := hD E
  by_cases hsmall : n < 2 * l
  · obtain ⟨z0, hz0⟩ := E.connected.nonempty
    have hm : ((X - C z0) ^ n).Monic := (monic_X_sub_C z0).pow n
    refine ⟨(X - C z0) ^ n, hm, by rw [(monic_X_sub_C z0).natDegree_pow]; simp, fun z hz => ?_⟩
    rw [eval_pow, eval_sub, eval_X, eval_C, norm_pow]
    exact le_max_of_le_right ((pow_le_pow_left₀ (norm_nonneg _) (hdiam z hz z0 hz0) n).trans
      (pow_le_pow_right₀ hD1 hsmall.le))
  · push Not at hsmall
    set m := n / l with hmdef
    have hm : 2 ≤ m := (Nat.le_div_iff_mul_le hl).2 hsmall
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hs : (0 : ℝ) < 1 / m := by positivity
    have hs2 : (1 : ℝ) / m ≤ 1 / 2 :=
      one_div_le_one_div_of_le two_pos (by exact_mod_cast hm)
    have hlm : l * m ≤ n := Nat.mul_div_le n l
    have hnl : n ≤ 2 * l * m := by
      have := Nat.lt_mul_div_succ n hl
      rw [← hmdef] at this
      nlinarith
    have hB : (n : ℝ) * (1 / m) ≤ 2 * l := by
      rw [mul_one_div, div_le_iff₀ hm0]; exact_mod_cast hnl
    obtain ⟨hfar, hder, hlev, hpack⟩ := hD _ hs hs2
    obtain ⟨k, v, ω, hmass⟩ := hG E _ hs hs2 hdiam
    obtain ⟨y, hy⟩ := hW _ E.L (E.pt _) (E.dist _) k v ω hs hs2 E.connected.nonempty
      (E.continuous_pt hs) (E.continuous_dist hs) (fun θ => ⟨E.dist_pos hs θ, rfl⟩) hfar hpack hmass
    obtain ⟨p, hp, hpn, hpb⟩ := hU E n _ y hn hs hs2 hB hder (fun θ => by
      obtain ⟨Q, h1, h2⟩ := hK E m hm hlev θ
      exact ⟨Q, h1.trans hlm, h2⟩) hy
    exact ⟨p, hp, hpn, fun z hz => le_max_of_le_left (hpb z hz)⟩

lemma exists_scale_factor {κ : ℝ} (hκ : 0 < κ) {n : ℕ} (hn : 1 ≤ n) :
    ∃ R : ℝ, κ < R ∧ R ^ n ≤ 2 * κ ^ n := by
  have hn0 : n ≠ 0 := by omega
  have ht : ((2 : ℝ) ^ (n : ℝ)⁻¹) ^ n = 2 := rpow_inv_natCast_pow zero_le_two hn0
  have ht1 : 1 < (2 : ℝ) ^ (n : ℝ)⁻¹ :=
    one_lt_rpow one_lt_two (inv_pos.2 (by exact_mod_cast hn))
  refine ⟨(2 : ℝ) ^ (n : ℝ)⁻¹ * κ, lt_mul_of_one_lt_left hκ ht1, ?_⟩
  rw [mul_pow, ht]

theorem main_of_parts (hD : DistortionC) (hG : GreenC) (hK : KernelC) (hU : DualC) :
    ∃ C : ℝ, ∀ K : Set ℂ, IsCompact K → IsConnected K → K.Nontrivial →
    0 < WidomContinuum.capacity K ∧ ∀ n : ℕ, 1 ≤ n → WidomContinuum.widom K n ≤ C := by
  obtain ⟨C, D, hC, hD1, hE⟩ := lemniscate_bound hD hG hK hU
  refine ⟨2 * C, fun K hK hKc hK2 => ?_⟩
  have hcap : WidomContinuum.capacity K = Fekete.capacity K := Fekete.logCapacity_eq hK
  have hpos : 0 < Fekete.capacity K := by
    obtain ⟨a, ha, b, hb, hab⟩ := hK2
    have hab' : 0 < ‖a - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hab)
    have hD0 : 0 < D := one_pos.trans_le hD1
    refine lt_of_lt_of_le (show 0 < ‖a - b‖ / (2 * D) by positivity) (not_lt.1 fun hlt => ?_)
    have hR : 0 < ‖a - b‖ / (2 * D) := by positivity
    obtain ⟨E, hEL⟩ := exists_enclosure hK hKc ⟨a, ha, b, hb, hab⟩ hlt
    have := (hE E).1 _ (hEL a ha) _ (hEL b hb)
    rw [← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, div_le_iff₀ hR] at this
    have e : D * (‖a - b‖ / (2 * D)) = ‖a - b‖ / 2 := by field_simp
    linarith
  rw [hcap]
  refine ⟨hpos, fun n hn => ?_⟩
  unfold WidomContinuum.widom
  rw [hcap, div_le_iff₀ (by positivity)]
  obtain ⟨R, hR, hRn⟩ := exists_scale_factor hpos hn
  have hR0 := hpos.trans hR
  obtain ⟨E, hEL⟩ := exists_enclosure hK hKc hK2 hR
  obtain ⟨q, hq, hqn, hqb⟩ := (hE E).2 n hn
  obtain ⟨p, hp, hpn, hpe⟩ := exists_rescale hq hqn hR0
  refine chebyshev_le hKc.nonempty hp hpn fun z hz => ?_
  rw [hpe]
  calc R ^ n * ‖q.eval (z / R)‖ ≤ (2 * Fekete.capacity K ^ n) * C :=
        mul_le_mul hRn (hqb _ (hEL z hz)) (norm_nonneg _) (by positivity)
    _ = _ := by ring

end WidomContinuum.Proof.Core

namespace WidomContinuum.Proof

/-- The main theorem, with every part of the proof supplied. -/
theorem main : ∃ C : ℝ, ∀ K : Set ℂ, IsCompact K → IsConnected K → K.Nontrivial →
    0 < capacity K ∧ ∀ n : ℕ, 1 ≤ n → widom K n ≤ C :=
  Core.main_of_parts Ker.distortion Geom.greenC Ker.kernel Core.dualC

end WidomContinuum.Proof
