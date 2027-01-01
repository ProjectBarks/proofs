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

public import FunctionFieldKernel.StrongApprox.Comm

/-!
# An element integral outside one split place with unbounded powers there
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace StrongApproximation

open KernelCore KernelCore.Approx
open KernelCore.Algebra (Q sc Bd exists_bd nadd_le_of nsub_eq_left nadd_eq_right emb Splits
  exists_sqrt_of_near_one int_ne_zero norm_int_le norm_int_eq_one norm_le_one_of_sq
  exists_int_near norm_int_le_pi_pow_iff norm_pi_pos norm_int_lt_iff)
open IsDedekindDomain

/-- The trace estimate for a quotient of two short elements. -/
theorem trace_est {F : Type} [NormedField F] [IsUltrametricDist F] {α₁ β₁ α₂ β₂ : F}
    {ρ κ : ℝ} {i d : ℕ} (hρ : 0 < ρ) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hd : ρ ^ d < κ ^ 2)
    (hα₁ : ‖α₁‖ ≤ ρ ^ (2 * i)) (hα₂ : ‖α₂‖ ≤ ρ ^ (2 * (i + d))) (hβ₁ : ‖β₁‖ ≤ 1)
    (h₁ : ‖α₁‖ * ‖β₁‖ = κ * ρ ^ (2 * i))
    (h₂ : ‖α₂‖ * ‖β₂‖ = κ * ρ ^ (2 * (i + d))) :
    κ * ρ ^ (i + (i + d)) < ‖α₂ * β₁ + β₂ * α₁‖ := by
  have p1 : 0 < ρ ^ (2 * i) := pow_pos hρ _
  have pd : 0 < ρ ^ d := pow_pos hρ _
  have e2 : ρ ^ (2 * (i + d)) = ρ ^ (2 * i) * (ρ ^ d * ρ ^ d) := by rw [← pow_add, ← pow_add]; ring_nf
  have e3 : ρ ^ (i + (i + d)) = ρ ^ (2 * i) * ρ ^ d := by rw [← pow_add]; ring_nf
  rw [e2] at hα₂ h₂
  rw [e3]
  have hA : κ ^ 2 * ρ ^ (2 * i) ≤ ‖β₂ * α₁‖ := by
    rw [norm_mul]
    rw [show κ ^ 2 * ρ ^ (2 * i) = κ * (κ * ρ ^ (2 * i)) by ring]
    refine mul_le_mul ?_ ?_ (by positivity) (norm_nonneg _)
    · have : κ * (ρ ^ (2 * i) * (ρ ^ d * ρ ^ d)) ≤ ‖β₂‖ * (ρ ^ (2 * i) * (ρ ^ d * ρ ^ d)) := by
        rw [← h₂, mul_comm ‖β₂‖]; exact mul_le_mul_of_nonneg_right hα₂ (norm_nonneg _)
      exact le_of_mul_le_mul_right this (by positivity)
    · rw [← h₁]; exact mul_le_of_le_one_right (norm_nonneg _) hβ₁
  have hd1 : ρ ^ d < 1 := hd.trans_le (pow_le_one₀ hκ.le hκ1)
  have hB : ‖α₂ * β₁‖ < ‖β₂ * α₁‖ := by
    rw [norm_mul]
    refine lt_of_le_of_lt ((mul_le_of_le_one_right (norm_nonneg _) hβ₁).trans hα₂)
      (lt_of_lt_of_le ?_ hA)
    rw [mul_comm (κ ^ 2)]
    exact mul_lt_mul_of_pos_left ((mul_lt_of_lt_one_right pd hd1).trans hd) p1
  rw [nadd_eq_right hB]
  refine lt_of_lt_of_le ?_ hA
  calc κ * (ρ ^ (2 * i) * ρ ^ d) < κ * (ρ ^ (2 * i) * κ) := by
        gcongr; exact hd.trans_le (by nlinarith)
    _ = _ := by ring

variable {k : Type} [Field k] [FFld k] [RatF k]

/-- A generator of the ideal `v`. -/
def pg (v : Place k) : OInt k := Submodule.IsPrincipal.generator v.asIdeal

theorem span_pg (v : Place k) : Ideal.span {pg v} = v.asIdeal :=
  Ideal.span_singleton_generator _

theorem pg_ne (v : Place k) : pg v ≠ 0 := fun h => v.ne_bot (by rw [← span_pg, h]; simp)

theorem mem_iff_pg (v : Place k) (x : OInt k) : x ∈ v.asIdeal ↔ pg v ∣ x := by
  rw [← Ideal.mem_span_singleton, span_pg]

theorem pg_mem (v : Place k) : pg v ∈ v.asIdeal := (mem_iff_pg v _).2 dvd_rfl

theorem pg_notMem {v w : Place k} (h : w ≠ v) : pg v ∉ w.asIdeal := fun hm =>
  h (HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top
    ((span_pg v).symm.le.trans ((Ideal.span_singleton_le_iff_mem _).2 hm))).symm)

theorem nv_pg_lt (v : Place k) : nv v (pg v : k) < 1 := (norm_int_lt_iff v _).2 (pg_mem v)

theorem nv_pg_eq {v w : Place k} (h : w ≠ v) : nv w (pg v : k) = 1 :=
  norm_int_eq_one (pg_notMem h)

theorem nv_pg_pow (w v : Place k) (n : ℕ) : nv w ((pg v : k) ^ n) = nv w (pg v : k) ^ n := by
  simp [nv]

/-- The image of a polynomial in `k_v`. -/
abbrev ep (v : Place k) : OInt k →+* Kv v := (emb v).comp (algebraMap (OInt k) k)

theorem ep_le_of_dvd {v : Place k} {x y : OInt k} (h : x ∣ y) : ‖ep v y‖ ≤ ‖ep v x‖ := by
  obtain ⟨c, rfl⟩ := h
  rw [map_mul, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (norm_int_le v c)

theorem dvd_of_ep_le {v : Place k} {n : ℕ} {x : OInt k}
    (h : ‖ep v x‖ ≤ ‖ep v (pg v)‖ ^ n) : pg v ^ n ∣ x := by
  rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow, span_pg]
  exact norm_int_le_pi_pow_iff.1 (h.trans (pow_le_pow_left₀ (norm_nonneg _)
    (KernelCore.Algebra.norm_le_pi_of_lt_one (nv_pg_lt v)) n))

theorem ep_pos (v : Place k) {x : OInt k} (hx : x ≠ 0) : 0 < ‖ep v x‖ :=
  nv_pos v (int_ne_zero hx)

/-- A uniform gap for all cofactors of bounded degree. -/
theorem exists_gap (v : Place k) (B : ℕ) : ∃ M, 0 < M ∧ ∀ c : OInt k, c ≠ 0 →
    pdeg c ≤ B → ‖ep v (pg v)‖ ^ M < ‖ep v c‖ ^ 2 := by
  classical
  obtain ⟨s, hs, hsv⟩ := exists_pos_le ((finite_pdeg_le (k := k) B).toFinset.erase 0)
    (fun c => ‖ep v c‖ ^ 2) fun c hc => pow_pos (ep_pos v (Finset.ne_of_mem_erase hc)) 2
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hs (nv_pg_lt v)
  exact ⟨M + 1, M.succ_pos, fun c hc hB => (pow_le_pow_of_le_one (norm_nonneg _)
    (nv_pg_lt v).le (Nat.le_succ M)).trans_lt (hM.trans_le (hsv c
      (Finset.mem_erase.2 ⟨hc, (Set.Finite.mem_toFinset _).2 hB⟩)))⟩

/-- A short element of level `j`. -/
structure Short (v : Place k) (δ : OInt k) (z : Kv v) (j : ℕ) where
  x : OInt k
  y : OInt k
  c : OInt k
  c0 : c ≠ 0
  cB : pdeg c ≤ pdeg δ + 2
  small : ‖ep v x + ep v y * z‖ ≤ ‖ep v (pg v)‖ ^ (2 * j)
  nrm : x ^ 2 - δ * y ^ 2 = pg v ^ (2 * j) * c

theorem nonempty_short {v : Place k} {δ : OInt k} {z : Kv v} (hz : z ^ 2 = ep v δ)
    (hns : ∀ x y : OInt k, x ^ 2 - δ * y ^ 2 = 0 → x = 0 ∧ y = 0) (j : ℕ) :
    Nonempty (Short v δ z j) := by
  have hz1 : ‖z‖ ≤ 1 := norm_le_one_of_sq (hz ▸ norm_int_le v δ)
  have hp : 0 < ‖ep v (pg v)‖ ^ (2 * j) := pow_pos (ep_pos v (pg_ne v)) _
  obtain ⟨r, hr⟩ := exists_int_near hz1 hp
  have hr : ‖ep v r - z‖ ≤ ‖ep v (pg v)‖ ^ (2 * j) := hr
  obtain ⟨x, y, c, hc0, hcB, hd, hn⟩ := exists_short_norm (pg_ne v) hns j
    (dvd_of_ep_le (x := r ^ 2 - δ) (by
      rw [map_sub, map_pow, ← hz, show ep v r ^ 2 - z ^ 2 = (ep v r - z) * (ep v r + z) by ring,
        norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _)
        (nadd_le_of (norm_int_le v r) hz1)).trans hr))
  refine ⟨⟨x, y, c, hc0, hcB, ?_, hn⟩⟩
  have h1 := ep_le_of_dvd (v := v) hd
  rw [map_pow, norm_pow, map_add, map_mul] at h1
  rw [show ep v x + ep v y * z = ep v x + ep v y * ep v r - ep v y * (ep v r - z) by ring]
  refine KernelCore.Algebra.nsub_le_of h1 ?_
  rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (norm_int_le v y)).trans hr

namespace Short

variable {v : Place k} {δ : OInt k} {z : Kv v} {j : ℕ} (t : Short v δ z j)

theorem conj_le (hz : z ^ 2 = ep v δ) : ‖ep v t.x - ep v t.y * z‖ ≤ 1 := by
  refine KernelCore.Algebra.nsub_le_of (norm_int_le v _) ?_
  rw [norm_mul]
  exact KernelCore.Algebra.mle1 (norm_int_le v _) (norm_le_one_of_sq (hz ▸ norm_int_le v δ))

theorem prod_eq (hz : z ^ 2 = ep v δ) :
    ‖ep v t.x + ep v t.y * z‖ * ‖ep v t.x - ep v t.y * z‖ =
      ‖ep v t.c‖ * ‖ep v (pg v)‖ ^ (2 * j) := by
  rw [← norm_mul, ← norm_pow, ← map_pow, ← norm_mul, ← map_mul, mul_comm t.c, ← t.nrm]
  congr 1
  rw [map_sub, map_mul, map_pow, map_pow, ← hz]; ring

end Short

namespace Ctx

open KernelCore.Approx.Ctx

variable {X : Ctx k}

theorem loc_bil (v : Place k) (x y : X.D) : bil (X.loc v x) (X.loc v y) = emb v (bil x y) := by
  simp only [bil, map_add, map_sub, map_mul]; rfl

theorem loc_tor (v : Place k) (e : X.D) (x y : k) :
    X.loc v (tor e x y) = tor (X.loc v e) (emb v x) (emb v y) := by
  rw [tor, tor, map_add, loc_sc, loc_smul]

theorem loc_injective (v : Place k) : Function.Injective (X.loc v) := fun x y h =>
  KernelCore.Algebra.ext_coord fun i => (emb v).injective (by rw [← coord_loc, ← coord_loc, h])

theorem at_tor {v : Place k} {e : X.D} (he : At v 1 e) (x y : OInt k) :
    At v 1 (tor e x y) := (at_sc (norm_int_le v x)).add (he.smul_le (norm_int_le v y))

/-- A global pure element whose square is close to one at `v` and which does not commute
with `u`. -/
theorem exists_split_pure {v : Place k} (hv : Splits (emb v X.a) (emb v X.b)) (u : X.D) :
    ∃ e : X.D, e.re = 0 ∧ (∃ z : Kv v, z ^ 2 = emb v (bil e e)) ∧ emb v (bil e e) ≠ 0 ∧
      (pure u ≠ 0 → ¬ Commute e u) := by
  obtain ⟨z, hz, h1⟩ := exists_sq_one ((map_ne_zero _).2 X.a_ne) ((map_ne_zero _).2 X.b_ne) hv
  have h4 : 0 < ‖(4 : Kv v)‖ := norm_pos_iff.2 four_ne_zero'
  obtain ⟨s, hs, hsv⟩ := exists_near_sq (X.ia v) (X.ib v) hz h1 (half_pos h4)
  have good : ∀ e : X.D, e.re = 0 → Bd s (X.loc v e - z) →
      (∃ w : Kv v, w ^ 2 = emb v (bil e e)) ∧ emb v (bil e e) ≠ 0 := fun e he hd => by
    have := hsv _ (by rw [loc_re, he, map_zero]) hd
    rw [loc_bil] at this
    have hlt : ‖emb v (bil e e) - 1‖ < ‖(4 : Kv v)‖ := by linarith
    refine ⟨exists_sqrt_of_near_one hlt, fun h0 => ?_⟩
    rw [h0, zero_sub, norm_neg, norm_one] at hlt
    exact hlt.not_ge KernelCore.Algebra.norm_four_le
  classical
  obtain ⟨e, he⟩ := weak_D (X := X) {v} (Function.update (fun _ => 0) v z) hs
  have he := he v (Finset.mem_singleton_self v)
  rw [Function.update_self] at he
  have hd : Bd s (X.loc v (pure e) - z) := by
    have := bd_pure he
    rwa [pure_sub, pure_of_re hz, ← loc_pure] at this
  obtain ⟨hsq, hne⟩ := good _ (pure_re e) hd
  by_cases hu : pure u ≠ 0 ∧ Commute (pure e) u
  · obtain ⟨hu0, hc⟩ := hu
    set f := pure e
    have hf : f.re = 0 := rfl
    have hδ : bil f f ≠ 0 := fun h => hne (by rw [h, map_zero])
    have hf0 : f ≠ 0 := fun h => hδ (by rw [h]; simp [bil])
    obtain ⟨w, hw, hw0, hwo⟩ := exists_orth X.div X.a_ne f
    obtain ⟨C, hC, hwC⟩ := exists_bd (X.loc v w)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < s / (C + 1) by positivity) (nv_pg_lt v)
    set t : k := (pg v : k) ^ n
    have ht : t ≠ 0 := pow_ne_zero _ (int_ne_zero (pg_ne v))
    have hre : (f + t • w).re = 0 := by simp [hf, hw]
    have hd' : Bd s (X.loc v (f + t • w) - z) := by
      rw [map_add, add_sub_right_comm, loc_smul]
      refine hd.add ((hwC.smul _).mono ?_)
      change nv v ((pg v : k) ^ n) * C ≤ s
      rw [nv_pg_pow]
      rw [lt_div_iff₀ (by positivity)] at hn
      nlinarith [pow_nonneg (norm_nonneg (emb v (pg v : k))) n]
    refine ⟨f + t • w, hre, (good _ hre hd').1, (good _ hre hd').2, fun _ hc' => ?_⟩
    have hcw : Commute w u := by
      have := (hc'.sub_left hc).smul_left t⁻¹
      rwa [add_sub_cancel_left, inv_smul_smul₀ ht] at this
    have hpu := pure_eq_smul_of_comm hf hδ hc
    set r := bil f u / bil f f
    have hr : r ≠ 0 := fun h => hu0 (by rw [hpu, h, zero_smul])
    have hcwf : Commute f w := by
      have := (comm_pure_left.1 hcw.symm).smul_left r⁻¹
      rwa [hpu, inv_smul_smul₀ hr] at this
    have := pure_eq_smul_of_comm hf hδ hcwf
    rw [pure_of_re hw, bil_comm, hwo, zero_div, zero_smul] at this
    exact hw0 this
  · exact ⟨pure e, rfl, hsq, hne, fun h hc => hu ⟨h, hc⟩⟩

end Ctx

end StrongApproximation

end
