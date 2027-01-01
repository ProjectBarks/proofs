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
public import DegreeSixKernel.LatticeDecay.Ei.BN.Core
public import DegreeSixKernel.LatticeDecay.Ei.Fin
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Conjugating integral elements of A close to the order. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.deprecated false

namespace LatticeDecay.Ei

open KernelCore KernelCore.Ord KernelCore.Ap KernelCore.Ob DegreeSixKernel Module NumberField LatticeDecay.Ei.BN
open scoped Quaternion

noncomputable section
variable {Z : Setup} {I : Invol Z}

/-- The right ideal of `w ∈ O` with `X ^ i w ∈ O` for all `i`. -/
def stabI (X : Z.D) : AddSubgroup (Ix Z → ℤ) where
  carrier := {w | ∀ i : ℕ, X ^ i * lat Z w ∈ Z.O}
  zero_mem' i := by rw [map_zero, mul_zero]; exact zero_mem _
  add_mem' ha hb i := by rw [map_add, mul_add]; exact add_mem (ha i) (hb i)
  neg_mem' ha i := by rw [map_neg, mul_neg]; exact neg_mem (ha i)

theorem exists_pow_den {X : Z.D} (hX : IsIntegral ℤ X) :
    ∃ d : ℕ, d ≠ 0 ∧ ∀ i : ℕ, (d : ℚ) • X ^ i ∈ Z.O := by
  obtain ⟨s, hs⟩ := hX.fg_adjoin_singleton
  obtain ⟨d, hd, hds⟩ := exists_nsmul_mem_all fun y : s ↦ (y : Z.D)
  refine ⟨d, hd, fun i ↦ ?_⟩
  rw [natCast_smul_D]
  have hy : X ^ i ∈ Submodule.span ℤ (s : Set Z.D) :=
    hs ▸ pow_mem (Algebra.self_mem_adjoin_singleton ℤ X) i
  generalize X ^ i = y at hy
  induction hy using Submodule.span_induction with
  | mem y hy => exact hds ⟨y, hy⟩
  | zero => simp
  | add _ _ _ _ h h' => rw [smul_add]; exact add_mem h h'
  | smul c _ _ h => rw [smul_comm]; exact zsmul_mem h c

theorem stabI_index_ne {X : Z.D} (hX : IsIntegral ℤ X) : (stabI X).index ≠ 0 := by
  obtain ⟨d, hd, h⟩ := exists_pow_den hX
  have hN : d ^ (Z.n * Z.n) ≠ 0 := pow_ne_zero _ hd
  obtain ⟨J, e, m⟩ := exists_ideal_index (z := (d : ℚ) • (1 : Z.D))
    ((IsInt.natCast _).smul_mem Z.maxO.1.one_mem) hN (by rw [nrdQ_smul, map_one]; push_cast; ring)
  have hle : J ≤ stabI X := fun w hw i ↦ by
    obtain ⟨u, hu⟩ := m w hw
    rw [hu, smul_mul_assoc, one_mul, mul_smul_comm, ← smul_mul_assoc]
    exact Z.maxO.1.mul_mem _ (h i) _ (lat_mem u)
  exact ne_zero_of_dvd_ne_zero (e ▸ hN) (AddSubgroup.index_dvd_of_le hle)

theorem exists_root_bd {N e : ℕ} (hN : N ≠ 0) (he : e ≠ 0) :
    ∃ n : ℕ, n ≠ 0 ∧ N ≤ n ^ e ∧ n ^ e ≤ 2 ^ e * N := by
  classical
  have hex : ∃ n : ℕ, N ≤ n ^ e := ⟨N, Nat.le_self_pow he N⟩
  have h1 := Nat.find_spec hex
  have h0 : Nat.find hex ≠ 0 := fun h ↦ hN (by rw [h, zero_pow he] at h1; omega)
  refine ⟨Nat.find hex, h0, h1, ?_⟩
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h0
  rw [hj]
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [Nat.succ_eq_add_one, zero_add, one_pow]
    exact Nat.mul_pos (pow_pos two_pos _) (Nat.pos_of_ne_zero hN)
  · have h2 : j ^ e < N := not_le.1 (Nat.find_min hex (by omega))
    calc (j + 1) ^ e ≤ (2 * j) ^ e := Nat.pow_le_pow_left (by omega) _
      _ = 2 ^ e * j ^ e := mul_pow _ _ _
      _ ≤ 2 ^ e * N := Nat.mul_le_mul_left _ h2.le

theorem exists_common_mul (B : ℕ) : ∃ M : ℕ, M ≠ 0 ∧ ∀ r : ℕ, r ≠ 0 → r ≤ B → r ∣ M :=
  ⟨B.factorial, Nat.factorial_ne_zero B, fun _ h h' ↦ Nat.dvd_factorial (Nat.pos_of_ne_zero h) h'⟩

theorem mem_O_of_dvd {r M : ℕ} (h : r ∣ M) {x : Z.D} (hx : (r : ℚ) • x ∈ Z.O) :
    (M : ℚ) • x ∈ Z.O := by
  obtain ⟨t, rfl⟩ := h
  rw [mul_comm, Nat.cast_mul, mul_smul, natCast_smul_D]
  exact zsmul_mem hx _

/-- A short vector in the centralizer lying in a right ideal. -/
theorem exists_short_cen (I : Invol Z) : ∃ C : ℕ, ∀ (X : Z.D), Commute X I.s →
    ∀ n : ℕ, n ≠ 0 → (stabI X).index ≠ 0 → (stabI X).index ≤ n ^ (Z.n * Z.n) →
    ∃ g : Z.D, g ≠ 0 ∧ Commute g I.s ∧ (∀ i : ℕ, X ^ i * g ∈ Z.O) ∧
      |nrdQ g| ≤ C * (n : ℚ) ^ Z.n := by
  obtain ⟨f, f', hc, hm, hne⟩ := Cen.exists_maps (I := I)
  obtain ⟨d, hd, hfd⟩ := exists_at_linear f
  obtain ⟨d', hd', hfd'⟩ := exists_at_linear f'
  obtain ⟨C, hC⟩ := exists_nrd_bound_map ((d : ℚ) • f)
  obtain ⟨C', hC'⟩ := exists_nrd_bound_map ((d' : ℚ) • f')
  refine ⟨C + C', fun X hX n hn hJ hle ↦ ?_⟩
  obtain ⟨w, hw, hw0, hwc⟩ := exists_short_of_index _ hJ hle
  have hy0 : lat Z w ≠ 0 := fun h ↦ hw0 (lat_inj (h.trans (map_zero _).symm))
  have hn0 : (0 : ℚ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have key : ∀ (f : Z.D →ₗ[ℚ] Z.D) (d : ℕ), d ≠ 0 → Commute (f (lat Z w)) I.s →
      f (lat Z w) ≠ 0 → (∀ a y, Commute a I.s → f (a * y) = a * f y) →
      (∀ (v : Place) x, At v x → At v ((d : ℚ) • f x)) →
      (∀ c : Ix Z → ℚ, (∀ i, |c i| ≤ 1) →
        |nrdQ ((d : ℚ) • f (∑ i, c i • zb Z i))| ≤ (C + C' : ℕ)) →
      ∃ g : Z.D, g ≠ 0 ∧ Commute g I.s ∧ (∀ i : ℕ, X ^ i * g ∈ Z.O) ∧
        |nrdQ g| ≤ (C + C' : ℕ) * (n : ℚ) ^ Z.n := fun f d hd hc h0 hm hfd hC ↦ by
    refine ⟨(d : ℚ) • f (lat Z w), smul_ne_zero (Nat.cast_ne_zero.2 hd) h0, hc.smul_left _,
      fun i ↦ ?_, ?_⟩
    · rw [mul_smul_comm, ← hm _ _ (hX.pow_left i)]
      exact mem_O_iff_dp.2 fun v ↦ hfd v _ (at_of_mem (hw i))
    · have := hC (fun i ↦ (w i : ℚ) / n) fun i ↦ by
        rw [abs_div, Nat.abs_cast, div_le_one hn0]; exact_mod_cast hwc i
      have e : ∑ i, ((w i : ℚ) / n) • zb Z i = (n : ℚ)⁻¹ • lat Z w := by
        change _ = _ • ∑ i, (w i : ℚ) • zb Z i
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by simp only [smul_smul, div_eq_inv_mul]
      rw [e, _root_.map_smul f, smul_comm, nrdQ_smul, abs_mul, inv_pow, abs_inv, abs_pow, Nat.abs_cast,
        inv_mul_le_iff₀ (by positivity), mul_comm] at this
      exact this
  by_cases h : f (lat Z w) = 0
  · exact key f' d' hd' (hc _).2 ((hne _ hy0).resolve_left (not_not.2 h))
      (fun a y ha ↦ (hm a y ha).2) hfd' fun c hc ↦ by
        push_cast; exact (hC' c hc).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
  · exact key f d hd (hc _).1 h (fun a y ha ↦ (hm a y ha).1) hfd fun c hc ↦ by
      push_cast; exact (hC c hc).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))

theorem bd_aux {r J N C n e : ℕ} (hJ : J ≠ 0) (h1 : r * J = N ^ e) (h2 : N ≤ C * n ^ e)
    (h3 : n ^ (e * e) ≤ 2 ^ (e * e) * J) : r ≤ C ^ e * 2 ^ (e * e) := by
  refine Nat.le_of_mul_le_mul_right (c := J) ?_ (Nat.pos_of_ne_zero hJ)
  calc r * J = N ^ e := h1
    _ ≤ (C * n ^ e) ^ e := Nat.pow_le_pow_left h2 _
    _ = C ^ e * n ^ (e * e) := by rw [mul_pow, ← pow_mul]
    _ ≤ C ^ e * (2 ^ (e * e) * J) := Nat.mul_le_mul_left _ h3
    _ = _ := (mul_assoc _ _ _).symm

namespace Cen
variable (E : Cen I)

/-- Every integral element of `A` has a conjugate with uniformly bounded denominator. -/
theorem exists_conj_bd : ∃ M : ℕ, M ≠ 0 ∧ ∀ x : E.A, IsIntegral ℤ (E.ι x) →
    ∃ g : E.A, g ≠ 0 ∧ (M : ℚ) • E.ι (g⁻¹ * x * g) ∈ Z.O := by
  obtain ⟨C, hC⟩ := exists_short_cen I
  obtain ⟨M, hM, hMd⟩ := exists_common_mul (C ^ Z.n * 2 ^ (Z.n * Z.n))
  refine ⟨M, hM, fun x hx ↦ ?_⟩
  have hJ := stabI_index_ne hx
  obtain ⟨n, hn, hle, hge⟩ := exists_root_bd hJ (mul_ne_zero (n_ne Z) (n_ne Z))
  obtain ⟨g, hg0, hgc, hgJ, hgC⟩ := hC (E.ι x) (E.comm x) n hn hJ hle
  obtain ⟨g, rfl⟩ := E.surj g hgc
  have hg : g ≠ 0 := fun e ↦ hg0 (by rw [e, map_zero])
  have hgO : E.ι g ∈ Z.O := by simpa using hgJ 0
  obtain ⟨z, hz⟩ := exists_int_nrd hgO
  have hpos : 0 < nrdQ (E.ι g) := by rw [nrdQ_ι]; exact E.norm_pos (E.N_ne hg)
  rw [abs_of_pos hpos, ← hz] at hgC
  rw [← hz] at hpos
  obtain ⟨N, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ z by exact_mod_cast hpos.le)
  have hN : N ≠ 0 := fun e ↦ by simp [e] at hpos
  have hNC : N ≤ C * n ^ Z.n := by exact_mod_cast hgC
  have hNe : N ^ Z.n ≠ 0 := pow_ne_zero _ hN
  obtain ⟨K, hK, hKm⟩ := exists_ideal_index hgO hNe (by rw [← hz]; push_cast; rfl)
  have hKJ : K ≤ stabI (E.ι x) := fun w hw i ↦ by
    obtain ⟨u, hu⟩ := hKm w hw
    rw [hu, ← mul_assoc]; exact Z.maxO.1.mul_mem _ (hgJ i) _ (lat_mem u)
  have hr := AddSubgroup.relIndex_mul_index hKJ
  rw [hK] at hr
  have hr0 : K.relIndex (stabI (E.ι x)) ≠ 0 := fun e ↦ hNe (by rw [← hr, e, zero_mul])
  have hrB := bd_aux hJ hr hNC hge
  obtain ⟨w, hw⟩ := exists_lat (hgJ 1)
  rw [pow_one] at hw
  have hwJ : w ∈ stabI (E.ι x) := fun i ↦ by
    rw [hw, ← mul_assoc, ← pow_succ]; exact hgJ _
  obtain ⟨u, hu⟩ := hKm _ (AddSubgroup.nsmul_relIndex_mem K hwJ)
  rw [map_nsmul, hw, ← Nat.cast_smul_eq_nsmul ℚ] at hu
  refine ⟨g, hg, mem_O_of_dvd (hMd _ hr0 hrB) ?_⟩
  have : E.ι (g⁻¹ * x * g) = (E.ι g)⁻¹ * (E.ι x * E.ι g) := by
    rw [map_mul, map_mul, map_inv₀, mul_assoc]
  rw [this, ← mul_smul_comm, hu, inv_mul_cancel_left₀ hg0]
  exact lat_mem u

end Cen

end

end LatticeDecay.Ei
end
