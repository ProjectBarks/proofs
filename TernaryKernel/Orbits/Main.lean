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

public import TernaryKernel.Orbits.Gd

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

open TernaryKernel WithZero
open scoped Matrix

namespace OrbitLib

open CoreLib

noncomputable section

/-! # Assembling the set of good elements -/

open Filter

variable {Z : Setup} {d : Datum Z}

theorem nq_zetaOf (A : ℕ) (z : ℤ × ℤ) : nq (zetaOf Z.δ A z) = (nm Z.δ z : ℚ) / (A : ℚ) ^ 2 := by
  simp only [nq, zetaOf, nm]; push_cast; ring

theorem zetaOf_inj {A : ℕ} (hA : A ≠ 0) {z z' : ℤ × ℤ} (h : zetaOf Z.δ A z = zetaOf Z.δ A z') :
    z = z' := by
  have hA' : (A : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hA
  have h1 : (z.1 : ℚ) = z'.1 := (div_left_inj₀ hA').1 (congrArg QuadraticAlgebra.re h)
  have h2 : (z.2 : ℚ) = z'.2 := (div_left_inj₀ hA').1 (congrArg QuadraticAlgebra.im h)
  exact Prod.ext (Int.cast_injective h1) (Int.cast_injective h2)

theorem gi_zetaOf (J : ℕ) (z : ℤ × ℤ) : GI Z (zetaOf Z.δ (Z.A J) z) := fun w hw => by
  change I0 (algebraMap ℚ (Kv w) ((z.1 : ℚ) / Z.A J)) ∧
    I0 (algebraMap ℚ (Kv w) ((z.2 : ℚ) / Z.A J))
  simp only [map_div₀, map_intCast, map_natCast]
  exact ⟨(i0_int _).div (u0_A hw J), (i0_int _).div (u0_A hw J)⟩

/-- The good elements over one member. -/
theorem exists_over (W : Wit d) {J j : ℕ} (hj : 1 ≤ j) {r z : ℤ × ℤ}
    (hz : (fam d).Member J j r z) {m : ℤ} (hm : (Z.A J : ℤ) ^ 2 - nm Z.δ z = D0 d * m)
    (hok : MOk d m) (hp : ¬ (Z.p.prime : ℤ) ∣ m) :
    ∃ R : Finset Z.Gamma, (Z.A J : ℝ) ^ 2 ≤ 2 * D0 d * R.card ∧
      (∀ g ∈ R, g ∈ d.Good (W.i0 + j) ∧ Z.zeta g = zetaOf Z.δ (Z.A J) z) ∧
      ∀ g ∈ R, ∀ g' ∈ R, g' ∈ Z.orbit g → g = g' := by
  obtain ⟨-, ⟨-, -, hdisc⟩, hbad⟩ := hz
  change 4 * nm Z.δ z ≤ (Z.A J : ℤ) ^ 2 at hdisc
  have hA : (0 : ℤ) < Z.A J := by exact_mod_cast Nat.pos_of_ne_zero (A_ne J)
  have hD : (0 : ℤ) < D0 d := by exact_mod_cast Nat.pos_of_ne_zero (D0_ne d)
  have hA2 : (0 : ℤ) < (Z.A J : ℤ) ^ 2 := by positivity
  have hbig : (Z.A J : ℤ) ^ 2 ≤ 2 * D0 d * m := by linarith
  obtain ⟨M, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ m by
    by_contra! h; nlinarith)
  have hM : M ≠ 0 := by rintro rfl; simp at hbig; linarith
  have hFM : (fam d).M J z = M := by
    change (((Z.A J : ℤ) ^ 2 - nm Z.δ z) / D0 d).toNat = M
    rw [hm, Int.mul_ediv_cancel_left _ hD.ne', Int.toNat_natCast]
  rw [hFM] at hbad
  have hnorm : sig d J ^ 2 * Z.b₁ * (NN Z M : ℚ) = 1 - nq (zetaOf Z.δ (Z.A J) z) := by
    have hA' : (Z.A J : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (A_ne J)
    have := congrArg (Int.cast : ℤ → ℚ) hm
    push_cast at this
    rw [sig_sq, nq_zetaOf]; push_cast; field_simp; linear_combination -this
  obtain ⟨R, hR, h1, h2⟩ := Mem.exists_many ⟨J, M, _, hM, hok,
    fun h => hp (Int.natCast_dvd_natCast.2 h), gi_zetaOf J z, hnorm⟩ W hj hbad
  exact ⟨R, by rw [hR]; exact_mod_cast hbig, h1, h2⟩

theorem orbits_aux (hc : Count) (Z : Setup) : Orbits Z := by
  classical
  intro d κ hκ
  obtain ⟨W⟩ := exists_wit d
  obtain ⟨c, C, hc0, hev⟩ := hc (fam d) κ hκ
  have hD : (0 : ℝ) < D0 d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (D0_ne d))
  refine ⟨c / (2 * D0 d), (d.v.prime : ℝ) ^ W.i0 * C, by positivity, ?_⟩
  filter_upwards [hev, eventually_ge_atTop 1] with J ⟨j, hj, hjC, hJ⟩ hJ1
  obtain ⟨r, hok, hr⟩ := exists_ok d hJ1
  obtain ⟨S, hS, hmem⟩ := hJ r hok
  have : ∀ z ∈ S, ∃ R : Finset Z.Gamma, (Z.A J : ℝ) ^ 2 ≤ 2 * D0 d * R.card ∧
      (∀ g ∈ R, g ∈ d.Good (W.i0 + j) ∧ Z.zeta g = zetaOf Z.δ (Z.A J) z) ∧
      ∀ g ∈ R, ∀ g' ∈ R, g' ∈ Z.orbit g → g = g' := fun z hz => by
    obtain ⟨m, hm, h1, h2⟩ := hr z (hmem z hz).1
    exact exists_over W hj (hmem z hz) hm h1 h2
  choose! R hR hR1 hR2 using this
  refine ⟨W.i0 + j, S.biUnion R, ?_, ?_, fun g hg => ?_, fun g hg g' hg' ho => ?_⟩
  · rw [pow_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left hjC (by positivity)
  · rw [Finset.card_biUnion]
    · have hsum : (S.card : ℝ) * (Z.A J : ℝ) ^ 2 ≤ 2 * D0 d * ((∑ z ∈ S, (R z).card : ℕ) : ℝ) := by
        rw [Nat.cast_sum, Finset.mul_sum]
        simpa using Finset.sum_le_sum hR
      have hS' : c * (Z.A J : ℝ) ^ 2 ≤ S.card := hS
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      calc c * (Z.A J : ℝ) ^ 4 = c * (Z.A J : ℝ) ^ 2 * (Z.A J : ℝ) ^ 2 := by ring
        _ ≤ S.card * (Z.A J : ℝ) ^ 2 := by gcongr
        _ ≤ _ := by linarith
    · intro z hz z' hz' hne
      refine Finset.disjoint_left.2 fun g h1 h2 => hne ?_
      exact zetaOf_inj (A_ne J) ((hR1 z hz g h1).2.symm.trans (hR1 z' hz' g h2).2)
  · obtain ⟨z, hz, hg⟩ := Finset.mem_biUnion.1 hg
    exact ⟨(hR1 z hz g hg).1, z, (hmem z hz).2.1, (hR1 z hz g hg).2⟩
  · obtain ⟨z, hz, hg⟩ := Finset.mem_biUnion.1 hg
    obtain ⟨z', hz', hg'⟩ := Finset.mem_biUnion.1 hg'
    obtain ⟨-, -, e, -⟩ := col_orbit ho
    obtain rfl := zetaOf_inj (A_ne J) ((hR1 z' hz' g' hg').2.symm.trans
      (e.trans (hR1 z hz g hg).2))
    exact hR2 z' hz' g hg g' hg' ho

end

end OrbitLib
