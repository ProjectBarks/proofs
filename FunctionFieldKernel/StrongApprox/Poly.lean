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

public import FunctionFieldKernel.Approx.Weak

/-!
# Short elements of a quadratic order with norm supported on one place
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace StrongApproximation

open KernelCore KernelCore.Approx
open Polynomial Module

variable {Fc : Type} [Field Fc] [Finite Fc]

/-- Polynomials of degree below `n`. -/
abbrev Low (Fc : Type) [Field Fc] (n : ℕ) : Type := degreeLT Fc n

instance (n : ℕ) : Finite (Low Fc n) := Finite.of_equiv _ (degreeLTEquiv Fc n).symm.toEquiv

theorem natDegree_low {n : ℕ} (x : Low Fc n) : (x : Polynomial Fc).natDegree ≤ n :=
  natDegree_le_of_degree_le (mem_degreeLT.1 x.2).le

theorem mem_low {n : ℕ} {x : Polynomial Fc} (h : x.natDegree < n) : x ∈ degreeLT Fc n :=
  mem_degreeLT.2 (degree_le_natDegree.trans_lt (by exact_mod_cast h))

/-- A nonzero pair of short polynomials with `m ∣ x + y r`. -/
theorem exists_short {m : Polynomial Fc} (hm : m ≠ 0) (r : Polynomial Fc) {n : ℕ}
    (hn : m.natDegree < n + n) :
    ∃ x y : Polynomial Fc, (x ≠ 0 ∨ y ≠ 0) ∧ x.natDegree ≤ n ∧ y.natDegree ≤ n ∧ m ∣ x + y * r := by
  have := (AdjoinRoot.powerBasis hm).finite
  let L : Low Fc n × Low Fc n →ₗ[Fc] AdjoinRoot m :=
    (AdjoinRoot.mkₐ m).toLinearMap ∘ₗ
      ((degreeLT Fc n).subtype.coprod ((LinearMap.mulRight Fc r) ∘ₗ (degreeLT Fc n).subtype))
  have hL : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    rw [(AdjoinRoot.powerBasis hm).finrank, AdjoinRoot.powerBasis_dim, finrank_prod,
      (degreeLTEquiv Fc n).finrank_eq, finrank_fin_fun]
    exact hn)
  obtain ⟨⟨x, y⟩, hxy, h0⟩ := (Submodule.ne_bot_iff _).1 hL
  refine ⟨x, y, ?_, natDegree_low x, natDegree_low y, AdjoinRoot.mk_eq_zero.1 hxy⟩
  by_contra h
  push Not at h
  exact h0 (Prod.ext (Subtype.ext h.1) (Subtype.ext h.2))

theorem finite_natDegree_le (n : ℕ) : {x : Polynomial Fc | x.natDegree ≤ n}.Finite :=
  (Set.finite_range fun x : Low Fc (n + 1) => (x : Polynomial Fc)).subset fun x hx =>
    ⟨⟨x, mem_low (Nat.lt_succ_of_le hx)⟩, rfl⟩

/-- Two indices with the same colour. -/
theorem exists_lt_eq {β : Type} [Finite β] (f : ℕ → β) : ∃ i j, i < j ∧ f i = f j := by
  obtain ⟨i, j, hne, h⟩ := Finite.exists_ne_map_eq_of_infinite f
  rcases lt_or_gt_of_ne hne with h' | h'
  · exact ⟨i, j, h', h⟩
  · exact ⟨j, i, h', h.symm⟩

/-- For each `j`, short `x, y` with `P ^ (2 j) ∣ x + y r` and `x² - δ y² = P ^ (2 j) c`,
`deg c` bounded. -/
theorem exists_short_norm_poly {P δ r : Polynomial Fc} (hP : P ≠ 0) (hns : ∀ x y : Polynomial Fc,
    x ^ 2 - δ * y ^ 2 = 0 → x = 0 ∧ y = 0) (j : ℕ) (hr : P ^ (2 * j) ∣ r ^ 2 - δ) :
    ∃ x y c : Polynomial Fc, c ≠ 0 ∧ c.natDegree ≤ δ.natDegree + 2 ∧ P ^ (2 * j) ∣ x + y * r ∧
      x ^ 2 - δ * y ^ 2 = P ^ (2 * j) * c := by
  have hQ : P ^ (2 * j) ≠ 0 := pow_ne_zero _ hP
  obtain ⟨x, y, hxy, hx, hy, hd⟩ := exists_short hQ r (n := j * P.natDegree + 1) (by
    rw [natDegree_pow]; nlinarith)
  have hN : x ^ 2 - δ * y ^ 2 ≠ 0 := fun h => hxy.elim (· (hns x y h).1) (· (hns x y h).2)
  have hdN : P ^ (2 * j) ∣ x ^ 2 - δ * y ^ 2 := by
    rw [show x ^ 2 - δ * y ^ 2 = (x + y * r) * (x - y * r) + (r ^ 2 - δ) * y ^ 2 by ring]
    exact dvd_add (hd.mul_right _) (hr.mul_right _)
  obtain ⟨c, hc⟩ := hdN
  have hc0 : c ≠ 0 := by rintro rfl; simp [hc] at hN
  refine ⟨x, y, c, hc0, ?_, hd, hc⟩
  have hdeg : (x ^ 2 - δ * y ^ 2).natDegree ≤ 2 * (j * P.natDegree + 1) + δ.natDegree := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · rw [natDegree_pow]; omega
    · refine natDegree_mul_le.trans ?_
      rw [natDegree_pow]; omega
  rw [hc, natDegree_mul hQ hc0, natDegree_pow, mul_assoc] at hdeg
  omega

variable {k : Type} [Field k] [FFld k] [RatF k]

theorem finite_pdeg_le (n : ℕ) : {x : OInt k | pdeg x ≤ n}.Finite :=
  (finite_natDegree_le (Fc := Fq k) n).preimage (RatF.poly (k := k)).symm.injective.injOn

/-- `exists_short_norm_poly` for the integers of `k`. -/
theorem exists_short_norm {P δ r : OInt k} (hP : P ≠ 0) (hns : ∀ x y : OInt k,
    x ^ 2 - δ * y ^ 2 = 0 → x = 0 ∧ y = 0) (j : ℕ) (hr : P ^ (2 * j) ∣ r ^ 2 - δ) :
    ∃ x y c : OInt k, c ≠ 0 ∧ pdeg c ≤ pdeg δ + 2 ∧ P ^ (2 * j) ∣ x + y * r ∧
      x ^ 2 - δ * y ^ 2 = P ^ (2 * j) * c := by
  let e := RatF.poly (k := k)
  obtain ⟨P, rfl⟩ := e.surjective P
  obtain ⟨δ, rfl⟩ := e.surjective δ
  obtain ⟨r, rfl⟩ := e.surjective r
  obtain ⟨x, y, c, hc0, hcB, hd, hn⟩ := exists_short_norm_poly (P := P) (δ := δ) (r := r)
    (fun h => hP (by rw [h, map_zero]))
    (fun x y h => by
      have := hns (e x) (e y) (by simpa using congrArg e h)
      simpa using this) j ((map_dvd_iff e).1 (by simpa using hr))
  refine ⟨e x, e y, e c, (map_ne_zero_iff e e.injective).2 hc0, ?_, ?_, ?_⟩
  · simpa [pdeg, toPoly, e] using hcB
  · simpa using map_dvd e hd
  · simpa using congrArg e hn

end StrongApproximation

end
