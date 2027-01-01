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

public import CubicKernel.Base
public import CubicKernel.Encoding.Step

@[expose] public section

/-! # Induction over the levels -/

set_option linter.all false

namespace CubicKernel.Arith.En

open Matrix Finset CubicKernel.Core CubicKernel.Core.BB CubicKernel.Forms

attribute [local instance] Classical.propDecidable

noncomputable section

variable {q n p : ℕ} [NeZero q]

theorem iso_step_le {B : M3 ℤ} (hk : n * p ∣ q) :
    nc (n * p) (iso q B) ≤ nc (n * p) (ki q n B) * nc n (iso q B) :=
  nc_step_le hk _ _ fun x hx y hy h => mem_inter.2 ⟨mem_kr.2 h, by
    have h1 : (1 : Gq q) ∈ iso q B := mem_iso.2 (by rw [mt_one, pb_one])
    have h2 : x⁻¹ ∈ iso q B := by
      simpa using mul_inv_mem_iso ((mem_iso.1 hx).trans (mem_iso.1 h1).symm)
    rw [mem_iso, mt_mul, ← pb_pb, mem_iso.1 h2]; exact mem_iso.1 hy⟩

theorem univ_step_ge (hk : n * p ∣ q) :
    nc (n * p) (kr q n) * nc n (univ : Finset (Gq q)) ≤ nc (n * p) (univ : Finset (Gq q)) :=
  le_nc_step hk _ fun _ h => mem_kr.1 h

/-- The slack left for uncontrolled steps. -/
def bud (n k : ℕ) : ℕ := if 2 ∣ k then (if 4 ∣ n then 64 else 4096) else 1

theorem bud_le (n k : ℕ) : bud n k ≤ 4096 := by unfold bud; split_ifs <;> simp

theorem bud_pos (n k : ℕ) : 1 ≤ bud n k := by unfold bud; split_ifs <;> simp

theorem step_bound {B : M3 ℤ} (hB : Unimod B) {k : ℕ} (hk : n * (p * k) ∣ q) (hp : p.Prime)
    (hpn : p ∣ n) : ∃ σ, nc (n * p) (ki q n B) ≤ σ * p ^ 3 ∧ σ * bud (n * p) k ≤ bud n (p * k) := by
  have hk' : n * p ∣ q := (Nat.mul_dvd_mul_left n (dvd_mul_right p k)).trans hk
  by_cases h2 : p = 2
  swap
  · refine ⟨1, by simpa using nc_ki_le hB hk' hp hpn (Or.inl h2), ?_⟩
    have e1 : 2 ∣ p * k ↔ 2 ∣ k := by
      rw [Nat.prime_two.dvd_mul, Nat.prime_dvd_prime_iff_eq Nat.prime_two hp]; simp [Ne.symm h2]
    have e2 : 4 ∣ n * p ↔ 4 ∣ n :=
      (Nat.Coprime.pow_left 2 ((Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm h2))).dvd_mul_right
    simp [bud, e1, e2]
  subst h2
  have h4' : 4 ∣ n * 2 := Nat.mul_dvd_mul_right hpn 2
  have hb1 : bud (n * 2) k ≤ 64 := by unfold bud; rw [if_pos h4']; split_ifs <;> simp
  by_cases h4 : 4 ∣ n
  · have hb0 : bud n (2 * k) = 64 := by simp [bud, h4]
    rw [hb0]
    by_cases hk2 : 2 ∣ k
    · have hc : Ctl q n 2 := Or.inr ⟨h4, (Nat.mul_dvd_mul_left n (Nat.mul_dvd_mul_left 2 hk2)).trans hk⟩
      exact ⟨1, by simpa using nc_ki_le hB hk' hp hpn hc, by simpa⟩
    · exact ⟨64, nc_ki_le_crude hk' two_pos B, by simp [bud, hk2]⟩
  · have hb0 : bud n (2 * k) = 4096 := by simp [bud, h4]
    exact ⟨64, nc_ki_le_crude hk' two_pos B, by rw [hb0]; omega⟩

/-- From level `n` to level `n k`, the proportion of isometries drops by `k ^ 5`. -/
theorem ind {B : M3 ℤ} (hB : Unimod B) (k : ℕ) : ∀ n, Full q n → n * k ∣ q →
    nc (n * k) (iso q B) * nc n (univ : Finset (Gq q)) * k ^ 5 ≤
      bud n k * (nc n (iso q B) * nc (n * k) (univ : Finset (Gq q))) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro n hf hk
  have hk0 : k ≠ 0 := ne_zero_of_dvd_ne_zero (NeZero.ne q) ((dvd_mul_left k n).trans hk)
  by_cases h1 : k = 1
  · subst h1; simp [bud]
  have hp := Nat.minFac_prime h1
  obtain ⟨l, hl⟩ := Nat.minFac_dvd k
  generalize k.minFac = p at *
  subst hl
  have hl0 : 0 < l := Nat.pos_of_ne_zero (right_ne_zero_of_mul hk0)
  have hlt : l < p * l := lt_mul_left hl0 hp.one_lt
  rw [← mul_assoc] at hk ⊢
  have hk' : n * p ∣ q := (dvd_mul_right _ l).trans hk
  have hpn : p ∣ n := hf p hp ((dvd_mul_left p n).trans hk')
  have ih' := ih l hlt (n * p) (fun r hr h => (hf r hr h).mul_right p) hk
  obtain ⟨σ, hσ, hb⟩ := step_bound (q := q) (n := n) (k := l) hB (by rwa [mul_assoc] at hk) hp hpn
  have u := (iso_step_le (B := B) hk').trans (Nat.mul_le_mul_right _ hσ)
  have v := (Nat.mul_le_mul_right _ (le_nc_kr hf hk' hpn hp.pos)).trans (univ_step_ge hk')
  have hpos : 0 < p ^ 3 * nc (n * p) (univ : Finset (Gq q)) :=
    Nat.mul_pos (pow_pos hp.pos 3) (nc_pos univ_nonempty)
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  generalize nc (n * p * l) (iso q B) = a2 at *
  generalize nc (n * p * l) (univ : Finset (Gq q)) = g2 at *
  generalize nc (n * p) (iso q B) = a1 at *
  generalize nc (n * p) (univ : Finset (Gq q)) = g1 at *
  generalize nc n (iso q B) = a0 at *
  generalize nc n (univ : Finset (Gq q)) = g0 at *
  generalize bud (n * p) l = b1 at *
  generalize bud n (p * l) = b0 at *
  calc p ^ 3 * g1 * (a2 * g0 * (p * l) ^ 5) = (a2 * g1 * l ^ 5) * (p ^ 8 * g0) := by ring
    _ ≤ (b1 * (a1 * g2)) * g1 := Nat.mul_le_mul ih' v
    _ ≤ (b1 * ((σ * p ^ 3 * a0) * g2)) * g1 := by gcongr
    _ = p ^ 3 * g1 * ((σ * b1) * (a0 * g2)) := by ring
    _ ≤ _ := by gcongr

end

end CubicKernel.Arith.En
