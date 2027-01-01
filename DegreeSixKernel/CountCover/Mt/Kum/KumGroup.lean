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
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
set_option autoImplicit false
set_option linter.all false

/-! Group-theoretic bookkeeping for the Kummer pair. -/

set_option linter.unusedSectionVars false

namespace CountCover.Mt.Kum

variable {G : Type} [CommGroup G]

/-- The subgroup of elements whose logarithm is divisible by `q`. -/
def dvdSub (lg : G →* Multiplicative ℤ) (q : ℕ) : Subgroup G where
  carrier := {x | (q : ℤ) ∣ (lg x).toAdd}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, map_mul, toAdd_mul] at *
    exact dvd_add ha hb
  one_mem' := by simp
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq, map_inv, toAdd_inv] at *
    exact dvd_neg.mpr ha

theorem mem_dvdSub {lg : G →* Multiplicative ℤ} {q : ℕ} {x : G} :
    x ∈ dvdSub lg q ↔ (q : ℤ) ∣ (lg x).toAdd := Iff.rfl

theorem pow_le_dvdSub (lg : G →* Multiplicative ℤ) (q : ℕ) :
    (powMonoidHom q : G →* G).range ≤ dvdSub lg q := by
  rintro _ ⟨y, rfl⟩
  rw [mem_dvdSub]
  simp

/-- Every coset of `N` has a representative of logarithm zero. -/
theorem exists_unit_rep {q : ℕ} (hq : q.Prime) (lg : G →* Multiplicative ℤ) {π : G}
    (hπ : (lg π).toAdd = 1) (N : Subgroup G) (hN : ∀ g : G, g ^ q ∈ N) {c : G} (hc : c ∈ N)
    (hcq : ¬ (q : ℤ) ∣ (lg c).toAdd) (x : G) :
    ∃ u : G, (lg u).toAdd = 0 ∧ u * x⁻¹ ∈ N := by
  have hcop : IsCoprime (q : ℤ) (lg c).toAdd :=
    (Nat.prime_iff_prime_int.mp hq).irreducible.coprime_iff_not_dvd.mpr hcq
  obtain ⟨s, t, hst⟩ := hcop
  set m := (lg x).toAdd with hm
  refine ⟨x * c ^ (-(m * t)) * (π ^ (-(m * s))) ^ q, ?_, ?_⟩
  · simp only [map_mul, map_zpow, map_pow, toAdd_mul, toAdd_zpow, toAdd_pow, hπ, ← hm,
      smul_eq_mul, nsmul_eq_mul]
    linear_combination (-m) * hst
  · have : x * c ^ (-(m * t)) * (π ^ (-(m * s))) ^ q * x⁻¹ =
        c ^ (-(m * t)) * (π ^ (-(m * s))) ^ q := by
      rw [mul_assoc x, mul_comm x, mul_inv_cancel_right]
    rw [this]
    exact N.mul_mem (N.zpow_mem hc _) (hN _)

/-- In a subgroup of index `q` containing an element of logarithm prime to `q`, every
element of logarithm zero is a `q`-th power, when the `q`-th powers have index `q ^ 2`. -/
theorem mem_pow_of_mem {q : ℕ} (hq : q.Prime) (lg : G →* Multiplicative ℤ) (N : Subgroup G)
    (hN : ∀ g : G, g ^ q ∈ N) (hNi : N.index = q)
    (hPi : (powMonoidHom q : G →* G).range.index = q * q) {c : G} (hc : c ∈ N)
    (hcq : ¬ (q : ℤ) ∣ (lg c).toAdd) {u : G} (hu : u ∈ N) (hu0 : (lg u).toAdd = 0) :
    u ∈ (powMonoidHom q : G →* G).range := by
  set P := (powMonoidHom q : G →* G).range
  set R := N ⊓ dvdSub lg q
  have hPR : P ≤ R := le_inf (by rintro _ ⟨y, rfl⟩; exact hN y) (pow_le_dvdSub lg q)
  have hRN : R ≤ N := inf_le_left
  have h1 : P.relIndex N = q := by
    have := Subgroup.relIndex_mul_index (hPR.trans hRN)
    rw [hNi, hPi] at this
    exact Nat.eq_of_mul_eq_mul_right hq.pos this
  have h2 := Subgroup.relIndex_mul_relIndex P R N hPR hRN
  rw [h1] at h2
  rcases (Nat.dvd_prime hq).mp (Dvd.intro _ h2) with h | h
  · exact Subgroup.relIndex_eq_one.mp h ⟨hu, mem_dvdSub.mpr (by simp [hu0])⟩
  · rw [h] at h2
    have h3 : R.relIndex N = 1 := Nat.eq_of_mul_eq_mul_left hq.pos (h2.trans (mul_one q).symm)
    exact absurd (mem_dvdSub.mp (Subgroup.relIndex_eq_one.mp h3 hc).2) hcq

/-- A proper subgroup containing the `q`-th powers and every element of logarithm zero
consists of elements of logarithm divisible by `q`. -/
theorem dvd_of_mem {q : ℕ} (hq : q.Prime) (lg : G →* Multiplicative ℤ) {π : G}
    (hπ : (lg π).toAdd = 1) (N : Subgroup G) (hN : ∀ g : G, g ^ q ∈ N) (hNi : N.index = q)
    (hU : ∀ u : G, (lg u).toAdd = 0 → u ∈ N) {c : G} (hc : c ∈ N) :
    (q : ℤ) ∣ (lg c).toAdd := by
  by_contra hcq
  have : N = ⊤ := (Subgroup.eq_top_iff' _).mpr fun x => by
    obtain ⟨u, hu0, hu⟩ := exists_unit_rep hq lg hπ N hN hc hcq x
    simpa using N.mul_mem (N.inv_mem hu) (hU u hu0)
  rw [this, Subgroup.index_top] at hNi
  exact hq.one_lt.ne hNi

/-- In a group of prime order a nontrivial element generates. -/
theorem exists_cancel {q : ℕ} (hq : q.Prime) (hG : Nat.card G = q) (x : G) {y : G}
    (hy : y ≠ 1) : ∃ i : ℕ, x * y ^ i = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨i, hi⟩ := (Submonoid.mem_powers_iff _ _).mp
    (mem_powers_of_prime_card (g' := x⁻¹) hG hy)
  exact ⟨i, by rw [hi, mul_inv_cancel]⟩

end CountCover.Mt.Kum
end
