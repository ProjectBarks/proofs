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

public import ThinPart.OrbitGeom.TStep

@[expose] public section

set_option linter.all false

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option autoImplicit false
set_option linter.style.openClassical false

namespace OrbitGeom.Tor

open Module
open scoped Classical

noncomputable section

variable {G M X ι : Type} [Group G] [Fintype G] [AddCommGroup M] [Module.Free ℤ M]
  [Module.Finite ℤ M] [MulAction G X] [Fintype X] [Fintype ι]

/-- `{z ∈ Z | n z ∈ Z'}`. -/
def divS (Z Z' : AddSubgroup (X → ℤ)) (n : ℕ) : AddSubgroup (X → ℤ) :=
  Z ⊓ Z'.comap (nsmulAddMonoidHom n)

theorem stable_divS {Z Z' : AddSubgroup (X → ℤ)} (hZ : (pact G X ℤ).Stable Z)
    (hZ' : (pact G X ℤ).Stable Z') (n : ℕ) : (pact G X ℤ).Stable (divS Z Z' n) :=
  fun g x hx => ⟨hZ g x hx.1, by
    change n • pact G X ℤ g x ∈ Z'; rw [← map_nsmul]; exact hZ' g _ hx.2⟩

/-- Comparison of `[(Z ⊗ M)^G : (Z' ⊗ M)^G]` with `[Z : Z']^t`. -/
theorem Good.chain {a : Act G M} {t c : ℕ} (ha : Good a t c) {Z : AddSubgroup (X → ℤ)}
    (hZ : (pact G X ℤ).Stable Z) (n : ℕ) : ∀ {Z' : AddSubgroup (X → ℤ)},
    (pact G X ℤ).Stable Z' → Z' ≤ Z → Z'.relIndex Z = n → n ≠ 0 →
    (tinv a Z').relIndex (tinv a Z) ≤ n ^ t * n ^ kloss G c ∧
      n ^ t ≤ (tinv a Z').relIndex (tinv a Z) * n ^ kloss G c := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Z' hZ' hle hn hn0
  by_cases h1 : n = 1
  · subst h1
    obtain rfl := le_antisymm hle (AddSubgroup.relIndex_eq_one.1 hn)
    simp
  set p := n.minFac
  have : Fact p.Prime := ⟨Nat.minFac_prime h1⟩
  let Z₁ := divS Z Z' p
  have hZ₁ := stable_divS hZ hZ' p
  have l1 : Z' ≤ Z₁ := fun z hz => ⟨hle hz, Z'.nsmul_mem hz p⟩
  have l2 : Z₁ ≤ Z := inf_le_left
  obtain ⟨d, i, -, hd, hi, -, hb, -⟩ := ha.step p hZ₁ hZ' fun z hz => hz.2
  have e1 := AddSubgroup.relIndex_mul_relIndex Z' Z₁ Z l1 l2
  have e2 := AddSubgroup.relIndex_mul_relIndex (tinv a Z') (tinv a Z₁) (tinv a Z)
    (inf_le_inf_right _ (ten_mono l1)) (inf_le_inf_right _ (ten_mono l2))
  rw [hd, hn] at e1
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [pow_zero, AddSubgroup.relIndex_eq_one] at hd
    have : Finite (Z ⧸ Z'.addSubgroupOf Z) := Nat.finite_of_card_ne_zero (show Z'.relIndex Z ≠ 0 from hn ▸ hn0)
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' (G := Z ⧸ Z'.addSubgroupOf Z) p
      (show p ∣ Z'.relIndex Z from hn ▸ Nat.minFac_dvd n)
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    have h0 : p • QuotientAddGroup.mk' (Z'.addSubgroupOf Z) z = 0 := hx ▸ addOrderOf_nsmul_eq_zero _
    rw [← map_nsmul, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at h0
    have : QuotientAddGroup.mk' (Z'.addSubgroupOf Z) z = 0 :=
      (QuotientAddGroup.eq_zero_iff _).2 (hd ⟨z.2, h0⟩)
    rw [this, addOrderOf_zero] at hx
    exact (Fact.out : p.Prime).one_lt.ne hx
  have hp1 : 1 < p ^ d := Nat.one_lt_pow hd0 (Fact.out : p.Prime).one_lt
  rw [← e1] at hn0
  obtain ⟨c1, c2⟩ := ih _ (e1 ▸ lt_mul_of_one_lt_left (Nat.pos_of_mul_pos_left hn0.bot_lt) hp1)
    hZ₁ l2 rfl (right_ne_zero_of_mul hn0)
  rw [← e1, ← e2, hi, mul_pow, mul_pow]
  rw [abs_le] at hb
  have s1 : p ^ i ≤ (p ^ d) ^ t * (p ^ d) ^ kloss G c := by
    rw [← pow_mul, ← pow_mul, ← pow_add, mul_comm d, mul_comm d]
    exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)
  have s2 : (p ^ d) ^ t ≤ p ^ i * (p ^ d) ^ kloss G c := by
    rw [← pow_mul, ← pow_mul, ← pow_add, mul_comm d, mul_comm d]
    exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)
  constructor
  · rw [mul_mul_mul_comm]; exact Nat.mul_le_mul s1 c1
  · rw [mul_mul_mul_comm]; exact Nat.mul_le_mul s2 c2

/-- `n • Z`. -/
def scl (n : ℕ) (Z : AddSubgroup (X → ℤ)) : AddSubgroup (X → ℤ) := Z.map (nsmulAddMonoidHom n)

theorem stable_scl {Z : AddSubgroup (X → ℤ)} (hZ : (pact G X ℤ).Stable Z) (n : ℕ) :
    (pact G X ℤ).Stable (scl n Z) := by
  rintro g _ ⟨z, hz, rfl⟩; exact ⟨_, hZ g z hz, (map_nsmul _ _ _).symm⟩

theorem scl_le (n : ℕ) (Z : AddSubgroup (X → ℤ)) : scl n Z ≤ Z := by
  rintro _ ⟨z, hz, rfl⟩; exact Z.nsmul_mem hz n

theorem mem_ten_scl {n : ℕ} {Z : AddSubgroup (X → ℤ)} {f : X → M} :
    f ∈ ten (scl n Z) M ↔ ∃ g ∈ ten Z M, n • g = f := by
  constructor
  · intro hf
    choose z hz e using fun j => hf (co (bas M) j)
    refine ⟨∑ j, pure (z j) (bas M j), AddSubgroup.sum_mem _ fun j _ => pure_mem (hz j) _, ?_⟩
    rw [expand (bas M) f, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← e j]; ext x; simp [pure, mul_smul]
  · rintro ⟨g, hg, rfl⟩ l
    exact ⟨_, hg l, (map_nsmul _ _ _).symm⟩

theorem nsmul_cancel' {n : ℕ} (hn : n ≠ 0) {f g : X → M} (h : n • f = n • g) : f = g := by
  have : HasUniqueDiv M := .of_isTorsionFree ℤ M
  exact funext fun x => nsmul_right_injective hn (congrFun h x)

end

end OrbitGeom.Tor
