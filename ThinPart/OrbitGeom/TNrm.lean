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

public import ThinPart.OrbitGeom.TChain
public import ThinPart.OrbitGeom.TIdx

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

open AddSubgroup

variable {G M X ι : Type} [Group G] [Fintype G] [AddCommGroup M] [Module.Free ℤ M]
  [Module.Finite ℤ M] [MulAction G X] [Fintype X] [Fintype ι]

theorem tinv_mono (a : Act G M) {Z Z' : AddSubgroup (X → ℤ)} (h : Z' ≤ Z) :
    tinv a Z' ≤ tinv a Z := inf_le_inf_right _ (ten_mono h)

theorem tnrm_mono (a : Act G M) {Z Z' : AddSubgroup (X → ℤ)} (h : Z' ≤ Z) :
    tnrm a Z' ≤ tnrm a Z := map_mono (ten_mono h)

theorem nrm_mem_tinv (a : Act G M) {Z : AddSubgroup (X → ℤ)} (hZ : (pact G X ℤ).Stable Z)
    {f : X → M} (hf : f ∈ ten Z M) : (a.diag X).nrm ⊤ f ∈ tinv a Z := tnrm_le a hZ ⟨f, hf, rfl⟩

theorem card_top_eq : Nat.card (⊤ : Subgroup G) = Fintype.card G := by
  rw [Subgroup.card_top, Nat.card_eq_fintype_card]

theorem nsmul_mem_tnrm (a : Act G M) {Z : AddSubgroup (X → ℤ)} {f : X → M}
    (hf : f ∈ tinv a Z) : Fintype.card G • f ∈ tnrm a Z :=
  ⟨f, hf.1, by rw [(a.diag X).nrm_of_mem hf.2, card_top_eq]⟩

theorem idx_tinv_ne_zero (a : Act G M) {Z Z' : AddSubgroup (X → ℤ)}
    (h : Z'.relIndex Z ≠ 0) : (tinv a Z').relIndex (tinv a Z) ≠ 0 :=
  relIndex_ne_zero_of_nsmul h fun f hf => ⟨fun l => by
    rw [map_nsmul]; exact nsmul_mem_of_idx _ (hf.1 l), nsmul_mem hf.2 _⟩

theorem idx_tnrm_ne_zero (a : Act G M) (Z : AddSubgroup (X → ℤ)) :
    (tnrm a Z).relIndex (tinv a Z) ≠ 0 :=
  relIndex_ne_zero_of_nsmul Fintype.card_ne_zero fun _ hf => nsmul_mem_tnrm a hf

theorem mem_tinv_scl {a : Act G M} {n : ℕ} (hn : n ≠ 0) {Z : AddSubgroup (X → ℤ)}
    {f : X → M} : f ∈ tinv a (scl n Z) ↔ ∃ g ∈ tinv a Z, n • g = f := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨g, hg, rfl⟩ := mem_ten_scl.1 h1
    exact ⟨g, ⟨hg, fun s hs => nsmul_cancel' hn (by rw [← map_nsmul]; exact h2 s hs)⟩, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨mem_ten_scl.2 ⟨g, hg.1, rfl⟩, nsmul_mem hg.2 _⟩

theorem idx_scl {n : ℕ} (Z : AddSubgroup (X → ℤ)) : (scl n Z).relIndex Z = n ^ finrank ℤ Z := by
  have : Free ℤ Z.toIntSubmodule := inferInstanceAs (Free ℤ Z)
  have : Module.Finite ℤ Z.toIntSubmodule := inferInstanceAs (Module.Finite ℤ Z)
  exact relIndex_map_nsmul n Z

theorem idx_sup_of_le {A : Type} [AddCommGroup A] {T S U : AddSubgroup A} (h : U ≤ T) :
    T.relIndex (S ⊔ U) = T.relIndex S := by
  rw [← relIndex_sup_right (S ⊔ U) T, sup_assoc, sup_eq_right.2 h, relIndex_sup_right]

/-- Bound for the index of the norms along a chain. -/
theorem Good.chain_nrm {a : Act G M} {t c : ℕ} (ha : Good a t c) {Z : AddSubgroup (X → ℤ)}
    (hZ : (pact G X ℤ).Stable Z) (n : ℕ) : ∀ {Z' : AddSubgroup (X → ℤ)},
    (pact G X ℤ).Stable Z' → Z' ≤ Z → Z'.relIndex Z = n → n ≠ 0 →
    (tinv a Z' ⊔ tnrm a Z).relIndex (tinv a Z) ≤ n ^ kloss G c := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Z' hZ' hle hn hn0
  by_cases h1 : n = 1
  · subst h1
    obtain rfl := le_antisymm hle (relIndex_eq_one.1 hn)
    rw [relIndex_eq_one.2 le_sup_left]; exact Nat.one_le_pow _ _ one_pos
  set p := n.minFac
  have : Fact p.Prime := ⟨Nat.minFac_prime h1⟩
  let Z₁ := divS Z Z' p
  have hZ₁ := stable_divS hZ hZ' p
  have l1 : Z' ≤ Z₁ := fun z hz => ⟨hle hz, Z'.nsmul_mem hz p⟩
  have l2 : Z₁ ≤ Z := inf_le_left
  obtain ⟨d, -, j, hd, -, hj, -, hb⟩ := ha.step p hZ₁ hZ' fun z hz => hz.2
  have e1 := relIndex_mul_relIndex Z' Z₁ Z l1 l2
  rw [hd, hn] at e1
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [pow_zero, relIndex_eq_one] at hd
    have : Finite (Z ⧸ Z'.addSubgroupOf Z) :=
      Nat.finite_of_card_ne_zero (show Z'.relIndex Z ≠ 0 from hn ▸ hn0)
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
  have c1 := ih _ (e1 ▸ lt_mul_of_one_lt_left (Nat.pos_of_mul_pos_left hn0.bot_lt) hp1)
    hZ₁ l2 rfl (right_ne_zero_of_mul hn0)
  have s1 : (tinv a Z' ⊔ tnrm a Z₁).relIndex (tinv a Z₁) ≤ (p ^ d) ^ kloss G c := by
    rw [hj, ← pow_mul, mul_comm d]; exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos hb
  rw [← e1, mul_pow]
  refine le_trans ?_ (Nat.mul_le_mul s1 c1)
  have k1 : (tinv a Z' ⊔ tnrm a Z).relIndex (tinv a Z₁ ⊔ tnrm a Z) ≤
      (tinv a Z' ⊔ tnrm a Z₁).relIndex (tinv a Z₁) := by
    rw [idx_sup_of_le le_sup_right]
    exact relIndex_le_of_le_left (sup_le_sup_left (tnrm_mono a l2) _)
      fun h => idx_tinv_ne_zero a (hd ▸ pow_ne_zero _ (Fact.out : p.Prime).ne_zero) (relIndex_eq_zero_of_le_left le_sup_left h)
  have k2 := relIndex_mul_relIndex (tinv a Z' ⊔ tnrm a Z) (tinv a Z₁ ⊔ tnrm a Z) (tinv a Z)
    (sup_le_sup_right (tinv_mono a l1) _) (sup_le (tinv_mono a l2) (tnrm_le a hZ))
  rw [← k2]; exact Nat.mul_le_mul_right _ k1

/-- **The norm index is bounded** in terms of `G`, `c` and the rank. -/
theorem Good.nrm_idx_le {a : Act G M} {t c : ℕ} (ha : Good a t c) {Z : AddSubgroup (X → ℤ)}
    (hZ : (pact G X ℤ).Stable Z) :
    IdxLe (tnrm a Z) (tinv a Z) (Fintype.card G ^ (finrank ℤ Z * kloss G c)) := by
  have h0 : Fintype.card G ≠ 0 := Fintype.card_ne_zero
  have := ha.chain_nrm hZ _ (stable_scl hZ (Fintype.card G)) (scl_le _ Z) (idx_scl Z)
    (pow_ne_zero _ h0)
  have hle : tinv a (scl (Fintype.card G) Z) ≤ tnrm a Z := fun f hf => by
    obtain ⟨g, hg, rfl⟩ := (mem_tinv_scl h0).1 hf
    exact nsmul_mem_tnrm a hg
  rw [sup_eq_right.2 hle, ← pow_mul] at this
  exact ⟨idx_tnrm_ne_zero a Z, this⟩

end

end OrbitGeom.Tor
