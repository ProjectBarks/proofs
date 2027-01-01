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

public import OddDegreeKernel.NonabelianLayers.Holonomy

/-!
# The bound on `|S(g,h)|` on an embedded copy of the model set

`emb : G ↪ Y` embeds a finite commutative group `G` into `Y` so that `x₀` acts by
multiplication with `a` and `y₀` by multiplication with `b ∉ ⟨a⟩`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace LayerPart.NA

open Finset MulAut

variable {G : Type*} [CommGroup G]

/-- Multiplication by `b` on the cycles of `a`. -/
def cycPerm (a b : G) : Equiv.Perm (G ⧸ Subgroup.zpowers a) := Equiv.mulLeft (b : G ⧸ _)

theorem cycPerm_apply (a b x : G) :
    cycPerm a b (x : G ⧸ Subgroup.zpowers a) = ((b * x : G) : G ⧸ Subgroup.zpowers a) := rfl

theorem cycPerm_ne {a b : G} (hb : b ∉ Subgroup.zpowers a) (c : G ⧸ Subgroup.zpowers a) :
    cycPerm a b c ≠ c := by
  change (b : G ⧸ Subgroup.zpowers a) * c ≠ c
  rwa [Ne, mul_eq_right, QuotientGroup.eq_one_iff]

theorem exists_pow_of_cycle_eq [Finite G] {a x y : G}
    (h : (x : G ⧸ Subgroup.zpowers a) = y) : ∃ j : ℕ, y = a ^ j * x := by
  classical
  rw [QuotientGroup.eq] at h
  obtain ⟨j, hj⟩ := mem_powers_iff_mem_zpowers.2 h
  exact ⟨j, by rw [show a ^ j = x⁻¹ * y from hj, mul_comm, mul_inv_cancel_left]⟩

theorem cycle_pow_mul (a x : G) (j : ℕ) :
    ((a ^ j * x : G) : G ⧸ Subgroup.zpowers a) = x := by
  rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).2 (pow_mem (Subgroup.mem_zpowers a) j),
    one_mul]

namespace Mono

variable {Q P Φ Y : Type*} [Group Q] [Group P] [Group Φ] (M : Mono Q Φ Y)
  [Fintype Φ] [Fintype Y] [DecidableEq Y] [Fintype G]

/-- **The bound for a nonabelian kernel.** `|S(g,h)| ≤ ρ^(n/3) |B|`, where `n` is the number of cycles of `a` on
`G`. -/
theorem card_commSet_le_of_emb {q : Q →* P} (hr : M.ι.range = q.ker)
    (hinj : Function.Injective (conj : Φ →* MulAut Φ)) (x₀ y₀ : Q) (emb : G ↪ Y) {a b : G}
    (ha : ∀ x, M.perm x₀ (emb x) = emb (a * x)) (hb : ∀ x, M.perm y₀ (emb x) = emb (b * x))
    (hba : b ∉ Subgroup.zpowers a)
    (hinn : ∀ x, ∃ c, M.α (x₀ ^ orderOf a) (emb x) = conj c) :
    (Nat.card (commSet q (q x₀) (q y₀)) : ℝ) ≤
      rho Φ ^ ((Nat.card (G ⧸ Subgroup.zpowers a) : ℝ) / 3) * Nat.card (Y → Φ) := by
  classical
  have : Fintype (G ⧸ Subgroup.zpowers a) := Fintype.ofFinite _
  have hpow : ∀ (j : ℕ) x, M.perm (x₀ ^ j) (emb x) = emb (a ^ j * x) := by
    intro j x
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', map_mul, Equiv.Perm.mul_apply, ih, ha, pow_succ', mul_assoc]
  obtain ⟨m, hm⟩ : ∃ m, orderOf a = m + 1 := ⟨orderOf a - 1, by have := orderOf_pos a; omega⟩
  rw [hm] at hinn
  obtain ⟨S, hS, hcard⟩ := exists_matching (cycPerm a b)
  rw [filter_true_of_mem fun c _ => cycPerm_ne hba c, card_univ] at hcard
  let cyc : S × Bool → G ⧸ Subgroup.zpowers a := fun p =>
    if p.2 then cycPerm a b p.1 else p.1
  have hcyc : Function.Injective cyc := by
    rintro ⟨⟨c, hc⟩, _ | _⟩ ⟨⟨d, hd⟩, _ | _⟩ h <;> simp only [cyc] at h <;> simp at h
    · subst h; rfl
    · exact absurd (h ▸ hc) (hS d hd).2
    · exact absurd (h ▸ hd) (hS c hc).2
    · subst h; rfl
  let e : S × Bool ↪ Y := ⟨fun p => emb (cyc p).out, fun p p' h => hcyc (by
    simpa using congrArg (QuotientGroup.mk (s := Subgroup.zpowers a)) (emb.injective h))⟩
  have he : ∀ p, e p = emb (cyc p).out := fun _ => rfl
  have key := M.card_commSet_le_rho hr hinj x₀ y₀ m e
    (fun p => by rw [he, hpow, ← hm, pow_orderOf_eq_one, one_mul])
    (fun p p' j h1 h2 h => by
      rw [he, he, hpow] at h
      have h' := emb.injective h
      have : cyc p = cyc p' := by
        have := congrArg (QuotientGroup.mk (s := Subgroup.zpowers a)) h'
        rwa [cycle_pow_mul, QuotientGroup.out_eq', QuotientGroup.out_eq'] at this
      rw [hcyc this, mul_eq_right] at h'
      have := orderOf_le_of_pow_eq_one h1 h'
      omega)
    (fun p => hinn _)
    (fun k => by
      obtain ⟨j, hj⟩ := exists_pow_of_cycle_eq (a := a) (x := (cyc (k, true)).out)
        (y := b * (cyc (k, false)).out) (by
          rw [QuotientGroup.out_eq', ← cycPerm_apply, QuotientGroup.out_eq']; rfl)
      exact ⟨j, by rw [he, he, hb, hpow, hj]⟩)
  refine key.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  rw [← Real.rpow_natCast, Fintype.card_coe]
  have hle : rho Φ ≤ 1 := by
    rw [rho, div_le_one (by have : (0 : ℝ) < Fintype.card Φ := by exact_mod_cast Fintype.card_pos
                            positivity)]
    have : equalOrderPairs Φ ≤ Fintype.card Φ ^ 2 := by
      rw [sq, ← Fintype.card_prod]; exact card_le_univ _
    exact_mod_cast this
  refine Real.rpow_le_rpow_of_exponent_ge (rho_pos Φ) hle ?_
  rw [Nat.card_eq_fintype_card, div_le_iff₀ (by norm_num)]
  exact_mod_cast (by omega : Fintype.card (G ⧸ Subgroup.zpowers a) ≤ S.card * 3)

end Mono

end LayerPart.NA
