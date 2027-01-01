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

public import OddDegreeKernel.NonabelianLayers.Cycles

/-!
# The bound on `|S(g,h)|` when `s` may carry the embedded copy to another copy
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace LayerPart.NA.Mono

open Finset MulAut

variable {G : Type*} [CommGroup G]
variable {Q P Φ Y : Type*} [Group Q] [Group P] [Group Φ] (M : Mono Q Φ Y)
  [Fintype Φ] [Fintype Y] [DecidableEq Y] [Fintype G]

theorem rho_le_one : rho Φ ≤ 1 := by
  rw [rho, div_le_one (by have : (0 : ℝ) < Fintype.card Φ := by exact_mod_cast Fintype.card_pos
                          positivity)]
  have : equalOrderPairs Φ ≤ Fintype.card Φ ^ 2 := by
    rw [sq, ← Fintype.card_prod]; exact card_le_univ _
  exact_mod_cast this

theorem perm_pow_emb {x₀ : Q} {emb : G → Y} {a : G} (ha : ∀ x, M.perm x₀ (emb x) = emb (a * x))
    (j : ℕ) (x : G) : M.perm (x₀ ^ j) (emb x) = emb (a ^ j * x) := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', map_mul, Equiv.Perm.mul_apply, ih, ha, pow_succ', mul_assoc]

/-- The bound on `|S(g,h)|`, allowing `y₀` to carry `emb` to a disjoint copy `emb'`. -/
theorem card_commSet_le_of_emb₂ {q : Q →* P} (hr : M.ι.range = q.ker)
    (hinj : Function.Injective (conj : Φ →* MulAut Φ)) (x₀ y₀ : Q) (emb emb' : G ↪ Y) {a b : G}
    (ha : ∀ x, M.perm x₀ (emb x) = emb (a * x)) (ha' : ∀ x, M.perm x₀ (emb' x) = emb' (a * x))
    (hb : ∀ x, M.perm y₀ (emb x) = emb' (b * x)) (hba : b ∉ Subgroup.zpowers a)
    (hdis : ∀ x x', emb x = emb' x' → x = x')
    (hinn : ∀ x, (∃ c, M.α (x₀ ^ orderOf a) (emb x) = conj c) ∧
      ∃ c, M.α (x₀ ^ orderOf a) (emb' x) = conj c) :
    (Nat.card (commSet q (q x₀) (q y₀)) : ℝ) ≤
      rho Φ ^ ((Nat.card (G ⧸ Subgroup.zpowers a) : ℝ) / 3) * Nat.card (Y → Φ) := by
  classical
  have : Fintype (G ⧸ Subgroup.zpowers a) := Fintype.ofFinite _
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
  let E : Bool → G ↪ Y := fun s => if s then emb' else emb
  have hE : ∀ s x, M.perm x₀ (E s x) = E s (a * x) := by
    rintro (_ | _) x
    exacts [ha x, ha' x]
  have hE' : ∀ s s' x x', E s x = E s' x' → x = x' := by
    rintro (_ | _) (_ | _) x x' h
    exacts [emb.injective h, hdis _ _ h, (hdis _ _ h.symm).symm, emb'.injective h]
  let e : S × Bool ↪ Y := ⟨fun p => E p.2 (cyc p).out, fun p p' h => hcyc (by
    simpa using congrArg (QuotientGroup.mk (s := Subgroup.zpowers a)) (hE' _ _ _ _ h))⟩
  have he : ∀ p, e p = E p.2 (cyc p).out := fun _ => rfl
  have key := M.card_commSet_le_rho hr hinj x₀ y₀ m e
    (fun p => by rw [he, M.perm_pow_emb (hE _), ← hm, pow_orderOf_eq_one, one_mul])
    (fun p p' j h1 h2 h => by
      rw [he, he, M.perm_pow_emb (hE _)] at h
      have h' := hE' _ _ _ _ h
      have : cyc p = cyc p' := by
        have := congrArg (QuotientGroup.mk (s := Subgroup.zpowers a)) h'
        rwa [cycle_pow_mul, QuotientGroup.out_eq', QuotientGroup.out_eq'] at this
      rw [hcyc this, mul_eq_right] at h'
      have := orderOf_le_of_pow_eq_one h1 h'
      omega)
    (by
      rintro ⟨k, _ | _⟩
      exacts [(hinn _).1, (hinn _).2])
    (fun k => by
      obtain ⟨j, hj⟩ := exists_pow_of_cycle_eq (a := a) (x := (cyc (k, true)).out)
        (y := b * (cyc (k, false)).out) (by
          rw [QuotientGroup.out_eq', ← cycPerm_apply, QuotientGroup.out_eq']; rfl)
      exact ⟨j, by
        change M.perm y₀ (emb _) = M.perm (x₀ ^ j) (emb' _)
        rw [hb, M.perm_pow_emb ha', hj]⟩)
  refine key.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  rw [← Real.rpow_natCast, Fintype.card_coe]
  refine Real.rpow_le_rpow_of_exponent_ge (rho_pos Φ) rho_le_one ?_
  rw [Nat.card_eq_fintype_card, div_le_iff₀ (by norm_num)]
  exact_mod_cast (by omega : Fintype.card (G ⧸ Subgroup.zpowers a) ≤ S.card * 3)

end LayerPart.NA.Mono
