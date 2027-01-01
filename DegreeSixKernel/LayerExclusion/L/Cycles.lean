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
public import DegreeSixKernel.LayerExclusion.L.Holonomy
public import DegreeSixKernel.LayerExclusion.L.Quad
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-!
# Lemma 25 on an embedded copy of the model set

`emb : G → Y` maps the model set into `Y` equivariantly for `[x₀, c]`. The elements `y₀`
and `c` may carry this copy to other copies; `lab : Y → G` is the projection to the model set.
-/

namespace LayerExclusion.L.Mono

open Finset MulAut

variable {G : Type*} [CommGroup G] [Finite G]
variable {Q P Φ Y : Type*} [Group Q] [Group P] [Group Φ] (M : Mono Q Φ Y)
  [Fintype Φ] [Fintype Y] [DecidableEq Y]

/-- **Lemma 25.** If `S` is a quadruple family for `a`, `b`, `σ` and the actions of
`[x₀, c]`, `y₀`, `c` on `Y` project to `a`, `b`, `σ` under `lab`, then
`|S(g,h)| ≤ ρ^|S| |B|`. -/
theorem card_commSet_le_of_quad {q : Q →* P} (hr : M.ι.range = q.ker)
    (hinj : Function.Injective (conj : Φ →* MulAut Φ)) (x₀ c y₀ : Q) {a b : G} {σ : G → G}
    {S : Finset G} (hS : IsQuadFamily a b σ S)
    (hσ : ∀ x y, cyc a x = cyc a y → cyc a (σ x) = cyc a (σ y)) (emb : G → Y) (lab : Y → G)
    (ha : ∀ x, M.perm (cm x₀ c) (emb x) = emb (a * x))
    (ha' : ∀ x, M.perm (cm x₀ c) (M.perm y₀ (emb x)) = M.perm y₀ (emb (a * x)))
    (hl0 : ∀ x, lab (emb x) = x)
    (hl1 : ∀ x, lab (M.perm y₀ (emb x)) = b * x)
    (hc0 : ∀ x, lab (M.perm c⁻¹ (emb x)) = σ x)
    (hc1 : ∀ x, lab (M.perm c⁻¹ (M.perm y₀ (emb x))) = σ (b * x))
    (hinn : ∀ x, (∃ d, M.α (cm x₀ c ^ orderOf a) (emb x) = conj d) ∧
      ∃ d, M.α (cm x₀ c ^ orderOf a) (M.perm y₀ (emb x)) = conj d) :
    (Nat.card (commSet q c (q x₀) (q y₀)) : ℝ) ≤ rho Φ ^ S.card * Nat.card (Y → Φ) := by
  classical
  let E : Bool → G → Y := fun s x => if s then M.perm y₀ (emb x) else emb x
  have hE : ∀ s x, M.perm (cm x₀ c) (E s x) = E s (a * x) := by
    rintro (_ | _) x
    exacts [ha x, ha' x]
  have hpow : ∀ (j : ℕ) s x, M.perm (cm x₀ c ^ j) (E s x) = E s (a ^ j * x) := by
    intro j s x
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', map_mul, Equiv.Perm.mul_apply, ih, hE, pow_succ', mul_assoc]
  have hlab : ∀ s x, lab (E s x) = quad b σ x (false, s) := by
    rintro (_ | _) x
    exacts [hl0 x, hl1 x]
  have hlabc : ∀ s x, lab (M.perm c⁻¹ (E s x)) = quad b σ x (true, s) := by
    rintro (_ | _) x
    exacts [hc0 x, hc1 x]
  have hqc : ∀ (s t : Bool) (j : ℕ) x, cyc a (quad b σ (a ^ j * x) (t, s)) =
      cyc a (quad b σ x (t, s)) := by
    rintro (_ | _) (_ | _) j x
    exacts [cyc_pow_mul a x j, hσ _ _ (cyc_pow_mul a x j),
      cyc_mul_congr b (cyc_pow_mul a x j), hσ _ _ (cyc_mul_congr b (cyc_pow_mul a x j))]
  have hkey : ∀ (p p' : S × Bool) (t : Bool) (j : ℕ),
      quad b σ (a ^ j * p.1) (t, p.2) = quad b σ p'.1 (false, p'.2) →
      t = false ∧ p = p' ∧ a ^ j = 1 := by
    intro p p' t j h
    have h' := congrArg (cyc a) h
    rw [hqc] at h'
    obtain ⟨h1, h2⟩ := hS.cyc_eq p.1.2 p'.1.2 h'
    simp only [Prod.mk.injEq] at h2
    obtain ⟨rfl, h3⟩ := h2
    obtain rfl : p = p' := Prod.ext (Subtype.ext h1) h3
    refine ⟨rfl, rfl, ?_⟩
    obtain ⟨x, _ | _⟩ := p
    · simpa using h
    · simpa using h
  let e : S × Bool ↪ Y := ⟨fun p => E p.2 p.1, fun p p' h => by
    have h' := congrArg lab h
    simp only [hlab] at h'
    exact (hkey p p' false 0 (by rwa [pow_zero, one_mul])).2.1⟩
  have he : ∀ p, e p = E p.2 p.1 := fun _ => rfl
  obtain ⟨m, hm⟩ : ∃ m, orderOf a = m + 1 := ⟨orderOf a - 1, by have := orderOf_pos a; omega⟩
  rw [hm] at hinn
  have key := M.card_commSet_le_rho hr hinj x₀ c y₀ m e
    (fun p => by rw [he, hpow, ← hm, pow_orderOf_eq_one, one_mul])
    (fun p p' j h1 h2 h => by
      rw [he, he, hpow] at h
      have h' := congrArg lab h
      rw [hlab, hlab] at h'
      have := orderOf_le_of_pow_eq_one h1 (hkey p p' false j h').2.2
      omega)
    (fun p p' j _ h => by
      have hinv : M.perm (cm x₀ c)⁻¹ (M.perm (cm x₀ c ^ j) (e p)) =
          E p.2 (a ^ (j + m) * p.1) := by
        rw [map_inv, Equiv.Perm.inv_eq_iff_eq, hE, he, hpow, ← mul_assoc, ← pow_succ',
          show j + m + 1 = j + (m + 1) by ring, pow_add, ← hm, pow_orderOf_eq_one, mul_one]
      rw [src, mul_inv_rev, map_mul, Equiv.Perm.mul_apply, hinv, he] at h
      have h' := congrArg lab h
      rw [hlabc, hlab] at h'
      exact Bool.noConfusion (hkey p p' true _ h').1)
    (by
      rintro ⟨x, _ | _⟩
      exacts [(hinn _).1, (hinn _).2])
    (fun k => ⟨0, by simp [he, E]⟩)
  rwa [Fintype.card_coe] at key

end LayerExclusion.L.Mono
end
