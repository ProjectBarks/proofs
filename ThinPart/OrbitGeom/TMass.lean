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

public import ThinPart.OrbitGeom.TJZ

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

open AddSubgroup Real

/-- A logarithmic mass on `G`-lattices, additive on direct sums, invariant under embeddings
and changing by at most `K log [Z : Z']` on passage to a sublattice of finite index. -/
structure Mass (G : Type) [Group G] where
  μ : ∀ {X : Type} [MulAction G X] [Fintype X], AddSubgroup (X → ℤ) → ℝ
  K : ℝ
  K0 : 0 ≤ K
  add : ∀ {X : Type} [MulAction G X] [Fintype X] {S I J : AddSubgroup (X → ℤ)},
    Stb G I → Stb G J → ISum S I J → μ S = μ I + μ J
  map : ∀ {X Y : Type} [MulAction G X] [Fintype X] [MulAction G Y] [Fintype Y]
    {Z : AddSubgroup (X → ℤ)} {f : (X → ℤ) →+ (Y → ℤ)},
    Stb G Z → LHom G Z f → InjOn' Z f → μ (Z.map f) = μ Z
  cmp : ∀ {X : Type} [MulAction G X] [Fintype X] {Z Z' : AddSubgroup (X → ℤ)},
    Stb G Z → Stb G Z' → Z' ≤ Z → Z'.relIndex Z ≠ 0 → |μ Z' - μ Z| ≤ K * log (Z'.relIndex Z)

variable {G X Y : Type} [Group G] [Fintype G] [MulAction G X] [Fintype X] [MulAction G Y]
  [Fintype Y]

theorem log_idx_le {T S : AddSubgroup (X → ℤ)} {n : ℕ} (h : IdxLe T S n) :
    log (T.relIndex S) ≤ log n := log_le_log (Nat.cast_pos.2 (Nat.pos_of_ne_zero h.1))
      (Nat.cast_le.2 h.2)

theorem Mass.cmp_le (m : Mass G) {Z Z' : AddSubgroup (X → ℤ)} (hZ : Stb G Z) (hZ' : Stb G Z')
    (hle : Z' ≤ Z) {n : ℕ} (h : IdxLe Z' Z n) : |m.μ Z' - m.μ Z| ≤ m.K * log n :=
  (m.cmp hZ hZ' hle h.1).trans (mul_le_mul_of_nonneg_left (log_idx_le h) m.K0)

theorem Mass.bot (m : Mass G) : m.μ (⊥ : AddSubgroup (X → ℤ)) = 0 := by
  have h : Stb G (⊥ : AddSubgroup (X → ℤ)) := Act.stable_bot _
  have := m.add h h (S := ⊥) ⟨sup_idem _, fun _ h _ => h⟩
  linarith

/-- Two simple lattices joined by a nonzero map. -/
def Rel (G : Type) [Group G] [MulAction G X] [MulAction G Y] (Z : AddSubgroup (X → ℤ))
    (W : AddSubgroup (Y → ℤ)) : Prop :=
  ∃ f : (X → ℤ) →+ (Y → ℤ), LHom G Z f ∧ (∀ z ∈ Z, f z ∈ W) ∧ ∃ z ∈ Z, f z ≠ 0

theorem Rel.idx {Z : AddSubgroup (X → ℤ)} {W : AddSubgroup (Y → ℤ)} {f : (X → ℤ) →+ (Y → ℤ)}
    (hZ : Simp G Z) (hW : Simp G W) (hf : LHom G Z f) (hm : ∀ z ∈ Z, f z ∈ W)
    (h : ∃ z ∈ Z, f z ≠ 0) : InjOn' Z f ∧ Z.map f ≤ W ∧ (Z.map f).relIndex W ≠ 0 := by
  obtain ⟨z, hz, h⟩ := h
  have hle : Z.map f ≤ W := by rintro _ ⟨x, hx, rfl⟩; exact hm x hx
  exact ⟨hZ.inj hf hz h, hle, hW.idx hle (hf.stb_map hZ.1) (mem_map_of_mem f hz) h⟩

theorem Rel.refl {Z : AddSubgroup (X → ℤ)} (hZ : Simp G Z) : Rel G Z Z := by
  obtain ⟨⟨z, hz⟩, h⟩ := ne_bot_iff_exists_ne_zero.1 hZ.2.1
  exact ⟨.id _, fun _ _ _ => rfl, fun _ h => h, z, hz, fun e => h (Subtype.ext e)⟩

theorem Rel.symm {Z : AddSubgroup (X → ℤ)} {W : AddSubgroup (Y → ℤ)} (hZ : Simp G Z)
    (hW : Simp G W) (h : Rel G Z W) : Rel G W Z := by
  obtain ⟨f, hf, hm, h⟩ := h
  obtain ⟨hi, -⟩ := Rel.idx hZ hW hf hm h
  obtain ⟨n, b, hn, hb, h1, h2⟩ := exists_qinv hZ.1 hf hi
  obtain ⟨⟨z, hz⟩, h⟩ := ne_bot_iff_exists_ne_zero.1 hZ.2.1
  exact ⟨b, hb.mono le_top, fun w _ => h1 w, f z, hm z hz, by
    rw [h2 z hz]; exact fun e => h (Subtype.ext (eq_zero_of_nsmul' hn e))⟩

theorem Rel.trans {V : Type} [MulAction G V] [Fintype V] {Z : AddSubgroup (X → ℤ)}
    {W : AddSubgroup (Y → ℤ)} {U : AddSubgroup (V → ℤ)} (hZ : Simp G Z) (hW : Simp G W)
    (hU : Simp G U) (h : Rel G Z W) (h' : Rel G W U) : Rel G Z U := by
  obtain ⟨f, hf, hm, h⟩ := h
  obtain ⟨f', hf', hm', h'⟩ := h'
  obtain ⟨hi, -⟩ := Rel.idx hZ hW hf hm h
  obtain ⟨hi', -⟩ := Rel.idx hW hU hf' hm' h'
  obtain ⟨⟨z, hz⟩, h⟩ := ne_bot_iff_exists_ne_zero.1 hZ.2.1
  exact ⟨f'.comp f, hf'.comp hf hm, fun x hx => hm' _ (hm x hx), z, hz,
    fun e => h (Subtype.ext (hi z hz (hi' _ (hm z hz) e)))⟩

/-- The mass of a simple lattice is close to that of a related model. -/
theorem exists_cmp_model {e : G → ℤ} {n : ℕ} (he : QI e n) (hs : Simp G (idl' e)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {X : Type} [MulAction G X] [Fintype X] (Z : AddSubgroup (X → ℤ)),
      Simp G Z → Rel G Z (idl' e) → ∀ m : Mass G, |m.μ Z - m.μ (idl' e)| ≤ m.K * B := by
  obtain ⟨K, hK⟩ := exists_jz he hs
  refine ⟨log K, log_natCast_nonneg K, fun {X} _ _ Z hZ ⟨f, hf, hm, h⟩ m => ?_⟩
  obtain ⟨hi, hle, h0⟩ := Rel.idx hZ hs hf hm h
  obtain ⟨w, hw, hinj, hidx⟩ := hK _ hle (hf.stb_map hZ.1) h0
  have hsub : (idl' e).map (orb w) ≤ Z.map f := by rintro _ ⟨x, -, rfl⟩; exact orb_mem (hf.stb_map hZ.1) hw x
  have h1 := relIndex_mul_relIndex _ _ _ hsub hle
  rw [IdxLe, ← h1] at hidx
  have := m.cmp_le (hf.stb_map hZ.1) ((lhom_orb w _).stb_map hs.1) hsub (n := K)
    ⟨left_ne_zero_of_mul hidx.1, Nat.le_of_mul_le_mul_right hidx.2 (Nat.pos_of_ne_zero h0)⟩
  rwa [m.map hZ.1 hf hi, m.map hs.1 (lhom_orb w _) hinj, abs_sub_comm] at this

end

end OrbitGeom.Tor
