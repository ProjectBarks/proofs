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

public import ThinPart.Shared.Gen.Main
public import ThinPart.LieArith.CvGal

@[expose] public section

set_option linter.all false

/-!
# Generation of fixed points for semilinear actions of Frobenius type
-/

set_option autoImplicit false
set_option linter.all false

namespace Shared.Gen

open Module Finset Matrix Function ThinPart LieArith LieArith.Cv LieArith.Cv.Rep

noncomputable section

/-- The hypotheses on a Frobenius-type automorphism of the scalars. -/
structure Frob {F : Type} [Field F] (σ : F → F) : Prop where
  /-- `σ` has exact order `m` on the fixed field of `σ ^ m`. -/
  ord : ∀ m, 0 < m → ∀ l, 0 < l → l < m → ∃ a, σ^[m] a = a ∧ σ^[l] a ≠ a
  /-- Every equation `c σ^m(s) = s` has a nonzero solution. -/
  lang : ∀ m (c : F), 0 < m → c ≠ 0 → ∃ s : F, s ≠ 0 ∧ c * σ^[m] s = s

variable {X : Dat} {F : Type} [Field F] [CharZero F] {P : Rep X F} {Q : Coef X F}
  {M : Submonoid (Mat X.n F)}

/-- The action attached to a semilinear automorphism preserving the standard Borel and torus. -/
def Gal.ofRep (Γ : Rep.Gal P) (tr : RFr.Tr P.R P.R) (hf : tr.f = Γ.θ)
    (hs : ∀ j, ∃ l, tr.perm (X.S.s j) = X.S.s l) : Gal P where
  tr := tr
  φ := Γ.Θ
  mul _ _ _ _ := map_mul _ _ _
  exp x hx := by rw [hf]; exact Γ.Θ_E (nil_of hx)
  simple := hs

theorem Gal.cyc (G : Gal P) (h : Frob G.σ) : G.Cyc (orderOf G.π) :=
  G.cyc_of_frob' (fun m hm => ⟨hm, h.ord m hm⟩) h.lang

/-- Fixed points of an action preserving the standard Borel and torus. -/
theorem wd_of_frob (hQ : Coef.Ok P Q M) (hS : Sgn X.S) (Γ : Rep.Gal P) (hF : Frob Γ.σ)
    (tr : RFr.Tr P.R P.R) (hσ : tr.σ = Γ.σ.toRingHom) (hf : tr.f = Γ.θ)
    (hs : ∀ j, ∃ l, tr.perm (X.S.s j) = X.S.s l) {g : Pr X F} (hg : g ∈ P.G0)
    (hfix : Γ.Θ g = g) :
    ∃ l : List (Vec X.D F), l.length ≤ 8 * X.S.r + 3 ∧
      (∀ x ∈ l, Γ.θ x = x ∧ (Pos x ∨ Neg x)) ∧ (l.map P.E).prod = g := by
  obtain ⟨l, h1, h2, h3⟩ := ((Gal.ofRep Γ tr hf hs).cyc (by
    change Frob tr.σ; rw [hσ]; exact hF)).wd hQ hS hg hfix
  exact ⟨l, h1, fun x hx => ⟨hf ▸ (h2 x hx).1, (h2 x hx).2⟩, h3⟩

/-- Fixed points of an action that preserves the standard Borel and torus after conjugation by
`v`, in the shape delivered by `Rep.Gal.exists_stable`. -/
theorem exists_list_of_frob (hQ : Coef.Ok P Q M) (hS : Sgn X.S) (Γ : Rep.Gal P) (hF : Frob Γ.σ)
    {v : Pr X F} (hv : v ∈ P.G0) (tr : RFr.Tr P.R P.R) (hσ : tr.σ = Γ.σ.toRingHom)
    (hf : tr.f = (Γ.tw v (G0_le_Nrm hv)).θ) (hs : ∀ j, ∃ l, tr.perm (X.S.s j) = X.S.s l)
    {g : Pr X F} (hg : g ∈ P.G0) (hfix : Γ.Θ g = g) :
    ∃ l : List (Vec X.D F), l.length ≤ 8 * X.S.r + 3 ∧
      (∀ x ∈ l, Γ.θ x = x ∧ P.Nil x ∧ P.E x ∈ P.G0) ∧ (l.map P.E).prod = g := by
  have hn := G0_le_Nrm hv
  obtain ⟨l, h1, h2, h3⟩ := wd_of_frob hQ hS (Γ.tw v hn) hF tr hσ hf hs
    (mul_mem (mul_mem hv hg) (inv_mem hv)) ((Γ.tw_fix hn g).2 hfix)
  have hE : ∀ x ∈ l, P.E (ac v⁻¹ x) = v⁻¹ * P.E x * v := fun x hx => by
    rw [← conj_E (nil_of (h2 x hx).2) (inv_mem hn), inv_inv]
  refine ⟨l.map (ac v⁻¹), by rwa [List.length_map], fun y hy => ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    refine ⟨ac_inj v ?_, (nil_of (h2 x hx).2).ac (inv_mem hn), ?_⟩
    · rw [← Γ.tw_θ hn, ac_ac_inv, (h2 x hx).1]
    · rw [hE x hx]; exact mul_mem (mul_mem (inv_mem hv) (E_mem0' (h2 x hx).2)) hv
  · rw [List.map_map, List.map_congr_left (g := MulAut.conj v⁻¹ ∘ P.E) fun x hx => by
      simp [hE x hx], ← List.map_map, ← map_list_prod, h3]; simp; group

/-- The same in terms of the generated subgroup. -/
theorem mem_closure_of_frob (hQ : Coef.Ok P Q M) (hS : Sgn X.S) (Γ : Rep.Gal P) (hF : Frob Γ.σ)
    {v : Pr X F} (hv : v ∈ P.G0) (tr : RFr.Tr P.R P.R) (hσ : tr.σ = Γ.σ.toRingHom)
    (hf : tr.f = (Γ.tw v (G0_le_Nrm hv)).θ) (hs : ∀ j, ∃ l, tr.perm (X.S.s j) = X.S.s l)
    {g : Pr X F} (hg : g ∈ P.G0) (hfix : Γ.Θ g = g) :
    g ∈ Subgroup.closure (P.E '' {x | Γ.θ x = x ∧ P.Nil x ∧ P.E x ∈ P.G0}) := by
  obtain ⟨l, -, hl, rfl⟩ := exists_list_of_frob hQ hS Γ hF hv tr hσ hf hs hg hfix
  refine Subgroup.list_prod_mem _ fun u hu => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hu
  exact Subgroup.subset_closure ⟨x, hl x hx, rfl⟩

end

end Shared.Gen
