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

public import ThinPart.Shared.Tm.Abs

@[expose] public section

set_option linter.all false

/-!
# Uniformity of the abstract comparison over all groups of bounded order
-/

set_option autoImplicit false
set_option linter.all false

namespace Shared.Tm

open Module Finset Real OrbitGeom.Tor
open scoped Classical

noncomputable section

/-- `X` with the action pulled back along `f`. -/
def Rs {A B : Type} [Group A] [Group B] (_f : A →* B) (X : Type) : Type := X

instance {A B X : Type} [Group A] [Group B] [MulAction B X] (f : A →* B) :
    MulAction A (Rs f X) := MulAction.compHom X f

instance {A B X : Type} [Group A] [Group B] [Fintype X] (f : A →* B) : Fintype (Rs f X) :=
  inferInstanceAs (Fintype X)

variable {G G' X Y : Type} [Group G] [Fintype G] [Group G'] [Fintype G']

/-- The action on `Rs f X`, typed on `X`. -/
def grs (f : G' →* G) [MulAction G X] (g : G') (z : X → ℤ) : X → ℤ := ga (X := Rs f X) g z

theorem ga_rs (f : G' →* G) [MulAction G X] (g : G') (z : X → ℤ) : grs f g z = ga (f g) z := by
  funext x
  change z (f g⁻¹ • x) = z ((f g)⁻¹ • x)
  rw [map_inv]

theorem stb_rs (f : G' →* G) [MulAction G X] {Z : AddSubgroup (X → ℤ)} (h : Stb G Z) :
    Stb G' (X := Rs f X) Z :=
  show ∀ g, ∀ z ∈ Z, grs f g z ∈ Z from fun g z hz => by rw [ga_rs]; exact h (f g) z hz

theorem lhom_rs (f : G' →* G) [MulAction G X] [MulAction G Y] {Z : AddSubgroup (X → ℤ)}
    {φ : (X → ℤ) →+ (Y → ℤ)} (h : LHom G Z φ) : LHom G' (X := Rs f X) (Y := Rs f Y) Z φ :=
  show ∀ g, ∀ z ∈ Z, φ (grs f g z) = grs f g (φ z) from fun g z hz => by
    rw [ga_rs, ga_rs]; exact h (f g) z hz

theorem irk_rs (φ : G' ≃* G) [MulAction G X] [Fintype X] (Z : AddSubgroup (X → ℤ)) :
    irk G' (X := Rs φ.toMonoidHom X) Z = irk G Z := by
  have : (lorb (X := Rs φ.toMonoidHom X) (all1 G') : (X → ℤ) →+ (X → ℤ)) =
      lorb (X := X) (all1 G) :=
    AddMonoidHom.ext (show ∀ z : X → ℤ, (∑ g : G', (1 : ℤ) • grs φ.toMonoidHom g z) =
      ∑ g : G, (1 : ℤ) • ga g z from fun z =>
      (Fintype.sum_equiv φ.toEquiv (fun g : G' => (1 : ℤ) • grs φ.toMonoidHom g z)
        (fun g : G => (1 : ℤ) • ga g z) fun g => congrArg _ (ga_rs φ.toMonoidHom g z)))
  exact congrArg (fun f : (X → ℤ) →+ (X → ℤ) => rk (Z.map f)) this

theorem tgt_rs (φ : G' ≃* G) [MulAction G X] [Fintype X] (a b : ℝ) (Z : AddSubgroup (X → ℤ)) :
    tgt G' a b (X := Rs φ.toMonoidHom X) Z = tgt G a b Z := by
  simp only [tgt, irk_rs]; rfl

/-- The mass pulled back along `φ`. -/
def pull (φ : G' ≃* G) (m : Mass G) : Mass G' where
  μ {X} _ _ Z := m.μ (X := Rs φ.symm.toMonoidHom X) Z
  K := m.K
  K0 := m.K0
  add {X} _ _ {S I J} hI hJ h := m.add (X := Rs φ.symm.toMonoidHom X) (S := S)
    (stb_rs _ hI) (stb_rs _ hJ) h
  map {X Y} _ _ _ _ {Z f} hZ hf hi := m.map (X := Rs φ.symm.toMonoidHom X)
    (Y := Rs φ.symm.toMonoidHom Y) (Z := Z) (f := f) (stb_rs _ hZ) (lhom_rs _ hf) hi
  cmp {X} _ _ {Z Z'} h h' hle h0 := m.cmp (X := Rs φ.symm.toMonoidHom X) (Z := Z) (Z' := Z')
    (stb_rs _ h) (stb_rs _ h') hle h0

theorem map_id' (Z : AddSubgroup (X → ℤ)) : Z.map (AddMonoidHom.id _) = Z := by
  ext z; simp

/-- Transport along an equivariant bijection. -/
theorem mu_equiv (m : Mass G) [MulAction G X] [Fintype X] [MulAction G Y] [Fintype Y]
    (e : X ≃ Y) (he : ∀ (g : G) x, e (g • x) = g • e x) :
    m.μ (⊤ : AddSubgroup (Y → ℤ)) = m.μ (⊤ : AddSubgroup (X → ℤ)) := by
  let f : (X → ℤ) →+ (Y → ℤ) :=
    { toFun := fun z y => z (e.symm y), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hs : (⊤ : AddSubgroup (X → ℤ)).map f = ⊤ :=
    eq_top_iff.2 fun z _ => ⟨fun x => z (e x), trivial, funext fun y => by simp [f]⟩
  rw [← hs]
  refine m.map stb_top (fun g z _ => funext fun y => ?_) fun z _ h => funext fun x => ?_
  · obtain ⟨x, rfl⟩ := e.surjective y
    change z (g⁻¹ • e.symm (e x)) = z (e.symm (g⁻¹ • e x))
    rw [← he, e.symm_apply_apply, e.symm_apply_apply]
  · simpa [f] using congrFun h (e x)

/-- The coset bijection induced by an isomorphism. -/
def cosE (φ : G' ≃* G) (H : Subgroup G') : G' ⧸ H ≃ G ⧸ H.map φ.toMonoidHom :=
  Quotient.congr φ.toEquiv fun a b => by
    change QuotientGroup.leftRel H a b ↔ QuotientGroup.leftRel _ (φ a) (φ b)
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply, ← map_inv, ← map_mul]
    exact (Subgroup.mem_map_iff_mem (f := φ.toMonoidHom) φ.injective).symm

theorem pull_perm (φ : G' ≃* G) (m : Mass G) (H : Subgroup G') :
    (pull φ m).μ (perm H) = m.μ (perm (H.map φ.toMonoidHom)) :=
  (mu_equiv m (X := Rs φ.symm.toMonoidHom (G' ⧸ H)) (cosE φ H) fun g x => by
    induction (show G' ⧸ H from x) using QuotientGroup.induction_on with
    | H a =>
      change ((φ (φ.symm g * a) : G) : G ⧸ H.map φ.toMonoidHom) = ((g * φ a : G) : _)
      rw [map_mul, φ.apply_symm_apply]).symm

/-- The exact mass `tgt`. -/
def tgtM (G : Type) [Group G] [Fintype G] (a b : ℝ) : Mass G :=
  Mass.exact (fun Z => tgt G a b Z)
    (fun h h' H => by
      simp only [tgt, irk, ISum.rk H, nu_add h h' H]; push_cast; ring)
    (fun h hf hi => by simp only [tgt, irk, rk_map _ hi, nu_map h hf hi])
    fun _ _ hle h0 => by simp only [tgt, irk, rk_eq_of_idx hle h0, nu_idx _ hle h0]

theorem Ctl.of_equiv {r : ℕ} {A : ℝ} (φ : G' ≃* G) (h : Ctl G' r A) : Ctl G r A := by
  intro m a b Δ hΔ hH X _ _ Z hZ hr
  have h1 := h (pull φ m) a b Δ hΔ (fun H => by
    have e : tgt G' a b (perm H) = tgt G a b (perm (H.map φ.toMonoidHom)) :=
      (tgt_rs φ.symm a b (perm H)).symm.trans (pull_perm φ (tgtM G a b) H)
    rw [pull_perm, e]; exact hH _) (X := Rs φ.toMonoidHom X) Z (stb_rs _ hZ) hr
  have h2 : (pull φ m).μ (X := Rs φ.toMonoidHom X) Z = m.μ Z := by
    have := m.map (X := X) (Y := Rs φ.symm.toMonoidHom (Rs φ.toMonoidHom X))
      (f := AddMonoidHom.id _) hZ
      (fun g z _ => show ga g z = grs φ.symm.toMonoidHom (X := Rs φ.toMonoidHom X) g z from
        ((ga_rs φ.symm.toMonoidHom (X := Rs φ.toMonoidHom X) g z).trans
          ((ga_rs φ.toMonoidHom (X := X) _ z).trans
            (congrArg (fun t => ga t z) (φ.apply_symm_apply g)))).symm) fun _ _ h => h
    exact (congrArg (m.μ (X := Rs φ.symm.toMonoidHom (Rs φ.toMonoidHom X))) (map_id' Z)).symm.trans
      this
  rwa [h2, tgt_rs φ] at h1

/-- **Uniform abstract comparison.** -/
theorem exists_ctl_unif (n r : ℕ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (G : Type) [Group G] [Fintype G], Fintype.card G ≤ n → Ctl G r A := by
  let I := Σ j : Fin (n + 1), Subgroup (Equiv.Perm (Fin j))
  choose A hA0 hA using fun i : I => exists_ctl i.2 r
  refine ⟨∑ i, A i, sum_nonneg fun i _ => hA0 i, fun G _ _ hn => ?_⟩
  let f : G →* Equiv.Perm (Fin (Fintype.card G)) :=
    (Fintype.equivFin G).permCongrHom.toMonoidHom.comp (MulAction.toPermHom G G)
  have hf : Function.Injective f :=
    (Fintype.equivFin G).permCongrHom.injective.comp MulAction.toPerm_injective
  have key : ∀ (j : Fin (n + 1)) (S : Subgroup (Equiv.Perm (Fin j))), (S ≃* G) →
      Ctl G r (∑ i, A i) :=
    fun j S ψ => (Ctl.of_equiv ψ (hA ⟨j, S⟩)).mono
      (single_le_sum (f := A) (fun i _ => hA0 i) (mem_univ (⟨j, S⟩ : I)))
  exact key ⟨Fintype.card G, Nat.lt_succ_of_le hn⟩ f.range (MonoidHom.ofInjective hf).symm

end

end Shared.Tm
