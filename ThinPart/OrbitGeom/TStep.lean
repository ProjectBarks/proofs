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

public import ThinPart.OrbitGeom.TTate
public import ThinPart.OrbitGeom.TMod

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

open Representation TensorProduct

variable {G M X : Type} [Group G] [Fintype G] [AddCommGroup M] [Module.Free ℤ M]
  [Module.Finite ℤ M] [MulAction G X] [Fintype X]

/-- `(Z ⊗ M)^G`. -/
def tinv (a : Act G M) (Z : AddSubgroup (X → ℤ)) : AddSubgroup (X → M) :=
  ten Z M ⊓ (a.diag X).inv

/-- The norms `N (Z ⊗ M)`. -/
def tnrm (a : Act G M) (Z : AddSubgroup (X → ℤ)) : AddSubgroup (X → M) :=
  (ten Z M).map ((a.diag X).nrm ⊤)

theorem tnrm_le (a : Act G M) {Z : AddSubgroup (X → ℤ)} (hZ : (pact G X ℤ).Stable Z) :
    tnrm a Z ≤ tinv a Z := by
  rintro _ ⟨f, hf, rfl⟩
  refine ⟨?_, (a.diag X).nrm_mem ⊤ f⟩
  rw [Act.nrm_app]; exact AddSubgroup.sum_mem _ fun g _ => stable_ten a hZ g f hf

theorem nrm_sub (a : Act G M) (S : AddSubgroup M) (hS : a.Stable S) (H : Subgroup G) (x : S) :
    ((a.sub S hS).nrm H x : M) = a.nrm H x := by
  rw [Act.nrm_app, Act.nrm_app, AddSubgroup.val_finsetSum]; rfl

/-- Hypothesis on the coefficient lattice. -/
structure Good (a : Act G M) (t c : ℕ) : Prop where
  cls : ∀ (p : ℕ) [Fact p.Prime], cls (a.red p) = t • TauCeti.permK0 (ZMod p) G G
  coh : ∀ (p : ℕ), p.Prime → ∀ P : Subgroup G, IsPGroup p P → a.tate0 P p ≤ p ^ c

/-- The exponent lost per unit of index. -/
def kloss (G : Type) [Fintype G] (c : ℕ) : ℕ := kdef (Fintype.card G) * c

theorem Good.step {a : Act G M} {t c : ℕ} (ha : Good a t c) (p : ℕ) [hp : Fact p.Prime]
    {Z Z' : AddSubgroup (X → ℤ)} (hZ : (pact G X ℤ).Stable Z) (hZ' : (pact G X ℤ).Stable Z')
    (h : ∀ z ∈ Z, p • z ∈ Z') :
    ∃ d i j : ℕ, Z'.relIndex Z = p ^ d ∧ (tinv a Z').relIndex (tinv a Z) = p ^ i ∧
      (tinv a Z' ⊔ tnrm a Z).relIndex (tinv a Z) = p ^ j ∧
      |(t * d : ℤ) - i| ≤ (kloss G c * d : ℕ) ∧ j ≤ kloss G c * d := by
  let S := Z'.addSubgroupOf Z
  have hS : ((pact G X ℤ).sub Z hZ).Stable S := fun g x hx => hZ' g x hx
  have hSp : ∀ x : Z, p • x ∈ S := fun x => h x x.2
  let q := QM.mk p S
  let ρ := ((pact G X ℤ).sub Z hZ).rep p S hS
  have hq (z : Z) : q z = 0 ↔ (z : X → ℤ) ∈ Z' := QM.mk_eq_zero' hSp
  have hρ (g : G) (z : Z) : q ((pact G X ℤ).sub Z hZ g z) = ρ g (q z) := rfl
  let r := redT (M := M) p q
  let A := (a.diag X).sub _ (stable_ten a hZ)
  have hker (f : ten Z M) : r f = 0 ↔ (f : X → M) ∈ ten Z' M := redT_eq_zero p q hq f
  let inc : tinv a Z →+ ten Z M := AddSubgroup.inclusion inf_le_left
  let I := toSub p (r.comp inc).range
  let R := LinearMap.range (ρ.tprod (a.red p)).norm
  have hn (f : ten Z M) : r (A.nrm ⊤ f) = (ρ.tprod (a.red p)).norm (r f) := redT_nrm p q a hZ hρ f
  have hR (v) : v ∈ R ↔ ∃ f : ten Z M, (f : X → M) ∈ tnrm a Z ∧ r f = v := by
    constructor
    · rintro ⟨v, rfl⟩
      obtain ⟨f, rfl⟩ := redT_surj p q QM.mk_surj v
      exact ⟨_, ⟨f, f.2, (nrm_sub _ _ _ _ _).symm⟩, hn f⟩
    · rintro ⟨_, ⟨g, hg, e⟩, rfl⟩
      refine ⟨r ⟨g, hg⟩, (hn _).symm.trans (congrArg r (Subtype.ext ?_))⟩
      exact (nrm_sub _ _ _ _ _).trans e
  have hRI : R ≤ I := fun v hv => by
    obtain ⟨f, hf, rfl⟩ := (hR v).1 hv; exact ⟨⟨f, tnrm_le a hZ hf⟩, rfl⟩
  have hI : I ≤ (ρ.tprod (a.red p)).invariants := by
    rintro _ ⟨f, rfl⟩ g
    exact (redT_eqv p q a hZ hρ g (inc f)).symm.trans (congrArg r (Subtype.ext (f.2.2 g trivial)))
  obtain ⟨b1, b2⟩ := modular_bound p (a.red p) t (ha.cls p) c
    (fun P _ hP _ => tate0_red a p P c (ha.coh p hp.out P hP)) ρ I hRI hI
  have b3 := Submodule.finrank_mono hI
  have b4 := Submodule.finrank_mono hRI
  change _ ≤ finrank (ZMod p) R + kloss G c * _ at b2
  refine ⟨_, _, finrank (ZMod p) I - finrank (ZMod p) R, ?_, ?_, ?_, b1, by omega⟩
  · rw [← card_eq_pow, relIndex_eq_card Z Z' q hq, AddMonoidHom.range_eq_top.2 QM.mk_surj,
      AddSubgroup.card_top]
  · rw [← card_eq_pow]
    refine relIndex_eq_card _ _ (r.comp inc) fun x => ?_
    rw [AddMonoidHom.comp_apply, hker]
    exact ⟨fun h => ⟨h, x.2.2⟩, fun h => h.1⟩
  · have e : (tinv a Z' ⊔ tnrm a Z).relIndex (tinv a Z) =
        R.toAddSubgroup.relIndex I.toAddSubgroup := by
      change _ = R.toAddSubgroup.relIndex (r.comp inc).range
      rw [AddMonoidHom.range_eq_map, ← AddSubgroup.relIndex_comap, AddSubgroup.relIndex_top_right, AddSubgroup.relIndex]
      congr 1; ext x
      change (x : X → M) ∈ tinv a Z' ⊔ tnrm a Z ↔ r (inc x) ∈ R
      rw [hR]
      constructor
      · intro hx
        obtain ⟨u, hu, w, hw, e⟩ := AddSubgroup.mem_sup.1 hx
        refine ⟨⟨w, (tnrm_le a hZ hw).1⟩, hw, ?_⟩
        rw [eq_comm, ← sub_eq_zero, ← map_sub, hker]
        change (x : X → M) - w ∈ ten Z' M
        rw [← e, add_sub_cancel_right]; exact hu.1
      · rintro ⟨f, hf, e⟩
        rw [eq_comm, ← sub_eq_zero, ← map_sub, hker] at e
        exact AddSubgroup.mem_sup.2 ⟨_, ⟨e, AddSubgroup.sub_mem _ x.2.2 (tnrm_le a hZ hf).2⟩, _, hf,
          sub_add_cancel _ _⟩
    rw [e]
    have h := AddSubgroup.relIndex_mul_relIndex ⊥ _ _ bot_le
      (show R.toAddSubgroup ≤ I.toAddSubgroup from hRI)
    rw [AddSubgroup.relIndex_bot_left, AddSubgroup.relIndex_bot_left] at h
    change Nat.card R * _ = Nat.card I at h
    rw [card_eq_pow (p := p) R, card_eq_pow (p := p) I] at h
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos (finrank (ZMod p) R))
    rw [h, ← pow_add, Nat.add_sub_cancel' b4]

end

end OrbitGeom.Tor
