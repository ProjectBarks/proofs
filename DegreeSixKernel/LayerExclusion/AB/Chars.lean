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
public import DegreeSixKernel.LayerExclusion.AB.Rep
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Continuous characters of the kernel of an extension -/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace LayerExclusion.AB

open Module Submodule
open scoped Topology

noncomputable section

/-- An extension `θ : E →* A` of topological groups with compact kernel. -/
structure Ext where
  A : Type
  E : Type
  [grpA : Group A]
  [grpE : Group E]
  [topE : TopologicalSpace E]
  [isTopE : IsTopologicalGroup E]
  [t2E : T2Space E]
  θ : E →* A
  surjective_θ : Function.Surjective θ
  compact_C : IsCompact (θ.ker : Set E)
  basisE : ∀ U ∈ 𝓝 (1 : E), ∃ H : Subgroup E, IsOpen (H : Set E) ∧ (H : Set E) ⊆ U

attribute [instance] Ext.grpA Ext.grpE Ext.topE Ext.isTopE Ext.t2E

namespace Ext

variable (X : Ext)

abbrev C : Subgroup X.E := X.θ.ker

/-- Conjugation on the kernel. -/
def cj (e : X.E) (c : X.C) : X.C := ⟨e * c * e⁻¹, X.θ.normal_ker.conj_mem _ c.2 e⟩

end Ext

/-- `y` is a continuous homomorphism from `S` to `ZMod l`. -/
def IsCharOn {G : Type} [Group G] [TopologicalSpace G] {l : ℕ} (S : Set G) (y : G → ZMod l) :
    Prop :=
  (∀ a ∈ S, ∀ b ∈ S, y (a * b) = y a + y b) ∧ IsOpen {a : S | y a = 0}

/-- A continuous character. -/
def IsChar {G : Type} [Group G] [TopologicalSpace G] {l : ℕ} (y : G → ZMod l) : Prop :=
  IsCharOn Set.univ y

/-- `e` fixes the character `y`. -/
def Ext.Fixes (X : Ext) {l : ℕ} (e : X.E) (y : X.C → ZMod l) : Prop := ∀ c, y (X.cj e c) = y c

/-- `y` extends to a continuous character of `θ⁻¹(S)`. -/
def Ext.Extends (X : Ext) {l : ℕ} (S : Set X.A) (y : X.C → ZMod l) : Prop :=
  ∃ φ : X.E → ZMod l, IsCharOn (X.θ ⁻¹' S) φ ∧ ∀ c : X.C, φ c = y c

variable {X : Ext} {l : ℕ}

/-! ## Characters -/

/-- `y` is a homomorphism `C → ZMod l` vanishing near `1`. -/
def IsW (X : Ext) {l : ℕ} (y : X.C → ZMod l) : Prop :=
  (∀ a b, y (a * b) = y a + y b) ∧
    ∃ H : Subgroup X.E, IsOpen (H : Set X.E) ∧ ∀ c : X.C, (c : X.E) ∈ H → y c = 0

/-- The space of continuous characters `C → 𝔽_l`. -/
def W (X : Ext) (l : ℕ) : Submodule (ZMod l) (X.C → ZMod l) where
  carrier := {y | IsW X y}
  zero_mem' := ⟨fun _ _ => by simp, ⊤, isOpen_univ, fun _ _ => rfl⟩
  add_mem' := by
    rintro y z ⟨hy, H, hH, hyH⟩ ⟨hz, H', hH', hzH⟩
    refine ⟨fun a b => by simp only [Pi.add_apply, hy, hz]; ring, H ⊓ H', hH.inter hH',
      fun c hc => by simp [hyH c hc.1, hzH c hc.2]⟩
  smul_mem' := by
    rintro a y ⟨hy, H, hH, hyH⟩
    exact ⟨fun b c => by simp [hy, mul_add], H, hH, fun c hc => by simp [hyH c hc]⟩

namespace W

variable (y : W X l)

theorem map_mul (a b : X.C) : y.1 (a * b) = y.1 a + y.1 b := y.2.1 a b

theorem map_one : y.1 1 = 0 := by simpa using map_mul y 1 1

theorem map_inv (a : X.C) : y.1 a⁻¹ = -y.1 a := by
  have := map_mul y a a⁻¹
  rw [mul_inv_cancel, map_one] at this
  exact eq_neg_of_add_eq_zero_right this.symm

/-- The kernel of a character. -/
def ker : Subgroup X.C where
  carrier := {c | y.1 c = 0}
  one_mem' := map_one y
  mul_mem' {a b} ha hb := by
    change y.1 (a * b) = 0
    rw [map_mul, show y.1 a = 0 from ha, show y.1 b = 0 from hb, add_zero]
  inv_mem' {a} ha := by
    change y.1 a⁻¹ = 0
    rw [map_inv, show y.1 a = 0 from ha, neg_zero]

theorem isOpen_ker : IsOpen (ker y : Set X.C) := by
  obtain ⟨H, hH, h⟩ := y.2.2
  exact Subgroup.isOpen_mono (H₁ := H.subgroupOf X.C)
    (fun c hc => h c hc) (hH.preimage continuous_subtype_val)

theorem isChar : IsChar y.1 :=
  ⟨fun a _ b _ => map_mul y a b, (isOpen_ker y).preimage continuous_subtype_val⟩

theorem ext' {y z : W X l} (h : ∀ c, y.1 c = z.1 c) : y = z := Subtype.ext (funext h)

end W

/-! ## The action -/

theorem cj_cj (e f : X.E) (c : X.C) : X.cj e (X.cj f c) = X.cj (e * f) c :=
  Subtype.ext (by simp only [Ext.cj]; group)

theorem cj_one (c : X.C) : X.cj 1 c = c := Subtype.ext (by simp [Ext.cj])

theorem cj_mul (e : X.E) (c d : X.C) : X.cj e (c * d) = X.cj e c * X.cj e d :=
  Subtype.ext (by simp only [Ext.cj, Subgroup.coe_mul]; group)

theorem isW_translate (y : W X l) (e : X.E) : IsW X fun c => y.1 (X.cj e c) := by
  obtain ⟨H, hH, h⟩ := y.2.2
  refine ⟨fun a b => by simp only [cj_mul, W.map_mul], H.comap (MulAut.conj e).toMonoidHom,
    hH.preimage (show Continuous fun x : X.E => e * x * e⁻¹ by fun_prop), fun c hc => h _ hc⟩

variable [Fact l.Prime]

/-- The action of `X.E` on characters. -/
def repE (X : Ext) (l : ℕ) [Fact l.Prime] : Representation (ZMod l) X.E (W X l) where
  toFun e :=
    { toFun := fun y => ⟨fun c => y.1 (X.cj e⁻¹ c), isW_translate y e⁻¹⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    ext y c
    change y.1 (X.cj (1 : X.E)⁻¹ c) = y.1 c
    rw [inv_one, cj_one]
  map_mul' e f := by
    ext y c
    change y.1 (X.cj (e * f)⁻¹ c) = y.1 (X.cj f⁻¹ (X.cj e⁻¹ c))
    rw [cj_cj, mul_inv_rev]

theorem repE_apply (e : X.E) (y : W X l) (c : X.C) : (repE X l e y).1 c = y.1 (X.cj e⁻¹ c) := rfl

theorem C_le_ker : X.C ≤ (repE X l).ker := by
  intro d hd
  rw [MonoidHom.mem_ker]
  ext y c
  rw [repE_apply]
  change y.1 (X.cj d⁻¹ c) = y.1 c
  have : X.cj d⁻¹ c = (⟨d, hd⟩ : X.C)⁻¹ * c * ⟨d, hd⟩ := Subtype.ext (by simp [Ext.cj])
  rw [this, W.map_mul, W.map_mul, W.map_inv]; ring

/-- The action of `X.A` on characters. -/
def repA (X : Ext) (l : ℕ) [Fact l.Prime] : Representation (ZMod l) X.A (W X l) :=
  (QuotientGroup.lift X.C (repE X l) C_le_ker).comp
    (QuotientGroup.quotientKerEquivOfSurjective X.θ X.surjective_θ).symm.toMonoidHom

theorem repA_θ (e : X.E) : repA X l (X.θ e) = repE X l e := by
  have : (QuotientGroup.quotientKerEquivOfSurjective X.θ X.surjective_θ).symm (X.θ e) = e := by
    rw [MulEquiv.symm_apply_eq]; rfl
  change QuotientGroup.lift X.C (repE X l) C_le_ker
    ((QuotientGroup.quotientKerEquivOfSurjective X.θ X.surjective_θ).symm (X.θ e)) = _
  rw [this]; rfl

/-- A chosen lift. -/
def lift (a : X.A) : X.E := Function.surjInv X.surjective_θ a

theorem θ_lift (a : X.A) : X.θ (lift a) = a := Function.surjInv_eq _ a

theorem repA_eq (a : X.A) : repA X l a = repE X l (lift a) := by
  rw [← repA_θ, θ_lift]

theorem fixes_of_mem_stab {e : X.E} {y : W X l} (h : X.θ e ∈ stab (repA X l) y) :
    X.Fixes e y.1 := by
  intro c
  have h' : repE X l e⁻¹ y = y := by
    rw [← repA_θ, map_inv]; exact (stab (repA X l) y).inv_mem h
  have := congrArg (fun z : W X l => z.1 c) h'
  simpa [repE_apply] using this

theorem mem_stab_of_fixes {e : X.E} {y : W X l} (h : X.Fixes e y.1) :
    X.θ e ∈ stab (repA X l) y := by
  rw [← Subgroup.inv_mem_iff, mem_stab, ← map_inv, repA_θ]
  exact W.ext' fun c => by rw [repE_apply, inv_inv]; exact h c

/-! ## Smoothness -/

/-- An open subgroup of `X.E` fixing `y` and meeting `C` inside the kernel of `y`. -/
theorem exists_open_fix (y : W X l) :
    ∃ O : Subgroup X.E, IsOpen (O : Set X.E) ∧ (∀ c : X.C, (c : X.E) ∈ O → y.1 c = 0) ∧
      ∀ e ∈ O, X.θ e ∈ stab (repA X l) y := by
  obtain ⟨H, hH, h⟩ := y.2.2
  have hev : ∀ᶠ e in 𝓝 (1 : X.E), ∀ c ∈ (X.C : Set X.E), e * c * e⁻¹ * c⁻¹ ∈ H := by
    refine X.compact_C.eventually_forall_of_forall_eventually fun c _ => ?_
    have : IsOpen {z : X.E × X.E | z.1 * z.2 * z.1⁻¹ * z.2⁻¹ ∈ H} :=
      hH.preimage (by fun_prop)
    exact this.mem_nhds (by simp)
  obtain ⟨O, hO, hsub⟩ := X.basisE _ (Filter.inter_mem hev (hH.mem_nhds H.one_mem))
  refine ⟨O, hO, fun c hc => h c (hsub hc).2, fun e he => mem_stab_of_fixes fun c => ?_⟩
  have := h (X.cj e c * c⁻¹) ((hsub he).1 c c.2)
  rwa [W.map_mul, W.map_inv, add_neg_eq_zero] at this

/-! ## The layer cut out by all characters -/

/-- The common kernel of all continuous characters `C → 𝔽_l`. -/
def layer (X : Ext) (l : ℕ) : Subgroup X.E where
  carrier := {x | ∃ hx : x ∈ X.C, ∀ y : W X l, y.1 ⟨x, hx⟩ = 0}
  one_mem' := ⟨X.C.one_mem, fun y => W.map_one y⟩
  mul_mem' := by
    rintro _ _ ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨X.C.mul_mem ha hb, fun y => (W.map_mul y ⟨_, ha⟩ ⟨_, hb⟩).trans (by simp [ha', hb'])⟩
  inv_mem' := by
    rintro _ ⟨ha, ha'⟩
    exact ⟨X.C.inv_mem ha, fun y => (W.map_inv y ⟨_, ha⟩).trans (by simp [ha'])⟩

theorem mem_layer {c : X.C} : (c : X.E) ∈ layer X l ↔ ∀ y : W X l, y.1 c = 0 :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨c.2, h⟩⟩

theorem comm_mem_layer_iff (e : X.E) (c : X.C) :
    e * c * e⁻¹ * (c : X.E)⁻¹ ∈ layer X l ↔ ∀ y : W X l, y.1 (X.cj e c) = y.1 c := by
  change ((X.cj e c * c⁻¹ : X.C) : X.E) ∈ _ ↔ _
  rw [mem_layer]
  simp only [W.map_mul, W.map_inv, add_neg_eq_zero]

theorem isLayer : (layer X l ≤ X.C ∧ (layer X l).Normal ∧ IsClosed (layer X l : Set X.E)) := by
  refine ⟨fun x hx => hx.1, ⟨?_⟩, ?_⟩
  · rintro x ⟨hx, h⟩ e
    exact ⟨X.θ.normal_ker.conj_mem _ hx e, fun y => h (⟨fun c => y.1 (X.cj e c), isW_translate y e⟩ : W X l)⟩
  · have : (layer X l : Set X.E) =
        X.C.subtype '' (⋂ y : W X l, (W.ker y : Set X.C)) ∩ (X.C : Set X.E) := by
      ext x
      constructor
      · rintro ⟨hx, h⟩; exact ⟨⟨⟨x, hx⟩, Set.mem_iInter.mpr h, rfl⟩, hx⟩
      · rintro ⟨⟨c, hc, rfl⟩, -⟩; exact mem_layer.mpr (Set.mem_iInter.mp hc)
    rw [this]
    refine IsClosed.inter ?_ X.compact_C.isClosed
    have hcl : IsClosed (X.C : Set X.E) := X.compact_C.isClosed
    exact (show IsClosedMap X.C.subtype from hcl.isClosedMap_subtype_val) _
      (isClosed_iInter fun y => Subgroup.isClosed_of_isOpen _ (W.isOpen_ker y))

/-- If `a` acts trivially on all characters, its lift centralizes the layer. -/
theorem exists_lift_centralizing {a : X.A} (h : ∀ y : W X l, repA X l a y = y) :
    ∃ e : X.E, X.θ e = a ∧ ∀ c ∈ X.C, e * c * e⁻¹ * c⁻¹ ∈ layer X l :=
  ⟨lift a, θ_lift _, fun c hc =>
    (comm_mem_layer_iff _ ⟨c, hc⟩).mpr fun y => fixes_of_mem_stab (by rw [θ_lift]; exact h y) _⟩

end

end LayerExclusion.AB
end
