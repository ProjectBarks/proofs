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

public import ThinPart.GapTheory.Envelope
public import ThinPart.GapTheory.Reduction

@[expose] public section

set_option linter.all false

/-!
# Enveloping algebras as labels for the reduction
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace GapTheory

open Submodule Module Pointwise

variable {F G A : Type*} [Field F] [Group G] [Ring A] [Algebra F A]

theorem conj_conj (ρ : G →* A) (γ : G) (a : A) : ρ γ⁻¹ * (ρ γ * a * ρ γ⁻¹) * ρ γ = a := by
  simp only [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]

theorem conj_mem_envTop (ρ : G →* A) (γ : G) {a : A} (ha : a ∈ envTop F ρ) :
    ρ γ * a * ρ γ⁻¹ ∈ envTop F ρ := by
  induction ha using span_induction with
  | mem x hx => obtain ⟨g, rfl⟩ := hx; exact subset_span ⟨γ * g * γ⁻¹, by simp⟩
  | zero => simp
  | add _ _ _ _ h1 h2 => rw [mul_add, add_mul]; exact add_mem h1 h2
  | smul r _ _ h1 => rw [mul_smul_comm, smul_mul_assoc]; exact smul_mem _ r h1

variable (F) in
/-- Subspaces of the algebra spanned by `ρ(G)`, ordered by inclusion. -/
def Label (ρ : G →* A) : Type _ := {W : Submodule F A // W ≤ envTop F ρ}

namespace Label

variable {ρ : G →* A}

instance : PartialOrder (Label F ρ) := inferInstanceAs (PartialOrder {W : Submodule F A // _})

/-- The underlying subspace. -/
def val (W : Label F ρ) : Submodule F A := Subtype.val W

theorem le_top' (W : Label F ρ) : W.val ≤ envTop F ρ := Subtype.property W

theorem ext {W W' : Label F ρ} (h : W.val = W'.val) : W = W' := Subtype.ext h

theorem le_iff {W W' : Label F ρ} : W ≤ W' ↔ W.val ≤ W'.val := Iff.rfl

instance : OrderTop (Label F ρ) where
  top := ⟨envTop F ρ, le_rfl⟩
  le_top W := W.le_top'

/-- Conjugation of a subspace. -/
def conjSub (ρ : G →* A) (γ : G) (W : Submodule F A) : Submodule F A :=
  W.comap ((LinearMap.mulRight F (ρ γ)).comp (LinearMap.mulLeft F (ρ γ⁻¹)))

theorem mem_conjSub {γ : G} {W : Submodule F A} {a : A} :
    a ∈ conjSub ρ γ W ↔ ρ γ⁻¹ * a * ρ γ ∈ W := Iff.rfl

instance : MulAction G (Label F ρ) where
  smul γ W := ⟨conjSub ρ γ W.val, fun a ha => by
    have := conj_mem_envTop ρ γ (W.le_top' (mem_conjSub.1 ha))
    have e := conj_conj ρ γ⁻¹ a
    rw [inv_inv] at e
    rwa [e] at this⟩
  one_smul W := ext (Submodule.ext fun a => by
    change ρ (1 : G)⁻¹ * a * ρ 1 ∈ W.val ↔ a ∈ W.val; simp)
  mul_smul γ δ W := ext (Submodule.ext fun a => by
    change ρ (γ * δ)⁻¹ * a * ρ (γ * δ) ∈ W.val ↔ ρ δ⁻¹ * (ρ γ⁻¹ * a * ρ γ) * ρ δ ∈ W.val
    simp [mul_assoc])

theorem mem_smul {γ : G} {W : Label F ρ} {a : A} :
    a ∈ (γ • W).val ↔ ρ γ⁻¹ * a * ρ γ ∈ W.val := Iff.rfl

theorem smul_eq_self_iff {γ : G} {W : Label F ρ} : γ • W = W ↔ γ ∈ envStab ρ W.val := by
  constructor
  · intro h a
    conv_lhs => rw [← h]
    rw [mem_smul, conj_conj]
  · intro h
    refine ext (Submodule.ext fun a => ?_)
    rw [mem_smul]
    have := (envStab ρ W.val).inv_mem h a
    rwa [inv_inv] at this

end Label

open Label

variable [FiniteDimensional F A]

/-- The envelopes attached to a representation, with height any bound for the dimension of the
algebra spanned by `ρ(G)`. -/
noncomputable def envelopes (ρ : G →* A) (J : ℕ) (hJ : finrank F (envTop F ρ) ≤ J) :
    Envelopes G (Label F ρ) where
  env S := ⟨env F ρ S, env_le_envTop⟩
  mono _ _ h := env_mono h
  conj γ S := Label.ext (Submodule.ext fun a => by
    change a ∈ env F ρ _ ↔ ρ γ⁻¹ * a * ρ γ ∈ env F ρ S
    have e := conj_conj ρ γ⁻¹ a
    rw [inv_inv] at e
    conv_lhs => rw [← e]
    exact mem_env_conj_iff γ)
  smul_top γ := Label.ext (le_antisymm (Label.le_top' _) fun a ha => by
    have := conj_mem_envTop ρ γ⁻¹ ha
    rwa [inv_inv] at this)
  rank W := finrank F W.val
  rank_lt a b h := Submodule.finrank_lt_finrank_of_lt h
  height := J
  rank_lt_height W hW :=
    (Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne W.le_top' fun h => hW (Label.ext h))).trans_le hJ

theorem envelopes_env_eq_top {ρ : G →* A} {J : ℕ} {hJ : finrank F (envTop F ρ) ≤ J} {S : Set G} :
    (envelopes ρ J hJ).env S = ⊤ ↔ env F ρ S = envTop F ρ :=
  ⟨fun h => congrArg Label.val h, fun h => Label.ext h⟩

/-- Only countably many envelopes arise from finite sets. -/
theorem Envelopes.countable_proper {Γ Z : Type*} [Group Γ] [Countable Γ] [PartialOrder Z]
    [OrderTop Z] [MulAction Γ Z] (E : Envelopes Γ Z) : {z | E.Proper z}.Countable := by
  refine (Set.countable_range fun S : Finset Γ => E.env S).mono ?_
  rintro z ⟨_, S, hS, _, _, _, rfl⟩
  exact ⟨hS.toFinset, by simp⟩

/-- Properness is invariant under the action. -/
theorem Envelopes.Proper.smul {Γ Z : Type*} [Group Γ] [PartialOrder Z]
    [OrderTop Z] [MulAction Γ Z] {E : Envelopes Γ Z} (γ : Γ) {z : Z} (h : E.Proper z) :
    E.Proper (γ • z) := by
  obtain ⟨hz, S, hS, h1, hinv, ⟨g, hg, hg1⟩, rfl⟩ := h
  refine ⟨fun e => hz (MulAction.injective γ (e.trans (E.smul_top γ).symm)),
    (fun g => γ * g * γ⁻¹) '' S, hS.image _, ⟨1, h1, by simp⟩, ?_, ⟨_, ⟨g, hg, rfl⟩, ?_⟩,
    E.conj γ S⟩
  · rintro _ ⟨g, hg, rfl⟩; exact ⟨g⁻¹, hinv g hg, by simp [mul_assoc]⟩
  · intro e; apply hg1
    calc g = γ⁻¹ * (γ * g * γ⁻¹) * γ := by group
      _ = 1 := by rw [show γ * g * γ⁻¹ = 1 from e]; group

end GapTheory
