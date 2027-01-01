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

public import FunctionFieldKernel.Defs.Setting

/-!
# From the internal setting to the statement
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace KernelCore.Bridge

noncomputable section

variable {F : Type} [Field F] [Finite F] [GoodF F]

/-- The internal form of an algebra of the statement. -/
def alg (Q : FunctionFieldKernel.Alg F) : Alg := { k := RatFunc F, a := Q.a, b := Q.b, aniso := Q.aniso }

theorem isOrder_iff {a b : RatFunc F} {O : Submodule (Polynomial F) (Quat a b)} :
    IsOrder (k := RatFunc F) O ↔ FunctionFieldKernel.IsOrder O :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2, h.3, h.4⟩⟩

theorem isMaxOrder_iff {a b : RatFunc F} {O : Submodule (Polynomial F) (Quat a b)} :
    IsMaxOrder (k := RatFunc F) O ↔ FunctionFieldKernel.IsMaxOrder O :=
  ⟨fun h => ⟨isOrder_iff.1 h.1, fun _ h' => h.2 (isOrder_iff.2 h')⟩,
    fun h => ⟨isOrder_iff.2 h.1, fun _ h' => h.2 (isOrder_iff.1 h')⟩⟩

/-- The internal form of a setup of the statement. -/
def setup (Z : FunctionFieldKernel.Setup F) : Setup :=
  { alg Z.toAlg with O := Z.O, maxO := isMaxOrder_iff.2 Z.maxO, S := Z.S }

/-- The form in the statement of an internal setup over `F(T)`. -/
def unsetup {a b : RatFunc F} (h : Aniso a b) (O : Submodule (Polynomial F) (Quat a b))
    (hO : IsMaxOrder (k := RatFunc F) O) (S : Finset (FunctionFieldKernel.Place F)) :
    FunctionFieldKernel.Setup F :=
  { a := a, b := b, aniso := h, O := O, maxO := isMaxOrder_iff.1 hO, S := S }

/-- The internal form of a completion. -/
def comp {Z : FunctionFieldKernel.Setup F} (X : FunctionFieldKernel.Completion Z) : Completion (setup Z) where
  A := X.A
  grpA := X.grpA
  topA := X.topA
  isTopA := X.isTopA
  comp := X.comp
  incl := X.incl
  comp_incl := X.comp_incl
  comp_incl_ne := X.comp_incl_ne
  ext := X.ext
  range := X.range
  basisA := X.basisA
  E := X.E
  grpE := X.grpE
  topE := X.topE
  isTopE := X.isTopE
  t2E := X.t2E
  θ := X.θ
  continuous_θ := X.continuous_θ
  isOpenMap_θ := X.isOpenMap_θ
  surjective_θ := X.surjective_θ
  ι := X.ι
  θ_ι := X.θ_ι
  dense_ι := X.dense_ι
  compact := X.compact
  basisE := X.basisE
  universal := X.universal

/-- The form in the statement of a completion. -/
def uncomp {Z : FunctionFieldKernel.Setup F} (X : Completion (setup Z)) : FunctionFieldKernel.Completion Z where
  A := X.A
  grpA := X.grpA
  topA := X.topA
  isTopA := X.isTopA
  comp := X.comp
  incl := X.incl
  comp_incl := X.comp_incl
  comp_incl_ne := X.comp_incl_ne
  ext := X.ext
  range := X.range
  basisA := X.basisA
  E := X.E
  grpE := X.grpE
  topE := X.topE
  isTopE := X.isTopE
  t2E := X.t2E
  θ := X.θ
  continuous_θ := X.continuous_θ
  isOpenMap_θ := X.isOpenMap_θ
  surjective_θ := X.surjective_θ
  ι := X.ι
  θ_ι := X.θ_ι
  dense_ι := X.dense_ι
  compact := X.compact
  basisE := X.basisE
  universal := X.universal

theorem cspPrincipal {Z : FunctionFieldKernel.Setup F} (h : (setup Z).CSP) : Z.CSPPrincipal := by
  intro H hH
  obtain ⟨⟨I, hI, hS⟩, hl⟩ := h H hH
  obtain ⟨c, rfl⟩ : ∃ c, I = Ideal.span {c} :=
    ⟨_, (Ideal.span_singleton_generator (I : Ideal (Polynomial F))).symm⟩
  exact ⟨c, fun e => hI (by subst e; exact Ideal.span_singleton_eq_bot.2 rfl), fun v hv hc => hS v hv ((Ideal.span_singleton_le_iff_mem _).2 hc), hl⟩

theorem holds (h : Conclusion) : FunctionFieldKernel.Holds F := fun Z hZ =>
  ⟨fun X => (h (setup Z) hZ).1 (comp X), cspPrincipal (h (setup Z) hZ).2⟩

theorem exists_place (P : Polynomial F) (hP : Irreducible P) :
    ∃ v : FunctionFieldKernel.Place F, v.asIdeal = Ideal.span {P} :=
  ⟨⟨Ideal.span {P}, (Ideal.span_singleton_prime hP.ne_zero).2 hP.prime,
    by simpa using hP.ne_zero⟩, rfl⟩

theorem inst (h : Instances) (n : ℕ) (hn : n = 1 ∨ n = 2) :
    ∃ Z : FunctionFieldKernel.Setup F, Z.InScope Z.S ∧ Z.S.card = n := by
  obtain ⟨a, b, ha, O, hO, S, hc, hS⟩ := h (RatFunc F) n hn
  exact ⟨unsetup ha O hO S, hS, hc⟩

theorem witnessAt (h : Witness) : FunctionFieldKernel.WitnessAt F where
  present := h.1.1 (RatFunc F)
  order Q := (h.1.2 (alg Q)).imp fun _ hO => isMaxOrder_iff.1 hO
  place P _ hP := exists_place P hP
  exists_completion Z hZ := (h.2.1 (setup Z) hZ).map uncomp
  unique Z _ X Y := h.2.2.1 (setup Z) (comp X) (comp Y)
  proper Z hZ := h.2.2.2.1 (setup Z) hZ
  infinite Z hZ := h.2.2.2.2.1 (setup Z) hZ
  one := inst h.2.2.2.2.2 1 (Or.inl rfl)
  two := inst h.2.2.2.2.2 2 (Or.inr rfl)

theorem conclusion (h : Conclusion) (w : Witness) : FunctionFieldKernel.Conclusion :=
  fun _ _ hp => ⟨0, fun F _ _ hc _ h4 =>
    have : GoodF F := ⟨hc ▸ hp, h4⟩
    ⟨holds h, witnessAt w⟩⟩

theorem fieldsExist : FunctionFieldKernel.FieldsExist := by
  intro p hp _ Q₀
  have : Fact p.Prime := ⟨hp⟩
  let n := 2 * (Q₀ + 1)
  have hn : n ≠ 0 := by omega
  have hc := GaloisField.card p n hn
  refine ⟨GaloisField p n, inferInstance, inferInstance, ringChar.eq _ p, ?_, ?_⟩
  · rw [hc]
    exact lt_of_lt_of_le (Nat.lt_pow_self hp.one_lt) (Nat.pow_le_pow_right hp.pos (by omega))
  · rw [hc, show n = 2 * (Q₀ + 1) from rfl, pow_mul']
    have : p ^ (Q₀ + 1) % 2 = 1 := Nat.odd_iff.1 ((hp.odd_of_ne_two ‹_›).pow)
    generalize p ^ (Q₀ + 1) = m at this ⊢
    rw [Nat.pow_mod]
    have : m % 4 = 1 ∨ m % 4 = 3 := by omega
    rcases this with e | e <;> rw [e]

end

end KernelCore.Bridge
