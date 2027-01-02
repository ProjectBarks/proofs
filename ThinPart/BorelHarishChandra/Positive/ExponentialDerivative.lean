/-
Original code: https://github.com/openai/math (commit a2bbc6fd79ca59f967fa6599169d1e688ca75185),
lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Positive/ExponentialDerivative.lean, Apache License 2.0.
Copyright 2026 Brandon Barker (modifications).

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

-- Copied from github.com/openai/math @ a2bbc6fd, lean/OAI/NumberTheory/ArithmeticGroups/Lattices/Positive/ExponentialDerivative.lean
-- (Apache-2.0). Changes: import paths renamed, proofs adapted to Lean v4.36.0 where needed.
-- This file was also given a `module` header and its declarations were made public.

public import ThinPart.BorelHarishChandra.LeftExponentialDerivative
public import ThinPart.BorelHarishChandra.Positive.UnipotentExponentialEquiv

@[expose] public section

set_option linter.all false

set_option linter.all false
set_option linter.style.openClassical false

/-! # Exponential Derivative -/

namespace OAI.NumberTheory.ArithmeticGroups.Lattices

noncomputable section

/-! A global strict derivative formula for the exponential on the
positive derivation subspace. -/

open NormedSpace

variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [FiniteDimensional ℝ L]
  {B : L →L[ℝ] L →L[ℝ] L}

local instance Positive.ExponentialDerivative.Construction.positiveDerivativeEnd_normed : NormedAddCommGroup (L →L[ℝ] L) := inferInstance
local instance Positive.ExponentialDerivative.Construction.positiveDerivativeEnd_space : NormedSpace ℝ (L →L[ℝ] L) := inferInstance
local instance Positive.ExponentialDerivative.Construction.positiveDerivativeEnd_finite : FiniteDimensional ℝ (L →L[ℝ] L) := inferInstance

def KillingSplit.Construction.KillingSplitWeightData.positiveExpDifferential (d : KillingSplit.Construction.KillingSplitWeightData B)
    (X : DerivationSpectralDecomposition.Construction.positiveBracketDerivations B d.regularElement.val) :
    DerivationSpectralDecomposition.Construction.positiveBracketDerivations B d.regularElement.val →L[ℝ] (L →L[ℝ] L) :=
  (Finite.ExponentialDerivative.Construction.finiteExponentialDerivative (Module.finrank ℝ L + 2) X.val).comp
    (DerivationSpectralDecomposition.Construction.positiveBracketDerivations B d.regularElement.val).subtypeL

def KillingSplit.Construction.KillingSplitWeightData.positiveLeftDifferentialAmbient (d : KillingSplit.Construction.KillingSplitWeightData B)
    (X : DerivationSpectralDecomposition.Construction.positiveBracketDerivations B d.regularElement.val) :
    DerivationSpectralDecomposition.Construction.positiveBracketDerivations B d.regularElement.val →L[ℝ] (L →L[ℝ] L) :=
  (LeftExponentialDerivative.Construction.leftExponentialDerivative (Module.finrank ℝ L + 2) X.val).comp
    (DerivationSpectralDecomposition.Construction.positiveBracketDerivations B d.regularElement.val).subtypeL

theorem KillingSplit.Construction.KillingSplitWeightData.positive_exp_hasStrictFDerivAt (d : KillingSplit.Construction.KillingSplitWeightData B)
    (X : DerivationSpectralDecomposition.Construction.positiveBracketDerivations B d.regularElement.val) :
    HasStrictFDerivAt (fun Y : DerivationSpectralDecomposition.Construction.positiveBracketDerivations B d.regularElement.val => exp Y.val)
      (d.positiveExpDifferential X) X := by
  have he : (fun Y : DerivationSpectralDecomposition.Construction.positiveBracketDerivations B d.regularElement.val => exp Y.val) =
      fun Y => Finite.ExponentialDerivative.Construction.finiteExponentialPolynomial (Module.finrank ℝ L + 2) Y.val := by
    funext Y
    exact NilpotentExponentialPolynomial.Construction.exp_eq_finite_sum_of_pow_eq_zero Y.val _ (pow_eq_zero_of_le (by omega)
      (NilpotentExponentialPolynomial.Construction.nilpotent_continuous_operator_pow_finrank Y.val (Positive.DerivationNilpotence.Construction.positiveBracketDerivations_isNilpotent B
        d.regularElement.val (d.le_symmetric d.regularElement.property).1 Y.val Y.property)))
  rw [he]
  exact (Finite.ExponentialDerivative.Construction.hasStrictFDerivAt_finiteExponentialPolynomial _ X.val).comp X
    (DerivationSpectralDecomposition.Construction.positiveBracketDerivations B d.regularElement.val).subtypeL.hasStrictFDerivAt

theorem KillingSplit.Construction.KillingSplitWeightData.positive_left_exp_hasStrictFDerivAt (d : KillingSplit.Construction.KillingSplitWeightData B)
    (X : DerivationSpectralDecomposition.Construction.positiveBracketDerivations B d.regularElement.val) :
    HasStrictFDerivAt
      (fun Y : DerivationSpectralDecomposition.Construction.positiveBracketDerivations B d.regularElement.val => exp (-X.val) * exp Y.val)
      (d.positiveLeftDifferentialAmbient X) X := by
  exact (ContinuousLinearMap.mul ℝ (L →L[ℝ] L) (exp (-X.val))).hasStrictFDerivAt.comp X
    (d.positive_exp_hasStrictFDerivAt X)

end

end OAI.NumberTheory.ArithmeticGroups.Lattices
