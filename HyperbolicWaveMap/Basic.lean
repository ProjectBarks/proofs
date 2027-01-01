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

public import Mathlib
public import HyperbolicWaveMap.Defs
public import TauCeti.Analysis.Normed.Module.Ball.Retraction
public import TauCeti.Analysis.ODE.GlobalSolution
public import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint
public import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
public import TauCeti.Analysis.ODE.Regularity
public import TauCeti.Analysis.Calculus.ContDiff.IntervalExtension
public import TauCeti.Analysis.Calculus.IntervalIntegral.ParametricPrimitive

/-!
# Library imports

The definitions, Mathlib and the modules of the TauCeti library used in the proof: Brouwer's
fixed point theorem, radial retractions, global solutions and regularity of ODEs, cutoff
functions, smooth extensions from an interval and parametric primitives.
-/
