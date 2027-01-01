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

public import OddDegreeKernel.Defs

/-!
# Prelude

An adjustment that keeps the meaning of the definitions of `Challenge.lean` in the presence
of the Tau Ceti library.
-/

@[expose] public section

/-- Keeps the `ℚ`-algebra structure of `ℚ_v` used in the statement of the main theorem. -/
noncomputable instance (priority := high) Inputs.algKvPre (v : OddDegreeKernel.Place) :
    Algebra ℚ (OddDegreeKernel.Kv v) :=
  IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (NumberField.RingOfIntegers ℚ) ℚ v
