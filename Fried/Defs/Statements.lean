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

public import Fried.Defs.Algebra
public import Fried.Defs.Geometry

/-! What it means for a number to be realized as a stretch factor. -/

@[expose] public section


namespace Fried

/-- `x` is the stretch factor of an orientation-preserving pseudo-Anosov homeomorphism, with
orientable invariant foliations, of a closed connected orientable surface of genus at least 2. -/
def Realizes (x : ℝ) : Prop :=
  ∃ (S : Surface) (f : S ≃ₜ S), GenusAtLeastTwo S ∧ PreservesOrientation f ∧
    IsPseudoAnosovOrientable f x

end Fried
