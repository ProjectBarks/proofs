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

public import QuaternionKernel.Contracts
public import QuaternionKernel.Sieve.Box

/-!
# Lemma 8: Brun's sieve for ideals of a number field
-/

@[expose] public section

namespace QuaternionKernel.Sieve

/-- **Lemma 8** for every number field, in abstract form and on boxes. -/
theorem sieve : QuaternionKernel.Contract.Sieve := fun k _ _ => ⟨prime_sieve k, box_residue_sieve k⟩

end QuaternionKernel.Sieve
