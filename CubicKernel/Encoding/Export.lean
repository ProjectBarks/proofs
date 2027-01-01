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

public import CubicKernel.Base
public import CubicKernel.Encoding.Dens

@[expose] public section

/-! # Encoding the bad members of a family by pairs of ternary forms -/

namespace CubicKernel.Arith

open CubicKernel.Core CubicKernel.Core.BB

/-- The encoding modulo `N rad(N)`. -/
noncomputable def En.encoding {R : Req} (F : Fam R) : Encoding F (2 ^ 32) (1 / 2) where
  q := En.qq F
  q_pos := En.qq_ne F
  cond := En.Cond F
  inv g _ _ h := En.Cond.inv F g h
  density _ _ hA hB := En.dens_le F hA hB
  cover _ _ _ hF hM hD := by
    obtain ⟨E⟩ := CubicKernel.Forms.nonempty_enc hM hD
    exact ⟨E.A, E.B, ⟨⟨E.A_symm, E.det_A⟩, ⟨E.B_symm, E.det_B⟩, E.pencil,
      fun v hA hB => by_contra fun hv => E.no_common_zero F.fits.1 hv hA hB,
      fun v hA hB => by_contra fun hv => E.no_common_dual_zero F.fits.1 hv hA hB⟩,
      En.cond_enc F hF E⟩

theorem encode : CubicKernel.Core.BB.Encode :=
  ⟨2 ^ 32, 1 / 2, by norm_num, by norm_num, fun _ F => ⟨En.encoding F⟩⟩

end CubicKernel.Arith
