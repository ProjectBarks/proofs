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

public import Fried.Stretch.Tiles
public import Fried.Stretch.Seams
public import Fried.Final.SeamLower

/-! The stretch factor of a pseudo-Anosov map is at most the growth rate of a homotopic
product of shears. -/

@[expose] public section

namespace Fried.Stretch

open Fried.Final

/-- Every half-translation structure carrying a pseudo-Anosov map has a tiling with seams. -/
theorem hasGeoSeams : HasGeoSeams := fun _ F _ _ _ _ => by
  obtain ⟨ι, ⟨T⟩⟩ := nonempty_tiling F
  obtain ⟨E, hE, h⟩ := exists_geoSeams T
  exact ⟨ι, E, hE, T, h⟩

/-- The stretch factor is at most the growth rate. -/
theorem stretchLeGrowth : Contract.StretchLeGrowth := stretchLeGrowth_of_geoSeams hasGeoSeams

end Fried.Stretch
