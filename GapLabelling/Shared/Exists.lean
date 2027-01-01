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

public import GapLabelling.Shared.Group
public import GapLabelling.Shared.Swap
public import GapLabelling.Sobolev.Ladder

@[expose] public section

section
namespace GapLabelling.Shared

theorem cobExists : CobExists := cobExists_of ⟨GapLabelling.Sobolev.ladderExist, swapExist⟩

end GapLabelling.Shared
end
