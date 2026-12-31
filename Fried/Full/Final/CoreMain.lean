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

public import Fried.Full.Final.Core
public import Fried.Full.Assemble.Closed

/-! Theorem 7.1. -/

@[expose] public section


namespace Fried.Full.Final

/-- Theorem 7.1: a datum solving (1) at `mu lam` for every bi-Perron `lam`. -/
theorem core : Contract.Core := core_of_integral Assemble.integral_closed

end Fried.Full.Final
