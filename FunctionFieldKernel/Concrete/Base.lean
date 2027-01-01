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

public import FunctionFieldKernel.Inputs.Defs
public import FunctionFieldKernel.Local.Global

/-!
# Basic facts about places and congruence subgroups in `KernelCore`
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Concrete

open KernelCore IsDedekindDomain
open scoped Topology

noncomputable section

section Places

variable {k : Type} [Field k] [FFld k]

/-- Residue fields are finite. -/
scoped instance finiteQuot (v : Place k) : Finite (OInt k ⧸ v.asIdeal) :=
  Ring.HasFiniteQuotients.finiteQuotient v.ne_bot

theorem q_eq (v : Place k) : LocalGroup.q (Kv v) = resCard v := by
  rw [LocalGroup.q_adic, resCard, Ideal.absNorm_apply, Submodule.cardQuot_apply]

theorem oddRes (v : Place k) : OddRes v := fun h => by
  have h2 : IsUnit (2 : Polynomial (Fq k)) := by
    simpa [map_ofNat] using (Polynomial.isUnit_C (x := (2 : Fq k))).2
      (Ring.two_ne_zero (FFld.odd (k := k))).isUnit
  exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h
    (by simpa [map_ofNat] using h2.map (algebraMap (Polynomial (Fq k)) (OInt k))))

theorem rc_ne (v : Place k) : LocalGroup.rc (Kv v) ≠ 2 := (LocalGroup.rc_ne_two_iff v).2 (oddRes v)

theorem expo_ne_zero (v : Place k) {I : Ideal (OInt k)} (hI : I ≠ ⊥) :
    expo v I ≠ 0 ↔ v.asIdeal ∣ I := by
  rw [expo, ← Ideal.count_associates_factors_eq hI v.isPrime v.ne_bot]
  exact Associates.count_ne_zero_iff_dvd hI v.irreducible

end Places

variable {Z : Setup}

theorem inK_anti {v : Place Z.k} {m n : ℕ} (h : m ≤ n) {g : Z.Gv v} (hg : Z.InK v n g) :
    Z.InK v m g := Submodule.smul_mono_left (Ideal.pow_le_pow_right h) hg

/-- `K_v(n)`. -/
def Kloc (hC : CongApi Z) (v : Place Z.k) (n : ℕ) : Subgroup (Z.Gv v) := (hC.subgroup v n).choose

variable {hC : CongApi Z}

theorem mem_Kloc {v : Place Z.k} {n : ℕ} {g : Z.Gv v} : g ∈ Kloc hC v n ↔ Z.InK v n g :=
  (hC.subgroup v n).choose_spec.1 g

variable (hC) (X : Completion Z)

/-- `K(l)`. -/
def Kl (l : Z.Lev) : Subgroup X.A := ⨅ v : Z.Out, (Kloc hC v.1 (expo v.1 l.1)).comap (X.comp v)

/-- `K`. -/
def K0 (X : Completion Z) : Subgroup X.A := ⨅ v : Z.Out, (Kloc hC v.1 0).comap (X.comp v)

variable {hC X}

theorem mem_Kl {l : Z.Lev} {x : X.A} : x ∈ Kl hC X l ↔ x ∈ X.Km l :=
  Subgroup.mem_iInf.trans (forall_congr' fun _ => mem_Kloc)

theorem mem_K0 {x : X.A} : x ∈ K0 hC X ↔ x ∈ X.K0 :=
  Subgroup.mem_iInf.trans (forall_congr' fun _ => mem_Kloc)

theorem isOpen_Kl (l : Z.Lev) : IsOpen (Kl hC X l : Set X.A) :=
  Subgroup.isOpen_of_mem_nhds _ ((X.basisA _).2 ⟨l, fun _ hx => mem_Kl.2 hx⟩)

end

end Concrete
