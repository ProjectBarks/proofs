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

public import TernaryKernel.Core.Pre
public import TernaryKernel.Central.Pull
public import TernaryKernel.Central.SplitPl
public import TernaryKernel.Central.Spec

/-!
# No central quotient of the congruence kernel

The restriction of a central extension to `H = SL₁(D)` splits at almost every place. At
those places it then splits over `G_v`, and the local splittings glue.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace CoreLib.NC

open TernaryKernel
open OrbitLib (finite_dvd)
open Classical

theorem false_of_pq (hU : SU3Split) {Z : Setup} {X : Completion Z} {q : ℕ} (P : PQ X q)
    (hO : OrderApi Z) (hA : X.Api) (hL : LocSimple Z) (hS : SemiAb Z) : False := by
  have := P.nz
  obtain ⟨B₁, h₁⟩ := exists_hsplit P
  obtain ⟨B₂, h₂⟩ := hU Z q P.prime
  let B : Finset Place := B₁ ∪ B₂ ∪ (finite_dvd P.lev_ne).toFinset ∪ hO.finite_bad.toFinset
  let D : Ctx P := ⟨hA, hL, B, fun v hv => by
    simp only [B, Finset.mem_union, Set.Finite.mem_toFinset]
    exact Or.inl (Or.inr hv)⟩
  obtain ⟨L⟩ := D.nonempty_lsec fun v hv => by
    have hv' : ((v ∉ B₁ ∧ v ∉ B₂) ∧ ¬ v.prime ∣ P.lev) ∧ ¬ ¬ Z.GoodPl v := by
      simpa only [D, B, Finset.mem_union, not_or, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        using hv
    have hg : Z.GoodPl v := not_not.1 hv'.2
    obtain ⟨τ, hτ, hτ'⟩ := h₁ v hv'.1.1.1
    by_cases hs : Z.Spl v
    · obtain ⟨M⟩ := hO.model v ⟨hg, hs⟩
      exact CoreLib.G.exists_split_pl hg M P.cov (X.incl v) (incl_inj v) hτ
        (fun g => D.exists_σ hv) hτ'
    · exact h₂ v hv'.1.1.2 hg hs _ _ P.cov (X.incl v) (incl_inj v) P.σ τ P.inj_σ hτ
        (fun g => D.exists_σ hv) hτ'
  exact L.false hS

theorem noCentral_of (hU : SU3Split) : Contract.NoCentral := fun _ hB hL _ hS X N hN hc => by
  by_contra hne
  have hA := (hB.2.2.2 X).2
  obtain ⟨q, ⟨P⟩⟩ := exists_pq hA hN hc hne
  exact false_of_pq hU P hB.1 hA hL hS

end CoreLib.NC
