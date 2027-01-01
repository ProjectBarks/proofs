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

public import DegreeSixKernel.Imports
public import DegreeSixKernel.LatticeDecay.Ei.Good
public import DegreeSixKernel.LatticeDecay.Ei.Open
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Strong approximation in SL₁(A). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.deprecated false

namespace LatticeDecay.Ei

open KernelCore KernelCore.Ap DegreeSixKernel Module NumberField LatticeDecay.Ei.BN
open scoped Quaternion

noncomputable section
section Red
open Sys
variable {ι Γ : Type} [Group Γ] {G : ι → Type} [∀ v, Group (G v)] {X : Sys ι Γ G}

/-- A factor without proper open finite-index subgroups lies in the closure. -/
theorem mem_Z_of_good' [DecidableEq ι] (hK : X.CompactK) {V : Finset ι} (hO : X.OpenAt V)
    (hF : X.FinAt V) (B : Finset ι)
    (hB : ∀ v ∉ B, ∀ H : Subgroup (G v), H.FiniteIndex → (∃ n, X.K v n ≤ H) → H = ⊤)
    (x : ∀ v, G v) (hx : ∀ v ∈ B, x v = 1) : x ∈ X.Z V := by
  have key : ∀ W : Finset ι, (fun v => if v ∈ W then x v else 1) ∈ X.Z V := by
    intro W
    induction W using Finset.induction_on with
    | empty => exact one_mem (X.Z V)
    | insert v W hvW ih =>
      have hv : Pi.mulSingle v (x v) ∈ X.Z V := by
        by_cases hvB : v ∈ B
        · rw [hx v hvB, Pi.mulSingle_one]; exact one_mem _
        · obtain ⟨A, hA⟩ := id hO
          have := hB v hvB _ (finiteIndex_Z hK hO hF (MonoidHom.mulSingle G v)) ⟨A, fun g hg ↦
            hA _ fun w _ ↦ by
              change (Pi.mulSingle v g : ∀ v, G v) w ∈ _
              by_cases hw : w = v
              · subst hw; simpa using hg
              · simp [hw]⟩
          have hm : x v ∈ (X.Z V).comap (MonoidHom.mulSingle G v) := this ▸ Subgroup.mem_top _
          exact hm
      convert mul_mem hv ih using 1
      funext w
      by_cases hw : w = v
      · subst hw; simp [hvW]
      · simp [hw]
  intro n
  obtain ⟨r, hr, h⟩ := key V n
  exact ⟨r, hr, fun v hv => by simpa [hv] using h v hv⟩

/-- **Strong approximation** from openness, finiteness, weak approximation on `B` and the
absence of finite-index subgroups outside `B`. -/
theorem strong_of' (hK : X.CompactK) (hOF : ∀ V, ∃ W, V ⊆ W ∧ X.OpenAt W ∧ X.FinAt W)
    (B : Finset ι) (hB : ∀ v ∉ B, ∀ H : Subgroup (G v), H.FiniteIndex → (∃ n, X.K v n ≤ H) → H = ⊤)
    (hW : ∀ (g : ∀ v, G v) (n : ℕ), ∃ a : Γ, X.Close B n g a) : X.Strong := by
  classical
  intro T g n
  let y : ∀ v, G v := fun v => if v ∈ T then g v else 1
  obtain ⟨a, ha⟩ := hW y n
  obtain ⟨V, hV, hO, hF⟩ := hOF (T ∪ B ∪ (X.ae a).toFinset)
  have haV : a ∈ X.ΓV V := fun v hv => by
    by_contra h
    exact hv (hV (Finset.mem_union_right _ ((X.ae a).mem_toFinset.2 h)))
  let z : ∀ v, G v := fun v => if v ∈ B then 1 else (X.f v a)⁻¹ * y v
  have hz : z ∈ X.Z V := mem_Z_of_good' hK hO hF B hB z fun v hv => ite_eq_left hv
  obtain ⟨b, hb, hbz⟩ := hz n
  have hall : ∀ v ∈ V, (y v)⁻¹ * X.f v (a * b) ∈ X.K v n := fun v hv => by
    have h := hbz v hv
    rw [map_mul]
    by_cases hvB : v ∈ B
    · simp only [z, hvB, ite_true, inv_one, one_mul] at h
      simpa [mul_assoc] using mul_mem (ha v hvB) h
    · simpa [z, hvB, mul_assoc] using h
  refine ⟨a * b, fun v hv => ?_, fun v hv => ?_⟩
  · simpa [y, hv] using hall v (hV (by simp [hv]))
  · by_cases hvV : v ∈ V
    · simpa [y, hv] using X.anti v (Nat.zero_le n) (hall v hvV)
    · exact (X.mem_ΓV.1 (mul_mem haV hb)) v hvV

end Red

namespace Cen
variable {Z : Setup} {I : Invol Z} (E : Cen I)

/-- At a place where `A` splits, an open subgroup of finite index is everything. -/
theorem eq_top_of_split {v : Place}
    (hs : ∀ u : Pl E.F, Abv (modV {v}) u → Nonempty (E.A →ₐ[E.F] M3 (u.adicCompletion E.F)))
    (H : Subgroup E.SL) (hH : H.FiniteIndex) (hO : ∃ n, E.sys.K v n ≤ H) : H = ⊤ := by
  obtain ⟨n, hn⟩ := hO
  let S : AM.Md := ⟨{v}, Finset.singleton_nonempty v⟩
  obtain ⟨b, hb⟩ := E.exists_da_of_co S
  refine eq_top_iff.2 fun x _ ↦ ?_
  obtain ⟨c, hc⟩ := exists_bd_end (F := E.F) S.hm (LinearMap.mulLeft E.F (E.av x)⁻¹)
  obtain ⟨g, hg, hgx⟩ := exists_near_co S.hm S.ex hs E.avH
    (fun a ha ↦ ⟨E.mkS a ha, E.av_mkS a ha⟩) N_av H x (n + b + c)
  have h1 := hb n _ (shift_end S.hm _ hc hgx) v (Finset.mem_singleton_self v)
  have h2 : x⁻¹ * g ∈ H := hn ((E.mem_K).2 (by
    change GD v _ (E.ι ((E.av x)⁻¹ * (E.av g - E.av x))) at h1
    rwa [_root_.mul_sub, inv_mul_cancel₀ (av_ne x), ← av_inv, ← av_mul] at h1))
  simpa using mul_mem hg (inv_mem h2)

/-- **Strong approximation** in `SL₁(A)`. -/
theorem strong : E.sys.Strong := by
  obtain ⟨m, hm, -, hs⟩ := exists_splOff (F := E.F) (A := E.A) one_ne_zero
  refine strong_of' E.compactK (fun V ↦ ?_) (abvSet ℚ m) (fun v hv ↦ E.eq_top_of_split
    fun u hu ↦ hs u fun h ↦ hv ((mem_abvSet hm).2 ?_)) (E.weak _)
  · obtain ⟨W, h, hO, hF⟩ := E.exists_openG V
    exact ⟨W, h, Sys.openAt_of E.weak hO, Sys.finAt_of (fun x ↦ (E.weak W x 0).imp
      fun a ha ↦ ⟨trivial, ha⟩) hF⟩
  · have h1 : u.under (𝓞 ℚ) ∈ ({v} : Finset Place) :=
      AM.abv_modV.1 ((abv_under (K := ℚ) u).2 hu)
    rw [← Finset.mem_singleton.1 h1]
    exact (abv_under u).2 h

end Cen

end

end LatticeDecay.Ei
end
