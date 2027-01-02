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

public import SuperApproximation.Return.Global

/-!
# The return trip `AffRetC`

At small primes the coordinates are taken on a fixed subgroup of deep elements; at large
primes on the subgroup of `LeviAt`.
-/

@[expose] public section

set_option linter.all false

namespace ProductTheory.Ret.Loc

open Finset
open Shared (moduli AffModel AffLink radOf KFam LeviAt mem_moduli_of_dvd)
open Calculus.Ad (smallP mem_smallP smallP_spec factorization_prod_pow prod_mem_moduli)
open ModelSetup.PO (kO oInt)

variable {q₀ d r N : ℕ} {Ω : Finset (GL (Fin d) ℚ)} {M : AffModel q₀ d Ω} {L : AffLink M}

theorem redFam_of_orig {K : ℕ → Subgroup (SuperApproximation.gen Ω)} (M : AffModel q₀ d Ω)
    (hO : Shared.OrigFam q₀ K) : Shared.RedFam (rho M) K := fun q hq g =>
  (hO q hq g).trans ((ModelSetup.mem_kfam (SuperApproximation.gen Ω).subtype (oInt M.toModel) hq g).symm.trans
    (ModelSetup.redFam_kfam _ _ q hq g))

/-- The properties of the subgroup used at the prime `p`. -/
def PSpec (C : RCoord q₀ (radOf Ω L.π) N L.φ) (κ cs B : ℕ) (Gs : Subgroup (SuperApproximation.gen Ω))
    (p : ℕ) (P : Subgroup (SuperApproximation.gen Ω)) : Prop :=
  P.FiniteIndex ∧ P.Normal ∧ P.relIndex (M.ker p) ≤ B ∧
    ∀ m, 1 ≤ m → ∀ g ∈ Gs, g ∈ P → g ∈ M.kH (p ^ (m + κ)) →
      ∃ z : Fin N → ℕ, ∀ z', Cong (p ^ (m + cs.factorization p)) z z' → CoordAt C (p ^ m) g z'

theorem nonempty_gsys (C : RCoord q₀ (radOf Ω L.π) N L.φ) (hn : NilLie (radOf Ω L.π) r)
    (hR : RootC) : Nonempty (GSys C) := by
  obtain ⟨c, hc⟩ := (maps L C).bnd.unif.get
  obtain ⟨p₁, hp₁⟩ := (maps L C).bnd.large
  obtain ⟨p₂, hp₂⟩ := hR q₀ d
  obtain ⟨B, hB⟩ := L.levi
  let p₀ := p₁ + p₂ + M.c + d + 2
  let κ := smK c
  let cs := ∏ p ∈ smallP q₀ p₀, p ^ κ
  have hcs : cs ∈ moduli q₀ := prod_mem_moduli _ _ smallP_spec
  have hO := ModelSetup.fam_kfam (SuperApproximation.gen Ω).subtype (oInt M.toModel)
  let Gs := kO M.toModel cs ⊓ M.kA cs
  have := hO.fin cs hcs
  have := hO.normal cs hcs
  have := M.famA.fin cs hcs
  have := M.famA.normal cs hcs
  have hP : ∀ p, ∃ P, p.Prime → ¬ p ∣ q₀ → PSpec C κ cs (B + 1) Gs p P := by
    intro p
    by_cases hp : p.Prime ∧ ¬ p ∣ q₀
    swap
    · exact ⟨⊤, fun h h' => absurd ⟨h, h'⟩ hp⟩
    obtain ⟨hp, hq⟩ := hp
    have := Fact.mk hp
    by_cases hs : p ≤ p₀
    · have hm : p ∈ smallP q₀ p₀ := mem_smallP.2 ⟨hs, hp, hq⟩
      have hd : p ^ κ ∣ cs := dvd_prod_of_mem (fun p => p ^ κ) hm
      have hf : cs.factorization p = κ :=
        factorization_prod_pow (fun _ => κ) (fun s hs => (smallP_spec s hs).1) hm
      refine ⟨⊤, fun _ _ => ⟨inferInstance, inferInstance, ?_, fun m hm g hg _ hH => ?_⟩⟩
      · rw [Subgroup.relIndex_top_left]; omega
      · rw [hf]
        exact locAt_small hn hq (hc p) m hm g ⟨hO.anti cs hcs _ hd hg.1,
          M.famA.anti cs hcs _ hd hg.2⟩ hH
    · have hnc : ¬ p ∣ M.c := fun h => hs (by have := Nat.le_of_dvd M.c_mem.1 h; omega)
      obtain ⟨P, h1, h2, -, h3, -, -, h4⟩ := hB p hp hq hnc
      refine ⟨P, fun _ _ => ⟨h2, h1, by omega, fun m hm g _ hg hH => ?_⟩⟩
      obtain ⟨z, hz⟩ := locAt_large hn hq (hp₁ p (by omega)) (hp₂ p hp hq (by omega)) (by omega)
        (by omega) h4 m hm g hg (Shared.AffModel.KH.mono hq hH (by omega))
      exact ⟨z, fun z' hz' => hz z' fun i => (hz' i).of_dvd (pow_dvd_pow p (by omega))⟩
  choose P hP using hP
  exact ⟨⟨κ, cs, hcs.1, Gs, inferInstance, inferInstance, P, B + 1, by omega,
    fun p hp hq => (hP p hp hq).1, fun p hp hq => (hP p hp hq).2.1,
    fun p hp hq => (hP p hp hq).2.2.1, fun p hp hq => (hP p hp hq).2.2.2⟩⟩

/-- The return trip from its two independent pieces. -/
theorem affRet_of (hR : RootC) (hV : VecFillC) : Shared.AffRetC := by
  intro q₀ d Ω M L ⟨K, N, δ, hO, hK, hδ, hM⟩ hG
  obtain ⟨c₀, hc₀, hfill⟩ := hV q₀ d Ω M
  obtain ⟨r, -, hn⟩ := nilLie_rad L
  obtain ⟨L0, hL0⟩ := nonempty_layC_of (W := lcs (radOf Ω L.π) 0) (W' := lcs (radOf Ω L.π) 1)
    L.φ L.surj L.ker (hn.lcs_succ_le 0)
  obtain ⟨S, hS⟩ := exists_nilSys hn q₀ L0
  obtain ⟨C⟩ := nonempty_rcoord hn q₀ (finrank_le_totRank S) L.φ
  obtain ⟨T⟩ := nonempty_gsys C hn hR
  refine Shared.superApprox_of_kgrowth M.valid hK Shared.one_mem_moduli
    (fun q hq g hg => (hO q hq g).1 (by rwa [mul_one] at hg)) hδ hM ?_
  exact kgrowth_of_parts M.famA hK T.κ r S.D S.s_pos T.B_pos
    (fun q hq _ hr _ he _ hY => T.part S (hS.trans hL0) rfl hK (redFam_of_orig M hO) hc₀ hfill
      (mem_moduli_of_dvd hq hr) he hY) hG

end ProductTheory.Ret.Loc
