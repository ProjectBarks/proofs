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

public import QuaternionKernel.Inputs.Defs
public import QuaternionKernel.Final.Main

/-!
# Assembly of the proof from Lemmas 3 and 6
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace Inputs.Asm

open NumberField QuaternionKernel QuaternionKernel.Detect QuaternionKernel.Final

noncomputable section

open Classical in
/-- Lemma 6 from centrality. -/
theorem movingSet {Z : Setup} (hC : CentralOfZ Z) (B : Fixed Z) : MovingSet B := by
  intro X N hN hnc Mov hMov m hm V₀
  have hS : ∀ v, v ∉ B.T₀ → v ∉ Z.S ∧ ¬ Z.Ram v := fun v hv =>
    ⟨fun h => hv (B.S_sub h), fun h => hv (B.q₀_sub v (B.ram_sub v h)).1⟩
  have hinf : ∀ F : Frob Z.k, (F.places ∩ (Mov \ ((B.T₀ : Set (Place Z.k)) ∪ V₀))).Infinite := by
    intro F hfin
    let W : Set (Place Z.k) := F.places \ (Mov ∪ B.T₀)
    have hadm : Z.Admits F W := ⟨fun _ h => h.1,
      (hfin.union (B.T₀ ∪ V₀).finite_toSet).subset fun v ⟨hv, hn⟩ => by
        by_cases hvV : v ∈ B.T₀ ∪ V₀
        · exact Or.inr hvV
        · rw [Finset.mem_union, not_or] at hvV
          exact Or.inl ⟨hv, (not_not.1 fun h => hn ⟨hv, h⟩ : v ∈ Mov ∪ B.T₀).resolve_right
            hvV.1, fun h => h.elim hvV.1 hvV.2⟩,
      fun v hv => hS v fun h => hv.2 (Or.inr h)⟩
    exact hnc (hC X N hN F W hadm fun v hv =>
      hMov v ⟨fun h => hv.2 (Or.inr h), hv.1.2.1⟩ fun h => hv.2 (Or.inl h))
  obtain ⟨Q, hcard, hQ, hdet⟩ := exists_detecting_set (b := B.basis)
    (fun i => (B.basis_supp i).1) (m := m)
    (fun ε hε => hinf ⟨B.r, B.basis, ε, fun i => (B.basis_supp i).1, hε⟩)
    (by
      have : 0 < (Finset.univ.filter (Triv B.basis)).card :=
        Finset.card_pos.2 ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, triv_empty⟩⟩
      exact (Nat.pow_le_pow_right two_pos hm).trans (Nat.le_mul_of_pos_right _ this))
  refine ⟨Q, ⟨hcard, fun v hv => ?_, fun b hb h1 h2 => ?_⟩, fun v hv =>
    ⟨(hQ v hv).1.1, fun h => (hQ v hv).1.2 (Or.inr h)⟩⟩
  · obtain ⟨⟨_, hn⟩, ε, _, hε⟩ := hQ v hv
    exact ⟨fun h => hn (Or.inl h), hε.2.1⟩
  obtain ⟨I, hI⟩ := B.basis_span b hb
  have h0 : ((∏ i ∈ I, B.basis i : 𝓞 Z.k) : Z.k) ≠ 0 := by
    rw [Ne, RingOfIntegers.coe_eq_zero_iff]
    exact Finset.prod_ne_zero_iff.2 fun i _ => (B.basis_supp i).1
  obtain ⟨v, hv, hns⟩ := hdet I fun h => h.elim
    (fun h => h1 (isSquare_of_mul h0 h hI))
    fun h => h2 (isSquare_of_mul (neg_ne_zero.2 h0) h (by rwa [neg_mul_neg]))
  obtain ⟨-, ε, _, hε⟩ := hQ v hv
  exact ⟨v, hv, fun h => hns (resSq_of_sqAt (chi_prod I B.basis fun i _ => (hε.2.2 i).1).1 hI h)⟩

/-- The facts available for a reduced set. -/
theorem bg (Z : Setup) (hZ : Z.Reduced Z.S) : Bg Z :=
  have hO := parts.algebra.2.2 Z
  have hA := QuaternionKernel.Approx.approx Z hZ hO
  ⟨hZ, hO, (parts.group Z hO).1 hZ hA, parts.loc Z hO, hA, QuaternionKernel.Embed.embed _⟩

/-- Theorem 1 for a reduced set. -/
theorem csp_reduced (Z : Setup) (hZ : Z.Reduced Z.S) (hD : DetectApi Z) : Z.CSP := by
  have P := parts
  have hE := QuaternionKernel.Embed.embed
  have hC := QuaternionKernel.Zeta.zeta
  have hO := P.algebra.2.2 Z
  have hR := (P.algebra.2.1 Z.toAlg).2
  have hG := (bg Z hZ).grp
  have hL := P.loc Z hO
  obtain ⟨δ, hδ⟩ := P.orbits Z hZ hO (hE _)
  obtain ⟨B, rfl, hB⟩ := P.squares Z hZ hR (P.detect Z.k).1 hL.1 δ
  obtain ⟨m, hm, hcl⟩ := P.clean Z (P.sieve Z.k).1 (P.sieve Z.k).2 (P.boxes Z.k) (P.ideals Z.k)
    B hB
  have hH := P.hyperbolic Z.toAlg
  obtain ⟨⟨Tr⟩, hF⟩ := P.trees Z hZ hO
  obtain ⟨W⟩ := (P.criterion Z hZ).1 Tr (P.lattice Z hZ hO hH Tr) (P.kernel Z hZ Tr)
  have hM := P.orbital Z hZ hO hL.1 hH B hδ.2 W
  have hsup := P.mass Z hZ hO hL.1 (P.boxes Z.k) (hC Z.k) hF B hδ.1 hB m hm hcl _ hM
  have hN : ∀ Qv, B.AdmSet m Qv → NoCoverFor (Z := Z) Qv := fun Qv hQ =>
    (P.criterion Z hZ).2 W.μ Qv W.decay (hsup Qv hQ)
  obtain ⟨X⟩ := hG.1
  refine (hG.2.2.1 X).1 (by_contra fun hne => ?_)
  have hT := P.abelian2 P.abelian Z hZ hG hL hD B X m hm hN
  obtain ⟨L⟩ := P.layer Z hZ hG hL hD B X m hm hne hT
  exact P.layer2 Z hZ hG hL B X m hm hN L

/-- Theorem 1 from Lemmas 3 and 6. -/
theorem conclusion (h : ∀ Z : Setup, Bg Z → NoCentral Z ∧ CentralOfZ Z) : Conclusion :=
  fun Z hZ =>
  have hc : Z.CSP := (parts.group Z (parts.algebra.2.2 Z)).2 hZ
    (fun _ _ h0 => QuaternionKernel.Approx.approx _ h0 (parts.algebra.2.2 _)) fun S₀ _ h0 =>
      csp_reduced _ h0 ⟨(h _ (bg _ h0)).1, movingSet (h (Z.withS S₀) (bg _ h0)).2⟩
  ⟨fun X => (QuaternionKernel.Group.C_eq_bot_iff X).2 hc, hc⟩

end

end Inputs.Asm
