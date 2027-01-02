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

public import SuperApproximation.Algebraic.Derived
public import SuperApproximation.Algebraic.Descent
public import SuperApproximation.Algebraic.Abelian

/-!
# Super-approximation forces a perfect identity component
-/

@[expose] public section

set_option linter.all false

namespace ModelSetup

open SuperApproximation Shared Expansion MvPolynomial Finset
open scoped commutatorElement

set_option linter.unusedSectionVars false

noncomputable section

variable {q₀ q d : ℕ}

/-- Value of an integer polynomial at a matrix over `ℤ[1/q₀]`. -/
def evS {g : GL (Fin d) ℚ} (hg : g ∈ glS q₀ d) (F : MvPolynomial (Fin d × Fin d) ℤ) : sint q₀ :=
  eval₂ (Int.castRingHom _) (fun ij : Fin d × Fin d => (⟨glMat g ij.1 ij.2, (hg ij.1 ij.2).1⟩ : sint q₀)) F

theorem coe_evS {g : GL (Fin d) ℚ} (hg : g ∈ glS q₀ d) (F : MvPolynomial (Fin d × Fin d) ℤ) :
    (evS hg F : ℚ) = evQ (glMat g) (MvPolynomial.map (Int.castRingHom ℚ) F) := by
  rw [evS, evQ, eval_map]
  refine (hom_eval₂ F _ (sint q₀).subtype _).trans ?_
  rw [RingHom.ext_int ((sint q₀).subtype.comp (Int.castRingHom _)) (Int.castRingHom ℚ)]
  rfl

theorem sintMod_evS (hq : q.Coprime q₀) {g : GL (Fin d) ℚ} (hg : g ∈ glS q₀ d)
    (F : MvPolynomial (Fin d × Fin d) ℤ) :
    sintMod hq (evS hg F) = eval₂ (Int.castRingHom _) (fun ij => red q g ij.1 ij.2) F := by
  rw [evS, hom_eval₂, RingHom.ext_int ((sintMod hq).comp (Int.castRingHom _))
    (Int.castRingHom (ZMod q))]
  rfl

theorem dvd_num_of_sintMod (hq : q.Coprime q₀) {x : sint q₀} (h : sintMod hq x = 0) :
    (q : ℤ) ∣ (x : ℚ).num := by
  have := (ratMod_eq_iff (coprime_den x.2 hq) 0).1 h
  rwa [zero_mul, ZMod.intCast_zmod_eq_zero_iff_dvd] at this

/-- An integer polynomial separating `g` from the commutator subgroup of `Γ`. -/
theorem exists_int_sep {Γ : Subgroup (GL (Fin d) ℚ)} (hΓ : Γ ≤ glS q₀ d) {g : Γ}
    (hg : toBar (g : GL (Fin d) ℚ) ∉ der (bar Γ)) :
    ∃ F : MvPolynomial (Fin d × Fin d) ℤ, (∀ c ∈ commutator Γ, evS (hΓ c.2) F = 0) ∧
      evS (hΓ g.2) F ≠ 0 := by
  obtain ⟨f, hf, hgf⟩ := exists_qsep (X := (⁅Γ, Γ⁆ : Subgroup (GL (Fin d) ℚ))) (fun h => hg (by
    rw [der, bar, ← Subgroup.map_commutator]; exact h))
  obtain ⟨F, c, hc, hF⟩ := exists_int_poly f
  refine ⟨F, fun x hx => Subtype.ext ?_, fun h => ?_⟩
  · rw [coe_evS, hF, map_mul, hf _ (Γ.map_subtype_commutator ▸ ⟨x, hx, rfl⟩), mul_zero]; rfl
  · have := congrArg Subtype.val h
    rw [coe_evS, hF, map_mul] at this
    have e : evQ (glMat (g : GL (Fin d) ℚ)) (C c) = c := eval_C _
    rw [e] at this
    exact mul_ne_zero hc hgf this

/-- A group with connected closure and super-approximation has perfect closure. -/
theorem isPerfect_of_superApprox {Ω : Finset (GL (Fin d) ℚ)} (hV : Valid q₀ Ω)
    (hS : SuperApprox q₀ Ω) (hi : ZariskiIrreducible (zclG (bar (gen Ω)) : Set (GB d))) :
    IsPerfect (zclG (bar (gen Ω)) : Set (GB d)) := by
  classical
  rw [isPerfect_iff_der (zclosed_zclG _)]
  have hΓ := gen_le hV.2.1
  let N : Subgroup (gen Ω) := (der (bar (gen Ω))).comap (toBar.comp (gen Ω).subtype)
  by_cases hN : N.FiniteIndex
  · have e : (N.map (gen Ω).subtype).subgroupOf (gen Ω) = N :=
      Subgroup.comap_map_eq_self_of_injective (gen Ω).subtype_injective N
    have h1 : zclG (bar (N.map (gen Ω).subtype)) ≤ der (bar (gen Ω)) := by
      refine zclG_le (zclosed_der _) ?_
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact hx
    rw [zclG_eq_of_finiteIndex (Subgroup.map_subtype_le N) (by rw [e]; exact hN) hi] at h1
    exact h1.trans (zcl_mono (Subgroup.commutator_mono (le_zclG _) (le_zclG _)))
  exfalso
  have hinf : Infinite (gen Ω ⧸ N) := by
    rw [← not_finite_iff_infinite]
    exact fun h => hN Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨c, hc, hE⟩ := (superApprox_iff hV.2.1).1 hS
  obtain ⟨M, hM⟩ := exists_abelian_bound #Ω hc
  let r : Fin M → gen Ω := fun i => (Infinite.natEmbedding (gen Ω ⧸ N) i).out
  have hr : ∀ i j, i ≠ j → toBar (((r i)⁻¹ * r j : gen Ω) : GL (Fin d) ℚ) ∉ der (bar (gen Ω)) :=
    fun i j hij h => hij (Fin.ext ((Infinite.natEmbedding (gen Ω ⧸ N)).injective (by
      rw [← QuotientGroup.out_eq' (Infinite.natEmbedding (gen Ω ⧸ N) i),
        ← QuotientGroup.out_eq' (Infinite.natEmbedding (gen Ω ⧸ N) j)]
      exact QuotientGroup.eq.2 h)))
  have hsep : ∀ ij : Fin M × Fin M, ∃ F : MvPolynomial (Fin d × Fin d) ℤ, ij.1 ≠ ij.2 →
      (∀ x ∈ commutator (gen Ω), evS (hΓ x.2) F = 0) ∧ evS (hΓ ((r ij.1)⁻¹ * r ij.2).2) F ≠ 0 := by
    rintro ⟨i, j⟩
    by_cases h : i = j
    · exact ⟨0, fun h' => absurd h h'⟩
    · obtain ⟨F, hF⟩ := exists_int_sep hΓ (hr i j h)
      exact ⟨F, fun _ => hF⟩
  choose F hF using hsep
  let v : Fin M × Fin M → ℤ := fun ij => (evS (hΓ ((r ij.1)⁻¹ * r ij.2).2) (F ij) : ℚ).num
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (q₀ + univ.sup (fun ij => (v ij).natAbs) + 1)
  have hq : p.Coprime q₀ := (Nat.Prime.coprime_iff_not_dvd hpp).2 fun h => by
    have := Nat.le_of_dvd hV.1 h; omega
  have : NeZero p := ⟨hpp.ne_zero⟩
  let s : Fin #Ω → Q hV.2.1 hq := fun i => proj hV.2.1 hq
    ⟨(Ω.equivFin.symm i).1, Subgroup.subset_closure (Ω.equivFin.symm i).2⟩
  have hs : univ.image s = qgens hV.2.1 hq := by
    ext x
    simp only [qgens, mem_image, mem_univ, true_and, mem_gens]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, rfl⟩; exact ⟨_, (Ω.equivFin.symm i).2, rfl⟩
    · rintro ⟨g, hg, rfl⟩
      exact ⟨Ω.equivFin ⟨g, hg⟩, by simp [s]⟩
  refine hM _ _ Group.Abelianization.of s (hs ▸ hE p hq) (fun i => proj hV.2.1 hq (r i)) ?_
  intro i j e
  by_contra hij
  have hmem : proj hV.2.1 hq ((r i)⁻¹ * r j) ∈ commutator (Q hV.2.1 hq) := by
    rw [← Group.Abelianization.ker_of, MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_inv]
    exact inv_mul_eq_one.2 e
  rw [← map_commutator_of_surjective (proj_surjective hV.2.1 hq)] at hmem
  obtain ⟨x, hx, hxe⟩ := hmem
  have hred : red p (x : GL (Fin d) ℚ) = red p (((r i)⁻¹ * r j : gen Ω) : GL (Fin d) ℚ) :=
    congrArg (mat hV.2.1 hq) hxe
  obtain ⟨h0, h1⟩ := hF (i, j) hij
  have hdvd : (p : ℤ) ∣ v (i, j) := dvd_num_of_sintMod hq (by
    rw [sintMod_evS, ← hred, ← sintMod_evS hq (hΓ x.2), h0 x hx, map_zero])
  have hv : v (i, j) ≠ 0 := fun h => h1 (Subtype.ext (Rat.num_eq_zero.1 h))
  have h2 : p ≤ (v (i, j)).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.2 hv) (Int.natCast_dvd.1 hdvd)
  have h3 : (v (i, j)).natAbs ≤ univ.sup fun ij => (v ij).natAbs :=
    le_sup (f := fun ij => (v ij).natAbs) (mem_univ (i, j))
  omega

/-- Necessity of a perfect identity component. -/
theorem necessity (hT : TransferDownC) : NecessityC := by
  intro q₀ d Ω hV _ _ hS
  obtain ⟨Ω', hV', e⟩ := (hT q₀ d Ω hV).1 (comp0Pre (gen Ω)) inf_le_left
    (finiteIndex_comp0Pre _)
  have hS' := (hT q₀ d Ω hV).2 Ω' hV' (by rw [FinIdx, e]; exact ⟨inf_le_left,
    finiteIndex_comp0Pre _⟩) hS
  have h := isPerfect_of_superApprox hV' hS' (by rw [e, zclG_comp0Pre]; exact zirr_comp _)
  rwa [e, zclG_comp0Pre] at h

end

end ModelSetup
