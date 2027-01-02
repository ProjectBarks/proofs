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

public import SuperApproximation.Bounded.ModelKernels

/-!
# Varjú's hypotheses at places

Quasirandomness gives the bound on indices of proper subgroups and the mixing bound.
-/

@[expose] public section

set_option linter.all false

namespace ProductTheory

open SuperApproximation Shared Expansion
open scoped commutatorElement

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

/-- In a quasirandom group proper subgroups have large index. -/
theorem index_ge_of_quasirandom {G : Type} [Group G] [Fintype G] {m : ℝ}
    (hq : Quasirandom G m) (H : Subgroup G) (hH : H ≠ ⊤) : m ≤ H.index := by
  classical
  let Q := Quotient (QuotientGroup.rightRel H)
  have hcard : Nat.card Q = H.index :=
    Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel H)
  have : Fintype Q := Fintype.ofFinite Q
  let pull : (Q → ℝ) →ₗ[ℝ] (G → ℝ) := LinearMap.funLeft ℝ ℝ (Quotient.mk _)
  let tot : (Q → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∑ x : G, pull f x
      map_add' := fun f g => by simp [Finset.sum_add_distrib]
      map_smul' := fun c f => by simp [Finset.mul_sum] }
  let E := (LinearMap.ker tot).map pull
  have hinv : ∀ (f : Q → ℝ) (s : G), (fun g => pull f (g * s)) =
      pull fun q => f (Quotient.map (· * s) (fun a b h => by
        have h := QuotientGroup.rightRel_apply.1 h
        exact QuotientGroup.rightRel_apply.2 (by simpa [mul_assoc] using h)) q) := fun f s => rfl
  have hne : E ≠ ⊥ := by
    obtain ⟨x, hx⟩ : ∃ x, x ∉ H := by
      by_contra h
      push Not at h
      exact hH (eq_top_iff.2 fun x _ => h x)
    let f : Q → ℝ := fun q => if q = Quotient.mk _ 1 then 1 else 0
    let c : ℝ := tot f / Fintype.card G
    have hc : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hmem : f - (fun _ => c) ∈ LinearMap.ker tot := by
      rw [LinearMap.mem_ker, map_sub]
      change tot f - ∑ _x : G, c = 0
      simp [c]; field_simp; ring
    intro hE
    have : pull (f - fun _ => c) ∈ E := Submodule.mem_map_of_mem hmem
    rw [hE, Submodule.mem_bot] at this
    have h1 := congrFun this 1
    have h2 := congrFun this x
    have hxq : (Quotient.mk _ x : Q) ≠ Quotient.mk _ 1 := fun e => hx (by
      have := QuotientGroup.rightRel_apply.1 (Quotient.exact e)
      simpa using this)
    change f (Quotient.mk _ 1) - c = 0 at h1
    change f (Quotient.mk _ x) - c = 0 at h2
    simp only [f, ite_true, hxq, ite_false] at h1 h2
    linarith
  have := hq E hne (by rintro _ ⟨f, hf, rfl⟩; exact hf) (by
    rintro _ ⟨f, hf, rfl⟩ s
    rw [hinv]
    refine Submodule.mem_map_of_mem ?_
    change ∑ x : G, pull f (x * s) = 0
    rw [Fintype.sum_equiv (Equiv.mulRight s) (fun x => pull f (x * s)) (pull f) fun _ => rfl]
    exact hf)
  refine this.trans ?_
  rw [← hcard, Nat.card_eq_fintype_card]
  have : Module.finrank ℝ E ≤ Fintype.card Q :=
    (Submodule.finrank_map_le _ _).trans ((Submodule.finrank_le _).trans (by simp))
  exact_mod_cast this

/-- Varjú's hypotheses at places. -/
theorem factors (hS : StrongC) (hQ : QuasiC) (hG : GowersC) (hP : ProductC) (hH : HierC) :
    FactorsC := by
  intro q₀ d Ω M
  obtain ⟨p₀, hSt⟩ := hS q₀ d Ω M
  obtain ⟨κ, hκ, hQ⟩ := hQ q₀ d Ω M
  obtain ⟨p₁, hQ⟩ := hQ 1
  obtain ⟨δ₀, p₂, hδ, hP⟩ := hP q₀ d Ω M
  obtain ⟨L, m, p₃, hL, hH⟩ := hH q₀ d Ω M
  set D := M.𝔤.D
  obtain ⟨L', hL'⟩ := exists_nat_ge (2 * (D ^ 2 : ℝ) / κ)
  set L'' := max L L'
  have hLpos : (0 : ℝ) < L'' := by exact_mod_cast (by omega : 0 < L'')
  have hexp : (D ^ 2 : ℝ) * (1 / L'') ≤ κ / 2 := by
    rw [div_le_iff₀ hκ] at hL'
    have : (L' : ℝ) ≤ L'' := by exact_mod_cast le_max_right _ _
    rw [mul_one_div, div_le_iff₀ hLpos]
    nlinarith
  obtain ⟨p₄, hp₄⟩ := exists_nat_ge ((8 : ℝ) ^ (2 / κ))
  refine ⟨L'', m, max (max p₀ p₁) (max (max p₂ p₃) p₄), δ₀, le_max_of_le_left hL, hδ,
    fun p hp hq h0 e he G _ _ π hπ => ?_⟩
  simp only [max_lt_iff] at h0
  obtain ⟨⟨h0, h1⟩, ⟨h2, h3⟩, h4⟩ := h0
  obtain ⟨hs, hna, hsz⟩ := hSt.simple p hp hq h0 e he G π hπ
  have hmod := prime_mem_moduli hp hq
  have hker : M.ker p ≤ π.ker := fun g hg => (hπ.2 g).2 (by
    change (red p (M.ρ g) - 1) * redM p e = 0
    rw [(M.mem_ker p hmod g).1 hg, sub_self, zero_mul])
  have hcomm : commutator G = ⊤ := by
    rcases hs.eq_bot_or_eq_top_of_normal (commutator G) with h | h
    · obtain ⟨g, h, hne⟩ := hna
      refine (hne ?_).elim
      have : ⁅g, h⁆ ∈ commutator G :=
        Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top h)
      rw [‹commutator G = ⊥›, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at this
      exact this
    · exact h
  have hmap : π.ker.map π = ⊥ := (Subgroup.map_eq_bot_iff _).2 le_rfl
  have hqr := hQ p hp hq h1 G π π.ker hπ.1 hcomm hker (by rw [hmap]; exact bot_le)
    (by rw [hmap]; simp)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hG0 : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hGle : (Fintype.card G : ℝ) ≤ (p : ℝ) ^ (D ^ 2 : ℝ) := by
    have := mker_fin M hmod
    have : Fintype.card G ≤ p ^ (D ^ 2) := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_congr
        (QuotientGroup.quotientKerEquivOfSurjective π hπ.1).toEquiv]
      exact (Subgroup.index_antitone hker).trans (mker_size M hmod)
    rw [show ((D : ℝ) ^ 2) = ((D ^ 2 : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
    exact_mod_cast this
  have hroot : (Fintype.card G : ℝ) ^ (1 / (L'' : ℝ)) ≤ (p : ℝ) ^ (κ / 2) := by
    refine (Real.rpow_le_rpow hG0.le hGle (by positivity)).trans ?_
    rw [← Real.rpow_mul hp0.le]
    exact Real.rpow_le_rpow_of_exponent_le hp1 hexp
  have hsplit : (p : ℝ) ^ κ = (p : ℝ) ^ (κ / 2) * (p : ℝ) ^ (κ / 2) := by
    rw [← Real.rpow_add hp0]; ring_nf
  have hhalf : (1 : ℝ) ≤ (p : ℝ) ^ (κ / 2) := Real.one_le_rpow hp1 (by positivity)
  refine ⟨hs, hna, fun H hH' => ?_, fun X Y Z h => ?_, hP p hp hq h2 e he G π hπ, ?_⟩
  · refine hroot.trans (le_trans ?_ (index_ge_of_quasirandom hqr H hH'))
    rw [hsplit]; nlinarith
  · refine hG G _ (by positivity) hqr X Y Z ?_
    have h8 : (8 : ℝ) ≤ (p : ℝ) ^ (κ / 2) := by
      have : (8 : ℝ) ^ (2 / κ) ≤ p := hp₄.trans (by exact_mod_cast h4.le)
      have := Real.rpow_le_rpow (by positivity) this (by positivity : 0 ≤ κ / 2)
      rwa [← Real.rpow_mul (by norm_num), show 2 / κ * (κ / 2) = 1 by field_simp,
        Real.rpow_one] at this
    have hbig : 8 * (Fintype.card G : ℝ) ^ (1 / (L'' : ℝ)) ≤ (p : ℝ) ^ κ := by
      rw [hsplit]; exact mul_le_mul h8 hroot (by positivity) (by positivity)
    have e3 : (Fintype.card G : ℝ) ^ 3 = (Fintype.card G : ℝ) ^ (1 / (L'' : ℝ)) *
        (Fintype.card G : ℝ) ^ (3 - 1 / (L'' : ℝ)) := by
      rw [← Real.rpow_add hG0, show (1 / (L'' : ℝ)) + (3 - 1 / (L'' : ℝ)) = (3 : ℕ) by
        push_cast; ring, Real.rpow_natCast]
    rw [e3, ← mul_assoc, mul_assoc _ (X.ncard : ℝ), mul_assoc _ _ (Z.ncard : ℝ)]
    exact mul_le_mul hbig h (by positivity) (by positivity)
  · obtain ⟨cls, t, top, a, b, c, d, e, f, g⟩ := hH p hp hq h3 e he G π hπ
    have up : ∀ {H K : Subgroup G}, AlmostLe L H K → AlmostLe L'' H K := fun h =>
      le_max_of_le_left h
    refine ⟨cls, t, top, a, b, c, d, fun H hH => ?_, fun j hj A hA B hB hne => ?_,
      fun i A hA B hB hne => ?_⟩
    · obtain ⟨K, hK, h⟩ := e H hH; exact ⟨K, hK, up h⟩
    · obtain ⟨j', hj', K, hK, h⟩ := f j hj A hA B hB hne; exact ⟨j', hj', K, hK, up h⟩
    · obtain ⟨j, hj, K, hK, h⟩ := g i A hA B hB hne; exact ⟨j, hj, K, hK, up h⟩

end

end ProductTheory
