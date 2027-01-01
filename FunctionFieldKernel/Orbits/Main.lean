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

public import FunctionFieldKernel.Orbits.Assemble
public import FunctionFieldKernel.Contracts

/-!
# Lemma 15: the contract
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace OrbitCount

open KernelCore

open IsDedekindDomain WithZero KernelCore.Algebra

noncomputable section

section Aux

variable {K : Type} [Field K] [FFld K] {a b : K}

theorem intValuation_of_ordOne {v : Place K} {x : OInt K} (h : OrdOne v x) :
    v.intValuation x = exp (-1) := by
  have hx : x ≠ 0 := fun e => h.2 (e ▸ zero_mem _)
  have h1 := le_exp_neg_one ((v.intValuation_lt_one_iff_mem x).2 h.1)
  have h2 := mt (v.intValuation_le_pow_iff_mem x 2).1 h.2
  rw [← exp_log (v.intValuation_ne_zero x hx)] at h1 h2 ⊢
  rw [exp_le_exp] at h1 h2
  rw [exp_inj]; push_cast at h2; omega

theorem ordGe_of_le {v : Place K} {m : OInt K} (hm : m ≠ 0) {y : K}
    (h : v.valuation K y ≤ v.intValuation m) : OrdGe v (ordv v m) y := by
  rw [OrdGe, ordv, neg_neg, show (m : K) = algebraMap (OInt K) K m from rfl,
    v.valuation_of_algebraMap, exp_log (v.intValuation_ne_zero m hm)]
  exact h

theorem qpow_eq (F : K) (s : K × K) (n : ℕ) : KernelCore.qpow F s n = qpow F s n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [KernelCore.qpow, qpow, ih]; rfl

variable {L : Type} [Field L] [FFld L] [_root_.Algebra K L]

/-- An embedding of `L = K(√F)` sending `ω` to a given square root of `F`. -/
theorem exists_algHom {F : K} (hF : ¬ IsSquare F) (hL : Module.finrank K L = 2) {ω : L}
    (hω : ω * ω = algebraMap K L F) {r : Quat a b} (hr : r * r = algebraMap K _ F) :
    ∃ ψ : L →ₐ[K] Quat a b, ψ ω = r := by
  have : Fact (∀ x : K, x ^ 2 ≠ F + 0 * x) := ⟨fun x hx => hF ⟨x, by rw [← sq, hx]; ring⟩⟩
  have : Module.Finite K L := Module.finite_of_finrank_eq_succ hL
  let φ : QuadraticAlgebra K F 0 →ₐ[K] L :=
    QuadraticAlgebra.lift ⟨ω, by rw [hω, zero_smul, add_zero, _root_.Algebra.algebraMap_eq_smul_one]⟩
  let χ : QuadraticAlgebra K F 0 →ₐ[K] Quat a b :=
    QuadraticAlgebra.lift ⟨r, by rw [hr, zero_smul, add_zero, _root_.Algebra.algebraMap_eq_smul_one]⟩
  have hinj : Function.Injective φ := φ.toRingHom.injective
  have hsurj : Function.Surjective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := φ.toLinearMap)
      (by rw [QuadraticAlgebra.finrank_eq_two, hL])).1 hinj
  let ε := AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩
  have h1 : ε ⟨0, 1⟩ = ω := by
    change φ ⟨0, 1⟩ = ω; simp [φ]
  refine ⟨χ.comp ε.symm.toAlgHom, ?_⟩
  rw [← h1]
  change χ (ε.symm (ε ⟨0, 1⟩)) = r
  rw [AlgEquiv.symm_apply_apply]; simp [χ]

theorem isIntegral_ev {F x y : K} {ω : L} (hω : ω * ω = algebraMap K L F) (h : QInt F x y) :
    IsIntegral (OInt K) (ev ω (x, y)) := by
  obtain ⟨t, ht⟩ := OInt.exists_of_isIntegral h.1
  obtain ⟨n, hn⟩ := OInt.exists_of_isIntegral h.2
  refine isIntegral_quad t n ?_
  rw [ht, hn]
  simp only [ev, _root_.Algebra.smul_def, map_mul, map_sub, map_pow, map_ofNat]
  linear_combination (algebraMap K L y) ^ 2 * hω

end Aux

/-- **Lemma 15.** -/
theorem orbits : Inputs.Contract.Orbits := by
  classical
  intro Z _ _ hemb
  have := Fintype.ofFinite (Fq Z.k)
  obtain ⟨β, hβ, h2, hW⟩ := exists_modulus Z.S
  obtain ⟨m, hm, M, hM, H⟩ := exists_many (mkOrd Z.aniso Z.isOrder) (scal_mkOrd Z.aniso Z.isOrder) (sc_mem Z.isOrder) hβ
  obtain ⟨e, he, hpow⟩ := exists_odd_exponent hm.1 (hm.2.of_isCoprime_of_dvd_right h2)
  have hmax := (isMaxOrder_iff_comp (isOrder_iff.1 Z.isOrder)).1 (isMaxOrder_iff.1 Z.maxO)
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hE : ∀ v, v ∈ (finite_mem hm.1).toFinset ↔ m ∈ v.asIdeal := fun v =>
    Set.Finite.mem_toFinset _
  let δ : Defect Z :=
    { E := (finite_mem hm.1).toFinset, m₀ := m
      E_spec := fun v hv =>
        ⟨fun h => notMem_of_adm hm ((hE v).1 hv) (hW v h),
         fun h => notMem_of_adm hm ((hE v).1 hv) (Ideal.mem_of_dvd _ h2 h)⟩
      supp := ⟨hm.1, fun v hv => (hE v).2 hv⟩
      e := e, odd := he }
  refine ⟨δ, fun F hF x y ⟨hs, ht⟩ => ?_, 1 / M, by positivity,
    fun F hF _ L _ _ _ ⟨hL, hns, ω, hω⟩ hcomp => ?_⟩
  · have hF' : ∀ q : Place Z.k, m ∈ q.asIdeal → q.intValuation F = exp (-1) := fun q hq =>
      intValuation_of_ordOne (hF q ((hE q).2 hq))
    rw [qpow_eq]
    exact ⟨⟨qpow_norm (s := (x, y)) hs e, fun q hq =>
      (qpow_trace_le _ (s := (x, y)) hs (ht q hq) e).1⟩,
      fun q hq => ordGe_of_le hm.1 (hpow F hF' (x, y) hs q ((hE q).1 hq))⟩
  rw [sq] at hω
  have : Ext Z.k L := ⟨hcomp⟩
  have : Module.Finite Z.k L := Module.finite_of_finrank_eq_succ hL
  have := isSeparable_of_finrank_two Z.k L hL
  have := finite_up (K := Z.k) (L := L)
  obtain ⟨r₀, hr₀⟩ := hemb F hF
  obtain ⟨ψ₀, -⟩ := exists_algHom hns hL hω hr₀
  obtain ⟨g₀, r, hr, hrO⟩ := exists_base Z.aniso Z.isOrder hmax hβ ψ₀
  obtain ⟨P, hP, hin, hsep⟩ := H (cjHom ψ₀ g₀) ω
    ⟨r, hr, fun y => by rw [← osm]; exact hrO y⟩
    (centralizer_le Z.aniso _ (notMem_range_of_sq hns hω))
  let w : Z.Dˣ → Z.D := fun g => cjHom (cjHom ψ₀ g₀) g ω
  have hsep' : ∀ g ∈ P, ∀ h ∈ P, ∀ γ : Z.G, γ.val ∈ Z.O →
      γ.val * w g * star γ.val = w h → g = h := fun g hg h hh γ hγ hc =>
    hsep g hg h hh (conj_of_cj (γ := toU γ) hγ ((isOrder_iff.1 Z.isOrder).gstar hγ) hc)
  refine ⟨P.image w, ?_, fun r hr => ?_, fun r hr r' hr' γ hγ hc => ?_⟩
  · rw [Finset.card_image_of_injOn fun g hg h hh e =>
      hsep' g hg h hh 1 Z.isOrder.one_mem (by simpa using e),
      one_div_mul_eq_div, div_le_iff₀' hM']
    exact_mod_cast hP
  · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hr
    refine ⟨?_, fun x y hxy => ?_⟩
    · change _ * _ = _
      rw [← map_mul, hω, AlgHom.commutes]
    · obtain ⟨z, hz⟩ := (hcomp _).1 (isIntegral_ev hω hxy)
      have := hin g hg z
      rw [hz] at this
      rw [osm]
      change sc _ m * (cjHom (cjHom ψ₀ g₀) g (ev ω (x, y))) ∈ Z.O at this
      rwa [map_ev] at this
  · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hr
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hr'
    rw [hsep' g hg h hh γ hγ hc]

end

end OrbitCount
