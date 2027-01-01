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
public import DegreeSixKernel.CountCover.Mt.Ind
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-!
# The norm-one torus of `ℚ(θ)`, read inside a Galois extension `M/ℚ`

For `σ ∈ Gal(M/ℚ)` and `d ∈ Mˣ` put `t_σ(d) = ∏_{h θ = θ} h (d / σ d)`, an element of norm one
of `ℚ(θ)`. At a place where `M` splits, the pairing of an arbitrary `s ∈ ℚ(θ)ˣ` and `t_σ(d)` is
`∑_ρ c(ρ (s / σ⁻¹ s), ρ d)`. Here `s = N(x)`, which need not have norm one.
-/

set_option autoImplicit false
set_option linter.all false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
set_option linter.style.haveILetI false
set_option linter.style.openClassical false

noncomputable section

namespace CountCover.Mt

open WithZero IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open DegreeSixKernel KernelCore KernelCore.Ord
open KernelCore.MN (Pl vl Abv Sm Nr Spl)
open Kum (ordv LocPow)
open scoped Pointwise AdicCompletionExtension
open Classical

/-! ### Moduli -/

theorem abv_iff_dvd {m : ℕ} {v : Place} : Abv m v ↔ v.prime ∣ m := by
  rw [Abv, vl, ← valued_ratCast, Rat.cast_natCast, ← vdeep_one_iff]
  simpa using vdeep_natCast_iff (v := v) m 1

/-- The product of the primes in `T`. -/
def modOf (T : Finset Place) : ℕ := ∏ v ∈ T, v.prime

theorem modOf_ne (T : Finset Place) : modOf T ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun v _ => (prime_prime v).ne_zero

theorem abv_modOf {T : Finset Place} {v : Place} : Abv (modOf T) v ↔ v ∈ T := by
  rw [abv_iff_dvd, modOf, (prime_prime v).prime.dvd_finsetProd_iff]
  exact ⟨fun ⟨w, hw, h⟩ => prime_injective
    ((Nat.prime_dvd_prime_iff_eq (prime_prime v) (prime_prime w)).1 h) ▸ hw,
    fun h => ⟨v, h, dvd_rfl⟩⟩

/-! ### Places of a Galois extension -/

section Gal

variable {M : Type} [Field M] [NumberField M]

/-- `g` on units. -/
def gu (g : M ≃ₐ[ℚ] M) : Mˣ →* Mˣ := Units.map (g : M →* M)

@[simp] theorem coe_gu (g : M ≃ₐ[ℚ] M) (x : Mˣ) : (gu g x : M) = g x := rfl

theorem gu_gu (g h : M ≃ₐ[ℚ] M) (x : Mˣ) : gu g (gu h x) = gu (g * h) x := rfl

theorem gu_one (x : Mˣ) : gu 1 x = x := rfl

theorem abv_und {m : ℕ} (W : Pl M) : Abv m W ↔ Abv m (und ℚ W) := (MN.abv_under W).symm

/-- `g` lies in the decomposition group of `W`. -/
def InDec (W : Pl M) (g : M ≃ₐ[ℚ] M) : Prop := ∀ x, vl W (g x) = vl W x

theorem inDec_iff (W : Pl M) (g : M ≃ₐ[ℚ] M) :
    InDec W g ↔ g ∈ MulAction.stabilizer (M ≃ₐ[ℚ] M) W.asIdeal := by
  rw [MulAction.mem_stabilizer_iff]
  refine ⟨fun hg => ?_, fun h x => valuation_apply_eq_of_asIdeal_eq_smul g h.symm x⟩
  ext a
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, ← valuation_lt_one_iff_mem (K := M),
    ← valuation_lt_one_iff_mem (K := M)]
  change vl W (algebraMap (𝓞 M) M (g⁻¹ • a)) < 1 ↔ vl W (algebraMap (𝓞 M) M a) < 1
  have e : algebraMap (𝓞 M) M (g⁻¹ • a) = g.symm (algebraMap (𝓞 M) M a) :=
    algebraMap.coe_smul' g⁻¹ a M
  rw [e, ← hg, AlgEquiv.apply_symm_apply]

/-- The decomposition group of `W`. -/
def dec (W : Pl M) : Finset (M ≃ₐ[ℚ] M) := Finset.univ.filter (InDec W)

theorem mem_dec {W : Pl M} {g : M ≃ₐ[ℚ] M} : g ∈ dec W ↔ InDec W g := by simp [dec]

theorem dec_nonempty (W : Pl M) : (dec W).Nonempty := ⟨1, mem_dec.2 fun _ => rfl⟩

theorem card_dec (W : Pl M) :
    (dec W).card = Nat.card (MulAction.stabilizer (M ≃ₐ[ℚ] M) W.asIdeal) := by
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun g => mem_dec.trans (inDec_iff W g))

theorem spl_of_finrank {v : Place} (W : Pl M) [W.asIdeal.LiesOver v.asIdeal]
    (h : Module.finrank (v.adicCompletion ℚ) (W.adicCompletion M) = 1) : Spl ℚ M v := by
  let e := AlgEquiv.ofBijective (Algebra.ofId (v.adicCompletion ℚ) (W.adicCompletion M))
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.1 h)
  exact ⟨(e.symm.toRingHom.comp (algebraMap M (W.adicCompletion M))).toRatAlgHom⟩

/-- A good place lies above a completely split place. -/
theorem spl_of_good [IsGalois ℚ M] {B : Finset Place} {W : Pl M} (h : W ∈ Ray.good B) :
    Spl ℚ M (und ℚ W) := by
  have := (NumberField.Chebotarev.under_notMem_ramifiedPrimes_iff_isUnramifiedAt
    (K := ℚ) W).1 h.2.1
  have hf : W.asIdeal.inertiaDeg (𝓞 ℚ) = 1 := by
    have h1 := Ideal.inertiaDeg_pos W.asIdeal (𝓞 ℚ)
    have h2 : ¬ 1 < W.asIdeal.inertiaDeg (𝓞 ℚ) := fun h2 =>
      TauCeti.mem_higherDegreePrimes_iff_not_prime_absNorm.1
        (TauCeti.mem_higherDegreePrimes_of_one_lt_inertiaDeg (K := ℚ) h2) h.1
    omega
  refine spl_of_finrank W ?_
  rw [finrank_adicCompletion, Ideal.ramificationIdx_eq_one W.asIdeal (𝓞 ℚ), hf]

/-! ### Approximation with confined support -/

/-- `x / a ≡ 1` to depth `j` at `W`. -/
def Near (W : Pl M) (j : ℕ) (x a : Mˣ) : Prop := vl W ((x : M) / a - 1) ≤ exp (-(j : ℤ))

theorem Near.mono {W : Pl M} {j k : ℕ} {x a : Mˣ} (h : Near W k x a) (hjk : j ≤ k) :
    Near W j x a := h.trans (exp_le_exp.2 (by omega))

theorem Near.refl (W : Pl M) (j : ℕ) (x : Mˣ) : Near W j x x := by simp [Near]

theorem Near.vl_eq {W : Pl M} {j : ℕ} (hj : j ≠ 0) {x a : Mˣ} (h : Near W j x a) :
    vl W x = vl W a := by
  have := MN.vl_eq_one_of_lt (h.trans_lt (show exp (-(j : ℤ)) < 1 by
    rw [← exp_zero, exp_lt_exp]; omega))
  rwa [map_div₀, div_eq_one_iff_eq (MN.vl_ne_zero W a.ne_zero)] at this

theorem near_mul {W : Pl M} {j : ℕ} {x y : M} (hx : vl W (x - 1) ≤ exp (-(j : ℤ)))
    (hy : vl W (y - 1) ≤ exp (-(j : ℤ))) : vl W (x * y - 1) ≤ exp (-(j : ℤ)) := by
  have h1 : vl W x ≤ 1 := by
    have := Valuation.map_add_le (vl W) (hx.trans (show exp (-(j : ℤ)) ≤ 1 by
      rw [← exp_zero, exp_le_exp]; omega)) (map_one (vl W)).le
    simpa using this
  rw [show x * y - 1 = x * (y - 1) + (x - 1) by ring]
  refine Valuation.map_add_le _ ?_ hx
  rw [map_mul]
  exact (mul_le_of_le_one_left' h1).trans hy

theorem Near.trans {W : Pl M} {j : ℕ} {x y a : Mˣ} (h : Near W j x y) (h' : Near W j y a) :
    Near W j x a := by
  have := near_mul h h'
  rwa [div_mul_div_cancel₀ y.ne_zero] at this

/-- A common depth for the places above `m`. -/
theorem exists_depth_nr {m : ℕ} (hm : m ≠ 0) (k : ℕ) :
    ∃ j : ℕ, ∀ x : M, (∀ W : Pl M, Abv m W → vl W (x - 1) ≤ exp (-(j : ℤ))) → Nr m k x := by
  obtain ⟨j, hj⟩ := MN.exists_bound (MN.abvSet M m) (fun W j => exp (-(j : ℤ)) ≤ vl W (m : M) ^ k)
    (fun _ _ _ h H => (exp_le_exp.2 (by omega)).trans H)
    fun W _ => MN.exists_exp_neg_le (MN.pow_vl_ne_zero hm W k)
  exact ⟨j, fun x hx W hW => (hx W hW).trans (hj W ((MN.mem_abvSet hm).2 hW))⟩

/-- Approximation on `T`, deep above `m`, with support in `T` and the good places, negative
exactly at the real place `neg`. -/
theorem exists_conf (B : Finset Place) {m : ℕ} (hm : m ≠ 0) (k j : ℕ) (T : Finset (Pl M))
    (hT : ∀ W ∈ T, ¬ Abv m W) (α : Pl M → Mˣ) (neg : Option (InfinitePlace M)) :
    ∃ x : Mˣ, Nr m k (x : M) ∧ (∀ W ∈ T, Near W j x (α W)) ∧
      (∀ W : Pl M, vl W x ≠ 1 → W ∈ T ∨ W ∈ Ray.good B) ∧
      ∀ (w : InfinitePlace M) (hw : w.IsReal),
        (neg = some w → InfinitePlace.embedding_of_isReal hw x < 0) ∧
        (neg ≠ some w → 0 < InfinitePlace.embedding_of_isReal hw x) := by
  obtain ⟨j₀, hj₀⟩ := exists_depth_nr (M := M) hm k
  set J := max (max j j₀) 1 with hJ
  have hJ0 : J ≠ 0 := by omega
  let U := T ∪ MN.abvSet M m
  let a : Pl M → Mˣ := fun W => if W ∈ T then α W else 1
  obtain ⟨z, hz, hs⟩ := TauCeti.GlobalNumberFields.exists_fieldUnit_valuation_sub_lt_and_signHom_eq
    (S := U) (fun W => (a W : M)) (fun W => exp (-(J : ℤ)) * vl W (a W))
    (fun W _ => mul_ne_zero exp_ne_zero (MN.vl_ne_zero W (a W).ne_zero))
    fun w => if neg = some w.1 then -1 else 1
  have hz' : ∀ W ∈ U, Near W J z (a W) := fun W hW => by
    rw [Near, div_sub_one (a W).ne_zero, map_div₀,
      div_le_iff₀ (zero_lt_iff.2 (MN.vl_ne_zero W (a W).ne_zero))]
    exact (hz W hW).le
  let S := (MN.finite_not_unit z.ne_zero).toFinset.filter fun W => W ∉ U ∧ W ∉ Ray.good B
  have hS : ∀ W ∈ S, W ∉ U ∧ W ∉ Ray.good B := fun W hW => (Finset.mem_filter.1 hW).2
  obtain ⟨β, hβ, hβ', hpos⟩ := Ray.exists_approx_pos B (U ∪ S) J
    fun W => if W ∈ U then 1 else z⁻¹
  have hβU : ∀ W ∈ U, Near W J (β * z) (a W) := fun W hW => by
    have h := hβ W (Finset.mem_union_left _ hW)
    simp only [hW, ↓reduceIte, Units.val_one, div_one] at h
    refine Near.trans ?_ (hz' W hW)
    rwa [Near, Units.val_mul, mul_div_cancel_right₀ _ z.ne_zero]
  refine ⟨β * z, hj₀ _ fun W hW => ?_, fun W hW => ?_, fun W hW => ?_, fun w hw => ?_⟩
  · have hWT : W ∉ T := fun h => hT W h hW
    have := hβU W (Finset.mem_union_right _ ((MN.mem_abvSet hm).2 hW))
    simp only [a, hWT, ↓reduceIte] at this
    simpa [Near] using this.mono (show j₀ ≤ J by omega)
  · have := hβU W (Finset.mem_union_left _ hW)
    simp only [a, hW, ↓reduceIte] at this
    exact this.mono (by omega)
  · by_contra hc
    rw [not_or] at hc
    apply hW
    by_cases hU : W ∈ U
    · have := (hβU W hU).vl_eq hJ0
      simpa [a, hc.1] using this
    by_cases hWS : W ∈ S
    · have h : Near W J β z⁻¹ := by
        have h := hβ W (Finset.mem_union_right _ hWS)
        simp only [hU, ↓reduceIte] at h
        exact h
      rw [Units.val_mul, map_mul, h.vl_eq hJ0, ← map_mul, Units.inv_mul, map_one]
    · have h1 := hβ' W (by simp [hU, hWS]) hc.2
      have h2 : vl W z = 1 := by
        by_contra h2
        exact hWS (Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 h2, hU, hc.2⟩)
      rw [Units.val_mul, map_mul, h2, mul_one]; exact h1
  · have hp := hpos w hw
    rw [Units.val_mul, map_mul]
    refine ⟨fun h => mul_neg_of_pos_of_neg hp ?_, fun h => mul_pos hp ?_⟩
    · exact (TauCeti.GlobalNumberFields.signHom_apply_eq_neg_one_iff z ⟨w, hw⟩).1
        (by rw [hs]; simp [h])
    · exact (TauCeti.GlobalNumberFields.signHom_apply_eq_one_iff z ⟨w, hw⟩).1
        (by rw [hs]; simp [h])

/-- A uniformizer at `W`. -/
def unif (W : Pl M) : Mˣ :=
  Units.mk0 (W.valuation_exists_uniformizer M).choose (W.valuation_uniformizer_ne_zero M)

theorem ordv_unif (W : Pl M) : ordv W (unif W) = 1 := by
  rw [ordv, unif, Units.val_mk0, (W.valuation_exists_uniformizer M).choose_spec]; simp

/-! ### Split places -/

variable (M) in
/-- The embeddings at a split place and the places they induce. -/
structure Sp (v : Place) where
  φ : M →ₐ[ℚ] Kv v
  w : (M ≃ₐ[ℚ] M) → Pl M
  ind : ∀ g, Ind (φ.comp g.toAlgHom) (w g)

theorem nonempty_sp {v : Place} (h : Spl ℚ M v) : Nonempty (Sp M v) := by
  obtain ⟨φ⟩ := h
  choose w hw using fun g : M ≃ₐ[ℚ] M => exists_ind (φ.comp g.toAlgHom)
  exact ⟨⟨φ, w, hw⟩⟩

/-- A fixed splitting. -/
def sp {v : Place} (h : Spl ℚ M v) : Sp M v := (nonempty_sp h).some

namespace Sp

variable {v : Place} (s : Sp M v) {q : ℕ}

/-- The component at `g`. -/
def u (g : M ≃ₐ[ℚ] M) : Mˣ →* (Kv v)ˣ := Units.map ((s.φ.comp g.toAlgHom : M →ₐ[ℚ] Kv v) : M →* Kv v)

@[simp] theorem coe_u (g : M ≃ₐ[ℚ] M) (x : Mˣ) : (s.u g x : Kv v) = s.φ (g x) := rfl

theorem u_gu (g h : M ≃ₐ[ℚ] M) (x : Mˣ) : s.u g (gu h x) = s.u (g * h) x := rfl

theorem und_w (g : M ≃ₐ[ℚ] M) : und ℚ (s.w g) = v := (s.ind g).und_eq

theorem ordv_w (g : M ≃ₐ[ℚ] M) (x : Mˣ) : ordv (s.w g) x = od (s.u g x) := (s.ind g).ordv_eq x

theorem vl_w (g : M ≃ₐ[ℚ] M) (x : M) : vl (s.w g) x = Valued.v (s.φ (g x)) := (s.ind g).val x

theorem pw_w (hq : q ≠ 0) (g : M ≃ₐ[ℚ] M) (x : Mˣ) : LocPow q (s.w g) x ↔ Pw q (s.u g x) := by
  rw [(s.ind g).pow, pw_iff hq]; rfl

theorem free {g : M ≃ₐ[ℚ] M} (h : InDec (s.w 1) g) : g = 1 := (s.ind 1).free g h

theorem w_inj : Function.Injective s.w := fun g h e => by
  refine inv_mul_eq_one.1 ((s.ind g).free _ fun x => ?_)
  rw [s.vl_w, s.vl_w, ← AlgEquiv.mul_apply, mul_inv_cancel_left, ← s.vl_w, ← s.vl_w, e]

theorem abv_w {m : ℕ} (g : M ≃ₐ[ℚ] M) : Abv m (s.w g) ↔ Abv m v := by rw [abv_und, s.und_w]

theorem not_mem (g : M ≃ₐ[ℚ] M) (ht : ¬ v.prime ∣ q) : (q : 𝓞 M) ∉ (s.w g).asIdeal := fun h =>
  ht (abv_iff_dvd.1 ((s.abv_w g).1 (MN.abv_iff.2 h)))

end Sp

end Gal

/-! ### The torus -/

/-- A Galois extension `M/ℚ` containing `θ`, representatives of the cosets of the stabilizer
of `θ`, and an automorphism moving `θ`. -/
structure Tor (n : ℕ) where
  M : Type
  [fld : Field M]
  [nf : NumberField M]
  [gal : IsGalois ℚ M]
  θ : M
  rep : Fin n → M ≃ₐ[ℚ] M
  inj : Function.Injective fun i => rep i θ
  surj : ∀ g : M ≃ₐ[ℚ] M, ∃ i, rep i θ = g θ
  σ : M ≃ₐ[ℚ] M
  σ_ne : σ θ ≠ θ

attribute [instance] Tor.fld Tor.nf Tor.gal

namespace Tor

variable {n : ℕ} (E : Tor n)

/-- The stabilizer of `θ`. -/
def H : Finset (E.M ≃ₐ[ℚ] E.M) := Finset.univ.filter fun g => g E.θ = E.θ

theorem mem_H {g : E.M ≃ₐ[ℚ] E.M} : g ∈ E.H ↔ g E.θ = E.θ := by simp [H]

/-- `g` fixes every conjugate of `θ`. -/
def Core (g : E.M ≃ₐ[ℚ] E.M) : Prop := ∀ ρ : E.M ≃ₐ[ℚ] E.M, g (ρ E.θ) = ρ E.θ

theorem Core.fix {g : E.M ≃ₐ[ℚ] E.M} (h : E.Core g) : g E.θ = E.θ := h 1

/-- `ℚ(θ)` splits completely at `v`. -/
def Half (v : Place) : Prop := ∀ W : Pl E.M, und ℚ W = v → ∀ g, InDec W g → E.Core g

/-- `x` is fixed by the stabilizer of `θ`. -/
def Fix (x : E.M) : Prop := ∀ g ∈ E.H, g x = x

/-- The norm to `ℚ(θ)`. -/
def nm : E.Mˣ →* E.Mˣ where
  toFun x := ∏ h ∈ E.H, gu h x
  map_one' := by simp
  map_mul' x y := by simp [Finset.prod_mul_distrib]

/-- `x / ρ x`. -/
def rt (ρ : E.M ≃ₐ[ℚ] E.M) : E.Mˣ →* E.Mˣ where
  toFun x := x / gu ρ x
  map_one' := by simp
  map_mul' x y := by rw [map_mul, mul_div_mul_comm]

/-- `t_ρ(x) = N(x / ρ x)`. -/
def tt (ρ : E.M ≃ₐ[ℚ] E.M) : E.Mˣ →* E.Mˣ := E.nm.comp (E.rt ρ)

/-- The element paired with `d` in the local term. -/
def aa : E.Mˣ →* E.Mˣ := (E.rt E.σ⁻¹).comp E.nm

theorem nm_apply (x : E.Mˣ) : E.nm x = ∏ h ∈ E.H, gu h x := rfl
theorem rt_apply (ρ : E.M ≃ₐ[ℚ] E.M) (x : E.Mˣ) : E.rt ρ x = x / gu ρ x := rfl
theorem tt_apply (ρ : E.M ≃ₐ[ℚ] E.M) (x : E.Mˣ) : E.tt ρ x = E.nm (E.rt ρ x) := rfl
theorem aa_apply (x : E.Mˣ) : E.aa x = E.rt E.σ⁻¹ (E.nm x) := rfl

theorem fix_nm (x : E.Mˣ) : E.Fix (E.nm x) := fun g hg => by
  change ((gu g (E.nm x) : E.Mˣ) : E.M) = _
  rw [nm_apply, map_prod]
  congr 1
  refine Finset.prod_nbij' (g * ·) (g⁻¹ * ·) (fun h hh => ?_) (fun h hh => ?_)
    (fun _ _ => by simp) (fun _ _ => by simp) fun _ _ => rfl
  · rw [mem_H] at *; rw [AlgEquiv.mul_apply, hh, hg]
  · rw [mem_H] at *; rw [AlgEquiv.mul_apply, hh, AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq, hg]

theorem fix_tt (ρ : E.M ≃ₐ[ℚ] E.M) (x : E.Mˣ) : E.Fix (E.tt ρ x) := E.fix_nm _

theorem Fix.apply {x : E.M} (hx : E.Fix x) {g g' : E.M ≃ₐ[ℚ] E.M} (h : g E.θ = g' E.θ) :
    g x = g' x := by
  have := hx (g⁻¹ * g') (E.mem_H.2 (by
    rw [AlgEquiv.mul_apply, ← h, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]))
  rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq] at this
  exact this.symm

/-- Decomposition into cosets. -/
theorem sum_coset {A : Type} [AddCommMonoid A] (F : (E.M ≃ₐ[ℚ] E.M) → A) :
    ∑ i, ∑ h ∈ E.H, F (E.rep i * h) = ∑ g, F g := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij (fun p => E.rep p.1 * p.2) (fun _ _ => Finset.mem_univ _) ?_ ?_
    fun _ _ => rfl
  · rintro ⟨i, h⟩ hi ⟨j, h'⟩ hj e
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, mem_H] at hi hj
    simp only at e
    obtain rfl : i = j := E.inj (by
      have := congrArg (· E.θ) e
      simpa [AlgEquiv.mul_apply, hi.2, hj.2] using this)
    rw [mul_left_cancel e]
  · intro g _
    obtain ⟨i, hi⟩ := E.surj g
    refine ⟨(i, (E.rep i)⁻¹ * g), ?_, by simp⟩
    simp [mem_H, AlgEquiv.mul_apply, ← hi]

theorem prod_coset {A : Type} [CommGroup A] (F : (E.M ≃ₐ[ℚ] E.M) → A) :
    ∏ i, ∏ h ∈ E.H, F (E.rep i * h) = ∏ g, F g :=
  congrArg Additive.toMul (E.sum_coset fun g => Additive.ofMul (F g))

/-- `t_ρ(x)` has norm one. -/
theorem prod_tt (ρ : E.M ≃ₐ[ℚ] E.M) (x : E.Mˣ) : ∏ i, gu (E.rep i) (E.tt ρ x) = 1 := by
  simp only [tt_apply, nm_apply, map_prod, gu_gu]
  rw [E.prod_coset fun g => gu g (E.rt ρ x)]
  simp only [rt_apply, map_div, gu_gu, Finset.prod_div_distrib]
  rw [Fintype.prod_equiv (Equiv.mulRight ρ) (fun g => gu (g * ρ) x) (fun g => gu g x)
    fun _ => rfl, div_self']

/-- The local term of the product formula. -/
def term {v : Place} {q : ℕ} (s : Sp E.M v) (c : (Kv v)ˣ → (Kv v)ˣ → ZMod q) (x d : E.Mˣ) :
    ZMod q := ∑ g, c (s.u g (E.aa x)) (s.u g d)

theorem sum_eq_term {v : Place} {q : ℕ} (s : Sp E.M v) {c : (Kv v)ˣ → (Kv v)ˣ → ZMod q}
    (S : Sym c) (x d : E.Mˣ) :
    ∑ i, c (s.u (E.rep i) (E.nm x)) (s.u (E.rep i) (E.tt E.σ d)) = E.term s c x d := by
  set y := E.nm x
  have key : ∀ i, ∀ h ∈ E.H, c (s.u (E.rep i) y) (s.u (E.rep i) (gu h (E.rt E.σ d))) =
      c (s.u (E.rep i * h) y) (s.u (E.rep i * h) d) -
        c (s.u (E.rep i * h * E.σ) (gu E.σ⁻¹ y)) (s.u (E.rep i * h * E.σ) d) := fun i h hh => by
    have e : s.u (E.rep i * h) y = s.u (E.rep i) y := Units.ext (by
      rw [Sp.coe_u, Sp.coe_u, AlgEquiv.mul_apply, E.fix_nm x h hh])
    rw [s.u_gu, s.u_gu, mul_inv_cancel_right, rt_apply, map_div, S.div_right, s.u_gu, e]
  simp only [tt_apply, nm_apply, map_prod, S.prod_right]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl (key i),
    E.sum_coset fun g => c (s.u g y) (s.u g d) - c (s.u (g * E.σ) (gu E.σ⁻¹ y)) (s.u (g * E.σ) d),
    Finset.sum_sub_distrib,
    Fintype.sum_equiv (Equiv.mulRight E.σ) (fun g => c (s.u (g * E.σ) (gu E.σ⁻¹ y))
      (s.u (g * E.σ) d)) (fun g => c (s.u g (gu E.σ⁻¹ y)) (s.u g d)) fun _ => rfl,
    term, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [aa_apply, rt_apply, map_div, S.div_left]

theorem term_of_symZ {v : Place} {q : ℕ} (s : Sp E.M v) {c : (Kv v)ˣ → (Kv v)ˣ → ZMod q}
    (h : SymZ c) (x d : E.Mˣ) : E.term s c x d = 0 := Finset.sum_eq_zero fun _ _ => h _ _

/-- The part of the decomposition group of `W` fixing `θ`. -/
def decH (W : Pl E.M) : Finset (E.M ≃ₐ[ℚ] E.M) := (dec W).filter fun g => g ∈ E.H

/-- `σ⁻¹ θ` lies outside the orbit of `θ` under the decomposition group of `W`. -/
def Out (W : Pl E.M) : Prop := ∀ g, InDec W g → g E.θ ≠ E.σ⁻¹ E.θ

/-- `W` can absorb a defect of order `q`. -/
structure Sink (q : ℕ) (W : Pl E.M) : Prop where
  out : E.Out W
  ndvd : ¬ (q : ℤ) ∣ ((E.decH W).card : ℤ)

/-- If a homomorphism sees only the conjugates in a set `D`, it sees `A x` with multiplicity
`|D ∩ H|`, provided `σ⁻¹ θ` is outside `D θ`. -/
theorem map_aa {A : Type} [CommGroup A] (ℓ : E.Mˣ →* A) (D : Finset (E.M ≃ₐ[ℚ] E.M))
    (hD : ∀ g ∈ D, g E.θ ≠ E.σ⁻¹ E.θ) (x : E.Mˣ) (a : A)
    (hx : ∀ g, ℓ (gu g x) = if g ∈ D then a else 1) :
    ℓ (E.aa x) = a ^ (D.filter fun g => g ∈ E.H).card := by
  have h1 : ∏ h ∈ E.H, ℓ (gu h x) = a ^ (D.filter fun g => g ∈ E.H).card := by
    simp only [hx]
    rw [Finset.prod_ite_mem, Finset.prod_const, Finset.filter_mem_eq_inter, Finset.inter_comm]
  have h3 : ∀ h ∈ E.H, ℓ (gu (E.σ⁻¹ * h) x) = 1 := fun h hh => by
    rw [hx, if_neg fun hg => hD _ hg (by rw [AlgEquiv.mul_apply, E.mem_H.1 hh])]
  rw [aa_apply, rt_apply, nm_apply]
  simp only [map_div, map_prod, gu_gu]
  rw [h1, Finset.prod_eq_one h3, div_one]

/-- The valuation of `A x` when `x` is a non-unit at `W` only, among the places above. -/
theorem ordv_aa {W : Pl E.M} (hW : E.Out W) {x : E.Mˣ}
    (hx : ∀ W', und ℚ W' = und ℚ W → W' ≠ W → vl W' x = 1) :
    ordv W (E.aa x) = (E.decH W).card * ordv W x := by
  have := E.map_aa ((Kum.lg W).comp (Kum.loc W)) (dec W) (fun g hg => hW g (mem_dec.1 hg)) x
    ((Kum.lg W).comp (Kum.loc W) x) fun g => by
      split_ifs with hg
      · apply Multiplicative.toAdd.injective
        simp only [MonoidHom.comp_apply, Kum.lg_loc, coe_gu, ordv]
        rw [show W.valuation E.M (g x) = W.valuation E.M x from mem_dec.1 hg x]
      · obtain ⟨W', h1, h2⟩ := exists_conjPl g W
        have hne : W' ≠ W := fun e => hg (mem_dec.2 fun y => by rw [← h1, e])
        apply Multiplicative.toAdd.injective
        rw [MonoidHom.comp_apply, Kum.lg_loc, coe_gu, ordv,
          show W.valuation E.M (g x) = 1 from (h1 x).symm.trans (hx W' h2 hne)]
        simp
  have := congrArg Multiplicative.toAdd this
  simp only [MonoidHom.comp_apply, Kum.lg_loc, toAdd_pow, nsmul_eq_mul] at this
  unfold decH; linarith

/-! #### Stability -/

/-- A property of units stable under the operations of the torus. -/
structure Stab (P : E.Mˣ → Prop) : Prop where
  one : P 1
  mul : ∀ x y, P x → P y → P (x * y)
  div : ∀ x y, P x → P y → P (x / y)
  aut : ∀ g x, P x → P (gu g x)

variable {E} in
theorem Stab.tt {P : E.Mˣ → Prop} (hP : E.Stab P) (ρ : E.M ≃ₐ[ℚ] E.M) {x : E.Mˣ} (hx : P x) :
    P (E.tt ρ x) :=
  Finset.prod_induction _ P hP.mul hP.one fun g _ => hP.aut g _ (hP.div _ _ hx (hP.aut ρ x hx))

variable {E} in
theorem Stab.nm {P : E.Mˣ → Prop} (hP : E.Stab P) {x : E.Mˣ} (hx : P x) : P (E.nm x) :=
  Finset.prod_induction _ P hP.mul hP.one fun g _ => hP.aut g _ hx

theorem stab_nr {m k : ℕ} (hk : k ≠ 0) : E.Stab fun x => Nr m k (x : E.M) :=
  ⟨MN.nr_one, fun _ _ => Nr.mul, fun _ _ h h' => by
    rw [Units.val_div_eq_div_val]; exact h.div h' hk, fun g _ => Nr.aut g⟩

theorem stab_unit (v : Place) : E.Stab fun x => ∀ W : Pl E.M, und ℚ W = v → vl W x = 1 :=
  ⟨fun _ _ => by simp, fun _ _ h h' W hW => by rw [Units.val_mul, map_mul, h W hW, h' W hW,
    one_mul], fun _ _ h h' W hW => by rw [Units.val_div_eq_div_val, map_div₀, h W hW, h' W hW,
    div_one], fun g _ h W hW => by
    obtain ⟨W', h1, h2⟩ := exists_conjPl g W
    exact (h1 _).symm.trans (h W' (h2.trans hW))⟩

end Tor

/-- The product formula on the torus of `E`: `ram` is the set of places where the elements
must be deep, and `w` is the absorbing place. -/
structure Recip {n : ℕ} (E : Tor n) (q : ℕ) (c : ∀ v : Place, (Kv v)ˣ → (Kv v)ˣ → ZMod q)
    (w : Place) where
  ram : Finset Place
  not_mem : w ∉ ram
  tame : ∀ v, v ∉ ram → v ≠ w → ¬ v.prime ∣ q
  sink : SymZ (c w)
  k : ℕ
  k_ne : k ≠ 0
  sym : ∀ v, Sym (c v)
  only : ∀ x d : E.Mˣ, Nr (modOf ram) k (x : E.M) → Nr (modOf ram) k (d : E.M) →
    (∀ W : Pl E.M, vl W x ≠ 1 ∨ vl W d ≠ 1 → und ℚ W = w ∨ Spl ℚ E.M (und ℚ W)) →
    ∀ v (hv : Spl ℚ E.M v), v ∉ ram →
    (∀ u (hu : Spl ℚ E.M u), u ≠ v → u ∉ ram → E.term (sp hu) (c u) x d = 0) →
    E.term (sp hv) (c v) x d = 0

end CountCover.Mt

end
end
