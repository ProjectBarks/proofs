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
public import DegreeSixKernel.KernelCore.AM.Comm
public import DegreeSixKernel.KernelCore.TR.Deep
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! The transfer for a maximal subfield of `D`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false

namespace KernelCore.AM

open NumberField IsDedekindDomain WithZero TensorProduct DegreeSixKernel KernelCore KernelCore.MN KernelCore.DT KernelCore.Ord KernelCore.Ap KernelCore.TR

noncomputable section
variable {Z : Setup}

/-! ### Continuity -/

section Cont
variable {K : Type} [Field K] [NumberField K]

theorem exists_den (y : K) : ∃ d : ℕ, d ≠ 0 ∧ IsIntegral ℤ ((d : K) * y) := by
  obtain ⟨d, hd, h⟩ := exists_nat_den fun i ↦ (integralBasis K).repr y i
  refine ⟨d, hd, ?_⟩
  rw [← (integralBasis K).sum_repr y, Finset.mul_sum]
  refine IsIntegral.sum _ fun i _ ↦ ?_
  obtain ⟨r, hr⟩ := h i
  obtain ⟨z, rfl⟩ := exists_int_eq r
  have : (d : K) * ((integralBasis K).repr y i • integralBasis K i) =
      (z : K) * (RingOfIntegers.basis K i : K) := by
    rw [integralBasis_apply, Rat.smul_def, ← mul_assoc]
    congr 1
    simpa using congrArg (Rat.cast : ℚ → K) hr.symm
  rw [this]
  exact (isIntegral_intCast z).mul (RingOfIntegers.basis K i).2

theorem exists_coprime_den {m : ℕ} {y : K} (h : Sm m 0 y) :
    ∃ s : ℕ, s ≠ 0 ∧ s.Coprime m ∧ ∃ a : 𝓞 K, (a : K) = s * y := by
  obtain ⟨d, hd, hy⟩ := exists_den y
  obtain ⟨s, t, rfl, hs, ht⟩ := exists_split_coprime m d (Nat.pos_of_ne_zero hd)
  refine ⟨s, left_ne_zero_of_mul hd, hs, ?_⟩
  refine HeightOneSpectrum.mem_integers_of_valuation_le_one K ((s : K) * y) fun (w : Pl K) ↦ ?_
  by_cases hw : Abv m w
  · exact ((sm_natCast s).mul h).le_one hw
  · have ht1 : vl w (t : K) = 1 := le_antisymm (vl_natCast_le w t) (not_lt.1 fun h' ↦ hw (by
      obtain ⟨c, hc⟩ := ht
      have := abv_iff.1 (show Abv t w from h')
      rw [abv_iff]
      refine w.isPrime.mem_of_pow_mem (s * t) ?_
      rw [← Nat.cast_pow, hc, Nat.cast_mul]
      exact Ideal.mul_mem_right _ _ this))
    have := w.valuation_le_one (K := K) (⟨_, hy⟩ : 𝓞 K)
    change vl w (((s * t : ℕ) : K) * y) ≤ 1 at this
    rwa [Nat.cast_mul, mul_right_comm, map_mul, ht1, mul_one] at this

/-- Linear maps out of a number field are continuous. -/
theorem cont_FK (S : Md) {A : Type} [DivisionRing A] [Algebra ℚ A] (F : Flt A) (hF : F.π = S.m)
    (hsc : ∀ q : ℚ, Sm S.m 0 q → ∀ x, F.sm 0 x → F.sm 0 (q • x)) : Cont ℚ (S.FK K) F :=
  cont_of S.m rfl hF (integralBasis K) 0 fun c hc ↦ by
    obtain ⟨s, hs0, hs, a, ha⟩ := exists_coprime_den (m := S.m) hc
    have hs' : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hs0
    refine ⟨fun i ↦ (s : ℚ)⁻¹ * ((RingOfIntegers.basis K).repr a i : ℤ), ?_, fun i x hx ↦ ?_⟩
    · have hs'' : (s : K) ≠ 0 := Nat.cast_ne_zero.2 hs0
      apply mul_left_cancel₀ hs''
      rw [pow_zero, one_mul, ← ha, Finset.mul_sum]
      conv_lhs => rw [← (integralBasis K).sum_repr (a : K)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integralBasis_repr_apply, Rat.smul_def, Rat.smul_def, ← mul_assoc]
      congr 1
      push_cast; field_simp; simp
    · refine hsc _ (fun v hv ↦ ?_) x hx
      rw [pow_zero, map_mul, map_inv₀, vl_coprime hs hv, inv_one, one_mul]
      exact vl_intCast_le v _

end Cont

theorem cont_F (S : Md) (K : Type) [Field K] [NumberField K] : Cont ℚ (S.FK K) (S.F Z) :=
  cont_FK (K := K) S (S.F Z) rfl fun q hq x hx v hv ↦ by
    have := GD.smul (sm_modV.1 hq v hv) (hx v hv)
    rwa [Nat.cast_zero, add_zero] at this

theorem cont_FF (S : Md) (K K' : Type) [Field K] [NumberField K] [Field K'] [NumberField K'] :
    Cont ℚ (S.FK K) (S.FK K') :=
  cont_FK (K := K) S (S.FK K') rfl fun q hq x hx ↦ by
    rw [Algebra.smul_def]; exact Sm.mul_left ((sm_algebraMap_iff (L := K')).2 hq) hx

/-! ### Transfer -/

/-- The transfer statement for a splitting field `K`. -/
def Transfers (S : Md) {Q : Type} [CommGroup Q] (H : Hom (S.F Z) Q) (K : Type) [Field K]
    [NumberField K] : Prop :=
  ∀ (L E : Type) [Field L] [NumberField L] [Field E] [NumberField E] [Algebra K E]
    [Algebra L E], Gen K L E → Module.finrank L E = Module.finrank ℚ K → ∀ f : L →ₐ[ℚ] Z.D,
    ∃ a, ∀ z : E, Nr S.m a z → nrdQ (f (Algebra.norm L z)) = 1 →
      H.φ (f (Algebra.norm L z)) = 1

/-- A root of unity that is the norm of a deep element is `1`. -/
theorem exists_eq_one_of_pow (S : Md) (K : Type) [Field K] [NumberField K] {r : ℕ} (hr : r ≠ 0) :
    ∃ c, ∀ γ : K, Nr S.m c γ → Algebra.norm ℚ γ ^ r = 1 → Algebra.norm ℚ γ = 1 := by
  have hr' : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hr
  obtain ⟨b, hb⟩ := (S.FK ℚ).bd (r : ℚ)⁻¹
  refine ⟨2 * b + 1, fun γ hγ h ↦ ?_⟩
  obtain ⟨b', hb'⟩ := (S.FK ℚ).bd (2 : ℚ)⁻¹
  have h1 : (S.FK ℚ).nr (1 + b') (Algebra.norm ℚ γ) :=
    nr_of_pow hr' hb (Nr.norm' (L := ℚ) hγ) (by rw [h]; exact (S.FK ℚ).nr_one _)
  rcases (pow_eq_one_iff_of_ne_zero hr).1 h with h2 | ⟨h2, -⟩
  · exact h2
  · have h3 := (S.FK ℚ).bdR hb' h1
    rw [h2, show (-1 - 1) * (2 : ℚ)⁻¹ = 0 - 1 by norm_num] at h3
    exact absurd rfl ((S.FK ℚ).ne (k := 0) (x := 0) h3)

theorem transfers (S : Md) {Q : Type} [CommGroup Q] (H : Hom (S.F Z) Q) {K : Type} [Field K]
    [NumberField K] [IsGalois ℚ K] (C : Cyc ℚ K) (e₀ : K ⊗[ℚ] Z.D ≃ₐ[K] Mx Z.n K) :
    Transfers S H K := by
  intro L E _ _ _ _ _ _ hE hf f
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (n_ne Z)
  let e : K ⊗[ℚ] Z.D ≃ₐ[K] Mx (n + 1) K := e₀.trans (Matrix.reindexAlgEquiv K K (finCongr hn))
  have hdet : ∀ w, (e w).det = nrdB w := fun w ↦ by
    rw [← det_algEquiv e₀]; exact Matrix.det_reindex_self _ _
  obtain ⟨c, h90⟩ := C.h90 S.hm
  exact exists_kill (G := S.FK K) (cont_F S K) (cont_FF S K K) S.m rfl
    (exists_eq_one_of_pow S K (Nat.succ_ne_zero n))
    (Module.finBasis ℚ K) e C.σ (fun w ↦ by rw [hdet, hdet, nrdB_map]; rfl) nrdQ
    (fun x hx ↦ nrdQ_eq_zero.not.2 hx) (fun a ↦ by rw [nrdQ_algebraMap, hn])
    ⟨c, fun a x hx h ↦ let ⟨u, _, hu, h'⟩ := h90 a x hx h; ⟨u, hu, hu.aut C.σ, h'⟩⟩ H
    (cont_F S E) (cont_FF S E K) hE hf f

/-! ### Deepening -/

/-- The norm of `L`, as an endomorphism of `L`. -/
def nrmL (L : Type) [Field L] [NumberField L] : L →* L :=
  (algebraMap ℚ L).toMonoidHom.comp (Algebra.norm ℚ)

theorem nrmL_apply {L : Type} [Field L] [NumberField L] (x : L) :
    nrmL L x = algebraMap ℚ L (Algebra.norm ℚ x) := rfl

/-- Deepening modulo `r`-th powers of norm one elements, uniformly in the subfield. -/
theorem exists_deepen_ker (S : Md) {r : ℕ} (hr : r ≠ 0) (a : ℕ) :
    ∃ c₀, ∀ (L : Type) [Field L] [NumberField L] (f : L →ₐ[ℚ] Z.D),
      Module.finrank ℚ L = Z.n → ∀ d : L, Algebra.norm ℚ d = 1 → (S.F Z).nr c₀ (f d) →
      ∀ c, ∃ s : L, (S.F Z).nr (a + 1) (f s) ∧ Algebra.norm ℚ s = 1 ∧ Nr S.m c (d * s ^ r) := by
  obtain ⟨b, hb⟩ := (S.F Z).bd ((Z.n * r : ℕ) : Z.D)⁻¹
  refine ⟨a + 2 * b + 1 + 1 + 3 * b, fun L _ _ f hL d hd1 hd c ↦ ?_⟩
  let P := pull (S.F Z) f.toRingHom S.m rfl
  have hP : ∀ {a : ℕ} {x : L}, P.nr a x ↔ (S.F Z).nr a (f x) := nr_pull
  have h1 : ∀ x, nrmL L x = 1 ↔ Algebra.norm ℚ x = 1 := fun x ↦ by
    rw [nrmL_apply, map_eq_one_iff _ (algebraMap ℚ L).injective]
  obtain ⟨s, hs, hs1, h⟩ := deepen_ker (F := P) (b := b) (r := r) (a := a) (nrmL L) (n := Z.n)
    (fun x ↦ by rw [nrmL_apply, nrmL_apply, Algebra.norm_algebraMap, hL, map_pow])
    (fun a x hx ↦ hP.2 fun v hv ↦ by
      have := (sm_modV.1 (Nr.norm' (L := ℚ) (nr_of_nr f S (hP.1 hx))) v hv).smul1 (Z := Z)
      rwa [nrmL_apply, AlgHom.commutes, ← map_one (algebraMap ℚ Z.D), ← map_sub,
        Algebra.algebraMap_eq_smul_one])
    (Nat.cast_ne_zero.2 (mul_ne_zero (n_ne Z) hr))
    (show (S.F Z).sm 0 (f ((S.m : L) ^ b * ((Z.n * r : ℕ) : L)⁻¹)) by
      rw [map_mul, map_pow, map_inv₀, map_natCast, map_natCast]; exact hb)
    ((h1 d).2 hd1) (hP.2 hd) c
  exact ⟨s, hP.1 hs, (h1 s).1 hs1, nr_of_nr f S (hP.1 h)⟩

end
end KernelCore.AM
end
