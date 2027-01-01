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
public import DegreeSixKernel.KernelCore.MN.Base
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Adjusting a preimage under the norm of a cyclic extension to be close to `1` -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false

namespace KernelCore.MN

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero
open Matrix

noncomputable section
section Inv

variable {K : Type} [Field K] [NumberField K] {m f : ℕ}

theorem sm_det {V : Matrix (Fin f) (Fin f) K} (hV : ∀ i j, Sm m 0 (V i j)) : Sm m 0 V.det := by
  rw [det_apply']
  exact sm_sum _ _ fun τ _ ↦ (sm_intCast _).mul (sm_prod _ _ fun i _ ↦ hV _ _)

theorem sm_adjugate {V : Matrix (Fin f) (Fin f) K} (hV : ∀ i j, Sm m 0 (V i j)) (i j : Fin f) :
    Sm m 0 (V.adjugate i j) := by
  rw [adjugate_apply]
  refine sm_det fun a b ↦ ?_
  rw [updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]; split_ifs
    · exact sm_one
    · exact sm_zero _ _
  · exact hV _ _

/-- If `V` is integral above `m`, then `|det V · x_j| ≤ max_i |(V x)_i|`. -/
theorem exists_ge_mulVec {V : Matrix (Fin f) (Fin f) K} (hV : ∀ i j, Sm m 0 (V i j))
    (x : Fin f → K) {w : Pl K} (hw : Abv m w) (j : Fin f) :
    ∃ i, vl w (V.det * x j) ≤ vl w (∑ l, V i l * x l) := by
  have : Nonempty (Fin f) := ⟨j⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ
    (fun i ↦ vl w (∑ l, V i l * x l)) Finset.univ_nonempty
  refine ⟨i, ?_⟩
  have e : V.det * x j = ∑ l, V.adjugate j l * ∑ l', V l l' * x l' := by
    change _ = (V.adjugate *ᵥ (V *ᵥ x)) j
    rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]; rfl
  rw [e]
  refine Valuation.map_sum_le _ fun l _ ↦ ?_
  rw [map_mul]
  exact (mul_le_of_le_one_left' ((sm_adjugate hV j l).le_one hw)).trans (hi l (Finset.mem_univ _))

theorem sm_vandermonde {v : Fin f → K} (hv : ∀ i, Sm m 0 (v i)) (i j : Fin f) :
    Sm m 0 (vandermonde v i j) := (hv i).pow _

/-- A uniform bound for Vandermonde determinants on distinct nodes below `M`. -/
theorem exists_vandermonde_bound (hm : m ≠ 0) (f M : ℕ) :
    ∃ l : ℕ, ∀ v : Fin f → Fin M, Function.Injective v → ∀ w : Pl K, Abv m w →
      vl w (m : K) ^ l ≤ vl w (vandermonde fun i ↦ ((v i : ℕ) : K)).det := by
  classical
  obtain ⟨l, hl⟩ := exists_bound (Finset.univ : Finset (Fin f → Fin M))
    (fun v l ↦ Function.Injective v → ∀ w : Pl K, Abv m w →
      vl w (m : K) ^ l ≤ vl w (vandermonde fun i ↦ ((v i : ℕ) : K)).det)
    (fun v a b hab h hv w hw ↦ (pow_vl_anti w m hab).trans (h hv w hw)) fun v _ ↦ by
      by_cases hv : Function.Injective v
      · obtain ⟨l, hl⟩ := exists_lower hm (det_vandermonde_ne_zero_iff.2
          (show Function.Injective fun i ↦ ((v i : ℕ) : K) from
            fun a b h ↦ hv (Fin.ext (Nat.cast_injective h))))
        exact ⟨l, fun _ ↦ hl⟩
      · exact ⟨0, fun h ↦ absurd h hv⟩
  exact ⟨l, fun v ↦ hl v (Finset.mem_univ _)⟩

/-- One integer combination of given vectors is large at every place above `m`. -/
theorem exists_comb (hm : m ≠ 0) (f l : ℕ) :
    ∃ l' : ℕ, ∀ r : Fin f → K,
      (∀ w : Pl K, Abv m w → ∃ j, vl w (m : K) ^ l ≤ vl w (r j)) →
      ∃ c : ℕ, ∀ w : Pl K, Abv m w → vl w (m : K) ^ l' ≤ vl w (∑ j : Fin f, (c : K) ^ (j : ℕ) * r j) := by
  classical
  let W := abvSet K m
  let M := W.card * f + 1
  obtain ⟨l₁, hl₁⟩ := exists_vandermonde_bound (K := K) hm f M
  refine ⟨l + l₁, fun r hr ↦ ?_⟩
  let P (c : Fin M) : K := ∑ j : Fin f, ((c : ℕ) : K) ^ (j : ℕ) * r j
  let bad (w : Pl K) : Finset (Fin M) :=
    Finset.univ.filter fun c ↦ vl w (P c) < vl w (m : K) ^ (l + l₁)
  have hcard : ∀ w ∈ W, (bad w).card ≤ f := fun w hw ↦ by
    have hw' := (mem_abvSet hm).1 hw
    by_contra hc
    obtain ⟨v⟩ := Function.Embedding.nonempty_of_card_le (α := Fin f) (β := bad w)
      (by simpa using (not_le.1 hc).le)
    let u : Fin f → Fin M := fun i ↦ v i
    have hu : Function.Injective u := fun a b h ↦ v.injective (Subtype.ext h)
    obtain ⟨j, hj⟩ := hr w hw'
    obtain ⟨i, hi⟩ := exists_ge_mulVec (sm_vandermonde (v := fun i ↦ ((u i : ℕ) : K))
      fun i ↦ sm_natCast _) r hw' j
    have hbad := (Finset.mem_filter.1 (v i).2).2
    refine hbad.not_ge (le_trans ?_ hi)
    rw [pow_add, map_mul, mul_comm]
    exact mul_le_mul' (hl₁ u hu w hw') hj
  have hlt : (W.biUnion bad).card < (Finset.univ : Finset (Fin M)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact Nat.lt_succ_of_le (Finset.card_biUnion_le.trans
      ((Finset.sum_le_sum hcard).trans (by simp)))
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨c, fun w hw ↦ not_lt.1 fun h ↦ hc ?_⟩
  exact Finset.mem_biUnion.2 ⟨w, (mem_abvSet hm).2 hw, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩

end Inv

/-! ### Cyclic extensions -/

/-- Partial norms `t σ(t) ⋯ σ^(i-1)(t)`. -/
def pp {F K : Type} [Field F] [Field K] [Algebra F K] (σ : K ≃ₐ[F] K) (t : K) : ℕ → K
  | 0 => 1
  | i + 1 => t * σ (pp σ t i)

/-- The Hilbert 90 resolvent. -/
def res {F K : Type} [Field F] [Field K] [Algebra F K] (σ : K ≃ₐ[F] K) (f : ℕ) (t s : K) : K :=
  ∑ i ∈ Finset.range f, pp σ t i * (σ ^ i) s

section CycAlg

variable {F K : Type} [Field F] [Field K] [Algebra F K] (σ : K ≃ₐ[F] K)

theorem pp_succ' (t : K) (i : ℕ) : pp σ t (i + 1) = pp σ t i * (σ ^ i) t := by
  induction i with
  | zero => simp [pp]
  | succ i ih =>
    change t * σ (pp σ t (i + 1)) = _
    rw [show pp σ t (i + 1) * (σ ^ (i + 1)) t = t * σ (pp σ t i) * (σ ^ (i + 1)) t from rfl, ih,
      map_mul, ← mul_assoc, pow_succ' σ i]; rfl

theorem pp_eq_prod (t : K) (i : ℕ) : pp σ t i = ∏ l ∈ Finset.range i, (σ ^ l) t := by
  induction i with
  | zero => rfl
  | succ i ih => rw [pp_succ', ih, Finset.prod_range_succ]

theorem res_eq_aux (f : ℕ) (t s : K) :
    t * σ (res σ f t s) + s = res σ f t s + pp σ t f * (σ ^ f) s := by
  induction f with
  | zero => simp [res, pp]
  | succ f ih =>
    have e : res σ (f + 1) t s = res σ f t s + pp σ t f * (σ ^ f) s := Finset.sum_range_succ _ _
    have e2 : (σ ^ (f + 1)) s = σ ((σ ^ f) s) := by rw [pow_succ']; rfl
    rw [e, map_add, map_mul, e2, show pp σ t (f + 1) = t * σ (pp σ t f) from rfl]
    linear_combination ih

theorem res_natCast_mul (f : ℕ) (t s : K) (c : ℕ) : res σ f t (c * s) = c * res σ f t s := by
  simp only [res, map_mul, map_natCast, Finset.mul_sum, mul_left_comm]

theorem res_sum {ι : Type} (f : ℕ) (t : K) (S : Finset ι) (g : ι → K) :
    res σ f t (∑ i ∈ S, g i) = ∑ i ∈ S, res σ f t (g i) := by
  simp only [res, map_sum, Finset.mul_sum]
  exact Finset.sum_comm

end CycAlg

/-- A generator of the Galois group of a cyclic extension of degree `f`. -/
structure Cyc (F K : Type) [Field F] [Field K] [Algebra F K] where
  σ : K ≃ₐ[F] K
  f : ℕ
  gen : ∀ τ : K ≃ₐ[F] K, τ ∈ Subgroup.zpowers σ
  ord : orderOf σ = f

theorem nonempty_cyc (F K : Type) [Field F] [Field K] [Algebra F K] [IsCyclic (K ≃ₐ[F] K)] :
    Nonempty (Cyc F K) :=
  let ⟨σ, h⟩ := IsCyclic.exists_generator (α := K ≃ₐ[F] K); ⟨⟨σ, _, h, rfl⟩⟩

namespace Cyc

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  [IsGalois F K] (C : Cyc F K)

theorem rank : Module.finrank F K = C.f := by
  rw [← C.ord, orderOf_eq_card_of_forall_mem_zpowers C.gen, IsGalois.card_aut_eq_finrank]

theorem pos : 0 < C.f := C.rank ▸ Module.finrank_pos

theorem pow_f : C.σ ^ C.f = 1 := C.ord ▸ pow_orderOf_eq_one _

theorem inj : Function.Injective fun i : Fin C.f ↦ C.σ ^ (i : ℕ) := fun i j h ↦
  Fin.ext (pow_injOn_Iio_orderOf (show (i : ℕ) < orderOf C.σ by rw [C.ord]; exact i.2)
    (show (j : ℕ) < orderOf C.σ by rw [C.ord]; exact j.2) h)

theorem bij : Function.Bijective fun i : Fin C.f ↦ C.σ ^ (i : ℕ) :=
  (Fintype.bijective_iff_injective_and_card _).2
    ⟨C.inj, by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank,
      C.rank]⟩

theorem pp_f (t : K) : pp C.σ t C.f = algebraMap F K (Algebra.norm F t) := by
  rw [Algebra.norm_eq_prod_automorphisms, pp_eq_prod, ← Fin.prod_univ_eq_prod_range]
  exact Fintype.prod_bijective _ C.bij _ _ fun _ ↦ rfl

theorem res_eq (t s : K) : t * C.σ (res C.σ C.f t s) - res C.σ C.f t s =
    (algebraMap F K (Algebra.norm F t) - 1) * s := by
  have := res_eq_aux C.σ C.f t s
  rw [C.pp_f, C.pow_f, AlgEquiv.one_apply] at this
  linear_combination this

variable {m : ℕ}

/-- A choice of `s` for which the resolvent is not too small anywhere above `m`. -/
theorem exists_res (hm : m ≠ 0) : ∃ l : ℕ, ∀ t : K, ∃ s : K, Sm m 0 s ∧
    ∀ w : Pl K, Abv m w → vl w (m : K) ^ l ≤ vl w (res C.σ C.f t s) := by
  obtain ⟨θ₀, hθ₀⟩ := Field.exists_primitive_element F K
  obtain ⟨j, hj⟩ := exists_sm_mul hm θ₀
  set θ := (m : K) ^ j * θ₀ with hθ
  have hdist : Function.Injective fun i : Fin C.f ↦ (C.σ ^ (i : ℕ)) θ := by
    intro a b h
    refine C.inj (AlgEquiv.coe_toAlgHom_injective ?_)
    have h0 : (C.σ ^ (a : ℕ)) θ₀ = (C.σ ^ (b : ℕ)) θ₀ := by
      simp only [hθ, map_mul, map_pow, map_natCast] at h
      exact mul_left_cancel₀ (natCast_pow_ne_zero hm j) h
    refine AlgHom.ext_of_adjoin_eq_top (s := {θ₀}) ?_ (by simpa using h0)
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic θ₀), hθ₀]; rfl
  let V := vandermonde fun i : Fin C.f ↦ (C.σ ^ (i : ℕ)) θ
  have hV : ∀ a b, Sm m 0 (Vᵀ a b) := fun a b ↦ sm_vandermonde (fun i ↦ hj.aut _) b a
  obtain ⟨l, hl⟩ := exists_lower hm (x := Vᵀ.det) (by
    rw [det_transpose]; exact det_vandermonde_ne_zero_iff.2 hdist)
  obtain ⟨l', hl'⟩ := exists_comb (K := K) hm C.f l
  refine ⟨l', fun t ↦ ?_⟩
  obtain ⟨c, hc⟩ := hl' (fun b ↦ res C.σ C.f t (θ ^ (b : ℕ))) fun w hw ↦ by
    obtain ⟨b, hb⟩ := exists_ge_mulVec hV (fun a ↦ pp C.σ t a) hw ⟨0, C.pos⟩
    refine ⟨b, (hl w hw).trans (le_trans (by simp [pp]) (hb.trans_eq ?_))⟩
    simp only [res, map_pow, ← Fin.sum_univ_eq_sum_range]
    exact congrArg _ (Finset.sum_congr rfl fun a _ ↦ mul_comm _ _)
  refine ⟨∑ b : Fin C.f, ((c ^ (b : ℕ) : ℕ) : K) * θ ^ (b : ℕ),
    sm_sum _ _ fun b _ ↦ (sm_natCast _).mul (hj.pow _), fun w hw ↦ ?_⟩
  simp only [res_sum, res_natCast_mul]
  simpa only [Nat.cast_pow] using hc w hw

/-- **Adjustment.** -/
theorem adjust (C : Cyc F K) (hm : m ≠ 0) : ∃ b : ℕ, ∀ (k : ℕ) (α : K) (d : F), Algebra.norm F α = d →
    Nr m (b + k + 1) d → ∃ α' : K, Algebra.norm F α' = d ∧ Nr m k α' := by
  obtain ⟨b, hb⟩ := exists_deepen (K := F) hm C.pos.ne'
  obtain ⟨l, hl⟩ := C.exists_res hm
  refine ⟨b, fun k α d hα hd ↦ ?_⟩
  by_cases hne : ∃ v : Pl F, Abv m v
  swap
  · exact ⟨α, hα, fun w hw ↦ absurd ⟨_, (abv_under w).2 hw⟩ hne⟩
  obtain ⟨q, hq, hdq⟩ := hb (k + 1) d hd (k + 1 + l)
  have hq0 : q ≠ 0 := nr_ne_zero hq (Nat.succ_ne_zero k) hne
  set Q := algebraMap F K q with hQ
  have hQ0 : Q ≠ 0 := (map_ne_zero _).2 hq0
  have hN : Algebra.norm F (α * Q) = d * q ^ C.f := by
    rw [map_mul, hα, hQ, Algebra.norm_algebraMap, C.rank]
  rw [← hN] at hdq
  obtain ⟨s, hs, hu⟩ := hl (α * Q)
  set u := res C.σ C.f (α * Q) s with hu'
  have hne' : ∃ w : Pl K, Abv m w := by
    obtain ⟨v, hv⟩ := hne
    obtain ⟨w, _⟩ := exists_above K v
    exact ⟨w, (abv_liesOver v w).2 hv⟩
  have hu0 : u ≠ 0 := by
    obtain ⟨w, hw⟩ := hne'
    rintro e
    have := hu w hw
    rw [e, map_zero, nonpos_iff_eq_zero] at this
    exact pow_vl_ne_zero hm w l this
  have h1 : Nr m (k + 1) (α * Q * C.σ u / u) := fun w hw ↦ by
    have e : α * Q * C.σ u / u - 1 = (algebraMap F K (Algebra.norm F (α * Q)) - 1) * s / u := by
      rw [← C.res_eq, ← hu']; field_simp
    rw [e, map_div₀, div_le_iff₀ (lt_of_lt_of_le
      (zero_lt_iff.2 (pow_vl_ne_zero hm w l)) (hu w hw)), map_mul]
    have := (sm_algebraMap_iff (L := K)).2 hdq w hw
    rw [map_sub, map_one, pow_add] at this
    exact ((mul_le_of_le_one_right' (hs.le_one hw)).trans this).trans
      (mul_le_mul' le_rfl (hu w hw))
  have h2 : Nr m (k + 1) Q := (nr_algebraMap_iff).2 hq
  refine ⟨α * Q * C.σ u / u / Q, ?_, (h1.div h2 (by omega)).mono (Nat.le_succ k)⟩
  have hNu : Algebra.norm F u ≠ 0 := Algebra.norm_ne_zero_iff.2 hu0
  have hNQ : Algebra.norm F Q ≠ 0 := Algebra.norm_ne_zero_iff.2 hQ0
  simp only [div_eq_mul_inv, map_mul, Algebra.norm_inv, Algebra.norm_eq_of_algEquiv, hα]
  field_simp

theorem nr_pp {k : ℕ} {t : K} (ht : Nr m k t) (i : ℕ) : Nr m k (pp C.σ t i) := by
  rw [pp_eq_prod]; exact nr_prod _ _ fun l _ ↦ ht.aut _

/-- Hilbert 90 near `1`. -/
theorem h90 (C : Cyc F K) (hm : m ≠ 0) : ∃ b : ℕ, ∀ (k : ℕ) (x : K), Algebra.norm F x = 1 →
    Nr m (b + k + 1) x → ∃ u : K, u ≠ 0 ∧ Nr m k u ∧ x * C.σ u = u := by
  obtain ⟨b, hb⟩ := exists_sm_mul hm (1 / (C.f : K))
  refine ⟨b, fun k x hx hn ↦ ?_⟩
  have hf : (C.f : K) ≠ 0 := Nat.cast_ne_zero.2 C.pos.ne'
  by_cases hne : ∃ w : Pl K, Abv m w
  swap
  · have : IsCyclic (K ≃ₐ[F] K) := ⟨⟨C.σ, C.gen⟩⟩
    obtain ⟨u, hu⟩ := groupCohomology.exists_div_of_norm_eq_one C.gen hx
    refine ⟨u, u.ne_zero, fun w hw ↦ absurd ⟨w, hw⟩ hne, ?_⟩
    have : C.σ u ≠ 0 := (map_ne_zero _).2 u.ne_zero
    rw [← hu]; field_simp
  have hu : Nr m (k + 1) (res C.σ C.f x 1 * (1 / (C.f : K))) := by
    have e : res C.σ C.f x 1 * (1 / (C.f : K)) - 1 =
        (∑ i ∈ Finset.range C.f, (pp C.σ x i - 1)) * (1 / (C.f : K)) := by
      simp only [res, map_one, mul_one, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
      field_simp
    rw [Nr, e]
    exact (sm_sum _ _ fun i _ ↦ (C.nr_pp hn i).mono (by omega)).mul_bd hm hb
  refine ⟨_, nr_ne_zero hu (by omega) hne, hu.mono (by omega), ?_⟩
  have := C.res_eq x 1
  rw [hx, map_one, sub_self, zero_mul, sub_eq_zero] at this
  rw [map_mul, ← mul_assoc, this]; simp

end Cyc

end
end KernelCore.MN
end
