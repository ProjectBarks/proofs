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
public import DegreeSixKernel.LatticeDecay.Ei.Plc
public import DegreeSixKernel.LatticeDecay.Ei.Near
public import DegreeSixKernel.LatticeDecay.Ei.Strong
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Local surjectivity of the reduced norm outside the bad places. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.deprecated false

namespace LatticeDecay.Ei

open KernelCore KernelCore.Ord KernelCore.Ap KernelCore.Ob DegreeSixKernel Module NumberField LatticeDecay.Ei.BN
open scoped Quaternion

noncomputable section
variable {Z : Setup} {I : Invol Z} {v : Place} {V : Finset Place}

theorem dm_one {k : ℕ} {x : Z.D} : AM.Dm {v} k x ↔ GD v k x := by simp [AM.Dm]

theorem sm_of_sub {K : Type} [Field K] [NumberField K] {W : Finset Place} {k : ℕ} {x : K}
    (hW : W ⊆ V) (h : Sm (modV V) k x) : Sm (modV W) k x := fun w hw ↦ by
  have e : ∀ U : Finset Place, und w ∈ U → vl w (modV U : K) = vl w ((und w).prime : K) :=
    fun U hU ↦ by
      obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem Place.prime hU
      have ht' : ¬ (und w).prime ∣ t := fun hd ↦ by
        have h2 : (und w).prime ^ 2 ∣ modV U := by
          rw [modV, ht, pow_two]; exact mul_dvd_mul_left _ hd
        have := (vdeep_natCast_iff (v := und w) (modV U) 2).2 h2
        rw [VDeep, AM.valued_modV hU] at this
        simp at this
      rw [modV, ht, Nat.cast_mul, map_mul,
        show vl w (t : K) = 1 by simpa using vlz_one' (w := w) (n := t) (mt Int.natCast_dvd_natCast.1 ht'),
        mul_one]
  have h1 := abv_modV'.1 hw
  have h2 := hW h1
  rw [e W h1, ← e V h2]
  exact h w (abv_modV'.2 h2)

theorem sm_of_each {K : Type} [Field K] [NumberField K] {k : ℕ} {x : K}
    (h : ∀ v ∈ V, Sm (modV {v}) k x) : Sm (modV V) k x := fun w hw ↦ by
  classical
  have hv := abv_modV'.1 hw
  have h1 := h _ hv w (abv_one'.2 rfl)
  rw [modV_single] at h1
  obtain ⟨t, ht⟩ := dvd_modV.2 hv
  have ht' : ¬ (und w).prime ∣ t := fun hd ↦ by
    have h2 : (und w).prime ^ 2 ∣ modV V := by rw [ht, pow_two]; exact mul_dvd_mul_left _ hd
    have := (vdeep_natCast_iff (v := und w) (modV V) 2).2 h2
    rw [VDeep, AM.valued_modV hv] at this
    simp at this
  rwa [ht, Nat.cast_mul, map_mul,
    show vl w (t : K) = 1 by simpa using vlz_one' (w := w) (n := t) (mt Int.natCast_dvd_natCast.1 ht'),
    mul_one]

theorem isIntegral_nat_mul {K : Type} [Field K] {s t : ℕ} {x : K} (h : IsIntegral ℤ ((s : K) * x)) :
    IsIntegral ℤ (((s * t : ℕ) : K) * x) := by
  have := (isIntegral_natCast (R := ℤ) (B := K) t).mul h
  rwa [Nat.cast_mul, mul_comm (s : K), mul_assoc]

namespace Cen
variable (E : Cen I)

theorem da_one {k : ℕ} {x : E.A} : E.DA {v} k x ↔ GD v k (E.ι x) := dm_one

theorem li_of_coeff {x : E.A} (h1 : Sm (modV V) 0 (tr E.F x)) (h2 : Sm (modV V) 0 (mid E.F x))
    (h3 : Sm (modV V) 0 (E.N x)) : E.LI V x := by
  obtain ⟨a, ha0, ha, ha'⟩ := AM.exists_coprime_int E.ιQ h1
  obtain ⟨b, hb0, hb, hb'⟩ := AM.exists_coprime_int E.ιQ h2
  obtain ⟨c, hc0, hc, hc'⟩ := AM.exists_coprime_int E.ιQ h3
  refine ⟨a * b * c, mul_ne_zero (mul_ne_zero ha0 hb0) hc0, (ha.mul_left hb).mul_left hc, ?_⟩
  have i1 := isIntegral_nat_mul (t := b * c) ha'
  have i2 := isIntegral_nat_mul (t := a * c) hb'
  have i3 := isIntegral_nat_mul (t := a * b) hc'
  rw [← mul_assoc] at i1
  rw [show b * (a * c) = a * b * c by ring] at i2
  rw [mul_comm c] at i3
  set s := a * b * c
  refine E.with_sub x fun L _ _ _ f y hL hy ↦ ?_
  subst hy
  have hcv : cval (algebraMap E.F L (tr E.F (f y))) (algebraMap E.F L (mid E.F (f y)))
      (algebraMap E.F L (E.N (f y))) y = 0 := by
    apply f.toRingHom.injective
    change f _ = f _
    simp only [cval, map_sub, map_add, map_mul, map_pow, AlgHom.commutes, map_zero]
    rw [cube_eq_A (F := E.F) (f y), N_apply]
    simp only [Algebra.smul_def]; noncomm_ring
  have hs : IsIntegral ℤ (s : E.F) := isIntegral_natCast s
  have up : ∀ q : E.F, IsIntegral ℤ q → IsIntegral ℤ (algebraMap E.F L q) := fun q hq ↦
    hq.map (algebraMap E.F L).toIntAlgHom
  have := isIntegral_of_cval (up _ i1) (up _ (hs.mul i2)) (up _ ((hs.pow 2).mul i3))
    (x := (s : L) * y) (by
      have := cval_scale (s : L) hcv
      simp only [map_mul, map_pow, map_natCast]
      convert this using 2 <;> ring)
  have := E.isIntegral_ι (this.map f.toRingHom.toIntAlgHom)
  rw [show f.toRingHom.toIntAlgHom ((s : L) * y) = f ((s : L) * y) from rfl, map_mul,
    map_natCast] at this
  rw [Algebra.smul_def, map_natCast]; exact this

theorem nr_N {k : ℕ} {x : E.A} (h : E.DA V k (x - 1)) : Nr (modV V) k (E.N x) :=
  E.with_sub x fun L _ _ _ f y hL hy ↦ by
    subst hy
    rw [E.N_emb f hL]
    have : Nr (modV V) k y := AM.sm_of_dm (E.emb f) (by rw [map_sub, map_one]; rwa [DA, map_sub, map_one] at h)
    exact MN.Nr.norm' this

theorem un1_N {x : E.A} (h : UA v (E.ι x)) : Un1 v (E.N x) :=
  un1_of_sm (E.N_ne fun e ↦ h.1 (by rw [e, map_zero])) (E.sm_N (E.da_one.2 h.2.1))
    (by rw [← N_inv]; exact E.sm_N (E.da_one.2 (by rw [map_inv₀]; exact h.2.2)))

/-- Approximation in `A` with control of the reduced norm. -/
theorem exists_approxN (V : Finset Place) (x : Place → E.A) (hx : ∀ v ∈ V, x v ≠ 0) (k : ℕ) :
    ∃ y : E.A, y ≠ 0 ∧ ∀ v ∈ V, GD v (k + 1 : ℕ) (E.ι ((x v)⁻¹ * y - 1)) ∧
      Nr (modV {v}) (k + 1) (E.N y / E.N (x v)) := by
  rcases V.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · exact ⟨1, one_ne_zero, by simp⟩
  choose b hb using fun v ↦ exists_gd_linear (v := v) (LinearMap.mulLeft ℚ (E.ι (x v))⁻¹)
  obtain ⟨y, hy⟩ := E.exists_approxA V x (k + 1 + V.sup b)
  have key : ∀ v ∈ V, GD v (k + 1 : ℕ) (E.ι ((x v)⁻¹ * y - 1)) := fun v hv ↦ by
    have h1 := hb v _ _ (hy v hv)
    have h2 := Finset.le_sup (f := b) hv
    rw [LinearMap.mulLeft_apply, _root_.mul_sub, inv_mul_cancel₀ (E.ι_ne (hx v hv))] at h1
    rw [map_sub, map_mul, map_inv₀, map_one]
    exact h1.mono (by omega)
  refine ⟨y, fun e ↦ ?_,
    fun v hv ↦ ⟨key v hv, ?_⟩⟩
  · have := key v₀ hv₀
    rw [map_sub, map_one] at this
    exact (ua_of_gd this).1 (by rw [e, mul_zero, map_zero])
  · have := E.nr_N (E.da_one.2 (key v hv))
    rwa [map_mul, N_inv, ← div_eq_inv_mul] at this

/-- The data fixed before `V` is chosen. -/
structure Base where
  S : AM.Md
  two : 2 ∣ S.m
  spl : SplOff E.F E.A S.m
  M : ℕ
  M_ne : M ≠ 0
  conj : ∀ (V : Finset Place) (x : E.A), E.LI V x →
    ∃ g : E.A, g ≠ 0 ∧ E.DA V 0 ((M : E.F) • (g⁻¹ * x * g))
  M_mem : ∀ v : Place, v.prime ∣ M → v ∈ S.V
  ram : ∀ v, Z.Ram v → v ∈ S.V
  big : ∀ v ∉ S.V, 7 < v.prime ∧ ¬ (v.prime : ℤ) ∣ I.r
  int : ∀ v ∉ S.V, ∀ c : E.F, Sm (modV {v}) 0 c → At v (E.ιF c)

theorem exists_int_den : ∃ d : ℕ, d ≠ 0 ∧ ∀ c : E.F, IsIntegral ℤ c → (d : ℚ) • E.ιF c ∈ Z.O := by
  obtain ⟨d, hd, h⟩ := exists_nsmul_mem_all fun i ↦ E.ιF (integralBasis E.F i)
  refine ⟨d, hd, fun c hc ↦ ?_⟩
  let a : 𝓞 E.F := ⟨c, hc⟩
  have e : c = ∑ i, (((RingOfIntegers.basis E.F).repr a i : ℤ) : E.F) * integralBasis E.F i := by
    conv_lhs => rw [← (integralBasis E.F).sum_repr c]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show (integralBasis E.F).repr c i = _ from integralBasis_repr_apply E.F a i,
      Rat.smul_def]
    simp
  rw [e, map_sum, Finset.smul_sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [map_mul, map_intCast, ← zsmul_eq_mul, smul_comm, Nat.cast_smul_eq_nsmul,
    ← natCast_zsmul]
  exact Submodule.smul_mem _ _ (h i)

theorem nonempty_base (hO : OrderApi Z) : Nonempty E.Base := by
  classical
  obtain ⟨M, hM, hconj⟩ := E.exists_conj_li
  obtain ⟨d, hd, hint⟩ := E.exists_int_den
  obtain ⟨m, hm, h2, hs⟩ := exists_splOff (F := E.F) (A := E.A) one_ne_zero
  have hr : I.r.natAbs ≠ 0 := Int.natAbs_ne_zero.2 I.neg.ne
  let Δ := m * M * d * 210 * I.r.natAbs
  have hΔ : Δ ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hm hM) hd) (by norm_num)) hr
  obtain ⟨S, hS, hSΔ⟩ := exists_md' hΔ hO.finite_ram.toFinset
  have hmem : ∀ (v : Place) (n : ℕ), n ∣ Δ → v.prime ∣ n → v ∈ S.V := fun v n hn h ↦
    hSΔ v (abvQ'.2 (h.trans hn))
  have dm : m ∣ Δ := ⟨M * d * 210 * I.r.natAbs, by simp only [Δ]; ring⟩
  have dM : M ∣ Δ := ⟨m * d * 210 * I.r.natAbs, by simp only [Δ]; ring⟩
  have dd : d ∣ Δ := ⟨m * M * 210 * I.r.natAbs, by simp only [Δ]; ring⟩
  have d210 : 210 ∣ Δ := ⟨m * M * d * I.r.natAbs, by simp only [Δ]; ring⟩
  have dr : I.r.natAbs ∣ Δ := dvd_mul_left _ _
  have h2m : 2 ∣ m := (dvd_mul_right 2 1).trans h2
  have hS2 : 2 ∣ S.m := by
    simpa using dvd_modV.2 (hmem (placeOf 2 Nat.prime_two) 2 (h2m.trans dm) (by simp))
  refine ⟨⟨S, hS2,
    fun w hw ↦ hs w fun h ↦ hw (abv_modV'.2 (hmem _ m dm (abvW'.1 h))), M, hM, hconj,
    fun v ↦ hmem v M dM, fun v hv ↦ hS ((Set.Finite.mem_toFinset _).2 hv),
    fun v hv ↦ ⟨?_, fun h ↦ hv (hmem v _ dr (Int.natCast_dvd.1 h))⟩, fun v hv c hc ↦ ?_⟩⟩
  · by_contra hle
    have hp := prime_prime v
    have := hp.two_le
    apply hv (hmem v 210 d210 ?_)
    generalize v.prime = p at *
    interval_cases p <;> first | decide | (exact absurd hp (by decide))
  · obtain ⟨s, hs0, hs', hi⟩ := AM.exists_coprime_int E.ιQ hc
    refine at_of_smul hs0 (not_dvd_of_coprime hs' (Finset.mem_singleton_self v)) ?_
    refine at_of_smul hd (fun h ↦ hv (hmem v d dd h)) ?_
    have := at_of_mem (v := v) (hint _ hi)
    rwa [show E.ιF (s * c) = (s : ℚ) • E.ιF c from AM.map_nat_mul E.ιQ s c] at this

namespace Base
variable {E} (B : E.Base)

theorem spl_of {W : Finset Place} (h : B.S.V ⊆ W) : SplOff E.F E.A (modV W) :=
  fun w hw ↦ B.spl w fun h' ↦ hw (Abv.of_dvd h' (dvd_modV_of_sub h))

theorem two_of {W : Finset Place} (h : B.S.V ⊆ W) : 2 ∣ modV W := B.two.trans (dvd_modV_of_sub h)

theorem deep_of {W : Finset Place} (h : B.S.V ⊆ W) (k : ℕ) :
    ∃ k' : ℕ, ∀ c : E.F, Nr (modV W) (k' + 1) c → ∃ x : E.A, E.N x = c ∧ E.DA W (k + 1) (x - 1) :=
  E.exists_deep ⟨W, B.S.ne.mono h⟩ (B.two_of h) (B.spl_of h) k

/-- **Local surjectivity** outside `B`. -/
theorem exists_unit (hv : v ∉ B.S.V) {x : E.A} (hx : x ≠ 0) (hu : Un1 v (E.N x)) :
    ∃ z : E.A, UA v (E.ι z) ∧ E.N z = E.N x := by
  classical
  obtain ⟨k, hk⟩ := B.deep_of (Finset.subset_insert v B.S.V) 0
  have hc := E.N_ne hx
  obtain ⟨a, ha, h1, h2, h3⟩ := exists_nr_near (A := E.A) (modV_ne {v})
    (fun w hw ↦ B.spl w fun h ↦ hv (abv_one'.1 hw ▸ abv_modV'.1 h)) hc hu.sm hu.inv.sm (k + 1)
  obtain ⟨g, hg, hgM⟩ := B.conj {v} a (E.li_of_coeff h1 h2 h3)
  set b := g⁻¹ * a * g with hbdef
  have hb : E.N b = E.N a := E.N_conj hg a
  have hbu : Un1 v (E.N b / E.N x) := by rw [hb]; exact un1_of_nr ha (Finset.mem_singleton_self v)
  have hb0 : E.N b ≠ 0 := fun e ↦ by
    obtain ⟨w, hw⟩ := exists_und E.F v
    have := hbu w hw; rw [e] at this; simp at this
  have hbu' : Un1 v (E.N b) := by simpa [div_mul_cancel₀ _ hc] using hbu.mul hu
  have hat : At v (E.ι b) := at_of_smul B.M_ne (fun h ↦ hv (B.M_mem v h)) (by
    rw [← ι_nat_smul]; exact E.da_one.1 hgM)
  have hU : UA v (E.ι b) := ua_of_nrd (E.ι_ne (E.ne_of_N hb0)) hat (by
    rw [nrdQ_ι, ← Algebra.norm_inv]
    exact (gq_iff_sm (k := 0)).2 (E.sm_norm hbu'.inv.sm))
  set t := b⁻¹ * x with ht
  have ht0 : t ≠ 0 := mul_ne_zero (inv_ne_zero (E.ne_of_N hb0)) hx
  obtain ⟨y, hy0, hy⟩ := E.exists_approxN (insert v B.S.V) (fun w ↦ if w = v then 1 else t)
    (fun w _ ↦ by split_ifs <;> simp [ht0]) k
  have hyv := hy v (Finset.mem_insert_self _ _)
  simp only [↓reduceIte, inv_one, one_mul, map_one, div_one] at hyv
  have htn : Nr (modV {v}) (k + 1) (E.N t) := by
    rw [ht, map_mul, N_inv, hb, ← div_eq_inv_mul, ← inv_div]
    exact ha.inv k.succ_ne_zero
  obtain ⟨z, hz, hz'⟩ := hk (E.N (y⁻¹ * t)) (sm_of_each fun w hw ↦ by
    change Nr _ _ _
    rw [map_mul, N_inv, ← div_eq_inv_mul]
    by_cases e : w = v
    · subst e; exact htn.div hyv.2 k.succ_ne_zero
    · have := (hy w hw).2
      rw [if_neg e] at this
      rw [← inv_div]; exact this.inv k.succ_ne_zero)
  have hz1 := hz' v (Finset.mem_insert_self _ _)
  rw [map_sub, map_one] at hz1 hyv
  refine ⟨b * y * z, ?_, ?_⟩
  · rw [map_mul, map_mul]; exact (hU.mul (ua_of_gd hyv.1)).mul (ua_of_gd hz1)
  · rw [map_mul, map_mul, hz, ht]
    have := E.N_ne hy0
    simp only [map_mul, N_inv]; field_simp

end Base
end Cen

end

end LatticeDecay.Ei
end
