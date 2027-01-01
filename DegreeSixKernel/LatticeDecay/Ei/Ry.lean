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
public import DegreeSixKernel.LatticeDecay.Dn.IdeleApprox
public import DegreeSixKernel.LatticeDecay.Ei.BN.Core
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! Approximation with support in the unramified places of prime norm. These have density one
in every number field, so they generate every ray class group. -/

set_option autoImplicit false
set_option linter.all false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

noncomputable section

namespace LatticeDecay.Ei.Ry

open NumberField IsDedekindDomain Filter TauCeti.GlobalNumberFields
open scoped Topology
open Classical LatticeDecay.Dn

variable {L : Type} [Field L] [NumberField L]

/-- The unramified places of prime norm outside `B`. -/
def good (B : Finset (Plc ℚ)) : Set (Plc L) :=
  {w | (Ideal.absNorm w.asIdeal).Prime ∧
    w.under (𝓞 ℚ) ∉ NumberField.Chebotarev.ramifiedPrimes ℚ L ∧ w.under (𝓞 ℚ) ∉ B}

theorem upperDense_good (B : Finset (Plc ℚ)) (T : Finset (Plc L)) :
    UpperDense 1 (good B \ (T : Set (Plc L))) := by
  obtain ⟨M, hM⟩ := exists_abs_zall_sub_lam_le L
  let F : Finset (Plc L) := T ∪ (HeightOneSpectrum.primesAbove_finite (𝓞 ℚ) (𝓞 L)
    (B ∪ NumberField.Chebotarev.ramifiedPrimes ℚ L).finite_toSet).toFinset
  refine ⟨M + 2 * Module.finrank ℚ L + F.card, (hM.and self_mem_nhdsWithin).frequently.mono ?_⟩
  rintro s ⟨h, hs⟩
  have hs : 1 < s := hs
  have h1 := zs_le_add_sum (Set.univ : Set (Plc L)) (good B \ (T : Set (Plc L)))
    ({true, false} : Finset Bool)
    (fun b => if b then TauCeti.higherDegreePrimes L else (F : Set (Plc L))) (fun v _ => by
      by_cases hp : (Ideal.absNorm v.asIdeal).Prime
      swap
      · exact Or.inr ⟨true, by simp, TauCeti.mem_higherDegreePrimes_iff_not_prime_absNorm.2 hp⟩
      by_cases hF : v ∈ F
      · exact Or.inr ⟨false, by simp, hF⟩
      simp only [F, Finset.mem_union, Set.Finite.mem_toFinset,
        HeightOneSpectrum.mem_primesAbove_iff, Finset.mem_coe, not_or] at hF
      exact Or.inl ⟨⟨hp, hF.2.2, hF.2.1⟩, hF.1⟩) hs
  rw [Finset.sum_pair (by decide)] at h1
  simp only [↓reduceIte, Bool.false_eq_true] at h1
  have h2 := zs_finset_le F (s := s) (by linarith)
  have h3 := TauCeti.primeIdealZetaSum_higherDegreePrimes_le (K := L) hs.le
  rw [abs_le] at h
  simp only [zall, zs, Nat.cast_one, div_one] at *
  linarith

/-- Every idele agrees, up to a principal idele, with one that is deep on `T` and a unit
outside `T` and the good places. -/
theorem exists_idele_approx (B : Finset (Plc ℚ)) (T : Finset (Plc L)) (m : ℕ)
    (x : IdeleGroup (𝓞 L) L) :
    ∃ α : Lˣ, (∀ v ∈ T, Valued.v (((v.ideleFiniteCoord
        (IdeleGroup.unitEmbedding (𝓞 L) L α * x) : (v.adicCompletion L)ˣ) :
          v.adicCompletion L) - 1) ≤ WithZero.exp (-(m : ℤ))) ∧
      ∀ v, v ∉ T → v ∉ good B → Valued.v (((v.ideleFiniteCoord
        (IdeleGroup.unitEmbedding (𝓞 L) L α * x) : (v.adicCompletion L)ˣ) :
          v.adicCompletion L)) = 1 := by
  have htop : (supp (good B \ (T : Set (Plc L)))).map (rc (md T m)) = ⊤ :=
    Subgroup.index_eq_one.1 (le_antisymm (index_supp_le one_pos (upperDense_good B T)
      fun v hv => hv.2) (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite))
  obtain ⟨y, hy, hyx⟩ : rc (md T m) x ∈ (supp (good B \ (T : Set (Plc L)))).map (rc (md T m)) :=
    htop ▸ Subgroup.mem_top _
  have h0 : ((x * y⁻¹ : IdeleGroup (𝓞 L) L) : IdeleClassGroup (𝓞 L) L) ∈
      raySubgroup (md T m) := by
    rw [← ker_rayClassQuotient, MonoidHom.mem_ker]
    change rc (md T m) _ = 1
    rw [map_mul, map_inv, hyx, mul_inv_cancel]
  obtain ⟨z, hz, _, ⟨β, rfl⟩, e⟩ := Subgroup.mem_sup.1 (mk_mem_raySubgroup_iff.1 h0)
  have hz' : IdeleGroup.unitEmbedding (𝓞 L) L β⁻¹ * x * y⁻¹ ∈
      ideleCongruenceSubgroup (md T m) := by
    rwa [mul_assoc, ← e, map_inv, mul_left_comm, inv_mul_cancel, mul_one]
  obtain ⟨h1, h2, -⟩ := mem_ideleCongruenceSubgroup_iff.1 hz'
  have hc : ∀ v : Plc L, v ∉ good B \ (T : Set (Plc L)) →
      v.ideleFiniteCoord (IdeleGroup.unitEmbedding (𝓞 L) L β⁻¹ * x * y⁻¹) =
        v.ideleFiniteCoord (IdeleGroup.unitEmbedding (𝓞 L) L β⁻¹ * x) := fun v hv => by
    rw [map_mul _ _ y⁻¹, map_inv _ y, hy v hv, inv_one, mul_one]
  refine ⟨β⁻¹, fun v hv => ?_, fun v hv hw => ?_⟩
  · have hpow : v.asIdeal ^ (m + 1) ∣ (md T m).finitePart := Finset.dvd_prod_of_mem _ hv
    have hexp := (Modulus.pow_dvd_finitePart_iff_le_exponent (md T m) v).1 hpow
    have h := (h2 v (dvd_md.2 hv)).trans (WithZero.exp_le_exp.2 (show -(↑((md T m).exponent v) : ℤ)
      ≤ -(m : ℤ) by omega))
    rwa [hc v fun h => h.2 hv] at h
  · have h := h1 v (mt dvd_md.1 hv)
    rwa [hc v fun h => hw h.1] at h

theorem exists_of_rc_eq_one {T : Finset (Plc L)} {j : ℕ} {x : IdeleGroup (𝓞 L) L}
    (h : rc (md T j) x = 1) :
    ∃ α : Lˣ, (∀ v ∈ T, Valued.v (((v.ideleFiniteCoord
        (IdeleGroup.unitEmbedding (𝓞 L) L α * x) : (v.adicCompletion L)ˣ) :
          v.adicCompletion L) - 1) ≤ WithZero.exp (-(j : ℤ))) ∧
      ∀ v, v ∉ T → Valued.v (((v.ideleFiniteCoord
        (IdeleGroup.unitEmbedding (𝓞 L) L α * x) : (v.adicCompletion L)ˣ) :
          v.adicCompletion L)) = 1 := by
  have h0 : (x : IdeleClassGroup (𝓞 L) L) ∈ raySubgroup (md T j) := by
    rw [← ker_rayClassQuotient, MonoidHom.mem_ker]; exact h
  obtain ⟨z, hz, _, ⟨β, rfl⟩, e⟩ := Subgroup.mem_sup.1 (mk_mem_raySubgroup_iff.1 h0)
  have hz' : IdeleGroup.unitEmbedding (𝓞 L) L β⁻¹ * x ∈ ideleCongruenceSubgroup (md T j) := by
    rwa [← e, map_inv, mul_left_comm, inv_mul_cancel, mul_one]
  obtain ⟨h1, h2, -⟩ := mem_ideleCongruenceSubgroup_iff.1 hz'
  refine ⟨β⁻¹, fun v hv => ?_, fun v hv => h1 v (mt dvd_md.1 hv)⟩
  have hpow : v.asIdeal ^ (j + 1) ∣ (md T j).finitePart := Finset.dvd_prod_of_mem _ hv
  have hexp := (Modulus.pow_dvd_finitePart_iff_le_exponent (md T j) v).1 hpow
  exact (h2 v (dvd_md.2 hv)).trans (WithZero.exp_le_exp.2 (show -(↑((md T j).exponent v) : ℤ)
    ≤ -(j : ℤ) by omega))

/-- The idele with components `c v` on `S` and `1` elsewhere. -/
def idl (S : Finset (Plc L)) (c : Plc L → Lˣ) : IdeleGroup (𝓞 L) L :=
  ∏ v ∈ S, IdeleGroup.ofAdicCompletion (𝓞 L) L v (locU v (c v))

theorem coord_idl (S : Finset (Plc L)) (c : Plc L → Lˣ) (v : Plc L) :
    v.ideleFiniteCoord (idl S c) = if v ∈ S then locU v (c v) else 1 :=
  v.ideleFiniteCoord_prod_ofAdicCompletion S _

/-- The data of a ray class group above `m` of depth `k`. -/
structure Ray (L : Type) [Field L] [NumberField L] (m k : ℕ) where
  j : ℕ
  deep : ∀ v : Plc L, BN.Abv m v → WithZero.exp (-(j : ℤ)) ≤ BN.vl v (m : L) ^ k

theorem nonempty_ray {m : ℕ} (hm : m ≠ 0) (k : ℕ) : Nonempty (Ray L m k) := by
  obtain ⟨j, hj⟩ := BN.exists_bound (BN.abvSet L m)
    (fun v j ↦ WithZero.exp (-(j : ℤ)) ≤ BN.vl v (m : L) ^ k)
    (fun v a b hab h ↦ le_trans (WithZero.exp_le_exp.2 (by omega)) h)
    fun v _ ↦ BN.exists_exp_neg_le (pow_ne_zero _ (BN.vl_natCast_ne_zero v hm))
  exact ⟨⟨j, fun v hv ↦ hj v ((BN.mem_abvSet hm).2 hv)⟩⟩

namespace Ray
variable {m k : ℕ} (R : Ray L m k)

/-- The ray class of a family supported on `S`. -/
def cl (S : Finset (Plc L)) (c : Plc L → Lˣ) : RayClassGroup (md (BN.abvSet L m) R.j) :=
  rc _ (idl S c)

theorem nr_of {S : Finset (Plc L)} (hm : m ≠ 0) (hS : ∀ v ∈ S, ¬ BN.Abv m v) {c : Plc L → Lˣ}
    {α : Lˣ} (h : ∀ v ∈ BN.abvSet L m, Valued.v (((v.ideleFiniteCoord
        (IdeleGroup.unitEmbedding (𝓞 L) L α * idl S c) : (v.adicCompletion L)ˣ) :
          v.adicCompletion L) - 1) ≤ WithZero.exp (-(R.j : ℤ))) : BN.Nr m k (α : L) :=
  fun v hv ↦ by
    have := h v ((BN.mem_abvSet hm).2 hv)
    rw [map_mul, coord_idl, if_neg fun h' ↦ hS v h' hv, mul_one,
      HeightOneSpectrum.valued_ideleFiniteCoord_unitEmbedding_sub_one] at this
    exact this.trans (R.deep v hv)

theorem vl_of {S : Finset (Plc L)} {c : Plc L → Lˣ} {α : Lˣ} {v : Plc L}
    (h : Valued.v (((v.ideleFiniteCoord
        (IdeleGroup.unitEmbedding (𝓞 L) L α * idl S c) : (v.adicCompletion L)ˣ) :
          v.adicCompletion L)) = 1) :
    BN.vl v ((α : L) * ((if v ∈ S then c v else 1 : Lˣ) : L)) = 1 := by
  rw [map_mul, coord_idl, HeightOneSpectrum.ideleFiniteCoord_unitEmbedding] at h
  split_ifs at h ⊢ with hv
  · rwa [Units.val_mul, map_mul, show Valued.v ((locU v (c v) : (v.adicCompletion L)ˣ) :
      v.adicCompletion L) = BN.vl v (c v) from BN.valued_lc v _,
      show Valued.v ((Units.map (algebraMap L (v.adicCompletion L)).toMonoidHom α :
        (v.adicCompletion L)ˣ) : v.adicCompletion L) = BN.vl v α from BN.valued_lc v _,
      ← map_mul] at h
  · rw [mul_one] at h; rw [Units.val_one, mul_one]; rwa [← BN.valued_alg]

/-- A family of trivial class is matched by a deep global element. -/
theorem of_cl {S : Finset (Plc L)} (hm : m ≠ 0) (hS : ∀ v ∈ S, ¬ BN.Abv m v) {c : Plc L → Lˣ}
    (h : R.cl S c = 1) : ∃ α : Lˣ, BN.Nr m k (α : L) ∧
      ∀ v, ¬ BN.Abv m v → BN.vl v ((α : L) * ((if v ∈ S then c v else 1 : Lˣ) : L)) = 1 := by
  obtain ⟨α, h1, h2⟩ := exists_of_rc_eq_one h
  exact ⟨α, R.nr_of hm hS h1, fun v hv ↦ vl_of (h2 v (mt (BN.mem_abvSet hm).1 hv))⟩

/-- Some power of every family has trivial class. -/
theorem cl_pow (S : Finset (Plc L)) (c : Plc L → Lˣ) :
    R.cl S (fun v ↦ c v ^ Nat.card (RayClassGroup (md (BN.abvSet L m) R.j))) = 1 := by
  rw [cl, idl]
  simp only [map_pow, Finset.prod_pow]
  exact pow_card_eq_one'

/-- Every family is matched by a deep global element outside a fixed finite set of good
places. -/
theorem exists_gen (R : Ray L m k) (hm : m ≠ 0) (B : Finset (Plc ℚ)) :
    ∃ P : Finset (Plc L), (∀ v ∈ P, v ∈ good B ∧ ¬ BN.Abv m v) ∧
      ∀ (S : Finset (Plc L)) (c : Plc L → Lˣ), (∀ v ∈ S, ¬ BN.Abv m v) →
        ∃ α : Lˣ, BN.Nr m k (α : L) ∧ ∀ v, ¬ BN.Abv m v → v ∉ P →
          BN.vl v ((α : L) * ((if v ∈ S then c v else 1 : Lˣ) : L)) = 1 := by
  let T := BN.abvSet L m
  let G := RayClassGroup (md T R.j)
  have : Fintype G := Fintype.ofFinite G
  have key : ∀ r : G, ∃ Q : Finset (Plc L), (∀ v ∈ Q, v ∈ good B ∧ ¬ BN.Abv m v) ∧
      ∀ (S : Finset (Plc L)) (c : Plc L → Lˣ),
        (∀ v ∈ S, ¬ BN.Abv m v) → R.cl S c = r →
        ∃ α : Lˣ, BN.Nr m k (α : L) ∧ ∀ v, ¬ BN.Abv m v → v ∉ Q →
          BN.vl v ((α : L) * ((if v ∈ S then c v else 1 : Lˣ) : L)) = 1 := fun r ↦ by
    by_cases hr : ∃ (S : Finset (Plc L)) (c : Plc L → Lˣ), (∀ v ∈ S, ¬ BN.Abv m v) ∧ R.cl S c = r
    swap
    · exact ⟨∅, by simp, fun S c hS h ↦ absurd ⟨S, c, hS, h⟩ hr⟩
    obtain ⟨S₀, c₀, hS₀, rfl⟩ := hr
    obtain ⟨β, h1, h2⟩ := exists_idele_approx B T R.j (idl S₀ c₀)
    have hβ := R.nr_of hm hS₀ h1
    let d : Plc L → L := fun v ↦ (β : L) * ((if v ∈ S₀ then c₀ v else 1 : Lˣ) : L)
    have hd : ∀ v, d v ≠ 0 := fun v ↦ mul_ne_zero β.ne_zero (Units.ne_zero _)
    have hfin : {v : Plc L | BN.vl v (d v) ≠ 1}.Finite :=
      ((BN.finite_not_unit β.ne_zero).union S₀.finite_toSet).subset fun v hv ↦ by
        by_contra hn
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, Finset.mem_coe] at hn
        exact hv (by simp [d, hn.2, hn.1])
    refine ⟨hfin.toFinset.filter fun v ↦ ¬ BN.Abv m v, fun v hv ↦ ?_,
      fun S c hS he ↦ ?_⟩
    · rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hv
      exact ⟨by_contra fun hg ↦ hv.1 (vl_of (h2 v (mt (BN.mem_abvSet hm).1 hv.2) hg)), hv.2⟩
    let e : Plc L → Lˣ := fun v ↦ (if v ∈ S then c v else 1) / (if v ∈ S₀ then c₀ v else 1)
    have he' : ∀ v ∈ S ∪ S₀, ¬ BN.Abv m v := fun v hv ↦
      (Finset.mem_union.1 hv).elim (hS v) (hS₀ v)
    have hcl : R.cl (S ∪ S₀) e = 1 := by
      have : idl (S ∪ S₀) e = idl S c / idl S₀ c₀ := by
        simp only [idl, e, map_div, Finset.prod_div_distrib]
        congr 1
        · refine (Finset.prod_subset Finset.subset_union_left fun v _ hv ↦ ?_).symm.trans
            (Finset.prod_congr rfl fun v hv ↦ by rw [if_pos hv])
          rw [if_neg hv, map_one, map_one]
        · refine (Finset.prod_subset Finset.subset_union_right fun v _ hv ↦ ?_).symm.trans
            (Finset.prod_congr rfl fun v hv ↦ by rw [if_pos hv])
          rw [if_neg hv, map_one, map_one]
      rw [cl, this, map_div, div_eq_one]; exact he
    obtain ⟨α, hα, hα'⟩ := R.of_cl hm he' hcl
    refine ⟨α * β, by rw [Units.val_mul]; exact hα.mul hβ, fun v hv hQ ↦ ?_⟩
    have h3 : BN.vl v (d v) = 1 := by_contra fun h ↦ hQ (Finset.mem_filter.2
      ⟨hfin.mem_toFinset.2 h, hv⟩)
    have h4 := hα' v hv
    have h5 : ((if v ∈ S ∪ S₀ then e v else 1 : Lˣ)) = e v := by
      split_ifs with h
      · rfl
      · rw [Finset.mem_union, not_or] at h; simp [e, h.1, h.2]
    rw [h5] at h4
    have h6 : ((α * β : Lˣ) : L) * ((if v ∈ S then c v else 1 : Lˣ) : L) =
        (α : L) * e v * d v := by
      simp only [e, d, Units.val_mul, Units.val_div_eq_div_val]
      field_simp
    rw [h6, map_mul, h4, h3, one_mul]
  choose Q hQ h using key
  exact ⟨Finset.univ.biUnion Q, fun v hv ↦ by
    obtain ⟨r, -, hv⟩ := Finset.mem_biUnion.1 hv; exact hQ r v hv,
    fun S c hS ↦ (h _ S c hS rfl).imp fun α hα ↦ ⟨hα.1, fun v hv hP ↦ hα.2 v hv fun h' ↦
      hP (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, h'⟩)⟩⟩

end Ray

end LatticeDecay.Ei.Ry
end
end
