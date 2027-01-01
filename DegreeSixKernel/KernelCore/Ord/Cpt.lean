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
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Compactness of the integers of a completion of a number field -/

set_option autoImplicit false

namespace KernelCore.Ord

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Metric Filter Topology

variable {k : Type} [Field k] [NumberField k] (v : HeightOneSpectrum (𝓞 k))

/-- The completion `k_v`. -/
abbrev Kvv : Type := v.adicCompletion k

theorem norm_le_one_iff_mem (x : Kvv v) :
    ‖x‖ ≤ 1 ↔ x ∈ v.adicCompletionIntegers k := Valued.toNormedField.norm_le_one_iff

theorem norm_algebraMap_le_one (r : 𝓞 k) : ‖algebraMap (𝓞 k) (Kvv v) r‖ ≤ 1 :=
  FinitePlace.norm_le_one k v r

theorem norm_algebraMap_lt_one (r : 𝓞 k) :
    ‖algebraMap (𝓞 k) (Kvv v) r‖ < 1 ↔ r ∈ v.asIdeal :=
  FinitePlace.norm_lt_one_iff_mem k v r

theorem norm_algebraMap_eq_one (r : 𝓞 k) :
    ‖algebraMap (𝓞 k) (Kvv v) r‖ = 1 ↔ r ∉ v.asIdeal :=
  FinitePlace.norm_eq_one_iff_notMem k v r

theorem valued_algebraMap (r : 𝓞 k) :
    Valued.v (algebraMap (𝓞 k) (Kvv v) r) = v.intValuation r := by
  rw [IsScalarTower.algebraMap_apply (𝓞 k) k (Kvv v)]
  exact (valuedAdicCompletion_eq_valuation' v _).trans (v.valuation_of_algebraMap (K := k) r)

/-- A uniformizer chosen in `𝓞 k`. -/
noncomputable def unif : 𝓞 k := v.intValuation_exists_uniformizer.choose

theorem intValuation_unif : v.intValuation (unif v) = WithZero.exp (-1 : ℤ) :=
  v.intValuation_exists_uniformizer.choose_spec

theorem valued_unif_pow (n : ℕ) :
    Valued.v (algebraMap (𝓞 k) (Kvv v) (unif v) ^ n) = WithZero.exp (-(n : ℤ)) := by
  rw [map_pow, valued_algebraMap, intValuation_unif, ← WithZero.exp_nsmul]
  simp

theorem norm_unif_lt_one : ‖algebraMap (𝓞 k) (Kvv v) (unif v)‖ < 1 := by
  rw [Valued.toNormedField.norm_lt_one_iff, valued_algebraMap, intValuation_unif]
  exact WithZero.exp_lt_one_iff.2 (by norm_num)

theorem unif_ne_zero : algebraMap (𝓞 k) (Kvv v) (unif v) ≠ 0 := by
  rw [← (Valued.v : Valuation (Kvv v) _).ne_zero_iff, valued_algebraMap, intValuation_unif]
  exact WithZero.exp_ne_zero

/-- Every element of `O_v` is close to an element of `𝓞 k`. -/
theorem exists_int_near {x : Kvv v} (hx : ‖x‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : 𝓞 k, ‖algebraMap (𝓞 k) (Kvv v) r - x‖ < ε := by
  obtain ⟨_, hy, y, rfl⟩ := (denseRange_algebraMap k v).inter_open_nonempty _
    (isOpen_ball (x := x) (ε := min ε 1)) ⟨x, mem_ball_self (lt_min hε one_pos)⟩
  rw [mem_ball, dist_eq_norm, lt_min_iff] at hy
  have hy1 : v.valuation k y ≤ 1 := by
    rw [← valuedAdicCompletion_eq_valuation', ← Valued.toNormedField.norm_le_one_iff]
    have := IsUltrametricDist.norm_add_le_max (algebraMap k (Kvv v) y - x) x
    rw [sub_add_cancel] at this
    exact this.trans (max_le hy.2.le hx)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (norm_unif_lt_one v)
  obtain ⟨r, hr⟩ := v.exists_valuation_sub_lt_of_integer hy1
    (Units.mk0 (WithZero.exp (-(n : ℤ))) WithZero.exp_ne_zero)
  refine ⟨r, ?_⟩
  have h1 : ‖algebraMap (𝓞 k) (Kvv v) r - algebraMap k (Kvv v) y‖ < ε := by
    refine lt_trans ?_ hn
    rw [← norm_pow, Valued.toNormedField.norm_lt_iff, valued_unif_pow,
      IsScalarTower.algebraMap_apply (𝓞 k) k (Kvv v), ← map_sub]
    exact (valuedAdicCompletion_eq_valuation' v _).trans_lt hr
  have := IsUltrametricDist.norm_add_le_max
    (algebraMap (𝓞 k) (Kvv v) r - algebraMap k (Kvv v) y) (algebraMap k (Kvv v) y - x)
  rw [sub_add_sub_cancel] at this
  exact this.trans_lt (max_lt h1 hy.1)

theorem norm_le_unif_pow {r : 𝓞 k} {n : ℕ} (h : r ∈ v.asIdeal ^ n) :
    ‖algebraMap (𝓞 k) (Kvv v) r‖ ≤ ‖algebraMap (𝓞 k) (Kvv v) (unif v)‖ ^ n := by
  rw [← norm_pow, Valued.toNormedField.norm_le_iff, valued_unif_pow, valued_algebraMap]
  exact (v.intValuation_le_pow_iff_mem r n).2 h

/-- The closed unit ball of `k_v` is compact. -/
theorem isCompact_unitBall : IsCompact (closedBall (0 : Kvv v) 1) := by
  refine isCompact_iff_totallyBounded_isComplete.2 ⟨?_, isClosed_closedBall.isComplete⟩
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (norm_unif_lt_one v)
  have : Finite (𝓞 k ⧸ v.asIdeal ^ n) :=
    Ring.HasFiniteQuotients.finiteQuotient (pow_ne_zero n v.ne_bot)
  refine ⟨Set.range fun q : 𝓞 k ⧸ v.asIdeal ^ n => algebraMap (𝓞 k) (Kvv v) q.out,
    Set.finite_range _, fun x hx => ?_⟩
  obtain ⟨r, hr⟩ := exists_int_near v (mem_closedBall_zero_iff.1 hx) hε
  let q : 𝓞 k ⧸ v.asIdeal ^ n := Ideal.Quotient.mk _ r
  refine Set.mem_iUnion₂.2 ⟨_, ⟨q, rfl⟩, ?_⟩
  rw [mem_ball, dist_comm, dist_eq_norm]
  have h1 : q.out - r ∈ v.asIdeal ^ n := Ideal.Quotient.eq.1 (Ideal.Quotient.mk_out q)
  have h2 := (norm_le_unif_pow v h1).trans_lt hn
  rw [map_sub] at h2
  have := IsUltrametricDist.norm_add_le_max
    (algebraMap (𝓞 k) (Kvv v) q.out - algebraMap (𝓞 k) (Kvv v) r) (algebraMap (𝓞 k) (Kvv v) r - x)
  rw [sub_add_sub_cancel] at this
  exact this.trans_lt (max_lt h2 hr)

/-- Every closed ball of `k_v` is compact. -/
theorem isCompact_closedBall_Kvv (c : Kvv v) (R : ℝ) : IsCompact (closedBall c R) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt R
    ((one_lt_inv₀ (norm_pos_iff.2 (unif_ne_zero v))).2 (norm_unif_lt_one v))
  set t : Kvv v := (algebraMap (𝓞 k) (Kvv v) (unif v))⁻¹ ^ n
  have ht : R < ‖t‖ := by simpa [t] using hn
  have ht0 : t ≠ 0 := pow_ne_zero _ (inv_ne_zero (unif_ne_zero v))
  refine ((isCompact_unitBall v).image (f := fun y => c + t * y) (by fun_prop)).of_isClosed_subset
    isClosed_closedBall fun x hx => ⟨t⁻¹ * (x - c), ?_, by field_simp; ring⟩
  rw [mem_closedBall_zero_iff, norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 ht0), mul_one,
    ← dist_eq_norm]
  exact (mem_closedBall.1 hx).trans ht.le

end KernelCore.Ord
end
