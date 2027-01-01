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
public import DegreeSixKernel.KernelCore.Approx
public import DegreeSixKernel.KernelCore.Orders
public import DegreeSixKernel.KernelCore.DT.Fld
public import DegreeSixKernel.KernelCore.MN.Tower
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! The filtration of `D` at a finite set of places. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false

namespace KernelCore.AM

open NumberField IsDedekindDomain WithZero TensorProduct DegreeSixKernel KernelCore KernelCore.MN KernelCore.DT KernelCore.Ord KernelCore.Ap

noncomputable section
variable {Z : Setup} {v : Place} {V : Finset Place}

instance : CharZero Z.D := charZero_of_injective_algebraMap (algebraMap ℚ Z.D).injective

/-! ### The modulus -/

theorem abv_modV : Abv (modV V) v ↔ v ∈ V := by
  rw [← dvd_modV, Abv, vl, ← valued_ratCast, Rat.cast_natCast, ← vdeep_one_iff]
  simpa using vdeep_natCast_iff (v := v) (modV V) 1

theorem valued_modV (hv : v ∈ V) : Valued.v ((modV V : ℕ) : Kv v) = exp (-1) := by
  classical
  rw [modV, ← Finset.mul_prod_erase _ _ hv, Nat.cast_mul, map_mul, valued_prime,
    valued_natCast_of_not_dvd, mul_one]
  exact fun h ↦ Finset.notMem_erase v V (dvd_modV.1 h)

theorem ordN_modV (hv : v ∈ V) : ordN v (modV V) = 1 := by
  have := valued_natCast (v := v) (modV_ne V)
  rw [valued_modV hv] at this
  simpa using this.symm

theorem sm_modV {k : ℕ} {q : ℚ} : Sm (modV V) k q ↔ ∀ v ∈ V, GQ v k q := by
  have key (v : Place) (hv : v ∈ V) :
      vl v q ≤ vl v (modV V : ℚ) ^ k ↔ GQ v k q := by
    rw [vl, ← valued_ratCast, ← valued_ratCast, Rat.cast_natCast, valued_modV hv, ← exp_nsmul]
    simp [GQ, VDeep]
  exact forall_congr' fun v ↦ ⟨fun h hv ↦ (key v hv).1 (h (abv_modV.2 hv)),
    fun h hv ↦ (key v (abv_modV.1 hv)).2 (h (abv_modV.1 hv))⟩

/-- `x ∈ m^k O_v` for `v ∈ V`. -/
def Dm (V : Finset Place) (k : ℕ) (x : Z.D) : Prop := ∀ v ∈ V, GD v k x

theorem dm_iff {k : ℕ} {x : Z.D} : Dm V k x ↔ ∀ v ∈ V, At v (((modV V ^ k : ℕ) : ℚ)⁻¹ • x) := by
  refine forall₂_congr fun v hv ↦ ?_
  rw [← atN_iff (pow_ne_zero _ (modV_ne V)), AtN, ← ordN, ordN_pow (modV_ne V), ordN_modV hv,
    mul_one]
  rfl

theorem gd_modV_iff (hv : v ∈ V) {k : ℕ} {x : Z.D} :
    GD v (k + 1) ((modV V : Z.D) * x) ↔ GD v k x := by
  have : (modV V : Z.D) * x = (modV V : ℚ) • x := by rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
  rw [this, GD, GD, loc_smul, kv_nat, add_comm]
  exact dp_smul_of_eq (valued_modV hv)

theorem cast_pow_mul (b : ℕ) (x : Z.D) : (modV V : Z.D) ^ b * x = ((modV V ^ b : ℕ) : ℚ) • x := by
  rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, Nat.cast_pow]

/-! ### Filtrations -/

/-- A nonempty finite set of places. -/
structure Md where
  V : Finset Place
  ne : V.Nonempty

namespace Md
variable (S : Md)

abbrev m : ℕ := modV S.V
theorem hm : S.m ≠ 0 := modV_ne _
theorem abv {v : Place} : Abv S.m v ↔ v ∈ S.V := abv_modV
theorem ex {K : Type} [Field K] [NumberField K] : ∃ w : Pl K, Abv S.m w := by
  obtain ⟨v, hv⟩ := S.ne
  obtain ⟨w, _⟩ := exists_above K v
  exact ⟨w, (abv_liesOver v w).2 (S.abv.2 hv)⟩

variable (Z) in
/-- The filtration on `D`. -/
def F : Flt Z.D where
  sm := Dm S.V
  mono h hx v hv := (hx v hv).mono (Int.ofNat_le.2 h)
  zero k v _ := gd_zero k
  one v _ := at_one
  add hx hy v hv := (hx v hv).add (hy v hv)
  neg hx v hv := (hx v hv).neg
  mul hx hy v hv := by simpa using (hx v hv).mul (hy v hv)
  inv {x} hx := by
    have key (v) (hv : v ∈ S.V) : Dp v 1 (Z.loc v x - 1) := by
      have := hx v hv
      rwa [GD, map_sub, map_one] at this
    obtain ⟨v, hv⟩ := S.ne
    have h0 : x ≠ 0 := by
      rintro rfl
      exact not_dp_one (by simpa using (key v hv).neg)
    refine ⟨h0, fun w hw ↦ dp_inv_of_near (key w hw) ?_⟩
    rw [← map_mul, mul_inv_cancel₀ h0, map_one]
  π := S.m
  π_ne := Nat.cast_ne_zero.2 S.hm
  π_comm x := Nat.cast_commute _ _
  π_sm v hv := by simpa using (gd_modV_iff hv (k := 0) (x := (1 : Z.D))).2 at_one
  π_sat h v hv := (gd_modV_iff hv).1 (by simpa using h v hv)
  bd x := (exists_clear S.V x).imp fun b hb v hv ↦ by rw [cast_pow_mul]; exact hb v hv

variable (K : Type) [Field K] [NumberField K] in
/-- The filtration on a number field. -/
def FK : Flt K where
  sm := Sm S.m
  mono h hx := hx.mono h
  zero := sm_zero _
  one := sm_one
  add := Sm.add
  neg := Sm.neg
  mul := Sm.mul
  inv {x} hx := ⟨nr_ne_zero hx one_ne_zero S.ex, sm_inv_of_unit fun _ hv ↦ Nr.unit hx one_ne_zero hv⟩
  π := S.m
  π_ne := Nat.cast_ne_zero.2 S.hm
  π_comm x := Commute.all _ _
  π_sm := by simpa using sm_pow_self (K := K) S.m 1
  π_sat {k x} h := by
    rw [sm_iff_div S.hm] at h ⊢
    have : (S.m : K) ≠ 0 := Nat.cast_ne_zero.2 S.hm
    convert h using 1
    rw [pow_succ]; field_simp
  bd := exists_sm_mul S.hm

theorem sm_F {k : ℕ} {x : Z.D} : (S.F Z).sm k x ↔ Dm S.V k x := ⟨id, id⟩
theorem sm_FK {K : Type} [Field K] [NumberField K] {k : ℕ} {x : K} :
    (S.FK K).sm k x ↔ Sm S.m k x := Iff.rfl

end Md

/-! ### Subfields -/

section Sub
variable {L : Type} [Field L] [NumberField L] (f : L →ₐ[ℚ] Z.D)

theorem vl_coprime {s m : ℕ} (hs : s.Coprime m) {w : Pl L} (hw : Abv m w) : vl w (s : L) = 1 := by
  refine le_antisymm (vl_natCast_le w s) (not_lt.1 fun h ↦ ?_)
  have h1 := abv_iff.1 hw
  have h2 := abv_iff.1 (show Abv s w from h)
  have := Ideal.add_mem _ (Ideal.mul_mem_left _ (Nat.gcdA s m : 𝓞 L) h2)
    (Ideal.mul_mem_left _ (Nat.gcdB s m : 𝓞 L) h1)
  have e := congrArg (Int.cast : ℤ → 𝓞 L) (Nat.gcd_eq_gcd_ab s m)
  rw [hs] at e
  push_cast at e
  rw [mul_comm (s : 𝓞 L), mul_comm (m : 𝓞 L)] at e
  rw [← e] at this
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 this)

theorem isIntegral_of_map {y : L} (h : f y ∈ Z.O) : IsIntegral ℤ y :=
  (isIntegral_algHom_iff (f.restrictScalars ℤ) f.toRingHom.injective).1
    (isIntegral_of_mem Z.maxO.1 h)

theorem map_nat_mul (s : ℕ) (y : L) : f (s * y) = (s : ℚ) • f y := by
  rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, map_mul, map_natCast]

/-- Integrality passes from `D` to a subfield. -/
theorem sm_of_at {y : L} (h : ∀ v ∈ V, At v (f y)) : Sm (modV V) 0 y := by
  obtain ⟨s, -, hs, hy⟩ := exists_coprime_clear V h
  rw [← map_nat_mul] at hy
  have := sm_int (m := modV V) (⟨_, isIntegral_of_map f hy⟩ : 𝓞 L)
  intro w hw
  have h1 := this w hw
  change vl w (s * y) ≤ _ at h1
  rwa [map_mul, vl_coprime hs hw, one_mul] at h1

theorem sm_of_dm {k : ℕ} {y : L} (h : Dm V k (f y)) : Sm (modV V) k y := by
  rw [sm_iff_div (modV_ne V)]
  refine sm_of_at f fun v hv ↦ ?_
  have := dm_iff.1 h v hv
  rwa [div_eq_inv_mul, map_mul, map_inv₀, map_pow, map_natCast, ← Nat.cast_pow, ← map_natCast
    (algebraMap ℚ Z.D), ← map_inv₀, ← Algebra.smul_def]

theorem exists_coprime_int (f : L →ₐ[ℚ] Z.D) {y : L} (h : Sm (modV V) 0 y) :
    ∃ s : ℕ, s ≠ 0 ∧ s.Coprime (modV V) ∧ IsIntegral ℤ ((s : L) * y) := by
  obtain ⟨d, hd, hy⟩ := exists_nat_mem (f y)
  obtain ⟨s, t, rfl, hs, ht⟩ := exists_split_coprime (modV V) d (Nat.pos_of_ne_zero hd)
  rw [← map_nat_mul] at hy
  refine ⟨s, left_ne_zero_of_mul hd, hs, ?_⟩
  obtain ⟨a, ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one L ((s : L) * y) fun (w : Pl L) ↦ by
    by_cases hw : Abv (modV V) w
    · exact ((sm_natCast s).mul h).le_one hw
    · have ht1 : vl w (t : L) = 1 := le_antisymm (vl_natCast_le w t) (not_lt.1 fun h' ↦ hw (by
        obtain ⟨c, hc⟩ := ht
        have := abv_iff.1 (show Abv t w from h')
        rw [abv_iff]
        refine w.isPrime.mem_of_pow_mem (s * t) ?_
        rw [← Nat.cast_pow, hc, Nat.cast_mul]
        exact Ideal.mul_mem_right _ _ this))
      have := w.valuation_le_one (K := L) (⟨_, isIntegral_of_map f hy⟩ : 𝓞 L)
      change vl w (((s * t : ℕ) : L) * y) ≤ 1 at this
      rwa [Nat.cast_mul, mul_right_comm, map_mul, ht1, mul_one] at this
  rw [← ha]; exact a.2

/-- A bound for the passage from a subfield to `D`. -/
theorem exists_dm_of_sm (S : Md) : ∃ b : ℕ, ∀ (k : ℕ) (y : L), Sm S.m (k + b) y →
    (S.F Z).sm k (f y) := by
  obtain ⟨b, hb⟩ := (S.F Z).exists_bd_all fun i ↦ f (integralBasis L i)
  have h0 : ∀ y : L, Sm S.m 0 y → (S.F Z).sm 0 ((S.F Z).π ^ b * f y) := fun y hy ↦ by
    obtain ⟨s, hs0, hs, hi⟩ := exists_coprime_int f hy
    let a : 𝓞 L := ⟨_, hi⟩
    have e : (s : L) * y =
        ∑ i, (((RingOfIntegers.basis L).repr a i : ℤ) : L) * integralBasis L i := by
      conv_lhs => rw [← (integralBasis L).sum_repr (s * y)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show (integralBasis L).repr (s * y) i = _ from integralBasis_repr_apply L a i,
        Rat.smul_def]
      simp
    have h1 : (S.F Z).sm 0 ((S.F Z).π ^ b * f (s * y)) := by
      rw [e, map_sum, Finset.mul_sum]
      refine (S.F Z).sum _ fun i _ ↦ ?_
      rw [map_mul, map_intCast, ← map_intCast (algebraMap ℚ Z.D), ← Algebra.smul_def,
        mul_smul_comm]
      exact fun v hv ↦ GD.int (hb i v hv) _
    rw [map_nat_mul, mul_smul_comm] at h1
    intro v hv
    have := At.inv_smul (v := v) (fun hd ↦ (prime_prime v).ne_one
      (Nat.eq_one_of_dvd_coprimes hs hd (dvd_modV.2 hv))) (h1 v hv)
    rwa [inv_smul_smul₀ (Nat.cast_ne_zero.2 hs0)] at this
  refine ⟨b, fun k y hy ↦ ?_⟩
  have := (S.F Z).sm_scale (k := k) (h0 _ ((sm_iff_div S.hm).1 hy))
  have e : (S.F Z).π ^ (k + b) * f (y / (S.m : L) ^ (k + b)) = f y := by
    change (S.m : Z.D) ^ _ * _ = _
    rw [← map_natCast f, ← map_pow, ← map_mul, mul_div_cancel₀ _ (natCast_pow_ne_zero S.hm _)]
  rwa [e] at this

theorem nr_of_nr (S : Md) {k : ℕ} {y : L} (h : (S.F Z).nr k (f y)) : Nr S.m k y :=
  sm_of_dm f (by rw [map_sub, map_one]; exact h)

theorem exists_nr_of_nr (S : Md) : ∃ b : ℕ, ∀ (k : ℕ) (y : L), Nr S.m (k + b) y →
    (S.F Z).nr k (f y) :=
  (exists_dm_of_sm f S).imp fun _ h k y hy ↦ by simpa [Flt.nr] using h k _ hy

end Sub

theorem with_maxSub_aux {L : Type} [Field L] [CharZero L] [iA : Algebra ℚ L]
    [FiniteDimensional ℚ L] {x : Z.D} {P : Prop} (hL : Module.finrank ℚ L = Z.n)
    (f : L →ₐ[ℚ] Z.D) (y : L) (hy : f y = x)
    (H : ∀ (L : Type) [Field L] [NumberField L] (f : L →ₐ[ℚ] Z.D) (y : L),
      Module.finrank ℚ L = Z.n → f y = x → P) : P := by
  obtain rfl : iA = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  have : NumberField L := ⟨⟩
  exact H L f y hL hy

/-- Every element of `D` lies in a maximal subfield. -/
theorem with_maxSub (x : Z.D) {P : Prop}
    (H : ∀ (L : Type) [Field L] [NumberField L] (f : L →ₐ[ℚ] Z.D) (y : L),
      Module.finrank ℚ L = Z.n → f y = x → P) : P := by
  obtain ⟨L, _, _, f, y, _, hL, hy⟩ := KernelCore.Loc.exists_maxSub (F := ℚ) x
  rw [TauCeti.Algebra.deg_eq_of_finrank_eq_sq Z.rank] at hL
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  exact with_maxSub_aux hL f y hy H

/-- The reduced norm is close to `1` near `1`. -/
theorem nr_nrd (S : Md) {k : ℕ} {x : Z.D} (h : (S.F Z).nr k x) : Nr S.m k (nrdQ x) :=
  with_maxSub x fun L _ _ f y hL hy ↦ by
    subst hy; rw [nrdQ_emb hL]; exact Nr.norm' (L := ℚ) (nr_of_nr f S h)

end
end KernelCore.AM
end
