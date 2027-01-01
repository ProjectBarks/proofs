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
public import DegreeSixKernel.KernelCore.OR.Unit
public import DegreeSixKernel.KernelCore.Ob.PlaceApi
public import DegreeSixKernel.KernelCore.Embed
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Conjugating two commuting integral elements into the maximal order

The conjugator found on a finite set `S` of places is corrected by roots of two Eisenstein
binomials so that its reduced norm is supported on `S`. Strong approximation then makes it a
unit outside `S`. -/

set_option autoImplicit false
set_option linter.all false

namespace KernelCore.OR

open DegreeSixKernel KernelCore KernelCore.Ord KernelCore.Loc KernelCore.Ap KernelCore.AM WithZero
  Polynomial

noncomputable section
variable {Z : Setup} {v : Place}

/-! ## An Eisenstein binomial -/

/-- `X ^ n + a`. -/
def binom {R : Type} [CommRing R] (n a : ℕ) : R[X] := X ^ n + C (a : R)

theorem binom_monic {R : Type} [CommRing R] {n : ℕ} (hn : n ≠ 0) (a : ℕ) :
    (binom n a : R[X]).Monic := monic_X_pow_add_C _ hn

theorem binom_natDegree {R : Type} [CommRing R] [Nontrivial R] (n a : ℕ) :
    (binom n a : R[X]).natDegree = n := natDegree_X_pow_add_C

theorem castQ_binom (R : Type) [CommRing R] [Algebra ℚ R] (n a : ℕ) :
    castQ R (binom n a) = binom n a := by simp [castQ, binom]

theorem pow_eq_of_binom {R A : Type} [CommRing R] [Ring A] [Algebra R A] {n a : ℕ} {x : A}
    (h : aeval x (binom n a : R[X]) = 0) : x ^ n = -(a : A) := by
  rw [binom, map_add, map_pow, aeval_X, aeval_C, map_natCast] at h
  exact eq_neg_of_add_eq_zero_left h

/-- `X ^ n + a` is irreducible over `ℚ_v` when `a` is a uniformizer. -/
theorem irr_binom {n a : ℕ} (hn : n ≠ 0) (ha : Valued.v (a : Kv v) = exp (-1)) :
    Irreducible (binom n a : (Kv v)[X]) := by
  have hm := binom_monic (R := Kv v) hn a
  have hd := binom_natDegree (R := Kv v) n a
  obtain ⟨q, hq, hqi, hqd⟩ := exists_monic_irreducible_factor (binom n a : (Kv v)[X])
    (not_isUnit_of_natDegree_pos _ (by rw [hd]; exact Nat.pos_of_ne_zero hn))
  have : Fact (Irreducible q) := ⟨hqi⟩
  have := (AdjoinRoot.powerBasis hq.ne_zero).finite
  have hroot : aeval (AdjoinRoot.root q) (binom n a : (Kv v)[X]) = 0 :=
    aeval_eq_zero_of_dvd_aeval_eq_zero hqd (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])
  have h1 := congrArg (Algebra.norm (Kv v)) (pow_eq_of_binom hroot)
  rw [map_pow, show -(a : AdjoinRoot q) = algebraMap (Kv v) _ (-(a : Kv v)) by simp,
    Algebra.norm_algebraMap, finrank_adjoinRoot hq.ne_zero] at h1
  have h2 := congrArg Valued.v h1
  rw [map_pow, map_pow, Valuation.map_neg, ha] at h2
  obtain ⟨j, hj⟩ := exists_valued_eq (x := Algebra.norm (Kv v) (AdjoinRoot.root q)) fun h ↦ by
    rw [h, map_zero, zero_pow hn, ← exp_nsmul] at h2; exact exp_ne_zero h2.symm
  rw [hj, ← exp_nsmul, ← exp_nsmul, exp_inj] at h2
  have hle := natDegree_le_of_dvd hqd hm.ne_zero
  rw [hd] at hle
  have hpos := hqi.natDegree_pos
  have heq : q.natDegree = n := by
    simp only [nsmul_eq_mul] at h2
    have : (n : ℤ) ∣ q.natDegree := ⟨j, by linarith⟩
    exact le_antisymm hle (Nat.le_of_dvd hpos (Int.ofNat_dvd.1 this))
  rwa [eq_of_monic_of_dvd_of_natDegree_le hq hm hqd (by rw [hd, heq])]

/-- An element of reduced norm `a` when `a` is a uniformizer on `S`. -/
theorem exists_nrd_eq (hO : OrderApi Z) {S : Md} (hV : ∀ v, Z.Ram v → v ∈ S.V) {a : ℕ}
    (ha : ∀ v ∈ S.V, Valued.v (a : Kv v) = exp (-1)) : ∃ w : Z.D, nrdQ w = a := by
  obtain ⟨v₀, hv₀⟩ := S.ne
  have ha0 : a ≠ 0 := by rintro rfl; have := ha v₀ hv₀; rw [Nat.cast_zero, map_zero] at this; exact exp_ne_zero this.symm
  have hm := binom_monic (R := ℚ) (n_ne Z) a
  have hloc : ∀ v ∈ S.V, Irreducible (castQ (Kv v) (binom Z.n a)) := fun v hv ↦ by
    rw [castQ_binom]; exact irr_binom (n_ne Z) (ha v hv)
  have hirr : Irreducible (binom Z.n a : ℚ[X]) := hm.irreducible_of_irreducible_map _ _ (hloc v₀ hv₀)
  have hev : Even Z.n := by rw [Z.six]; decide
  obtain ⟨w, hw⟩ := (embed Z hO).1 _ hm (binom_natDegree _ _) hirr (fun v hv ↦ hloc v (hV v hv))
    fun x hx ↦ by
      have := pow_eq_of_binom hx
      have : (0 : ℝ) < a := Nat.cast_pos.2 (Nat.pos_of_ne_zero ha0)
      linarith [hev.pow_nonneg x]
  refine ⟨w, ?_⟩
  have h1 := congrArg nrdQ (pow_eq_of_binom hw)
  rw [map_pow, show -(a : Z.D) = algebraMap ℚ Z.D (-(a : ℚ)) by simp, nrdQ_algebraMap,
    hev.neg_pow] at h1
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [nrdQ_zero, zero_pow (n_ne Z)] at h1
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 ha0) h1.symm
  exact (pow_left_inj₀ (nrdQ_pos hw0).le (Nat.cast_nonneg a) (n_ne Z)).1 h1

/-- Every natural number prime to `S.m` is a reduced norm. -/
theorem exists_nrd_unit (hO : OrderApi Z) {S : Md} (hV : ∀ v, Z.Ram v → v ∈ S.V) {s : ℕ}
    (hs : Nat.Coprime s S.m) : ∃ w : Z.D, nrdQ w = s := by
  obtain ⟨w₁, h₁⟩ := exists_nrd_eq hO hV (a := S.m) fun v hv ↦ valued_modV hv
  obtain ⟨w₂, h₂⟩ := exists_nrd_eq hO hV (a := S.m * s) fun v hv ↦ by
    rw [Nat.cast_mul, map_mul, valued_modV hv, valued_natCast_of_not_dvd, mul_one]
    exact fun h ↦ (prime_prime v).one_lt.ne' (Nat.eq_one_of_dvd_coprimes hs h (dvd_modV.2 hv))
  refine ⟨w₂ * w₁⁻¹, ?_⟩
  have h1 : (S.m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 S.hm
  rw [map_mul, nrdQ_inv, h₁, h₂]
  push_cast
  field_simp

/-- Correcting `c` so that its reduced norm is a natural number supported on `S`. -/
theorem exists_corr_nrd (hO : OrderApi Z) {S : Md} (hV : ∀ v, Z.Ram v → v ∈ S.V) {c : Z.D}
    (hc : c ≠ 0) : ∃ (c₁ z : Z.D) (s t : ℕ), c₁ ≠ 0 ∧ z ≠ 0 ∧ nrdQ c₁ = s * t ∧ nrdQ z = t ∧
      (∀ v ∈ S.V, ¬ v.prime ∣ s) ∧ (∀ v ∉ S.V, ¬ v.prime ∣ t) ∧
      ∀ x, c₁⁻¹ * x * c₁ = c⁻¹ * x * c := by
  obtain ⟨k, hk, hkO⟩ := exists_nat_mem c
  have hk' : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hk
  set c₁ : Z.D := (k : ℚ) • c with hc₁
  have hc₁0 : c₁ ≠ 0 := smul_ne_zero hk' hc
  obtain ⟨d, hd⟩ := exists_int_nrd hkO
  have hpos := nrdQ_pos hc₁0
  rw [← hd] at hpos
  obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ d by exact_mod_cast hpos.le)
  rw [Int.cast_natCast] at hd hpos
  obtain ⟨s, t, rfl, hs, ht⟩ := exists_split_coprime S.m d (by exact_mod_cast hpos)
  have hs0 : s ≠ 0 := by rintro rfl; simp at hpos
  obtain ⟨w, hw⟩ := exists_nrd_unit hO hV hs
  have h2 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hs0
  have hw0 : w ≠ 0 := by rintro rfl; rw [nrdQ_zero] at hw; exact h2 hw.symm
  rw [Nat.cast_mul] at hd
  refine ⟨c₁, c₁ * w⁻¹, s, t, hc₁0, mul_ne_zero hc₁0 (inv_ne_zero hw0), hd.symm, ?_,
    fun v hv h ↦ (prime_prime v).one_lt.ne' (Nat.eq_one_of_dvd_coprimes hs h (dvd_modV.2 hv)),
    fun v hv h ↦ not_dvd_modV_pow hv _ (h.trans ht), fun x ↦ ?_⟩
  · rw [map_mul, nrdQ_inv, hw, ← hd]
    field_simp
  · have e : c₁⁻¹ = (k : ℚ)⁻¹ • c⁻¹ := inv_eq_of_mul_eq_one_right (by
      rw [hc₁, smul_mul_smul_comm, mul_inv_cancel₀ hk', mul_inv_cancel₀ hc, one_smul])
    rw [e, hc₁, smul_mul_assoc, smul_mul_smul_comm, inv_mul_cancel₀ hk', one_smul]

/-! ## Strong approximation -/

theorem nrdB_loc (x : Z.D) : nrdB (Z.loc v x) = kv v (nrdQ x) := nrdB_one_tmul x

/-- A local target `g` with `z g = b`. -/
theorem exists_target {z : Z.D} (hz : z ≠ 0) {b : Z.Dv v} (hb : nrdB b = kv v (nrdQ z)) :
    ∃ g : Z.Gv v, Z.loc v z * Z.lval g = b := by
  refine ⟨mkGv (Z.loc v z⁻¹ * b) ?_, ?_⟩
  · rw [map_mul, hb, ← nrdB_loc, ← map_mul, ← map_mul, inv_mul_cancel₀ hz, map_one, map_one]
  · rw [lval_mkGv, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hz, map_one, one_mul]

/-- If `x` is integral and its norm is a unit at `v`, so is `x⁻¹`. -/
theorem at_inv_of_nrd {x : Z.D} {t : ℕ} (ht : ¬ v.prime ∣ t) (hn : nrdQ x = t) (hx : At v x) :
    At v x⁻¹ := by
  have ht0 : t ≠ 0 := by rintro rfl; exact ht (dvd_zero _)
  have hx0 : x ≠ 0 := by rintro rfl; rw [nrdQ_zero] at hn; exact ht0 (by exact_mod_cast hn.symm)
  rw [inv_eq_adj hx0, hn]; exact hx.adj'.inv_smul ht

theorem loc_mul_inv {c : Z.D} (hc : c ≠ 0) : Z.loc v c * Z.loc v c⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel₀ hc, map_one]

theorem loc_inv_mul {c : Z.D} (hc : c ≠ 0) : Z.loc v c⁻¹ * Z.loc v c = 1 := by
  rw [← map_mul, inv_mul_cancel₀ hc, map_one]

/-- Moving `z` by `g⁻¹ u` changes `z g` by a unit. -/
theorem at_conj_near {c₁ z x : Z.D} {b b' : Z.Dv v} {g : Z.Gv v} {u : Z.G} (hc : c₁ ≠ 0)
    (hz : z ≠ 0) (hb : Dp v 0 b) (hb' : Dp v 0 b') (hbb : b * b' = 1)
    (hg : Z.loc v z * Z.lval g = Z.loc v c₁ * b) (hu : g⁻¹ * Z.toLoc v u ∈ Ksub Z v 0)
    (hx : At v (c₁⁻¹ * x * c₁)) : At v ((z * val u)⁻¹ * x * (z * val u)) := by
  have hzu := mul_ne_zero hz (val_ne u)
  have h1 : Dp v 0 (Z.lval (g⁻¹ * Z.toLoc v u)) := mem_Ksub0.1 hu
  have h2 : Dp v 0 (Z.lval (g⁻¹ * Z.toLoc v u)⁻¹) := mem_Ksub0.1 (inv_mem hu)
  have e : Z.loc v c₁⁻¹ * Z.loc v (z * val u) = b * Z.lval (g⁻¹ * Z.toLoc v u) := by
    rw [map_mul, ← lval_toLoc, ← mul_inv_cancel_left g (Z.toLoc v u), lval_mul,
      mul_inv_cancel_left, ← mul_assoc (Z.loc v z), hg, ← mul_assoc, ← mul_assoc,
      loc_inv_mul hc, one_mul]
  have e' : Z.loc v (z * val u)⁻¹ * Z.loc v c₁ = Z.lval (g⁻¹ * Z.toLoc v u)⁻¹ * b' := by
    have p : (b * Z.lval (g⁻¹ * Z.toLoc v u)) * (Z.lval (g⁻¹ * Z.toLoc v u)⁻¹ * b') = 1 := by
      rw [mul_assoc, ← mul_assoc (Z.lval _), lval_mul_inv, one_mul, hbb]
    have q : (Z.loc v (z * val u)⁻¹ * Z.loc v c₁) * (b * Z.lval (g⁻¹ * Z.toLoc v u)) = 1 := by
      rw [← e, mul_assoc, ← mul_assoc (Z.loc v c₁), loc_mul_inv hc, one_mul, loc_inv_mul hzu]
    rw [← mul_one (Z.loc v (z * val u)⁻¹ * Z.loc v c₁), ← p, ← mul_assoc, q, one_mul]
  rw [At, map_mul, map_mul] at hx ⊢
  exact dp_conj_of_unit (loc_mul_inv hc) (loc_inv_mul hc) (loc_mul_inv hzu) e.symm e'.symm
    (hb.mul' h1) (h2.mul' hb') hx

/-- Two commuting integral elements have a common conjugate in `O`. -/
theorem exists_glob_conj (hO : OrderApi Z) (S₀ : Md) (hV₀ : ∀ v, Z.Ram v → v ∈ S₀.V)
    {x y : Z.D} (hx : IsIntegral ℤ x) (hy : IsIntegral ℤ y) (hxy : Commute x y) :
    ∃ c : Z.D, c ≠ 0 ∧ c⁻¹ * x * c ∈ Z.O ∧ c⁻¹ * y * c ∈ Z.O := by
  classical
  let S : Md := ⟨S₀.V ∪ ((finite_not_dp x).toFinset ∪ (finite_not_dp y).toFinset), S₀.ne.inl⟩
  have hV : ∀ v, Z.Ram v → v ∈ S.V := fun v hv ↦ Finset.mem_union_left _ (hV₀ v hv)
  obtain ⟨c, hc, hcS⟩ := exists_base_pair S.ne hx hy hxy
  obtain ⟨c₁, z, s, t, hc₁, hz0, hn₁, hz, hs, ht, hzc⟩ := exists_corr_nrd hO hV hc
  have key : ∀ v : Place, ∃ g : Z.Gv v, ∀ u : Z.G, g⁻¹ * Z.toLoc v u ∈ Ksub Z v 0 →
      (v ∈ S.V → ∀ a, At v (c₁⁻¹ * a * c₁) → At v ((z * val u)⁻¹ * a * (z * val u))) ∧
      (v ∉ S.V → At v (z * val u)) := fun v ↦ by
    by_cases hv : v ∈ S.V
    · obtain ⟨b, b', hb, hb', hbb, -, hbn⟩ := exists_unit_nrd (Z := Z) (v := v)
        (a := (s : Kv v)⁻¹) (by rw [map_inv₀, valued_natCast_of_not_dvd (hs v hv), inv_one])
      have hs0 : (s : Kv v) ≠ 0 := Nat.cast_ne_zero.2 fun h ↦ hs v hv (h ▸ dvd_zero _)
      obtain ⟨g, hg⟩ := exists_target hz0 (b := Z.loc v c₁ * b) (by
        rw [map_mul, hbn, nrdB_loc, hn₁, hz]
        simp only [kv, map_mul, map_natCast]
        field_simp)
      exact ⟨g, fun u hu ↦ ⟨fun _ a ↦ at_conj_near hc₁ hz0 hb hb' hbb hg hu,
        fun h ↦ (h hv).elim⟩⟩
    · obtain ⟨b, -, hb, -, -, -, hbn⟩ := exists_unit_nrd (Z := Z) (v := v)
        (valued_natCast_of_not_dvd (ht v hv))
      obtain ⟨g, hg⟩ := exists_target hz0 (b := b) (by rw [hbn, hz]; exact (map_natCast _ _).symm)
      refine ⟨g, fun u hu ↦ ⟨fun h ↦ (hv h).elim, fun _ ↦ ?_⟩⟩
      have := hb.mul' (mem_Ksub0.1 hu)
      rwa [← hg, mul_assoc, ← lval_mul, mul_inv_cancel_left, lval_toLoc, ← map_mul] at this
  choose g hg using key
  obtain ⟨u, hu, hu'⟩ := strong hO (S.V ∪ (finite_not_dp z).toFinset) g 0
  have hn : nrdQ (z * val u) = t := by rw [map_mul, nrdQ_val, mul_one, hz]
  have fin : ∀ a : Z.D, (∀ v ∈ S.V, At v (c⁻¹ * a * c)) → (∀ v ∉ S.V, At v a) →
      (z * val u)⁻¹ * a * (z * val u) ∈ Z.O := fun a h1 h2 ↦ mem_O_iff_dp.2 fun v ↦ by
    change At v _
    by_cases hv : v ∈ S.V
    · exact (hg v u (hu v (Finset.mem_union_left _ hv))).1 hv a (hzc a ▸ h1 v hv)
    · have h3 : At v (z * val u) := by
        by_cases hT : v ∈ S.V ∪ (finite_not_dp z).toFinset
        · exact (hg v u (hu v hT)).2 hv
        · have : At v z := by_contra fun h ↦
            hT (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 h))
          exact this.mul (mem_Ksub0_toLoc.1 (hu' v hT))
      exact ((at_inv_of_nrd (ht v hv) hn h3).mul (h2 v hv)).mul h3
  exact ⟨_, mul_ne_zero hz0 (val_ne u),
    fin x (fun v hv ↦ (hcS v hv).1) fun v hv ↦ by_contra fun h ↦
      hv (Finset.mem_union_right _ (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2 h))),
    fin y (fun v hv ↦ (hcS v hv).2) fun v hv ↦ by_contra fun h ↦
      hv (Finset.mem_union_right _ (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 h)))⟩

theorem baseC : Ob.BaseC := fun _ hO S hV _ _ hx hy hxy ↦ exists_glob_conj hO S hV hx hy hxy

end

end KernelCore.OR
end
