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

public import OddDegreeKernel.Orbits.Opt
public import OddDegreeKernel.Orbits.Weight
public import OddDegreeKernel.Orbits.Power
import all OddDegreeKernel.Orbits.Opt

/-! # Monogenic orders inside `D` -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace CountPart.OR

open OddDegreeKernel Inputs LayerPart.Ord LayerPart.Loc LayerPart.Ap LayerPart.Gen NumberField Polynomial
  Module

noncomputable section

variable {Z : Setup}

variable (Z) in
/-- The order of `Z` with integer coordinates. -/
def mkOrd : Ord Z.D where
  O := Z.O.toAddSubgroup
  one_mem := Z.maxO.1.one_mem
  mul_mem := Z.maxO.1.mul_mem
  isUnit _ h := (Ne.isUnit h)
  n := finrank ℚ Z.D
  n_pos := finrank_pos
  e := AddEquiv.ofBijective ((lat Z).codRestrict Z.O.toAddSubgroup lat_mem)
    ⟨fun _ _ h ↦ lat_inj (congrArg Subtype.val h), fun x ↦
      let ⟨w, hw⟩ := exists_lat x.2; ⟨w, Subtype.ext hw⟩⟩

/-- The conjugate embedding `g⁻¹ ψ g`. -/
def cjHom {L : Type} [Field L] [Algebra ℚ L] (ψ : L →ₐ[ℚ] Z.D) (g : Z.Dˣ) : L →ₐ[ℚ] Z.D where
  toFun x := cj g (ψ x)
  map_one' := by simp [cj]
  map_mul' x y := by simp [cj, mul_assoc]
  map_zero' := by simp [cj]
  map_add' x y := by simp [cj, mul_add, add_mul]
  commutes' r := by
    rw [AlgHom.commutes, cj, ← _root_.Algebra.commutes, mul_assoc, Units.inv_mul, mul_one]

theorem cjHom_apply {L : Type} [Field L] [Algebra ℚ L] (ψ : L →ₐ[ℚ] Z.D) (g : Z.Dˣ) (x : L) :
    cjHom ψ g x = cj g (ψ x) := rfl

/-- The element of `Γ` with underlying element `x`. -/
def mkGam (x : Z.D) (h : nrdQ x = 1) (hx : x ∈ Z.O) : Z.Gamma :=
  ⟨mkG x h, (mem_gamma' _).2 hx⟩

theorem nrdQ_emb' {L : Type} [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L]
    (hL : finrank ℚ L = Z.n) (f : L →ₐ[ℚ] Z.D) (y : L) : nrdQ (f y) = Algebra.norm ℚ y := by
  change (-1) ^ Z.n * (chr (f y)).coeff 0 = _
  rw [Algebra.norm_apply, LinearMap.det_eq_sign_charpoly_coeff, chr_emb hL f, hL]

theorem aeval_castQ' {A : Type} [Ring A] [Algebra ℚ A] (x : A) (q : ℤ[X]) :
    aeval x (castP ℚ q) = aeval x q := by
  rw [castP_rat, aeval_map_algebraMap]

/-- An embedding of `L` sending `θ` to a given root. -/
theorem exists_emb_poly {L : Type} [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L] {p : ℚ[X]}
    (hp : Irreducible p) (hm : p.Monic) (hd : p.natDegree = finrank ℚ L) {θ : L}
    (hθ : aeval θ p = 0) {x : Z.D} (hx : aeval x p = 0) : ∃ ψ : L →ₐ[ℚ] Z.D, ψ θ = x := by
  have : Fact (Irreducible p) := ⟨hp⟩
  let f : AdjoinRoot p →ₐ[ℚ] L := liftD p θ hθ
  have hinj : Function.Injective f := f.toRingHom.injective
  have hsurj : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.toLinearMap) (by
      rw [finrank_adjoinRoot hm.ne_zero, hd])).1 hinj
  let e := AlgEquiv.ofBijective f ⟨hinj, hsurj⟩
  refine ⟨(liftD _ x hx).comp e.symm.toAlgHom, ?_⟩
  have : e (AdjoinRoot.root _) = θ := aeval_X θ
  rw [← this]
  change liftD _ x hx (e.symm (e _)) = x
  rw [AlgEquiv.symm_apply_apply]
  exact liftD_root ..

/-- A monic polynomial irreducible modulo `v` is irreducible over `K_v`. -/
theorem irr_loc {v : Place} {g : ℤ[X]} (hg : g.Monic) (h : InertMod v.prime g) :
    Irreducible (castQ (Kv v) (castP ℚ g)) := by
  have := Fact.mk (prime_prime v)
  have h0 : (v.prime : IsLocalRing.ResidueField (Zv v)) = 0 := by
    rw [← map_natCast (IsLocalRing.residue (Zv v)), IsLocalRing.residue_eq_zero_iff,
      mem_maxIdeal_Zv]
    simpa using vdeep_of_valued (k := 1) (valued_prime (v := v))
  let φ := ZMod.castHom (ringChar.dvd h0) (IsLocalRing.ResidueField (Zv v))
  have hs : Function.Surjective φ := fun a ↦ by
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective a
    obtain ⟨z, hz⟩ := exists_zint_near (vdeep_coe a) 1
    refine ⟨z, ?_⟩
    rw [map_intCast, ← map_intCast (IsLocalRing.residue (Zv v)), eq_comm, ← sub_eq_zero,
      ← map_sub, IsLocalRing.residue_eq_zero_iff, mem_maxIdeal_Zv]
    simpa using hz
  let e := Polynomial.mapEquiv (RingEquiv.ofBijective φ ⟨φ.injective, hs⟩)
  have h1 : Irreducible (e (castP (ZMod v.prime) g)) := (MulEquiv.irreducible_iff e).2 h
  have h2 : e (castP (ZMod v.prime) g) =
      (g.map (Int.castRingHom (Zv v))).map (IsLocalRing.residue (Zv v)) := by
    change (g.map _).map φ = _
    rw [Polynomial.map_map, Polynomial.map_map, RingHom.ext_int (φ.comp _)]
  rw [h2] at h1
  have hm := hg.map (Int.castRingHom (Zv v))
  have h3 := (hm.irreducible_iff_irreducible_map_fraction_map (K := Kv v)).1
    (hm.irreducible_of_irreducible_map _ _ h1)
  rw [Polynomial.map_map] at h3
  rw [castQ, castP, Polynomial.map_map, RingHom.ext_int ((algebraMap ℚ (Kv v)).comp _)]
  exact h3

section Fld

variable {n : ℕ} {g : ℤ[X]} {L : Type} [Field L] [NumberField L] (E : Fld n g L)

/-- `ℤ[u]`. -/
abbrev Zu : Subalgebra ℤ (𝓞 L) := Algebra.adjoin ℤ ({E.u} : Set (𝓞 L))

theorem comb_eq (a : Fin n → ℚ) : comb E.x a = E.ev a := (E.ev_apply a).symm

theorem comb_int_eq (z : Fin n → ℤ) :
    (comb E.x fun i ↦ (z i : ℚ)) = ∑ i : Fin n, (z i : L) * E.x ^ (i : ℕ) := by
  simp only [comb, Int.cast_smul_eq_zsmul, zsmul_eq_mul]

theorem comb_int_mem (z : Fin n → ℤ) :
    ∃ y ∈ Zu E, (y : L) = comb E.x fun i ↦ (z i : ℚ) := by
  refine ⟨∑ i : Fin n, (z i : 𝓞 L) * E.u ^ (i : ℕ), sum_mem fun i _ ↦ mul_mem
    (intCast_mem _ _) (pow_mem (Algebra.self_mem_adjoin_singleton ℤ E.u) _), ?_⟩
  change algebraMap (𝓞 L) L _ = _
  rw [comb_int_eq]
  simp [map_sum]

theorem exists_comb_int {y : 𝓞 L} (hy : y ∈ Zu E) :
    ∃ z : Fin n → ℤ, (y : L) = comb E.x fun i ↦ (z i : ℚ) := by
  obtain ⟨q, rfl⟩ := E.exists_poly hy
  refine ⟨fun i ↦ (q %ₘ g).coeff i, ?_⟩
  have h1 : aeval E.x (q %ₘ g) = aeval E.x q := by
    rw [modByMonic_eq_sub_mul_div, map_sub, map_mul, E.rootQ, zero_mul, sub_zero]
  have h2 : (q %ₘ g).natDegree < n := by
    have := natDegree_modByMonic_lt q E.monic (fun h ↦ E.pos.ne' (by rw [← E.deg, h, natDegree_one]))
    rwa [E.deg] at this
  rw [coe_aeval]
  change aeval E.x q = _
  rw [← h1, aeval_eq_sum_range' h2, ← Fin.sum_univ_eq_sum_range, comb_int_eq]
  simp

theorem norm_tOf {N : ℕ} (hN : N ≠ 0) (hodd : Odd n) (hf : (fPoly N g).coeff 0 = -1) :
    Algebra.norm ℚ (tOf N E.u) = 1 := by
  have ht : aeval (tOf N E.u) (castP ℚ (fPoly N g)) = 0 := by
    rw [aeval_castP, tOf]; simpa using aeval_fPoly N E.rootQ
  have hint : IsIntegral ℚ (tOf N E.u) := IsIntegral.of_finite ℚ _
  have hdeg : (minpoly ℚ (tOf N E.u)).natDegree = finrank ℚ L := by
    rw [← Field.primitive_element_iff_minpoly_natDegree_eq, eq_top_iff,
      ← (Field.primitive_element_iff_minpoly_natDegree_eq ℚ E.x).2 E.deg_minpoly,
      IntermediateField.adjoin_simple_le_iff]
    have hN' : (N : L) ≠ 0 := Nat.cast_ne_zero.2 hN
    have : E.x = (tOf N E.u - 1) / N := by
      rw [tOf, Fld.x]; simp; field_simp
    rw [this]
    exact div_mem (sub_mem (IntermediateField.mem_adjoin_simple_self ℚ _) (one_mem _))
      (natCast_mem _ N)
  have hm : (castP ℚ (fPoly N g)).Monic := (monic_fPoly N E.monic).map _
  have hd : (castP ℚ (fPoly N g)).natDegree = n := by
    rw [castP, (monic_fPoly N E.monic).natDegree_map, natDegree_fPoly, E.deg]
  have hirr : Irreducible (castP ℚ (fPoly N g)) := by
    rw [eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hm (minpoly.dvd ℚ _ ht)
      (by rw [hdeg, E.rank, hd])]
    exact minpoly.irreducible hint
  have hc := charpoly_eq hm hirr hd (T := Algebra.leftMulMatrix E.bas (tOf N E.u))
    (by rw [aeval_algHom_apply, ht, map_zero])
  rw [Algebra.norm_eq_matrix_det E.bas, Matrix.det_eq_sign_charpoly_coeff, hc, Fintype.card_fin,
    hodd.neg_one_pow, castP, coeff_map, hf]
  simp

theorem exists_nearInt {m e : ℕ}
    (He : ∀ q : ℤ[X], NearInt m (AdjoinRoot.mk g q ^ e)) {y : 𝓞 L} (hy : y ∈ Zu E) :
    ∃ (r : ℤ) (w : 𝓞 L), w ∈ Zu E ∧ y ^ e = r + m * w := by
  obtain ⟨q, rfl⟩ := E.exists_poly hy
  obtain ⟨r, w, hw⟩ := He q
  obtain ⟨w, rfl⟩ := AdjoinRoot.mk_surjective w
  let f : AdjoinRoot g →+* 𝓞 L := AdjoinRoot.lift (Int.castRingHom _) E.u E.root
  have hf : ∀ q, f (AdjoinRoot.mk g q) = aeval E.u q := fun q ↦ rfl
  refine ⟨r, aeval E.u w, aeval_mem_adjoin_singleton ℤ E.u, ?_⟩
  have := congrArg f hw
  rwa [map_pow, map_add, map_mul, map_intCast, map_natCast, hf, hf] at this

end Fld

section Emb

variable {g : ℤ[X]} {L : Type} [Field L] [NumberField L] (E : Fld Z.n g L)

theorem linInd_emb (ψ : L →ₐ[ℚ] Z.D) : LinearIndependent ℚ fun i : Fin Z.n ↦ ψ E.x ^ (i : ℕ) := by
  have := E.linInd.map' ψ.toLinearMap (LinearMap.ker_eq_bot.2 ψ.toRingHom.injective)
  simpa [Function.comp_def] using this

theorem mem_range_of_commute' (ψ : L →ₐ[ℚ] Z.D) {N : ℕ} (hN : N ≠ 0) {c : Z.D}
    (hc : c * ψ (tOf N E.u) = ψ (tOf N E.u) * c) : ∃ l, ψ l = c := by
  refine mem_range_of_commute ψ (E.rank.trans (TauCeti.Algebra.deg_eq_of_finrank_eq_sq Z.rank).symm)
    fun y ↦ ?_
  have hN' : (N : L) ≠ 0 := Nat.cast_ne_zero.2 hN
  have hx : E.x = algebraMap ℚ L (N : ℚ)⁻¹ * (tOf N E.u - 1) := by
    rw [tOf, Fld.x, map_inv₀, map_natCast]; field_simp; ring
  have hcom : Commute (ψ E.x) c := by
    rw [hx, map_mul, map_sub, map_one, AlgHom.commutes]
    exact Commute.mul_left (_root_.Algebra.commutes _ _)
      (Commute.sub_left (Commute.symm hc) (Commute.one_left _))
  rw [← E.ev.apply_symm_apply y, ← comb_eq, map_comb]
  exact (Commute.sum_left _ _ _ fun i _ ↦ (hcom.pow_left _).smul_left _).eq

theorem at_of_adm {v : Place} {c k : ℕ} (hv : v.prime ∣ c) (hk : k ∈ admN c) {x : Z.D}
    (h : At v ((k : Z.D) * x)) : At v x := by
  have := h.inv_smul (n := k) fun hd ↦ (prime_prime v).one_lt.ne'
    (Nat.eq_one_of_dvd_coprimes hk.2 hd hv)
  rwa [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (Nat.cast_ne_zero.2 hk.1)] at this

/-- An embedding of `L` that is integral at `V` on `ℤ[u]` and optimal at the primes of the
index. -/
theorem exists_wdat (V : Finset Place) (ψ₀ : L →ₐ[ℚ] Z.D)
    (hW : ∀ v : Place, v.prime ∣ idx E.u → ¬ Z.Ram v) :
    ∃ (ψ : L →ₐ[ℚ] Z.D) (W : WDat (mkOrd Z) (Zu E)), W.ψ = ψ.toRingHom ∧ W.r ∈ admN (modV V) := by
  classical
  have hc : idx E.u ≠ 0 := E.idx_ne_zero
  let C := (finite_dvd hc).toFinset
  have hC : ∀ v, v ∈ C ↔ v.prime ∣ idx E.u := fun v ↦ Set.Finite.mem_toFinset _
  obtain ⟨y, hy1, hy2⟩ := exists_opt_base (V ∪ C) C Finset.subset_union_right
    (fun v hv ↦ hW v ((hC v).1 hv)) E.monic E.deg
    (by rw [← map_aevalZ ψ₀, E.rootQ, map_zero]) (linInd_emb E ψ₀)
  let ψ := cjHom ψ₀ y
  have hcomb : ∀ a : Fin Z.n → ℚ, ψ (comb E.x a) = cjl y (comb (ψ₀ E.x) a) := fun a ↦ by
    rw [← map_comb]; rfl
  have hcl : ∀ i : Fin Z.n, ∃ s ∈ admN (modV (V ∪ C)), (s : Z.D) * ψ (E.x ^ (i : ℕ)) ∈ Z.O :=
    fun i ↦ by
      have : ∀ v ∈ V ∪ C, At v (ψ (E.x ^ (i : ℕ))) := fun v hv ↦ by
        rw [map_pow]
        induction (i : ℕ) with
        | zero => rw [pow_zero]; exact at_one
        | succ k ih => rw [pow_succ]; exact ih.mul (hy1 v hv)
      obtain ⟨s, hs, hcop, h⟩ := exists_coprime_clear _ this
      rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul] at h
      exact ⟨s, ⟨hs, hcop⟩, h⟩
  choose s hs hsO using hcl
  have hr : ∏ i, s i ∈ admN (modV (V ∪ C)) := prod_mem fun i _ ↦ hs i
  have hr' : ∀ d, d ∣ modV (V ∪ C) ∨ (∀ p, p.Prime → p ∣ d → p ∣ modV (V ∪ C)) →
      ∏ i, s i ∈ admN d := fun d hd ↦ ⟨hr.1, Nat.coprime_of_dvd fun p hp h1 h2 ↦ by
    have : p ∣ modV (V ∪ C) := hd.elim (h2.trans ·) fun h ↦ h p hp h2
    exact hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hr.2 h1 this)⟩
  refine ⟨ψ, ⟨ψ.toRingHom, ∏ i, s i, hr' _ (Or.inr fun p hp hd ↦ ?_), hc, fun z hz ↦ ?_,
    fun z hz ↦ ?_⟩, rfl, hr' _ (Or.inr fun p hp hd ↦ ?_)⟩
  · have : (placeOf p hp).prime ∣ modV (V ∪ C) :=
      dvd_modV.2 (Finset.mem_union_right _ ((hC _).2 (by rwa [prime_placeOf])))
    rwa [prime_placeOf] at this
  · obtain ⟨a, ha⟩ := exists_comb_int E hz
    change _ * ψ (z : L) ∈ Z.O
    rw [ha, map_comb, comb, Finset.mul_sum]
    refine sum_mem fun i _ ↦ ?_
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem s (Finset.mem_univ i)
    rw [mul_smul_comm, Int.cast_smul_eq_zsmul, hk, mul_comm (s i), Nat.cast_mul, mul_assoc,
      ← nsmul_eq_mul]
    rw [← map_pow]
    exact zsmul_mem (nsmul_mem (hsO i) k) _
  · obtain ⟨k, hk, hz⟩ := hz
    obtain ⟨a, ha⟩ := exists_comb_int E (ix_mul_mem (Zu E) z)
    have hc' : (idx E.u : L) ≠ 0 := Nat.cast_ne_zero.2 hc
    have hz' : (z : L) = comb E.x fun i ↦ (a i : ℚ) / idx E.u := by
      have ha : (idx E.u : L) * z = comb E.x fun i ↦ (a i : ℚ) := by rw [← ha]; push_cast; rfl
      apply mul_left_cancel₀ hc'
      rw [ha, comb, comb, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Rat.smul_def]; push_cast; field_simp
    have hint : ∀ i, ∃ b : ℤ, (idx E.u : ℚ) * b = a i := fun i ↦
      exists_int_of_vdeep_fact hc fun v ↦ by
        by_cases hv : v.prime ∣ idx E.u
        · have h1 := at_of_adm hv hk (at_of_mem (v := v) hz)
          change At v (ψ z) at h1
          rw [hz', hcomb] at h1
          have h2 := (vdeep_mul_of_eq (valued_natCast (v := v) hc)).2 (hy2 v ((hC v).2 hv) _ h1 i)
          rw [add_zero, ← map_natCast (algebraMap ℚ (Kv v)), ← map_mul,
            mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hc)] at h2
          simpa using h2
        · simpa [Nat.factorization_eq_zero_of_not_dvd hv] using vdeep_intCast (v := v) (a i)
    choose b hb using hint
    obtain ⟨w, hw, hw'⟩ := comb_int_mem E b
    have : z = w := RingOfIntegers.ext (by
      rw [hz', hw']; congr 1; funext i
      rw [← hb, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hc)])
    rwa [this]
  · have : (placeOf p hp).prime ∣ modV (V ∪ C) :=
      dvd_modV.2 (Finset.mem_union_left _ (dvd_modV.1 (by rwa [prime_placeOf])))
    rwa [prime_placeOf] at this

end Emb

end

end CountPart.OR
