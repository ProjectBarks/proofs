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
public import DegreeSixKernel.KernelCore.AM.Move
public import DegreeSixKernel.KernelCore.Diag
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! A local splitting criterion. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false

namespace KernelCore.AM

open NumberField IsDedekindDomain WithZero TensorProduct DegreeSixKernel KernelCore KernelCore.MN KernelCore.DT KernelCore.Ord KernelCore.Ap KernelCore.Dg Polynomial IsDiscreteValuationRing

noncomputable section
section Gen
variable {A : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [HenselianLocalRing A]
  {n : ℕ}

theorem av_lt {a ϖ : A} (ha : a ≠ 0) (hϖ : Irreducible ϖ) : addVal A a < addVal A (a * ϖ) := by
  rw [addVal_mul, addVal_uniformizer hϖ]
  exact (ENat.lt_add_one_iff (addVal_eq_top_iff.not.2 ha)).2 le_rfl

theorem av_lt' {a ϖ : A} (ha : a ≠ 0) (hϖ : Irreducible ϖ) (x : A) :
    addVal A a < addVal A (a * ϖ * x) :=
  (av_lt ha hϖ).trans_le (addVal_le_iff_dvd.2 (dvd_mul_right _ _))

theorem dvd_deriv (r : Fin n → A) {i j : Fin n} (h : i ≠ j) :
    r i - r j ∣ (derivative (prodX Finset.univ r)).eval (r i) := by
  rw [eval_deriv_prodX, eval_prodX]
  exact Finset.dvd_prod_of_mem (fun j ↦ r i - r j) (Finset.mem_erase.2 ⟨h.symm, Finset.mem_univ _⟩)

theorem deriv_ne {r : Fin n → A} (hr : Function.Injective r) (i : Fin n) :
    (derivative (prodX Finset.univ r)).eval (r i) ≠ 0 := by
  rw [eval_deriv_prodX, eval_prodX]
  exact Finset.prod_ne_zero_iff.2 fun j hj ↦ sub_ne_zero.2 (hr.ne (Finset.ne_of_mem_erase hj).symm)

/-- Matrices close to a diagonal matrix with distinct entries have distinct eigenvalues. -/
theorem exists_stable {r : Fin n → A} (hr : Function.Injective r) :
    ∃ δ : A, δ ≠ 0 ∧ ∀ B : Matrix (Fin n) (Fin n) A, ∃ z : Fin n → A, Function.Injective z ∧
      ∀ i, (Matrix.diagonal r + δ • B).charpoly.IsRoot (z i) := by
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible A
  set F := prodX Finset.univ r with hF
  set Δ := ∏ i, F.derivative.eval (r i) with hΔ
  have hΔ0 : Δ ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ ↦ deriv_ne hr i
  have hdΔ : ∀ i, F.derivative.eval (r i) ∣ Δ := fun i ↦
    Finset.dvd_prod_of_mem (fun i ↦ F.derivative.eval (r i)) (Finset.mem_univ i)
  have hϖ0 := hϖ.ne_zero
  have hε0 : Δ * ϖ ≠ 0 := mul_ne_zero hΔ0 hϖ0
  refine ⟨Δ * ϖ * Δ, mul_ne_zero hε0 hΔ0, fun B ↦ ?_⟩
  set δ := Δ * ϖ * Δ with hδ
  set G := (Matrix.diagonal r + δ • B).charpoly with hG
  obtain ⟨k, hk⟩ : C δ ∣ G - F := by
    let π := Ideal.Quotient.mk (Ideal.span {δ})
    have hπ : π δ = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self δ)
    have e : π.mapMatrix (Matrix.diagonal r + δ • B) = π.mapMatrix (Matrix.diagonal r) := by
      ext i j; simp [hπ]
    have e' : (G - F).map π = 0 := by
      rw [Polynomial.map_sub, sub_eq_zero, hG, ← Matrix.charpoly_map, ← RingHom.mapMatrix_apply, e,
        RingHom.mapMatrix_apply, Matrix.charpoly_map, Matrix.charpoly_diagonal]; rfl
    refine (C_dvd_iff_dvd_coeff _ _).2 fun i ↦ Ideal.mem_span_singleton.1 ?_
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simpa using congrArg (fun p ↦ p.coeff i) e'
  have hGk : G = F + C δ * k := by rw [← hk]; ring
  have hlt : ∀ i x, addVal A (F.derivative.eval (r i)) < addVal A (δ * x) := fun i x ↦ by
    rw [hδ, mul_assoc]
    exact (addVal_le_iff_dvd.2 (hdΔ i)).trans_lt (av_lt' hΔ0 hϖ _)
  have hroot : ∀ i, ∃ z, G.IsRoot z ∧ Δ * ϖ ∣ z - r i := fun i ↦ by
    have hder : addVal A (G.derivative.eval (r i)) = addVal A (F.derivative.eval (r i)) := by
      rw [hGk, derivative_add, derivative_C_mul, eval_add, eval_mul, eval_C]
      exact (addVal A).map_add_eq_of_lt_left (hlt i _)
    have hFi : F.eval (r i) = 0 := by
      rw [hF, eval_prodX]; exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
    obtain ⟨z, ⟨hz, hz'⟩, -⟩ := (G.existsUnique_isRoot_le_addVal_iff (r i)
      (r := addVal A (Δ * ϖ)) (by
        rw [hder]; exact (addVal_le_iff_dvd.2 (hdΔ i)).trans_lt (av_lt hΔ0 hϖ))).2 (by
      rw [hder, hGk, eval_add, hFi, zero_add, eval_mul, eval_C, addVal_mul (a := δ), hδ, addVal_mul (a := Δ * ϖ)]
      exact (add_le_add le_rfl (addVal_le_iff_dvd.2 (hdΔ i))).trans le_self_add)
    exact ⟨z, hz, addVal_le_iff_dvd.1 hz'⟩
  choose z hz hz' using hroot
  refine ⟨z, fun i j e ↦ by_contra fun h ↦ ?_, hz⟩
  have h1 : (r i - r j) * ϖ ∣ Δ * ϖ := mul_dvd_mul_right ((dvd_deriv r h).trans (hdΔ i)) _
  have h2 : (r i - r j) * ϖ ∣ (r i - r j) * 1 := by
    rw [mul_one]
    convert dvd_sub (h1.trans (hz' j)) (h1.trans (hz' i)) using 1
    rw [e]; ring
  exact hϖ.not_isUnit (isUnit_of_dvd_one
    ((mul_dvd_mul_iff_left (sub_ne_zero.2 (hr.ne h))).1 h2))

end Gen

section Eig
variable {A : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [CharZero A]

/-- Distinct elements whose product is `e` up to a power. -/
theorem exists_eig (m : ℕ) {e : A} (he : e ≠ 0) :
    ∃ (s : A) (r : Fin (m + 1) → A), s ≠ 0 ∧ Function.Injective r ∧ ∏ i, r i = s ^ (m + 1) * e := by
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible A
  let t : Fin m → A := fun i ↦ ((i : ℕ) + 1 : ℕ)
  have ht : ∀ i, t i ≠ 0 := fun i ↦ Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  set P := ∏ i, t i with hP
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ ↦ ht i
  set w := ϖ * e with hw
  have hw0 : w ≠ 0 := mul_ne_zero hϖ.ne_zero he
  set s := w ^ (m + 1) * P with hs
  have hs0 : s ≠ 0 := mul_ne_zero (pow_ne_zero _ hw0) hP0
  have hne : ∀ i, w * e ≠ s * w * t i := fun i h ↦ by
    have : e * 1 = e * (ϖ * (w ^ m * P * t i)) := by
      apply mul_left_cancel₀ hw0
      rw [mul_one, h, hs]; nth_rw 1 [hw]; ring
    exact hϖ.not_isUnit (isUnit_of_dvd_one ⟨_, mul_left_cancel₀ he this⟩)
  refine ⟨s, Fin.cons (w * e) fun i ↦ s * w * t i, hs0, ?_, ?_⟩
  · rw [Fin.cons_injective_iff]
    refine ⟨fun ⟨i, h⟩ ↦ hne i h.symm, fun i j h ↦ Fin.ext ?_⟩
    have := mul_left_cancel₀ (mul_ne_zero hs0 hw0) h
    simpa [t] using this
  · rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← hP]
    rw [pow_succ s]; nth_rw 2 [hs]; ring

end Eig

variable {Z : Setup} {v : Place}

/-- `f` has `n` distinct roots. -/
def Full {K : Type} [Field K] (n : ℕ) (f : K[X]) : Prop :=
  ∃ z : Fin n → K, Function.Injective z ∧ ∀ i, f.IsRoot (z i)

theorem Full.dvd {K : Type} [Field K] {n : ℕ} {f : K[X]} (h : Full n f) : ∃ z : Fin n → K,
    prodX Finset.univ z ∣ f := by
  obtain ⟨z, hz, hf⟩ := h
  refine ⟨z, Finset.prod_dvd_of_coprime (fun i _ j _ hij ↦
    isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 (hz.ne hij)).isUnit) fun i _ ↦
    dvd_iff_isRoot.2 (hf i)⟩

theorem Full.eq {K : Type} [Field K] {n : ℕ} {f : K[X]} (h : Full n f) (hf : f.Monic)
    (hd : f.natDegree ≤ n) : ∃ z : Fin n → K, f = prodX Finset.univ z := by
  obtain ⟨z, hz⟩ := h.dvd
  exact ⟨z, eq_of_monic_of_dvd_of_natDegree_le (monic_prodX _ _) hf hz
    (by rwa [natDegree_prodX, Finset.card_fin])⟩

theorem splits_prodX {K : Type} [Field K] {n : ℕ} (z : Fin n → K) :
    (prodX Finset.univ z).Splits := Splits.prod fun _ _ ↦ Splits.X_sub_C _

theorem exists_scale {c : Kv v} (hc : c ≠ 0) : ∃ k : ℕ, ∀ x, VDeep v k x → VDeep v 0 (c⁻¹ * x) := by
  obtain ⟨k, hk⟩ := exists_vdeep c⁻¹
  exact ⟨k, fun x hx ↦ by simpa using vd_mul hk hx⟩

theorem isRoot_smul {K : Type} [Field K] {n : ℕ} {c : K} (hc : c ≠ 0)
    (B : Matrix (Fin n) (Fin n) K) (z : K) :
    (c • B).charpoly.IsRoot (c * z) ↔ B.charpoly.IsRoot z := by
  simp only [IsRoot.def, eval_charpoly_mat]
  rw [show algebraMap K (Matrix (Fin n) (Fin n) K) (c * z) - c • B =
    c • (algebraMap K _ z - B) by rw [smul_sub, Algebra.smul_def c (algebraMap K _ z), ← map_mul],
    Matrix.det_smul]
  simp [hc]

/-- Near some diagonal matrix of prescribed determinant the characteristic polynomial has
distinct roots. -/
theorem exists_full {m : ℕ} {d : Kv v} (hd : d ≠ 0) :
    ∃ (M : Mat (m + 1) (Kv v)) (k : ℕ), M.det = d ∧
      ∀ B, MDp v k (B - M) → Full (m + 1) B.charpoly := by
  obtain ⟨a, ha⟩ := exists_vdeep d
  have hp0 : (v.prime : Kv v) ^ a ≠ 0 := pow_ne_zero _ prime_ne_zero'
  have he : VDeep v 0 (((v.prime : Kv v) ^ a) ^ (m + 1) * d) := by
    have : VDeep v (a * (m + 1) : ℕ) (((v.prime : Kv v) ^ a) ^ (m + 1)) :=
      vdeep_of_valued (by rw [← pow_mul, ← zpow_natCast, valued_pow_prime])
    exact vd_mono (vd_mul this ha) (by push_cast; nlinarith)
  let e : Zv v := ⟨_, mem_Zv.2 he⟩
  obtain ⟨s, r, hs, hr, hprod⟩ := exists_eig m (e := e) fun h ↦
    mul_ne_zero (pow_ne_zero _ hp0) hd (congrArg Subtype.val h)
  obtain ⟨δ, hδ, H⟩ := exists_stable hr
  have hs' : (s : Kv v) ≠ 0 := fun h ↦ hs (Subtype.ext h)
  have hδ' : (δ : Kv v) ≠ 0 := fun h ↦ hδ (Subtype.ext h)
  set c : Kv v := s * (v.prime : Kv v) ^ a with hc
  have hc0 : c ≠ 0 := mul_ne_zero hs' hp0
  obtain ⟨k, hk⟩ := exists_scale (div_ne_zero hδ' hc0)
  refine ⟨c⁻¹ • Matrix.diagonal fun i ↦ (r i : Kv v), k, ?_, fun B hB ↦ ?_⟩
  · have := congrArg (Ov v).subtype hprod
    rw [map_prod] at this
    rw [Matrix.det_smul, Matrix.det_diagonal, Fintype.card_fin]
    change _ * ∏ i, (Ov v).subtype (r i) = _
    rw [this, map_mul, map_pow]
    change _ * ((s : Kv v) ^ _ * (((v.prime : Kv v) ^ a) ^ (m + 1) * d)) = _
    rw [← mul_assoc ((s : Kv v) ^ _), ← mul_pow, ← hc, ← mul_assoc, ← mul_pow,
      inv_mul_cancel₀ hc0, one_pow, one_mul]
  · have hI : MDp v 0 (((δ : Kv v) / c)⁻¹ • (B - c⁻¹ • Matrix.diagonal
      fun i ↦ (r i : Kv v))) := fun i j ↦ hk _ (hB i j)
    obtain ⟨z, hz, hzr⟩ := H (toInt hI)
    have e1 : (Ov v).subtype.mapMatrix (Matrix.diagonal r + δ • toInt hI) = c • B := by
      have : (Ov v).subtype.mapMatrix (δ • toInt hI) =
          c • (B - c⁻¹ • Matrix.diagonal fun i ↦ (r i : Kv v)) := by
        refine Matrix.ext fun i j ↦ ?_
        change (δ : Kv v) * (((δ : Kv v) / c)⁻¹ * _) = c * _
        rw [inv_div, ← mul_assoc, mul_div_cancel₀ _ hδ']
      rw [map_add, map_diag, this, smul_sub, smul_inv_smul₀ hc0, add_sub_cancel]
    refine ⟨fun i ↦ z i / c, fun i j h ↦ hz (Subtype.ext ((div_left_inj' hc0).1 h)), fun i ↦ ?_⟩
    rw [← isRoot_smul hc0, mul_div_cancel₀ _ hc0, ← e1, RingHom.mapMatrix_apply,
      Matrix.charpoly_map]
    exact (hzr i).map (f := (Ov v).subtype)

theorem exists_full' {n : ℕ} (hn : n ≠ 0) {d : Kv v} (hd : d ≠ 0) :
    ∃ (M : Mat n (Kv v)) (k : ℕ), M.det = d ∧ ∀ B, MDp v k (B - M) → Full n B.charpoly := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact exists_full hd

/-- A local coset on which `x g` has distinct eigenvalues. -/
theorem exists_loc_full (hv : ¬ Z.Ram v) {x : Z.D} (hx : x ≠ 0) :
    ∃ (g : Z.Gv v) (k : ℕ), ∀ y : Z.G, g⁻¹ * Z.toLoc v y ∈ Ksub Z v k →
      Full Z.n (castQ (Kv v) (chr (x * val y))) := by
  obtain ⟨M⟩ := nonempty_model hv
  set A := M.ψ (Z.loc v x) with hA
  have hA0 : A.det ≠ 0 := by
    rw [hA, det_algEquiv]; exact fun h ↦ hx (by
      have : nrdB ((1 : Kv v) ⊗ₜ[ℚ] x) = 0 := h
      simpa using this)
  obtain ⟨B, k, hB, H⟩ := exists_full' (n_ne Z) hA0
  have hinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv _ (Ne.isUnit hA0)
  let g : Z.Gv v := mkGv (M.ψ.symm (A⁻¹ * B)) (by
    rw [← det_algEquiv M.ψ, AlgEquiv.apply_symm_apply, ← mul_right_inj' hA0, ← Matrix.det_mul,
      ← mul_assoc, hinv, one_mul, hB, mul_one])
  have hg : M.ψ (Z.lval g) = A⁻¹ * B := AlgEquiv.apply_symm_apply _ _
  obtain ⟨b, hb⟩ := exists_dp (M.ψ.symm B)
  refine ⟨g, k + b, fun y hy ↦ ?_⟩
  rw [← M.charpoly _ _ (hasChar _)]
  refine H _ ?_
  have h1 : Dp v k (M.ψ.symm B * (Z.lval (g⁻¹ * Z.toLoc v y) - 1)) := by
    have := hb.mul (show Dp v ((k + b : ℕ) : ℤ) _ from hy)
    exact this.mono (by push_cast; omega)
  rw [← mdp_model M, map_mul, map_sub, map_one, AlgEquiv.apply_symm_apply, mul_sub, mul_one,
    lval_mul, map_mul, ← mul_assoc] at h1
  have h2 : B * M.ψ (Z.lval g⁻¹) = A := by
    have : B = A * M.ψ (Z.lval g) := by rw [hg, ← mul_assoc, hinv, one_mul]
    rw [this, mul_assoc, ← map_mul, lval_mul_inv, map_one, mul_one]
  rwa [h2, ← map_mul, lval_toLoc, ← map_mul] at h1

/-- An element with distinct eigenvalues at one place generates its maximal subfield. -/
theorem exists_pb (hv : ¬ Z.Ram v) {L : Type} [Field L] [NumberField L] (f : L →ₐ[ℚ] Z.D)
    (hL : Module.finrank ℚ L = Z.n) {y : L} (h : Full Z.n (castQ (Kv v) (chr (f y)))) :
    ∃ pb : PowerBasis ℚ L, pb.gen = y ∧ minpoly ℚ y = chr (f y) := by
  obtain ⟨M⟩ := nonempty_model hv
  have hi : IsIntegral ℚ y := .of_finite ℚ y
  have haev : aeval (f y) (chr (f y)) = 0 := aeval_chr _
  rw [aeval_algHom_apply, map_eq_zero_iff f f.toRingHom.injective] at haev
  have hdvd := minpoly.dvd ℚ y haev
  have hfull : Full Z.n (castQ (Kv v) (minpoly ℚ y)) := by
    obtain ⟨z, hz, hr⟩ := h
    refine ⟨z, hz, fun i ↦ isRoot_of_aeval (A := M.ψ (Z.loc v (f y))) ?_ ?_⟩
    · have : aeval ((restrictHom M.ψ).comp f y) (minpoly ℚ y) = 0 := by
        rw [aeval_algHom_apply, minpoly.aeval, map_zero]
      rwa [castQ, aeval_map_algebraMap]
    · rw [M.charpoly _ _ (hasChar _)]; exact hr i
  obtain ⟨z, hz⟩ := hfull.dvd
  have hdeg : (minpoly ℚ y).natDegree = Z.n := by
    have := natDegree_le_of_dvd hz ((minpoly.monic hi).map _).ne_zero
    rw [natDegree_prodX, Finset.card_fin, castQ, natDegree_map] at this
    exact le_antisymm ((minpoly.natDegree_le y).trans hL.le) this
  have htop' : IntermediateField.adjoin ℚ {y} = ⊤ :=
    IntermediateField.eq_of_le_of_finrank_eq le_top (by
      rw [IntermediateField.adjoin.finrank hi, hdeg, IntermediateField.finrank_top', hL])
  have htop : Algebra.adjoin ℚ {y} = ⊤ :=
    (IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic hi.isAlgebraic).1 htop'
  refine ⟨PowerBasis.ofAdjoinEqTop hi htop, rfl, ?_⟩
  exact (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi) (chr_monic _) hdvd
    (by rw [chr_natDegree, hdeg])).symm

theorem exists_outside (V : Finset Place) : ∃ v, v ∉ V := by
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (modV V + 1)
  refine ⟨placeOf p hpp, fun h ↦ ?_⟩
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero (modV_ne V)) (dvd_modV.2 h)
  rw [prime_placeOf] at this; omega

theorem splits_congr {K : Type} [Field K] (a b : ℚ →+* K) {f : ℚ[X]} (h : (f.map a).Splits) :
    (f.map b).Splits := Subsingleton.elim a b ▸ h

theorem splAt_of_full {x : Z.D} (h : Full Z.n (castQ (Kv v) (chr x))) : SplAt (chr x) v := by
  obtain ⟨z, hz⟩ := h.eq ((chr_monic x).map _) (by rw [castQ, natDegree_map, chr_natDegree])
  have : (castQ (Kv v) (chr x)).Splits := by rw [hz]; exact splits_prodX z
  exact splits_congr _ _ this

/-- Moving `x` by an element of `N` into a maximal subfield split on `T`. -/
theorem Kills.oracle (hO : OrderApi Z) {S : Md} {k : ℕ} {N : Subgroup Z.G} (hN : Kills S k N)
    (hV : ∀ v, Z.Ram v → v ∈ S.V) {x : Z.D} (hx : x ≠ 0) (T : Finset Place) (hT0 : T.Nonempty)
    (hT : ∀ v ∈ T, v ∉ S.V) (n : ℕ) {P : Prop}
    (H : ∀ z ∈ N, (S.F Z).nr n (val z) → (∀ v ∉ S.V, v ∉ T → At v (val z)) →
      ∀ (L : Type) [Field L] [NumberField L] (f : L →ₐ[ℚ] Z.D) (pb : PowerBasis ℚ L),
      Module.finrank ℚ L = Z.n → f pb.gen = x * val z →
      (∀ v ∈ T, SplAt (minpoly ℚ pb.gen) v) → P) : P := by
  classical
  obtain ⟨v₀, hv₀⟩ := hT0
  have key : ∀ v : Place, ∃ (g : Z.Gv v) (k : ℕ), v ∈ T →
      ∀ y : Z.G, g⁻¹ * Z.toLoc v y ∈ Ksub Z v k → Full Z.n (castQ (Kv v) (chr (x * val y))) :=
    fun v ↦ by
      by_cases hv : v ∈ T
      · obtain ⟨g, k, h⟩ := exists_loc_full (mt (hV v) (hT v hv)) hx
        exact ⟨g, k, fun _ ↦ h⟩
      · exact ⟨1, 0, fun h ↦ (hv h).elim⟩
  choose g j hj using key
  obtain ⟨z, hz, h1, h2, h3⟩ := hN.move hO hV T hT g (T.sup j + n)
  have hf : ∀ v ∈ T, Full Z.n (castQ (Kv v) (chr (x * val z))) := fun v hv ↦
    hj v hv z (Ksub_anti ((Finset.le_sup (f := j) hv).trans (Nat.le_add_right _ _)) (h1 v hv))
  refine with_maxSub (x * val z) fun L _ _ f y hL hy ↦ ?_
  rw [← hy] at hf
  obtain ⟨pb, rfl, hpb⟩ := exists_pb (mt (hV v₀) (hT v₀ hv₀)) f hL (hf v₀ hv₀)
  exact H z hz ((S.F Z).nr_mono (Nat.le_add_left _ _) h2) h3 L f pb hL hy
    fun v hv ↦ hpb ▸ splAt_of_full (hf v hv)

end
end KernelCore.AM
end
