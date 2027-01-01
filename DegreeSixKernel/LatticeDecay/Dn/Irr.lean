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
public import DegreeSixKernel.LatticeDecay.Dn.Family
public import DegreeSixKernel.LatticeDecay.Dn.Norm
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! A local element at an unramified place of prime norm such that every nearby global
element has characteristic polynomial irreducible modulo that place. -/

set_option autoImplicit false
set_option linter.all false

noncomputable section

namespace LatticeDecay.Dn

open NumberField IsDedekindDomain Polynomial Module DegreeSixKernel KernelCore

/-- An irreducible polynomial of degree `n` over `𝔽_p` with constant term `(-1)^n`. -/
theorem exists_irr_poly (p : ℕ) [hp : Fact p.Prime] {n : ℕ} (hn : 0 < n) :
    ∃ f : (ZMod p)[X], f.Monic ∧ Irreducible f ∧ f.natDegree = n ∧ f.coeff 0 = (-1) ^ n := by
  have hn0 : n ≠ 0 := hn.ne'
  have hp2 := hp.out.two_le
  let F := GaloisField p n
  have hF : finrank (ZMod p) F = n := GaloisField.finrank p hn0
  obtain ⟨β, hβ⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord : orderOf β = p ^ n - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hβ, Nat.card_units, GaloisField.card p n hn0]
  set N := ∑ i ∈ Finset.range n, p ^ i
  have hN : (p - 1) * N = p ^ n - 1 := by
    have := geom_sum_mul (p : ℤ) n
    have h1 : 1 ≤ p ^ n := Nat.one_le_pow _ _ hp.out.pos
    zify [h1, hp.out.one_le]
    rw [mul_comm]; simpa [N] using this
  set α : F := ((β ^ (p - 1) : Fˣ) : F)
  have hint : IsIntegral (ZMod p) α := .of_finite _ _
  set f := minpoly (ZMod p) α
  have hirr : Irreducible f := minpoly.irreducible hint
  have hdeg : f.natDegree = n := by
    have hle : f.natDegree ≤ n := hF ▸ minpoly.natDegree_le α
    refine le_antisymm hle (not_lt.1 fun hlt => ?_)
    set d := f.natDegree
    have hd0 : d ≠ 0 := hirr.natDegree_pos.ne'
    have h1 : α ^ p ^ d - α = 0 := by
      have := aeval_eq_zero_of_dvd_aeval_eq_zero
        (hirr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.1 (dvd_refl d)) (minpoly.aeval (ZMod p) α)
      simpa using this
    have h2 : 1 ≤ p ^ d := Nat.one_le_pow _ _ hp.out.pos
    have h3 : β ^ ((p - 1) * (p ^ d - 1)) = 1 := by
      rw [pow_mul]
      apply mul_right_cancel (b := β ^ (p - 1))
      rw [← pow_succ, Nat.sub_add_cancel h2, one_mul]
      exact Units.ext (by simpa [α, sub_eq_zero] using h1)
    have h4 := orderOf_dvd_of_pow_eq_one h3
    rw [hord, ← hN] at h4
    have h5 : N ∣ p ^ d - 1 := Nat.dvd_of_mul_dvd_mul_left (by omega) h4
    have h6 : 1 < p ^ d := Nat.one_lt_pow hd0 hp.out.one_lt
    have h7 := Nat.le_of_dvd (by omega) h5
    have h8 : p ^ d ≤ N := Finset.single_le_sum (f := fun i => p ^ i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 hlt)
    omega
  have htop : Algebra.adjoin (ZMod p) {α} = ⊤ :=
    (IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic hint.isAlgebraic).1
      (IntermediateField.eq_of_le_of_finrank_eq le_top (by
        rw [IntermediateField.adjoin.finrank hint, IntermediateField.finrank_top', hF]
        exact hdeg))
  let pb := PowerBasis.ofAdjoinEqTop hint htop
  have hnorm : Algebra.norm (ZMod p) α = 1 := by
    apply (algebraMap (ZMod p) F).injective
    rw [FiniteField.algebraMap_norm_eq_pow_sum, hF, Nat.card_zmod, map_one]
    change ((β ^ (p - 1) : Fˣ) : F) ^ N = 1
    rw [← Units.val_pow_eq_pow_val, ← pow_mul, hN, ← hord, pow_orderOf_eq_one, Units.val_one]
  have hc := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb
  rw [show pb.dim = n from hdeg] at hc
  change Algebra.norm (ZMod p) α = (-1) ^ n * f.coeff 0 at hc
  rw [hnorm] at hc
  exact ⟨f, minpoly.monic hint, hirr, hdeg, by
    have : ((-1 : ZMod p) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
    linear_combination (-(-1 : ZMod p) ^ n) * hc - f.coeff 0 * this⟩

/-- A companion matrix over `ℤ`. -/
theorem exists_companion {F : ℤ[X]} (hF : F.Monic) {n : ℕ} (hn : F.natDegree = n) :
    ∃ A : Mat n ℤ, A.charpoly = F := by
  subst hn
  let pb := AdjoinRoot.powerBasis' hF
  refine ⟨Algebra.leftMulMatrix pb.basis pb.gen, (charpoly_leftMulMatrix pb).trans ?_⟩
  refine (minpoly.unique' ℤ _ hF ?_ fun q hq => or_iff_not_imp_left.2 fun h0 hr => ?_).symm
  · change aeval (AdjoinRoot.root F) F = 0
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  · rw [degree_eq_natDegree hF.ne_zero] at hq
    exact hq.not_ge (pb.dim_le_degree_of_root h0 hr)

/-- An element of `SLₙ(ℤ)` whose characteristic polynomial is irreducible modulo `p`. -/
theorem exists_irr_sl (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n) :
    ∃ A : SLn n ℤ, Irreducible ((A : Mat n ℤ).charpoly.map (Int.castRingHom (ZMod p))) := by
  obtain ⟨f, hf, hirr, hdeg, h0⟩ := exists_irr_poly p hn
  obtain ⟨G, hG, hGd, hGm⟩ := lifts_and_natDegree_eq_and_monic
    (mem_lifts_of_surjective (ZMod.ringHom_surjective (Int.castRingHom (ZMod p))) f) hf
  set F : ℤ[X] := G - C (G.coeff 0 - (-1) ^ n)
  have hlt : (C (G.coeff 0 - (-1) ^ n)).degree < G.degree := by
    rw [degree_eq_natDegree hGm.ne_zero, hGd, hdeg]
    exact degree_C_le.trans_lt (by exact_mod_cast hn)
  have hF : F.Monic := hGm.sub_of_left hlt
  have hFd : F.natDegree = n := by
    rw [natDegree_sub_eq_left_of_natDegree_lt, hGd, hdeg]
    rw [natDegree_C, hGd, hdeg]; exact hn
  have hFf : F.map (Int.castRingHom (ZMod p)) = f := by
    have : Int.castRingHom (ZMod p) (G.coeff 0) = (-1) ^ n := by rw [← h0, ← hG, coeff_map]
    rw [Polynomial.map_sub, hG, map_C, map_sub, map_pow, map_neg, map_one, this]; simp
  obtain ⟨A, hA⟩ := exists_companion hF hFd
  refine ⟨⟨A, ?_⟩, ?_⟩
  · rw [Matrix.det_eq_sign_charpoly_coeff, hA, Fintype.card_fin, show F.coeff 0 = (-1) ^ n by simp only [F, coeff_sub, coeff_C_zero]; ring, ← mul_pow]; simp
  · change Irreducible (A.charpoly.map _); rwa [hA, hFf]

variable {Z : Setup}

theorem vdeep_one_lt {v : Place} {x : Kv v} (h : VDeep v (1 : ℕ) x) : Valued.v x < 1 :=
  h.trans_lt (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num)

theorem vl_intCast_le {v : Place} (a : ℤ) : Valued.v (a : Kv v) ≤ 1 := by
  rw [← map_intCast (algebraMap ℚ (Kv v)), valued_k]
  simpa using vl_int_le v (a : 𝓞 ℚ)

/-- Congruent integral matrices have congruent characteristic polynomials. -/
theorem sub_mem_of_near {v : (ZPl Z)} (A : Mat Z.n ℤ) (B : Mat Z.n (Kv v))
    (hB : ∀ i j, VDeep v (1 : ℕ) (B i j - (A i j : Kv v)))
    {f : (𝓞 ℚ)[X]} (hf : B.charpoly = castK (Kv v) (intP f)) (i : ℕ) :
    f.coeff i - A.charpoly.coeff i ∈ v.asIdeal := by
  let O := v.adicCompletionIntegers ℚ
  let A' : Mat Z.n O := A.map (Int.castRingHom O)
  have hA' : ∀ i j, ((A' i j : O) : Kv v) = A i j := fun i j => by simp [A']
  have hint : ∀ i j, Valued.v (B i j) ≤ 1 := fun i j => by
    simpa using Valuation.map_add_le _ (vdeep_one_lt (hB i j)).le (vl_intCast_le (v := v) (A i j))
  let B' : Mat Z.n O := Matrix.of fun i j => ⟨B i j, hint i j⟩
  have hred : B'.map (IsLocalRing.residue O) = A'.map (IsLocalRing.residue O) := by
    ext i j
    rw [Matrix.map_apply, Matrix.map_apply, ← sub_eq_zero, ← map_sub]
    refine (IsLocalRing.residue_eq_zero_iff _).mpr ((Valuation.mem_maximalIdeal_iff _ _).mpr ?_)
    change Valued.v (B i j - (A' i j : O)) < 1
    rw [hA']; exact vdeep_one_lt (hB i j)
  have hAc : A'.charpoly.coeff i = A.charpoly.coeff i := by
    rw [show A'.charpoly = _ from Matrix.charpoly_map A (Int.castRingHom O), coeff_map]; rfl
  have h1 : IsLocalRing.residue O (B'.charpoly.coeff i - A'.charpoly.coeff i) = 0 := by
    rw [map_sub, ← coeff_map, ← coeff_map, ← Matrix.charpoly_map, ← Matrix.charpoly_map, hred,
      sub_self]
  rw [hAc] at h1
  have h2 : Valued.v (((B'.charpoly.coeff i : O) : Kv v) - A.charpoly.coeff i) < 1 := by
    have := (Valuation.mem_maximalIdeal_iff _ _).mp ((IsLocalRing.residue_eq_zero_iff _).mp h1)
    simpa using this
  have h3 : ((B'.charpoly.coeff i : O) : Kv v) = algebraMap ℚ (Kv v) (f.coeff i : ℚ) := by
    change O.subtype _ = _
    rw [← coeff_map, ← Matrix.charpoly_map, show B'.map O.subtype = B from rfl, hf]
    simp [castK, castQ, intP]
  rw [h3, ← map_intCast (algebraMap ℚ (Kv v)), ← map_sub, valued_k] at h2
  exact (v.valuation_lt_one_iff_mem (K := ℚ) _).1 (by simpa using h2)

/-- A local element forcing irreducibility modulo `φ`. -/
theorem exists_irr_loc {p : ℕ} [Fact p.Prime] (φ : Res ℚ p) (M : MatModel Z (Res.place φ)) :
    ∃ g : Z.Gv (Res.place φ), Z.InK _ 0 g ∧ ∀ (x : Z.G) (f : (𝓞 ℚ)[X]), (HasIC Z) (val x) f →
      Z.InK _ 1 (g⁻¹ * Z.toLoc _ x) → Irreducible (f.map φ) := by
  obtain ⟨A, hA⟩ := exists_irr_sl p (Nat.pos_of_ne_zero (KernelCore.Ord.n_ne Z))
  let A' : SLn Z.n (Kv (Res.place φ)) := A
  have hA' : ∀ i j, (A' : Mat Z.n (Kv (Res.place φ))) i j = (A : Mat Z.n ℤ) i j := fun _ _ => rfl
  have hK : Z.InK _ 0 (M.e.symm A') := by
    rw [← M.mem_K, MulEquiv.apply_symm_apply]
    intro i j
    simp only [VDeep, Nat.cast_zero, neg_zero, WithZero.exp_zero, hA']
    have : (1 : Mat Z.n (Kv (Res.place φ))) i j = ((1 : Mat Z.n ℤ) i j : ℤ) := by
      simp only [Matrix.one_apply]; split_ifs <;> simp
    rw [this, ← Int.cast_sub]; exact vl_intCast_le _
  refine ⟨M.e.symm A', hK, fun x f hf hx => ?_⟩
  have h := (M.mem 1 _).1 (sub_of_inK hK hx)
  rw [map_sub, ← M.e_eq, ← M.e_eq, MulEquiv.apply_symm_apply] at h
  have hc : (M.e (Z.toLoc _ x) : Mat Z.n (Kv (Res.place φ))).charpoly = castK _ (intP f) := by
    rw [M.e_eq]; exact M.charpoly _ _ hf.2.2
  convert hA using 1
  ext i
  have := (Res.mem_place φ _).1 (sub_mem_of_near (A : Mat Z.n ℤ) _ (fun i j => h i j) hc i)
  simpa [sub_eq_zero] using this

end LatticeDecay.Dn

end
end
