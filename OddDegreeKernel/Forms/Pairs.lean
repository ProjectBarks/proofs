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

public import OddDegreeKernel.Forms.Gen
public import OddDegreeKernel.Forms.Distinguished
public import OddDegreeKernel.Forms.Density
public import OddDegreeKernel.Forms.NonExc
import all OddDegreeKernel.Forms.Gen
import all OddDegreeKernel.Forms.Density

/-!
# Pairs of forms attached to units

For a unit `s = q(u)` of norm one in `ℤ[u]`, the matrices `A = G q(U)` and `B = A (1 + N U)`,
where `U` is the companion matrix of `g` and `G` the reference form, are integral, symmetric,
of determinant one, and `A⁻¹ B` has characteristic polynomial `f`. If neither `s` nor `s / t`
is a square, the pair is admissible. If `s` is a square at every root of `g` modulo the primes
of `Qv`, the pair satisfies the congruence condition.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace LayerPart.Forms

open Matrix Polynomial NumberField Module Inputs LayerPart.Pencil LayerPart.Lift LayerPart.Gen
open LayerPart.Gen.Fld LayerPart.Density

noncomputable section

/-! ### Transport along a change of basis -/

section Transport
variable {n : ℕ}

theorem bil_congr {R : Type} [CommRing R] (K A : Mat n R) (x y : Fin n → R) :
    x ⬝ᵥ (Kᵀ * A * K) *ᵥ y = (K *ᵥ x) ⬝ᵥ A *ᵥ (K *ᵥ y) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

theorem commonIso_of_congr {K A B : Mat n ℚ} (hK : IsUnit K.det)
    (h : CommonIso (Kᵀ * A * K) (Kᵀ * B * K)) : CommonIso A B := by
  obtain ⟨W, hW, h⟩ := h
  have hinj : Function.Injective (mulVecLin K) := fun x y e => by
    have := congrArg (K⁻¹ *ᵥ ·) e
    simpa [mulVec_mulVec, nonsing_inv_mul _ hK] using this
  refine ⟨W.map (mulVecLin K), ?_, ?_⟩
  · rw [← hW]; exact (Submodule.equivMapOfInjective _ hinj W).finrank_eq.symm
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    simpa only [bil_congr, mulVecLin_apply] using h x hx y hy

theorem inv_congr {K A : Mat n ℚ} (hK : IsUnit K.det) (hA : IsUnit A.det) :
    (Kᵀ * A * K)⁻¹ = K⁻¹ * A⁻¹ * K⁻¹ᵀ := by
  refine inv_eq_right_inv ?_
  rw [mul_assoc, ← mul_assoc K, ← mul_assoc K, mul_nonsing_inv _ hK, one_mul, mul_assoc,
    ← mul_assoc A, mul_nonsing_inv _ hA, one_mul, ← transpose_mul, nonsing_inv_mul _ hK,
    transpose_one]

theorem admissible_congr {K A B : Mat n ℚ} (hK : IsUnit K.det) (hA : IsUnit A.det)
    (hB : IsUnit B.det) (h : Admissible A B) : Admissible (Kᵀ * A * K) (Kᵀ * B * K) := by
  obtain ⟨h1, h2, h3⟩ := h
  have c1 : ∀ X Y : Mat n ℚ, X * K * (K⁻¹ * Y) = X * Y := fun X Y => by
    rw [mul_assoc, mul_nonsing_inv_cancel_left _ _ hK]
  have c2 : ∀ X Y : Mat n ℚ, X * K⁻¹ᵀ * (Kᵀ * Y) = X * Y := fun X Y => by
    rw [mul_assoc, ← mul_assoc K⁻¹ᵀ, ← transpose_mul, mul_nonsing_inv _ hK, transpose_one,
      one_mul]
  refine ⟨?_, fun h => h2 (commonIso_of_congr hK h), fun h => h3 (commonIso_of_congr hK ?_)⟩
  · have e : (Kᵀ * A * K)⁻¹ * (Kᵀ * B * K) = K⁻¹ * (A⁻¹ * B) * K := by
      rw [inv_congr hK hA, mul_assoc Kᵀ, c2]; simp only [mul_assoc]
    rw [e, mul_assoc, charpoly_mul_comm, mul_nonsing_inv_cancel_right _ _ hK]
    exact h1
  · have e : Kᵀ * A * K * (Kᵀ * B * K)⁻¹ * (Kᵀ * A * K) = Kᵀ * (A * B⁻¹ * A) * K := by
      have c3 : ∀ Y : Mat n ℚ, K⁻¹ᵀ * (Kᵀ * Y) = Y := fun Y => by
        rw [← mul_assoc, ← transpose_mul, mul_nonsing_inv _ hK, transpose_one, one_mul]
      rw [inv_congr hK hB]
      simp only [mul_assoc, mul_nonsing_inv_cancel_left _ _ hK, c3]
    rwa [e] at h

end Transport

/-! ### The matrices -/

section Mat
variable {n : ℕ} {g : ℤ[X]}

/-- The polynomial `1 + N X`. -/
def tq (N : ℕ) : ℤ[X] := 1 + C (N : ℤ) * X

theorem aeval_tq {A : Type} [Ring A] (N : ℕ) (x : A) : aeval x (tq N) = 1 + (N : ℤ) • x := by
  simp [tq]

/-- The form attached to `q(u)`. -/
def frm (n : ℕ) (g q : ℤ[X]) : Mat n ℤ := refG n g * mat n g q

theorem mat_mul (q q' : ℤ[X]) : mat n g (q * q') = mat n g q * mat n g q' := map_mul _ _ _

theorem mat_tq (N : ℕ) : mat n g (tq N) = 1 + (N : ℤ) • cmp n g := aeval_tq N _

theorem add_smul_eq (A : Mat n ℤ) (N : ℕ) :
    A + (N : ℤ) • (A * cmp n g) = A * mat n g (tq N) := by
  rw [mat_tq, mul_add, mul_one, Matrix.mul_smul]

theorem sa_mat (hg : g.Monic) (hd : g.natDegree = n) (hn : 0 < n) (q : ℤ[X]) :
    SA (refG n g) (mat n g q) := (sa_refG hg hd hn).aeval q

theorem frm_isSymm (hg : g.Monic) (hd : g.natDegree = n) (hn : 0 < n) (q : ℤ[X]) :
    (frm n g q).IsSymm := (sa_mat hg hd hn q).isSymm (refG_isSymm g)

theorem frm_mul (q q' : ℤ[X]) : frm n g q * mat n g q' = frm n g (q * q') := by
  rw [frm, frm, mat_mul, mul_assoc]

theorem frm_mul_cmp (q : ℤ[X]) : frm n g q * cmp n g = frm n g (q * X) := by
  rw [← frm_mul, mat, aeval_X]

theorem det_frm (hn : Odd n) (q : ℤ[X]) : (frm n g q).det = (mat n g q).det := by
  rw [frm, det_mul, det_refG hn, one_mul]

theorem adj_frm_mul {q : ℤ[X]} (h : (frm n g q).det = 1) (T : Mat n ℤ) :
    (frm n g q).adjugate * (frm n g q * T) = T := by
  rw [← mul_assoc, adj_mul_self h, one_mul]

theorem castM_refG (R : Type) [CommRing R] : castM R (refG n g) = refG n (castP R g) :=
  map_refG _ _

theorem castM_frm (R : Type) [CommRing R] (q : ℤ[X]) :
    castM R (frm n g q) = refG n (castP R g) * aeval (cmp n (castP R g)) (castP R q) := by
  rw [frm, castM_mul, castM_refG, castM_mat]

/-- The local condition holds for the pair attached to `q`. -/
theorem loc_frm {R : Req n} (F : Fam R) (hF : F.Mem g) (hn : 0 < n) {q : ℤ[X]}
    (hA : (frm n g q).det = 1)
    (hsq : ∀ v ∈ R.Qv, ∀ r : ZMod v, (castP (ZMod v) g).eval r = 0 →
      IsSquare ((castP (ZMod v) q).eval r)) {p : ℕ} (hp : p ∈ F.N.primeFactors) :
    Loc F (frm n g q) p (frm n g q * cmp n g) := by
  have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  have hm : (castP (ZMod p) g).Monic := hF.1.map _
  have hd : (castP (ZMod p) g).natDegree = n := (hF.1.natDegree_map _).trans hF.2.1
  have hc : castM (ZMod p) (cmp n g) = cmp n (castP (ZMod p) g) := map_cmp _ _
  unfold Loc Good
  rw [adj_frm_mul hA, ← hF.2.2.2 p hp, hc, castM_frm]
  by_cases hQ : p ∈ R.Qv
  · rw [ite_eq_left hQ]
    obtain ⟨ρ, hρ⟩ := F.split p hQ
    have hs : Splits' (castP (ZMod p) g) ρ := hF.2.2.2 p hp ▸ hρ
    obtain ⟨c, hc'⟩ := hs.exists_inv_sq (q := castP (ZMod p) q) hn fun i => by
      refine ⟨fun h0 => ?_, hsq p hQ _ (hs.eval_root i)⟩
      have hdet : IsUnit (aeval (cmp n (castP (ZMod p) g)) (castP (ZMod p) q)).det := by
        rw [← castM_mat, det_castM]
        rw [frm, det_mul] at hA
        exact (isUnit_of_mul_isUnit_right (hA ▸ isUnit_one : IsUnit (_ * _))).map
          (Int.castRingHom (ZMod p))
      classical
      obtain ⟨e, he⟩ := hs.interp (Pi.single i 1)
      have h1 : aeval (cmp n (castP (ZMod p) g)) (castP (ZMod p) q * e) = 0 := by
        rw [← map_zero (aeval (R := ZMod p) (cmp n (castP (ZMod p) g)))]
        refine hs.aeval_eq hn fun j => ?_
        rw [eval_mul, he, eval_zero]
        by_cases hj : j = i
        · rw [hj, h0, zero_mul]
        · rw [Pi.single_eq_of_ne hj, mul_zero]
      rw [map_mul] at h1
      have h2 := congrArg ((aeval (cmp n (castP (ZMod p) g)) (castP (ZMod p) q))⁻¹ * ·) h1
      simp only [nonsing_inv_mul_cancel_left _ _ hdet, mul_zero] at h2
      have := hs.eval_eq hn (h2.trans (map_zero _).symm) i
      simp [he] at this
    exact ⟨aeval _ c, commute_aeval _ _, by rw [congr_aeval hm hd hn, hc', mul_one]⟩
  · rw [ite_eq_right hQ]
    refine ⟨hm, hd, ?_, aeval_cmp hm hd hn⟩
    unfold SA
    rw [mul_assoc, ← commute_aeval, ← mul_assoc, sa_refG hm hd hn, mul_assoc]

end Mat

theorem aeval_castP' {A : Type} [Ring A] [Algebra ℚ A] (x : A) (q : ℤ[X]) :
    aeval x (castP ℚ q) = aeval x q := by
  rw [castP_rat, aeval_map_algebraMap]

theorem castP_injective : Function.Injective (castP ℚ) :=
  map_injective _ (Int.cast_injective)

theorem charpoly_castM {n : ℕ} (T : Mat n ℤ) : (castM ℚ T).charpoly = castP ℚ T.charpoly :=
  charpoly_map _ _

theorem inv_castM {n : ℕ} {A : Mat n ℤ} (hA : A.det = 1) :
    (castM ℚ A)⁻¹ = castM ℚ A.adjugate :=
  inv_eq_right_inv (by rw [← castM_mul, self_mul_adj hA, castM_one])

/-! ### The forms on the field -/

section Field
variable {r : ℕ} {g : ℤ[X]} {L : Type} [Field L] [NumberField L] (E : Fld (2 * r + 1) g L)

/-- The last coordinate, with the sign of the reference form. -/
def lam : L →ₗ[ℚ] ℚ := (sgn (2 * r + 1) : ℚ) • E.bas.coord (Fin.last (2 * r))

theorem lam_ev (x : Fin (2 * r + 1) → ℚ) : lam E (E.ev x) = top (2 * r + 1) (sgn (2 * r + 1) : ℚ) ⬝ᵥ x := by
  have : E.bas.coord (Fin.last (2 * r)) (E.ev x) = x (Fin.last _) :=
    congrFun (E.ev.symm_apply_apply x) _
  rw [lam, LinearMap.smul_apply, this, smul_eq_mul, dotProduct, Finset.sum_eq_single (Fin.last _)]
  · simp [top]
  · intro i _ hi; simp only [top]; rw [ite_eq_right (fun h => hi (Fin.ext (by simp; omega)))]
    simp
  · simp

theorem lam_pow (k : ℕ) : lam E (E.x ^ k) =
    top (2 * r + 1) (sgn (2 * r + 1) : ℚ) ⬝ᵥ ((cmp (2 * r + 1) (castP ℚ g) ^ k) *ᵥ e0 _) := by
  rw [← lam_ev E, ← E.leftMul_u, ← map_pow, E.ev_mulVec, E.ev_e0, mul_one]

theorem lam_low (i : ℕ) (hi : i < 2 * r) : lam E (E.x ^ i) = 0 := by
  rw [lam_pow, top_dot_pow _ _ (by omega), ite_eq_right (by omega)]

theorem lam_top : lam E (E.x ^ (2 * r)) ≠ 0 := by
  rw [lam_pow, top_dot_pow _ _ (by omega), ite_eq_left rfl]; exact sgn_ne_zero _

theorem bil_refG (x y : Fin (2 * r + 1) → ℚ) :
    x ⬝ᵥ refG (2 * r + 1) (castP ℚ g) *ᵥ y = lam E (E.ev x * E.ev y) := by
  have h : refG (2 * r + 1) (castP ℚ g) = of fun i j : Fin (2 * r + 1) =>
      lam E (E.x ^ (i : ℕ) * E.x ^ (j : ℕ)) := by
    ext i j; rw [of_apply, ← pow_add, lam_pow]; rfl
  rw [h, ev_apply, ev_apply]
  simp only [dotProduct, mulVec, of_apply, Finset.sum_mul, Finset.mul_sum, map_sum,
    smul_mul_smul_comm, map_smul, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem bil_mul (q : ℤ[X]) (T : Mat (2 * r + 1) ℚ) {a : L}
    (hT : ∀ y, E.ev (T *ᵥ y) = a * E.ev y) (x y : Fin (2 * r + 1) → ℚ) :
    x ⬝ᵥ (castM ℚ (frm (2 * r + 1) g q) * T) *ᵥ y = lam E (aeval E.x q * a * E.ev x * E.ev y) := by
  rw [frm, castM_mul, castM_refG, ← mulVec_mulVec, ← mulVec_mulVec, bil_refG E, E.ev_mat, hT]
  congr 1; ring

theorem bil_frm (q : ℤ[X]) (x y : Fin (2 * r + 1) → ℚ) :
    x ⬝ᵥ castM ℚ (frm (2 * r + 1) g q) *ᵥ y = lam E (aeval E.x q * E.ev x * E.ev y) := by
  have := bil_mul E q 1 (a := 1) (by simp) x y
  rwa [mul_one, mul_one] at this

include E in
theorem irr_fPoly {N : ℕ} (hN : N ≠ 0) : Irreducible (castP ℚ (fPoly N g)) := by
  set t := aeval E.x (tq N)
  have ht : aeval t (castP ℚ (fPoly N g)) = 0 := by
    rw [aeval_castP, show t = _ from aeval_tq N E.x]; exact aeval_fPoly N E.rootQ
  have hint : IsIntegral ℚ t := IsIntegral.of_finite ℚ t
  have hdeg : (minpoly ℚ t).natDegree = finrank ℚ L := by
    rw [← Field.primitive_element_iff_minpoly_natDegree_eq, eq_top_iff,
      ← (Field.primitive_element_iff_minpoly_natDegree_eq ℚ E.x).2 E.deg_minpoly,
      IntermediateField.adjoin_simple_le_iff]
    have hN' : (N : L) ≠ 0 := Nat.cast_ne_zero.2 hN
    have : E.x = (t - 1) / N := by
      rw [show t = _ from aeval_tq N E.x]; simp; field_simp
    rw [this]
    exact div_mem (sub_mem (IntermediateField.mem_adjoin_simple_self ℚ t) (one_mem _))
      (natCast_mem _ N)
  have hm : (castP ℚ (fPoly N g)).Monic := (monic_fPoly N E.monic).map _
  rw [eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hm (minpoly.dvd ℚ t ht)
    (by rw [hdeg, E.rank, castP, (monic_fPoly N E.monic).natDegree_map, natDegree_fPoly, E.deg])]
  exact minpoly.irreducible hint

include E in
theorem charpoly_tq {N : ℕ} (hN : N ≠ 0) : (mat (2 * r + 1) g (tq N)).charpoly = fPoly N g := by
  refine castP_injective ?_
  rw [← charpoly_castM]
  have hm := monic_fPoly N E.monic
  have hd : (castP ℚ (fPoly N g)).natDegree = 2 * r + 1 := by
    rw [castP, hm.natDegree_map, natDegree_fPoly, E.deg]
  refine charpoly_eq (f := castP ℚ (fPoly N g)) (hm.map _) (irr_fPoly E hN) hd ?_
  rw [castM_mat, aeval_castP', aeval_castP', aeval_tq]
  exact aeval_fPoly N (by rw [← aeval_castP']; exact aeval_cmp E.monicQ E.degQ E.pos)

include E in
theorem det_tq {N : ℕ} (hN : N ≠ 0) (h0 : (fPoly N g).coeff 0 = -1) :
    (mat (2 * r + 1) g (tq N)).det = 1 := by
  rw [det_eq_sign_charpoly_coeff, charpoly_tq E hN, h0, Fintype.card_fin,
    Odd.neg_one_pow ⟨r, rfl⟩]; rfl

theorem ev_adj {q : ℤ[X]} (hq : (mat (2 * r + 1) g q).det = 1) (y : Fin (2 * r + 1) → ℚ) :
    E.ev (castM ℚ (mat (2 * r + 1) g q).adjugate *ᵥ y) = (aeval E.x q)⁻¹ * E.ev y := by
  have h := E.ev_mat q (castM ℚ (mat (2 * r + 1) g q).adjugate *ᵥ y)
  rw [mulVec_mulVec, ← castM_mul, self_mul_adj hq, castM_one, one_mulVec] at h
  have h0 : aeval E.x q ≠ 0 := fun h0 => by
    have := E.norm_aeval q; rw [h0, hq] at this; simp at this
  rw [h, inv_mul_cancel_left₀ h0]

/-- The pair attached to a nonexceptional unit is admissible. -/
theorem admissible_frm (hr : 1 ≤ r) {N : ℕ} (hN : N ≠ 0) (h0 : (fPoly N g).coeff 0 = -1)
    {q : ℤ[X]} (hq : (mat (2 * r + 1) g q).det = 1) (h1 : ¬ IsSquare (aeval E.x q))
    (h2 : ¬ IsSquare (aeval E.x q / aeval E.x (tq N))) :
    Admissible (castM ℚ (frm (2 * r + 1) g q)) (castM ℚ (frm (2 * r + 1) g q * mat (2 * r + 1) g (tq N))) := by
  have hodd : Odd (2 * r + 1) := ⟨r, rfl⟩
  have hA : (frm (2 * r + 1) g q).det = 1 := (det_frm hodd q).trans hq
  have hT := det_tq E hN h0
  have hB : (frm (2 * r + 1) g q * mat (2 * r + 1) g (tq N)).det = 1 := by rw [det_mul, hA, hT, one_mul]
  have hrk : rk (2 * r + 1) = r := by unfold rk; omega
  have hsq : IsSquare (Algebra.norm ℚ (aeval E.x q)) := ⟨1, by rw [E.norm_aeval, hq]; simp⟩
  have hst : IsSquare (Algebra.norm ℚ (aeval E.x (tq N))) := ⟨1, by rw [E.norm_aeval, hT]; simp⟩
  have ht : aeval E.x (tq N) = algebraMap ℚ L 1 + algebraMap ℚ L N * E.x := by
    rw [aeval_tq]; simp
  refine ⟨?_, ?_, ?_⟩
  · rw [inv_castM hA, ← castM_mul, adj_frm_mul hA, charpoly_castM, charpoly_tq E hN]
    exact irr_fPoly E hN
  · rintro ⟨W, hW, h⟩
    rw [castM_mul] at h
    refine h1 (isSquare_of_common_isotropic hr E.rank E.deg_minpoly (lam E) (lam_low E)
      (lam_top E) hsq (W.map E.ev.toLinearMap) (by rw [LinearEquiv.finrank_map_eq, hW, hrk])
      ?_ ?_)
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact (bil_frm E q x y).symm.trans (h x hx y hy).1
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      have e0' := (bil_frm E q x y).symm.trans (h x hx y hy).1
      have e1 := (bil_mul E q _ (E.ev_mat (tq N)) x y).symm.trans (h x hx y hy).2
      have : aeval E.x q * aeval E.x (tq N) * E.ev x * E.ev y =
          aeval E.x q * E.ev x * E.ev y + (N : ℚ) • (aeval E.x q * E.x * E.ev x * E.ev y) := by
        rw [ht, Algebra.smul_def, map_one]; ring
      rw [this, map_add, map_smul, e0', zero_add, smul_eq_mul] at e1
      exact (mul_eq_zero.1 e1).resolve_left (Nat.cast_ne_zero.2 hN)
  · have e : castM ℚ (frm (2 * r + 1) g q) * (castM ℚ (frm (2 * r + 1) g q * mat (2 * r + 1) g (tq N)))⁻¹ *
        castM ℚ (frm (2 * r + 1) g q) = castM ℚ (frm (2 * r + 1) g q) * castM ℚ (mat (2 * r + 1) g (tq N)).adjugate := by
      rw [inv_castM hB, ← castM_mul, ← castM_mul, ← castM_mul]
      congr 1
      have : (frm (2 * r + 1) g q * mat (2 * r + 1) g (tq N)).adjugate =
          (mat (2 * r + 1) g (tq N)).adjugate * (frm (2 * r + 1) g q).adjugate := adjugate_mul_distrib _ _
      rw [this, mul_assoc, mul_assoc, adj_mul_self hA, mul_one]
    rw [e]
    rintro ⟨W, hW, h⟩
    refine h2 (isSquare_div_of_common_isotropic hr E.rank E.deg_minpoly (lam E) (lam_low E)
      (lam_top E) 1 N (Nat.cast_ne_zero.2 hN) ht hsq hst (W.map E.ev.toLinearMap)
      (by rw [LinearEquiv.finrank_map_eq, hW, hrk]) ?_ ?_)
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact (bil_frm E q x y).symm.trans (h x hx y hy).1
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact (bil_mul E q _ (ev_adj E hT) x y).symm.trans (h x hx y hy).2

end Field

end

end LayerPart.Forms
