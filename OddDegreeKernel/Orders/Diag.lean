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

public import OddDegreeKernel.Orders.Model
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import all OddDegreeKernel.Orders.Model

/-! # The diagonal form of good elements -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace LayerPart.Dg

open Inputs LayerPart.Ord OddDegreeKernel WithZero Polynomial

noncomputable section

section Gen

open Matrix Finset IsLocalRing

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- `∏_{j ∈ s} (X - r j)`. -/
def prodX (s : Finset n) (r : n → R) : R[X] := ∏ j ∈ s, (X - C (r j))

theorem monic_prodX (s : Finset n) (r : n → R) : (prodX s r).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem natDegree_prodX [Nontrivial R] (s : Finset n) (r : n → R) :
    (prodX s r).natDegree = s.card := by
  rw [prodX, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]; simp

theorem eval_prodX (s : Finset n) (r : n → R) (x : R) :
    (prodX s r).eval x = ∏ j ∈ s, (x - r j) := by simp [prodX, eval_prod]

theorem map_prodX {S : Type*} [CommRing S] (f : R →+* S) (s : Finset n) (r : n → R) :
    (prodX s r).map f = prodX s fun j => f (r j) := by simp [prodX, Polynomial.map_prod]

theorem prodX_eq (r : n → R) (i : n) :
    prodX univ r = (X - C (r i)) * prodX (univ.erase i) r :=
  (mul_prod_erase _ (fun j => X - C (r j)) (mem_univ i)).symm

theorem eval_deriv_prodX (r : n → R) (i : n) :
    (derivative (prodX univ r)).eval (r i) = (prodX (univ.erase i) r).eval (r i) := by
  rw [prodX_eq r i]; simp

theorem aeval_mulVec {U : Matrix n n R} {w : n → R} {a : R} (h : U *ᵥ w = a • w) (f : R[X]) :
    aeval U f *ᵥ w = f.eval a • w := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, add_mulVec, hp, hq, eval_add, add_smul]
  | monomial m c =>
    have : ∀ m, U ^ m *ᵥ w = a ^ m • w := fun m => by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ']
    rw [aeval_monomial, ← mulVec_mulVec, this, eval_monomial, Algebra.algebraMap_eq_smul_one,
      smul_mulVec, one_mulVec, smul_smul]

theorem exists_eigvec {K : Type*} [Field K] {U : Matrix n n K} {a : K}
    (h : U.charpoly.eval a = 0) : ∃ w, w ≠ 0 ∧ U *ᵥ w = a • w := by
  rw [eval_charpoly] at h
  obtain ⟨w, hw, e⟩ := exists_mulVec_eq_zero_iff.2 h
  refine ⟨w, hw, ?_⟩
  rw [sub_mulVec, sub_eq_zero] at e
  rw [← e]; ext i; simp [mulVec_diagonal]

/-- A matrix commuting with a diagonal matrix with distinct entries is diagonal. -/
theorem eq_diagonal_of_commute [IsDomain R] {r : n → R} (hr : Function.Injective r)
    {B : Matrix n n R} (h : B * diagonal r = diagonal r * B) : B = diagonal B.diag := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · have := congrFun (congrFun h i) j
    rw [mul_diagonal, diagonal_mul] at this
    rw [diagonal_apply_ne _ hij]
    have : B i j * (r j - r i) = 0 := by linear_combination this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 fun e ↦ hij (hr e).symm)

variable [IsLocalRing R]

theorem isUnit_of_residue {x : R} (h : residue R x ≠ 0) : IsUnit x :=
  (residue_ne_zero_iff_isUnit x).1 h

theorem residue_ne_zero {x : R} (h : IsUnit x) : residue R x ≠ 0 :=
  (residue_ne_zero_iff_isUnit x).2 h

/-- Hensel lifting of a split factorization. -/
theorem exists_prodX_eq [HenselianLocalRing R] {f : R[X]} (hf : f.Monic)
    (hd : f.natDegree = Fintype.card n) {ρ : n → ResidueField R} (hρ : Function.Injective ρ)
    (e : f.map (residue R) = prodX univ ρ) :
    ∃ r : n → R, f = prodX univ r ∧ ∀ i j, i ≠ j → IsUnit (r i - r j) := by
  have : ∀ i, ∃ a, f.IsRoot a ∧ residue R a = ρ i := fun i => by
    obtain ⟨a₀, ha₀⟩ := residue_surjective (ρ i)
    obtain ⟨a, ha, ha'⟩ := HenselianLocalRing.is_henselian f hf a₀
      (by
        rw [← residue_eq_zero_iff, ← eval_map_apply, e, ha₀, prodX_eq ρ i]; simp)
      (isUnit_of_residue (by
        rw [← eval_map_apply, ← derivative_map, e, ha₀, eval_deriv_prodX, eval_prodX]
        exact prod_ne_zero_iff.2 fun j hj => sub_ne_zero.2 (hρ.ne (ne_of_mem_erase hj).symm)))
    exact ⟨a, ha, by rw [← ha₀, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff]; exact ha'⟩
  choose r hr hr' using this
  have hu : ∀ i j, i ≠ j → IsUnit (r i - r j) := fun i j h => isUnit_of_residue (by
    rw [map_sub, hr', hr']; exact sub_ne_zero.2 (hρ.ne h))
  refine ⟨r, eq_of_monic_of_dvd_of_natDegree_le (monic_prodX univ r) hf ?_
    (by rw [natDegree_prodX, hd, card_univ]), hu⟩
  refine prod_dvd_of_coprime (fun i _ j _ h => isCoprime_X_sub_C_of_isUnit_sub (hu i j h))
    fun i _ => dvd_iff_isRoot.2 (hr i)

/-- The Lagrange projector polynomial. -/
def lag (r : n → R) (c : n → R) (i : n) : R[X] := C (c i) * prodX (univ.erase i) r

theorem dvd_lag1 (r c : n → R) (i : n) :
    prodX univ r ∣ (X - C (r i)) * lag r c i := ⟨C (c i), by rw [prodX_eq r i, lag]; ring⟩

theorem dvd_lag2 (r c : n → R) (i : n) (hc : c i * (prodX (univ.erase i) r).eval (r i) = 1) :
    prodX univ r ∣ lag r c i * (lag r c i - 1) := by
  have hd : X - C (r i) ∣ lag r c i - 1 := dvd_iff_isRoot.2 (by simp [lag, hc])
  rw [prodX_eq r i, mul_comm (X - _)]
  exact mul_dvd_mul (dvd_mul_left _ _) hd

theorem dvd_lag3 (r c : n → R) {i j : n} (h : i ≠ j) :
    prodX univ r ∣ lag r c i * lag r c j := by
  rw [prodX_eq r j]
  exact mul_dvd_mul ((dvd_prod_of_mem (fun l => X - C (r l))
    (mem_erase.2 ⟨Ne.symm h, mem_univ _⟩)).mul_left _) (dvd_mul_left _ _)

theorem eval_lag (r c : n → R) (i : n) :
    (lag r c i).eval (r i) = c i * (prodX (univ.erase i) r).eval (r i) := by simp [lag]

theorem map_aeval_mat {S : Type*} [CommRing S] (f : R →+* S) (U : Matrix n n R) (p : R[X]) :
    f.mapMatrix (aeval U p) = aeval (f.mapMatrix U) (p.map f) :=
  map_aeval_eq_aeval_map (RingHom.ext fun x => Matrix.ext fun i j => by
    simp [Matrix.algebraMap_matrix_apply]; split_ifs <;> simp) _ _

/-- Diagonalization over a local ring. -/
theorem exists_diag_of_prodX {U : Matrix n n R} {r : n → R}
    (hU : U.charpoly = prodX univ r) (hu : ∀ i j, i ≠ j → IsUnit (r i - r j)) (i₀ : n) :
    ∃ g : SpecialLinearGroup n R, U * (g : Matrix n n R) = (g : Matrix n n R) * diagonal r := by
  have hQ : ∀ i, IsUnit ((prodX (univ.erase i) r).eval (r i)) := fun i => by
    simp only [eval_prodX]
    exact IsUnit.prod_iff.2 fun j hj => hu i j (ne_of_mem_erase hj).symm
  let c : n → R := fun i => ((hQ i).unit⁻¹ : Rˣ)
  have hc : ∀ i, c i * (prodX (univ.erase i) r).eval (r i) = 1 := fun i => (hQ i).val_inv_mul
  have hzero : ∀ f, prodX univ r ∣ f → aeval U f = 0 := fun f ⟨g, hg⟩ => by
    rw [hg, map_mul, ← hU, aeval_self_charpoly, zero_mul]
  let E : n → Matrix n n R := fun i => aeval U (lag r c i)
  have hUE : ∀ i, U * E i = r i • E i := fun i => by
    have := hzero _ (dvd_lag1 r c i)
    rw [map_mul, map_sub, aeval_X, aeval_C, sub_mul, sub_eq_zero,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at this
    exact this
  have hEE : ∀ i j, E i * E j = if i = j then E i else 0 := fun i j => by
    split_ifs with h
    · subst h
      have := hzero _ (dvd_lag2 r c i (hc i))
      rwa [map_mul, map_sub, map_one, mul_sub, mul_one, sub_eq_zero] at this
    · simp only [E, ← map_mul]
      exact hzero _ (dvd_lag3 r c h)
  -- each `E i` has a unit entry
  have hent : ∀ i, ∃ a b, IsUnit (E i a b) := fun i => by
    let φ := (residue R).mapMatrix (m := n)
    obtain ⟨w, hw, e⟩ := exists_eigvec (U := φ U) (a := residue R (r i)) (by
      change (U.map (residue R)).charpoly.eval _ = 0
      rw [charpoly_map, hU, eval_map_apply, prodX_eq r i]; simp)
    have h1 : φ (E i) *ᵥ w = w := by
      have : φ (E i) = aeval (φ U) ((lag r c i).map (residue R)) := map_aeval_mat _ _ _
      rw [this, aeval_mulVec e, eval_map_apply, eval_lag, hc]; simp
    by_contra hno
    push Not at hno
    apply hw
    rw [← h1, show φ (E i) = 0 from Matrix.ext fun a b =>
      (residue_eq_zero_iff _).2 (hno a b), zero_mulVec]
  choose a b hab using hent
  let P : Matrix n n R := Matrix.of fun x i => E i x (b i)
  let W : Matrix n n R := Matrix.of fun i y => ((hab i).unit⁻¹ : Rˣ) * E i (a i) y
  have hWP : W * P = 1 := by
    ext i j
    have : (W * P) i j = ((hab i).unit⁻¹ : Rˣ) * (E i * E j) (a i) (b j) := by
      simp only [W, P, Matrix.mul_apply, of_apply, mul_sum, mul_assoc]
    rw [this, hEE]
    split_ifs with h
    · subst h; rw [one_apply_eq, (hab i).val_inv_mul]
    · rw [one_apply_ne h]; simp
  have hUP : U * P = P * diagonal r := by
    ext x i
    rw [mul_diagonal, mul_comm]
    exact congrFun (congrFun (hUE i) x) (b i)
  have hd : W.det * P.det = 1 := by rw [← det_mul, hWP, det_one]
  let D1 : n → R := Function.update 1 i₀ W.det
  refine ⟨⟨P * diagonal D1, ?_⟩, ?_⟩
  · change (P * diagonal D1).det = 1
    rw [det_mul, det_diagonal, prod_update_of_mem (mem_univ _), mul_comm]
    simpa using hd
  · change U * (P * diagonal D1) = P * diagonal D1 * diagonal r
    rw [← mul_assoc, hUP, mul_assoc, mul_assoc, diagonal_mul_diagonal, diagonal_mul_diagonal]
    simp only [mul_comm]

end Gen

/-! ## Over `ℤ_v` -/

variable {Z : Setup} {v : Place}

theorem prime_res (v : Place) : (v.prime : IsLocalRing.ResidueField (Zv v)) = 0 := by
  rw [← map_natCast (IsLocalRing.residue (Zv v)), IsLocalRing.residue_eq_zero_iff,
    mem_maxIdeal_Zv]
  simpa using vdeep_of_valued (k := 1) (valued_prime (v := v))

/-- The roots in `ℤ_v` of a monic polynomial that splits with distinct roots modulo `v`. -/
theorem exists_roots {n : ℕ} {f : ℤ[X]} (hf : f.Monic) (hsp : SplitMod n v.prime f) :
    ∃ r : Fin n → Zv v, f.map (Int.castRingHom (Zv v)) = prodX Finset.univ r ∧
      ∀ i j, i ≠ j → IsUnit (r i - r j) := by
  have := Fact.mk (prime_prime v)
  obtain ⟨ρ, hρ, e⟩ := hsp
  have e : f.map (Int.castRingHom (ZMod v.prime)) = prodX Finset.univ ρ := e
  have hd : f.natDegree = Fintype.card (Fin n) := by
    rw [← hf.natDegree_map (Int.castRingHom (ZMod v.prime)), e, natDegree_prodX,
      Finset.card_univ]
  let φ := ZMod.castHom (ringChar.dvd (prime_res v)) (IsLocalRing.ResidueField (Zv v))
  refine exists_prodX_eq (hf.map _) (by rw [hf.natDegree_map, hd])
    (ρ := fun i ↦ φ (ρ i)) (φ.injective.comp hρ) ?_
  have h := congrArg (Polynomial.map φ) e
  rw [map_prodX, Polynomial.map_map] at h
  rw [Polynomial.map_map]
  exact (congrArg (fun ψ ↦ f.map ψ) (RingHom.ext_int _ _)).trans h

theorem castQ_castP {R : Type} [CommRing R] [Algebra ℚ R] (f : ℤ[X]) :
    castQ R (castP ℚ f) = f.map (Int.castRingHom R) := by
  rw [castQ, castP, Polynomial.map_map, RingHom.ext_int ((algebraMap ℚ R).comp _)]

theorem map_castP_Zv {n : ℕ} {f : ℤ[X]} (r : Fin n → Zv v)
    (hr : f.map (Int.castRingHom (Zv v)) = prodX Finset.univ r) :
    (prodX Finset.univ r).map (Ov v).subtype = f.map (Int.castRingHom (Kv v)) := by
  rw [← hr, Polynomial.map_map, RingHom.ext_int ((Ov v).subtype.comp (Int.castRingHom (Zv v)))
    (Int.castRingHom (Kv v))]

/-- An integral matrix over `ℤ_v`. -/
def toInt {d : ℕ} {A : Mat d (Kv v)} (h : MDp v 0 A) : Mat d (Zv v) :=
  Matrix.of fun i j ↦ ⟨A i j, mem_Zv.2 (h i j)⟩

theorem map_toInt {d : ℕ} {A : Mat d (Kv v)} (h : MDp v 0 A) :
    (Ov v).subtype.mapMatrix (toInt h) = A := rfl

theorem map_diag {d : ℕ} (r : Fin d → Zv v) :
    (Ov v).subtype.mapMatrix (Matrix.diagonal r) = Matrix.diagonal fun i ↦ (r i : Kv v) :=
  Matrix.diagonal_map (map_zero _)

/-- Diagonalization inside `K_v`. -/
theorem exists_diag_basis {d : ℕ} {U : Mat d (Kv v)} (hU : MDp v 0 U) {r : Fin d → Zv v}
    (hr : U.charpoly = (prodX Finset.univ r).map (Ov v).subtype)
    (hu : ∀ i j, i ≠ j → IsUnit (r i - r j)) (i₀ : Fin d) :
    ∃ k : SLn d (Kv v), SLCong 0 k ∧
      ((k⁻¹ : SLn d (Kv v)) : Mat d (Kv v)) * U * k = Matrix.diagonal fun i ↦ (r i : Kv v) := by
  obtain ⟨h, e⟩ := exists_diag_of_prodX (U := toInt hU)
    (Polynomial.map_injective (Ov v).subtype Subtype.val_injective
      ((Matrix.charpoly_map _ _).symm.trans hr)) hu i₀
  refine ⟨Matrix.SpecialLinearGroup.map (Ov v).subtype h, fun i j ↦ ?_, ?_⟩
  · exact (matO v d).sub_mem (show _ ∈ matO v d from fun a b ↦ vdeep_coe ((h : Mat d (Zv v)) a b))
      (matO v d).one_mem i j
  · have e' := congrArg (Ov v).subtype.mapMatrix e
    rw [map_mul, map_mul, map_diag, map_toInt] at e'
    change U * (Matrix.SpecialLinearGroup.map (Ov v).subtype h : Mat d (Kv v)) =
      (Matrix.SpecialLinearGroup.map (Ov v).subtype h : Mat d (Kv v)) * _ at e'
    rw [mul_assoc, e', ← mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, one_mul]

theorem mdp_model (M : MatModel Z v) {n : ℕ} {x : Z.Dv v} : MDp v n (M.ψ x) ↔ Dp v n x :=
  (M.mem n x).symm

theorem loc_zsmul (z : ℤ) (x : Z.D) : Z.loc v (z • x) = (z : Kv v) • Z.loc v x := by
  rw [← Int.cast_smul_eq_zsmul ℚ, loc_smul, kv, map_intCast]

theorem sl_inv_mul {d : ℕ} (k : SLn d (Kv v)) :
    ((k⁻¹ : SLn d (Kv v)) : Mat d (Kv v)) * k = 1 := by
  rw [← Matrix.SpecialLinearGroup.coe_mul]; simp

theorem sl_mul_inv {d : ℕ} (k : SLn d (Kv v)) :
    (k : Mat d (Kv v)) * ((k⁻¹ : SLn d (Kv v)) : Mat d (Kv v)) = 1 := by
  rw [← Matrix.SpecialLinearGroup.coe_mul]; simp

theorem goodDiag (Z : Setup) : GoodDiag Z := by
  rintro d v hv M t ⟨-, u, hu, htu, f, hf, hch, hsp, s, hts, hs⟩
  obtain ⟨r, hr, hd⟩ := exists_roots hf hsp
  set U := M.ψ (Z.loc v u) with hUdef
  have hU : MDp v 0 U := (mdp_model M (n := 0)).2 (dp_loc hu)
  have hcp := M.charpoly u _ hch
  rw [← hUdef, castQ_castP, ← map_castP_Zv r hr] at hcp
  obtain ⟨k, hk, hkU⟩ := exists_diag_basis hU hcp hd 0
  have hdiff : ∀ i j, i ≠ j → Valued.v ((r i : Kv v) - r j) = 1 := fun i j h ↦ by
    have := isUnit_Zv.1 (hd i j h)
    rwa [AddSubgroupClass.coe_sub] at this
  have hinj : Function.Injective fun i ↦ (r i : Kv v) := fun i j h ↦
    by_contra fun h' ↦ by
      have h : (r i : Kv v) = r j := h
      simpa [h] using hdiff i j h'
  have hco : ∀ g : Z.Gamma, ((k⁻¹ * M.e (Z.toLoc v g) * k : SLn Z.n (Kv v)) : Mat Z.n (Kv v)) =
      ((k⁻¹ : SLn Z.n (Kv v)) : Mat Z.n (Kv v)) * M.ψ (Z.loc v (Z.elt g)) * k := fun g ↦ by
    simp only [Matrix.SpecialLinearGroup.coe_mul, M.e_eq]; rfl
  have hKK := sl_inv_mul k
  have hKK' := sl_mul_inv k
  have hK0 : (k : Mat Z.n (Kv v)) ∈ matO v Z.n := fun i j ↦ by
    simpa using vd_add (hk i j) ((matO v Z.n).one_mem i j)
  have hK0' : ((k⁻¹ : SLn Z.n (Kv v)) : Mat Z.n (Kv v)) ∈ matO v Z.n := by
    have : Z.InK v 0 (M.e.symm k) := (M.mem_K 0 _).1 (by rwa [MulEquiv.apply_symm_apply])
    have := (mdp_model M (n := 0)).2 (dp_inv (dp_of_inK (n := 0) this))
    rwa [← M.e_eq, map_inv, MulEquiv.apply_symm_apply] at this
  simp only [IsDiag]
  generalize ((k⁻¹ : SLn Z.n (Kv v)) : Mat Z.n (Kv v)) = K' at *
  generalize (k : Mat Z.n (Kv v)) = K at *
  set q : Kv v := (v.prime : Kv v) ^ d.k0 with hq
  have hqv : Valued.v q = exp (-(d.k0 : ℤ)) := by rw [hq, ← zpow_natCast, valued_pow_prime]
  have hq0 : VDeep v d.k0 q := vdeep_of_valued hqv
  have hT : M.ψ (Z.loc v (Z.elt t)) = 1 + q • U := by
    rw [← sub_add_cancel (Z.elt t) 1, htu, map_add, map_add, loc_zsmul, map_smul, map_one,
      map_one, add_comm, hq]; simp [U]
  have hτ : K' * M.ψ (Z.loc v (Z.elt t)) * K = Matrix.diagonal fun i ↦ 1 + q * r i := by
    rw [hT, Matrix.mul_add, Matrix.add_mul, mul_one, hKK, mul_smul_comm, smul_mul_assoc, hkU]
    refine Matrix.ext fun i j ↦ ?_
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  set S := M.ψ (Z.loc v (Z.elt s)) with hSdef
  have hS : S ∈ matO v Z.n := (mdp_model M (n := 0)).2 (dp_loc (elt_mem s))
  have hcomm : S * U = U * S := by
    have h1 : Z.elt t * Z.elt s = Z.elt s * Z.elt t := congrArg Z.elt hts.eq
    have h2 := congrArg (fun w ↦ M.ψ (Z.loc v w)) h1
    simp only [map_mul] at h2
    rw [hT, ← hSdef, Matrix.add_mul, Matrix.mul_add, one_mul, mul_one, add_right_inj,
      smul_mul_assoc, mul_smul_comm] at h2
    exact (smul_right_injective _ (pow_ne_zero _ prime_ne_zero') h2).symm
  have hσ : K' * S * K = Matrix.diagonal (K' * S * K).diag := by
    refine eq_diagonal_of_commute hinj ?_
    rw [← hkU]
    calc K' * S * K * (K' * U * K) = K' * S * (K * K') * U * K := by simp only [mul_assoc]
      _ = K' * U * (K * K') * S * K := by
        rw [hKK', mul_one, mul_one, mul_assoc K', hcomm, ← mul_assoc]
      _ = _ := by simp only [mul_assoc]
  set σ := (K' * S * K).diag
  have hσ0 : VDeep v 0 (σ 0) := mul_mem (mul_mem hK0' hS) hK0 0 0
  refine ⟨s, k, fun i ↦ 1 + q * r i, σ, hts, hk, (hco t).trans hτ, (hco s).trans hσ,
    fun i ↦ ?_, fun i j h ↦ ?_, ?_⟩
  · dsimp only
    rw [add_sub_cancel_left]
    exact vd_mul0' hq0 (vdeep_coe _)
  · rw [add_sub_add_left_eq_sub, ← mul_sub, map_mul, hqv, hdiff i j h, mul_one]
  · by_contra hcon
    push Not at hcon
    obtain ⟨m, hm⟩ := exists_zint_near hσ0 1
    apply hs m
    have hdeep : MDp v 1 (K' * S * K - (m : Kv v) • 1) := by
      rw [hσ]
      intro i j
      by_cases h : i = j
      · subst h
        simpa using vd_add (hcon i 0) hm
      · simpa [h] using vdeep_null (v := v) 1
    have hback : S - (m : Kv v) • 1 = K * (K' * S * K - (m : Kv v) • 1) * K' := by
      rw [Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, ← mul_assoc,
        ← mul_assoc, hKK', one_mul, mul_assoc, hKK', mul_one]
    have h3 : MDp v (1 : ℕ) (M.ψ (Z.loc v (Z.elt s - m))) := by
      have : Z.loc v (m : Z.D) = (m : Kv v) • (1 : Z.Dv v) := by
        rw [Int.cast_smul_eq_zsmul, zsmul_one, map_intCast]
      rw [map_sub, map_sub, this, map_smul, map_one, ← hSdef, hback]
      intro i j
      rw [Matrix.mul_apply]
      refine vdeep_sum _ fun l _ ↦ vd_mul0' ?_ (hK0' l j)
      rw [Matrix.mul_apply]
      exact vdeep_sum _ fun l' _ ↦ vd_mul0 (hK0 i l') (hdeep l' l)
    refine (inNO_iff' (prime_prime v).ne_zero _).2 fun w ↦ ?_
    by_cases hw : w = v
    · subst hw; rw [ordN, (prime_prime w).factorization_self]; exact (mdp_model M).1 h3
    · rw [ordN, Nat.factorization_eq_zero_of_not_dvd fun h ↦ hw (prime_injective
        ((Nat.prime_dvd_prime_iff_eq (prime_prime w) (prime_prime v)).1 h))]
      exact dp_loc (Z.O.sub_mem (elt_mem s) ((toSubalg Z.maxO.1).intCast_mem m))

end

end LayerPart.Dg

namespace LayerPart

theorem diag : Inputs.Contract.Diag := fun Z _ ↦ Dg.goodDiag Z

end LayerPart
