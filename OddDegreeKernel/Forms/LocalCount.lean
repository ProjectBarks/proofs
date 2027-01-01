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

public import OddDegreeKernel.Forms.Pencil
public import TauCeti.LinearAlgebra.Matrix.IsometryMatrices.FiniteField
import all TauCeti.Algebra.Group.Hom.Instances
import all TauCeti.Algebra.Group.Hom.Lift
import all TauCeti.Algebra.Group.Subgroup.Map
import all TauCeti.Algebra.Module.Equiv.AutCongr
import all TauCeti.Algebra.Ring.Invertible
import all TauCeti.LinearAlgebra.BilinearForm.BaseChange
import all TauCeti.LinearAlgebra.BilinearForm.Basic
import all TauCeti.LinearAlgebra.BilinearForm.Diagonalization
import all TauCeti.LinearAlgebra.BilinearForm.Ideals
import all TauCeti.LinearAlgebra.BilinearForm.Isometry
import all TauCeti.LinearAlgebra.BilinearForm.Isometry.Basic
import all TauCeti.LinearAlgebra.BilinearForm.LinearIndependent
import all TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import all TauCeti.LinearAlgebra.BilinearForm.PosSemidef
import all TauCeti.LinearAlgebra.BilinearForm.Prod
import all TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
import all TauCeti.LinearAlgebra.Determinant.Prod
import all TauCeti.LinearAlgebra.Matrix.Alternating
import all TauCeti.LinearAlgebra.Matrix.IdealEntries
import all TauCeti.LinearAlgebra.Matrix.IsometryMatrices.Basic
import all TauCeti.LinearAlgebra.Matrix.IsometryMatrices.Field
import all TauCeti.LinearAlgebra.Matrix.IsometryMatrices.FiniteField
import all TauCeti.LinearAlgebra.Matrix.ToLin
import all TauCeti.LinearAlgebra.QuadraticForm.Basic
import all TauCeti.LinearAlgebra.QuadraticForm.Diagonal.Basic
import all TauCeti.LinearAlgebra.QuadraticForm.Isometry
import all TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic
import all TauCeti.LinearAlgebra.QuadraticForm.PosDef
import all TauCeti.LinearAlgebra.QuadraticForm.Radical
import all TauCeti.LinearAlgebra.QuadraticForm.TotallyIsotropic
import all TauCeti.LinearAlgebra.Reflection
import all TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import all TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Quadric
import all TauCeti.RingTheory.LocalRing.Basic
import all TauCeti.RingTheory.Polynomial.Chebyshev.Growth
import all TauCeti.RingTheory.RootsOfUnity.Basic
import all TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Counting self-adjoint matrices over `𝔽_p`

Fix a symmetric `n × n` matrix `A` of determinant
one over `𝔽_p`, `p` odd and `n = 2r+1` odd, and let `so` be the order of `SO(A)`. The number of
`A`-self-adjoint roots of an irreducible `f` of degree `n` is at most `so`; the number of those
in the class of the reference form, for `f` split with distinct roots, is at most `so / 2`.
Moreover `so * p^(n-1)` is at most the number of symmetric matrices of determinant one.
The order of the orthogonal group is taken from TauCeti (Apache 2.0).
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace LayerPart.Pencil

open Matrix Polynomial Finset

attribute [local instance] Classical.propDecidable

/-! ### General facts over a field -/

section Field
variable {K : Type*} [Field K] {n : ℕ}

theorem aeval_poly_coeff {q : K[X]} (hq : q.degree < n) :
    poly (fun i : Fin n => q.coeff i) = q := by
  ext k; rw [coeff_poly]; split_ifs with h
  · rfl
  · exact (coeff_eq_zero_of_degree_lt (hq.trans_le (by exact_mod_cast not_lt.1 h))).symm

theorem dvd_of_aeval_cmp {f q : K[X]} (hf : f.Monic) (hd : f.natDegree = n) (hn : 0 < n)
    (h : aeval (cmp n f) q = 0) : f ∣ q := by
  obtain ⟨t, ht⟩ := dvd_modByMonic_sub q f
  have h1 : aeval (cmp n f) (q %ₘ f) = 0 := by
    rw [← sub_add_cancel (q %ₘ f) q, ht]; simp [h, aeval_cmp hf hd hn]
  have hdeg : (q %ₘ f).degree < n := by
    have := degree_modByMonic_lt q hf
    rwa [degree_eq_natDegree hf.ne_zero, hd] at this
  have h2 : (fun i : Fin n => (q %ₘ f).coeff i) = 0 := by
    rw [← aeval_poly_cmp f (fun i : Fin n => (q %ₘ f).coeff i), aeval_poly_coeff hdeg, h1,
      zero_mulVec]
  refine (modByMonic_eq_zero_iff_dvd hf).1 ?_
  rw [← aeval_poly_coeff hdeg]
  simp [congrFun h2, poly]

theorem det_kry_ne_zero {f : K[X]} (hirr : Irreducible f) (hd : f.natDegree = n)
    {U : Matrix (Fin n) (Fin n) K} (hU : aeval U f = 0) {v : Fin n → K} (hv : v ≠ 0) :
    (kry U v).det ≠ 0 := by
  intro h0
  obtain ⟨c, hc, hcv⟩ := exists_mulVec_eq_zero_iff.2 h0
  rw [kry_mulVec_eq] at hcv
  have hnd : ¬ f ∣ poly c := fun hdvd =>
    hc (poly_eq_zero (eq_zero_of_dvd_of_degree_lt hdvd (by
      rw [degree_eq_natDegree hirr.ne_zero, hd]; exact degree_poly_lt c)))
  obtain ⟨a, b, hab⟩ := (hirr.coprime_iff_not_dvd.2 hnd)
  have := congrArg (fun q => aeval U q *ᵥ v) hab
  simp only [map_add, map_mul, hU, mul_zero, zero_add, ← mulVec_mulVec, hcv, mulVec_zero,
    map_one, one_mulVec] at this
  exact hv this.symm

/-- `f` splits into distinct linear factors with roots `ρ`. -/
def Splits' (f : K[X]) (ρ : Fin n → K) : Prop :=
  Function.Injective ρ ∧ f = ∏ i, (X - C (ρ i))

theorem Splits'.dvd {f q : K[X]} {ρ : Fin n → K} (h : Splits' f ρ)
    (hq : ∀ i, q.eval (ρ i) = 0) : f ∣ q := by
  rw [h.2]
  exact Finset.prod_dvd_of_coprime (fun i _ j _ hij => pairwise_coprime_X_sub_C h.1 hij)
    fun i _ => dvd_iff_isRoot.2 (hq i)

theorem Splits'.eval_root {f : K[X]} {ρ : Fin n → K} (h : Splits' f ρ) (i : Fin n) :
    f.eval (ρ i) = 0 := by
  rw [h.2, eval_prod]; exact Finset.prod_eq_zero (mem_univ i) (by simp)

theorem Splits'.monic {f : K[X]} {ρ : Fin n → K} (h : Splits' f ρ) : f.Monic := by
  rw [h.2]; exact monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _

theorem Splits'.deg {f : K[X]} {ρ : Fin n → K} (h : Splits' f ρ) : f.natDegree = n := by
  rw [h.2, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]; simp

theorem Splits'.interp {f : K[X]} {ρ : Fin n → K} (h : Splits' f ρ) (a : Fin n → K) :
    ∃ c : K[X], ∀ i, c.eval (ρ i) = a i :=
  ⟨Lagrange.interpolate univ ρ a, fun i =>
    Lagrange.eval_interpolate_at_node a h.1.injOn (mem_univ i)⟩

theorem Splits'.aeval_eq {f q q' : K[X]} {ρ : Fin n → K} (h : Splits' f ρ) (hn : 0 < n)
    (hq : ∀ i, q.eval (ρ i) = q'.eval (ρ i)) : aeval (cmp n f) q = aeval (cmp n f) q' := by
  rw [← sub_eq_zero, ← map_sub]
  exact aeval_eq_zero_of_dvd_aeval_eq_zero (h.dvd fun i => by simp [hq i])
    (aeval_cmp h.monic h.deg hn)

theorem Splits'.eval_eq {f q q' : K[X]} {ρ : Fin n → K} (h : Splits' f ρ) (hn : 0 < n)
    (hq : aeval (cmp n f) q = aeval (cmp n f) q') (i : Fin n) :
    q.eval (ρ i) = q'.eval (ρ i) := by
  rw [← sub_eq_zero, ← map_sub] at hq
  obtain ⟨t, ht⟩ := dvd_of_aeval_cmp h.monic h.deg hn hq
  have := congrArg (eval (ρ i)) ht
  simpa [h.eval_root i, sub_eq_zero] using this

/-- If `h` takes nonzero square values at the roots, some `c` has `h c² ≡ 1`. -/
theorem Splits'.exists_inv_sq {f q : K[X]} {ρ : Fin n → K} (h : Splits' f ρ) (hn : 0 < n)
    (hq : ∀ i, q.eval (ρ i) ≠ 0 ∧ IsSquare (q.eval (ρ i))) :
    ∃ c : K[X], aeval (cmp n f) (q * c ^ 2) = 1 := by
  choose a ha using fun i => (hq i).2
  obtain ⟨c, hc⟩ := h.interp fun i => (a i)⁻¹
  refine ⟨c, ?_⟩
  rw [← map_one (aeval (R := K) (cmp n f))]
  refine h.aeval_eq hn fun i => ?_
  have ha0 : a i ≠ 0 := fun h0 => (hq i).1 (by rw [ha i, h0, mul_zero])
  simp only [eval_mul, eval_pow, hc, ha i, eval_one]
  field_simp

/-- `Kᵀ (G * q(C)) K = G * (q c²)(C)` for `K = c(C)`. -/
theorem congr_aeval {f : K[X]} (hf : f.Monic) (hd : f.natDegree = n) (hn : 0 < n)
    (q c : K[X]) :
    (aeval (cmp n f) c)ᵀ * (refG n f * aeval (cmp n f) q) * aeval (cmp n f) c =
      refG n f * aeval (cmp n f) (q * c ^ 2) := by
  have h1 : (aeval (cmp n f) c)ᵀ * refG n f = refG n f * aeval (cmp n f) c :=
    ((sa_refG hf hd hn).aeval c).symm
  rw [← mul_assoc, h1, mul_assoc, mul_assoc, ← map_mul, ← map_mul]
  congr 2; ring

end Field

/-! ### Counting -/

/-- The order of `SO_{2r+1}(𝔽_p)`. -/
def so (p r : ℕ) : ℕ := p ^ (r ^ 2) * ∏ i ∈ range r, (p ^ (2 * (i + 1)) - 1)

section Count
variable {p r : ℕ} [hp : Fact p.Prime]

theorem ringChar_ne (hp2 : p ≠ 2) : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]

theorem two_ne (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (ringChar_ne hp2)

/-- The isometries of `A`. -/
noncomputable def orth {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod p)) :
    Finset (Matrix (Fin n) (Fin n) (ZMod p)) := univ.filter fun X => Xᵀ * A * X = A

theorem mem_orth {n : ℕ} {A X : Matrix (Fin n) (Fin n) (ZMod p)} :
    X ∈ orth A ↔ Xᵀ * A * X = A := by simp [orth]

theorem card_orth (hp2 : p ≠ 2) {A : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) (ZMod p)}
    (hA : A.IsSymm) (hdet : A.det ≠ 0) : (orth A).card = 2 * so p r := by
  have h := hA.natCard_isometryMatrices_eq_of_card_eq_two_mul_add_one (ringChar_ne hp2) hdet
    (Fintype.card_fin _)
  have e : (orth A).card = Nat.card (isometryMatrices A) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact congrArg card (by ext; simp [orth])
  rw [e]; apply Nat.cast_injective (R := ℤ); rw [h, so, ZMod.card]
  push_cast [Nat.cast_sub (Nat.one_le_pow _ _ hp.out.pos)]
  ring

/-- At most `|O(A)|` matrices `K` have `Kᵀ A K = H`. -/
theorem card_congr_le {n : ℕ} (A H : Matrix (Fin n) (Fin n) (ZMod p)) (hH : H.det ≠ 0)
    (S : Finset (Matrix (Fin n) (Fin n) (ZMod p))) (hS : ∀ K ∈ S, Kᵀ * A * K = H) :
    S.card ≤ (orth A).card := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨K0, hK0⟩
  · simp
  have hK : IsUnit K0.det := by
    rw [isUnit_iff_ne_zero]; intro h; apply hH; rw [← hS K0 hK0]; simp [h]
  refine card_le_card_of_injOn (fun K => K * K0⁻¹) (fun K hKS => ?_) (fun K _ K' _ e => ?_)
  · rw [mem_coe, mem_orth]
    calc (K * K0⁻¹)ᵀ * A * (K * K0⁻¹) = K0⁻¹ᵀ * (Kᵀ * A * K) * K0⁻¹ := by
          simp only [transpose_mul, mul_assoc]
      _ = (K0 * K0⁻¹)ᵀ * A * (K0 * K0⁻¹) := by
          rw [hS K hKS, ← hS K0 hK0]; simp only [transpose_mul, mul_assoc]
      _ = A := by rw [mul_nonsing_inv _ hK]; simp
  · simpa [nonsing_inv_mul_cancel_right _ _ hK] using congrArg (· * K0) e

theorem eq_of_mul_eq_mul {n : ℕ} {U U' K C : Matrix (Fin n) (Fin n) (ZMod p)} (hK : K.det ≠ 0)
    (h : U * K = K * C) (h' : U' * K = K * C) : U = U' := by
  have := congrArg (· * K⁻¹) (h.trans h'.symm)
  simpa [mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.2 hK)] using this

end Count
section Count0
variable {p : ℕ}

/-- The self-adjoint roots of `f`. -/
def GoodIrr {n : ℕ} (f : (ZMod p)[X]) (A U : Matrix (Fin n) (Fin n) (ZMod p)) : Prop :=
  SA A U ∧ aeval U f = 0

/-- The matrices `U` such that `(A, U)` is equivalent to the reference pair of `f`. -/
def GoodSplit {n : ℕ} (f : (ZMod p)[X]) (A U : Matrix (Fin n) (Fin n) (ZMod p)) : Prop :=
  ∃ K, U * K = K * cmp n f ∧ Kᵀ * A * K = refG n f

end Count0
section Count
variable {p r : ℕ} [hp : Fact p.Prime]

theorem card_hank_le {f : (ZMod p)[X]} (hp2 : p ≠ 2) :
    2 * (univ.filter fun H : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) (ZMod p) =>
      SA H (cmp _ f) ∧ H.det ≠ 0 ∧ IsSquare H.det).card ≤ p ^ (2 * r + 1) - 1 := by
  set Hs := univ.filter fun H : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) (ZMod p) =>
      SA H (cmp _ f) ∧ H.det ≠ 0 ∧ IsSquare H.det
  set T := univ.filter fun H : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) (ZMod p) =>
      SA H (cmp _ f) ∧ H.det ≠ 0
  obtain ⟨c, hc⟩ := FiniteField.exists_nonsquare (ringChar_ne hp2)
  have hc0 : c ≠ 0 := fun h => hc (h ▸ IsSquare.zero)
  have hT : T.card ≤ p ^ (2 * r + 1) - 1 := by
    have : (univ.erase (0 : Fin (2 * r + 1) → ZMod p)).card = p ^ (2 * r + 1) - 1 := by simp
    rw [← this]
    refine card_le_card_of_injOn (fun H => e0 _ ᵥ* H) (fun H hH => ?_) (fun H hH H' hH' e => ?_)
    · simp only [T, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hH
      simp only [coe_erase, coe_univ, Set.mem_sdiff, Set.mem_univ, true_and,
        Set.mem_singleton_iff]
      intro e
      apply hH.2
      rw [eq_hank_of_sa hH.1, e]
      have : hank (cmp (2 * r + 1) f) 0 (e0 _) = 0 := by ext i j; simp [hank]
      rw [this, det_zero]
    · simp only [T, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hH hH'
      simp only at e
      rw [eq_hank_of_sa hH.1, eq_hank_of_sa hH'.1, e]
  have hmem : ∀ H, H ∈ Hs ↔ SA H (cmp _ f) ∧ H.det ≠ 0 ∧ IsSquare H.det := by simp [Hs]
  have hdisj : Disjoint Hs (Hs.image (c • ·)) := by
    rw [Finset.disjoint_left]
    intro H hH hH2
    obtain ⟨H', hH', rfl⟩ := mem_image.1 hH2
    obtain ⟨-, h0, hs⟩ := (hmem _).1 hH
    obtain ⟨-, h0', hs'⟩ := (hmem _).1 hH'
    rw [← quadraticChar_one_iff_isSquare h0] at hs
    rw [← quadraticChar_one_iff_isSquare h0'] at hs'
    rw [det_smul, map_mul, map_pow, hs', quadraticChar_neg_one_iff_not_isSquare.2 hc,
      Fintype.card_fin, Odd.neg_one_pow ⟨r, rfl⟩] at hs
    norm_num at hs
  have hsub : Hs ∪ Hs.image (c • ·) ⊆ T := by
    intro H hH
    simp only [T, mem_filter, mem_univ, true_and]
    rcases mem_union.1 hH with hH | hH
    · exact ⟨((hmem _).1 hH).1, ((hmem _).1 hH).2.1⟩
    · obtain ⟨H', hH', rfl⟩ := mem_image.1 hH
      obtain ⟨h1, h2, -⟩ := (hmem _).1 hH'
      refine ⟨?_, by rw [det_smul]; exact mul_ne_zero (pow_ne_zero _ hc0) h2⟩
      unfold SA at *; rw [smul_mul_assoc, mul_smul_comm, h1]
  have := card_le_card hsub
  rw [card_union_of_disjoint hdisj, card_image_of_injective _ (smul_right_injective _ hc0)] at this
  omega

theorem card_goodIrr_le (hp2 : p ≠ 2) {f : (ZMod p)[X]} (hf : f.Monic)
    (hd : f.natDegree = 2 * r + 1) (hirr : Irreducible f)
    {A : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) (ZMod p)} (hA : A.IsSymm) (hdet : A.det = 1)
    (S : Finset (Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) (ZMod p)))
    (hS : ∀ U ∈ S, GoodIrr f A U) : S.card ≤ so p r := by
  set V := univ.erase (0 : Fin (2 * r + 1) → ZMod p)
  have hV : V.card = p ^ (2 * r + 1) - 1 := by simp [V]
  have hVpos : 0 < p ^ (2 * r + 1) - 1 := by
    have : 1 < p ^ (2 * r + 1) := Nat.one_lt_pow (by omega) hp.out.one_lt
    omega
  set Hs := univ.filter fun H : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) (ZMod p) =>
      SA H (cmp _ f) ∧ H.det ≠ 0 ∧ IsSquare H.det
  have hK : ∀ x ∈ S ×ˢ V, (kry x.1 x.2).det ≠ 0 ∧ x.1 * kry x.1 x.2 = kry x.1 x.2 * cmp _ f := by
    rintro ⟨U, v⟩ hx
    simp only [V, mem_product, mem_erase, mem_univ, and_true] at hx
    exact ⟨det_kry_ne_zero hirr hd (hS U hx.1).2 hx.2, mul_kry_cmp hf hd (hS U hx.1).2 v⟩
  have hcount : (S ×ˢ V).card ≤ (orth A).card * Hs.card := by
    refine card_le_mul_card_image_of_maps_to (f := fun x => (kry x.1 x.2)ᵀ * A * kry x.1 x.2)
      (fun x hx => ?_) _ (fun H hH => ?_)
    · obtain ⟨h0, h1⟩ := hK x hx
      simp only [Hs, mem_filter, mem_univ, true_and, det_mul, det_transpose, hdet, mul_one]
      exact ⟨(hS _ (mem_product.1 hx).1).1.congr h1, mul_ne_zero h0 h0, _, rfl⟩
    · simp only [Hs, mem_filter, mem_univ, true_and] at hH
      refine le_trans ?_ (card_congr_le A H hH.2.1 (univ.filter fun K => Kᵀ * A * K = H)
        (by simp))
      refine card_le_card_of_injOn (fun x => kry x.1 x.2) (fun x hx => ?_) (fun x hx y hy e => ?_)
      · simpa using (mem_filter.1 hx).2
      · simp only at e
        obtain ⟨h0, h1⟩ := hK x (mem_filter.1 hx).1
        obtain ⟨-, h1'⟩ := hK y (mem_filter.1 hy).1
        rw [← e] at h1'
        refine Prod.ext (eq_of_mul_eq_mul h0 h1 h1') ?_
        rw [← kry_e0 (by omega) x.1 x.2, e, kry_e0 (by omega)]
  rw [card_product, hV, card_orth hp2 hA (by simp [hdet])] at hcount
  have h2 := Nat.mul_le_mul_left (so p r) (card_hank_le (r := r) (f := f) hp2)
  refine Nat.le_of_mul_le_mul_right (c := p ^ (2 * r + 1) - 1) (hcount.trans ?_) hVpos
  calc 2 * so p r * Hs.card = so p r * (2 * Hs.card) := by ring
    _ ≤ _ := h2

theorem card_goodSplit_le (hp2 : p ≠ 2) (hr : 1 ≤ r) {f : (ZMod p)[X]}
    {ρ : Fin (2 * r + 1) → ZMod p} (hs : Splits' f ρ)
    {A : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) (ZMod p)} (hA : A.IsSymm) (hdet : A.det = 1)
    (S : Finset (Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) (ZMod p)))
    (hS : ∀ U ∈ S, GoodSplit f A U) : 2 * S.card ≤ so p r := by
  have hn : 0 < 2 * r + 1 := by omega
  have hG : (refG (2 * r + 1) f).det = 1 := det_refG ⟨r, rfl⟩ f
  -- four involutions
  let sg : Bool → ZMod p := fun b => if b then 1 else -1
  have hsg : Function.Injective sg := by
    have : (1 : ZMod p) ≠ -1 := fun h => two_ne hp2 (by linear_combination h)
    intro a b; cases a <;> cases b <;> simp [sg, this, this.symm]
  have hsq : ∀ b, sg b ^ 2 = 1 := by intro b; cases b <;> simp [sg]
  choose d hd using fun b : Bool × Bool => hs.interp fun i => if i = 0 then sg b.1 else sg b.2
  let D := fun b => aeval (cmp (2 * r + 1) f) (d b)
  have hD : Function.Injective D := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ e
    have h0 := hs.eval_eq hn e 0
    have h1 := hs.eval_eq hn e 1
    simp only [hd, ite_true] at h0
    have h10 : (1 : Fin (2 * r + 1)) ≠ 0 := by
      rw [Ne, Fin.ext_iff, Fin.val_one', Nat.mod_eq_of_lt (by omega)]; simp
    simp only [hd, h10, ite_false] at h1
    rw [hsg h0, hsg h1]
  have hDG : ∀ b, (D b)ᵀ * refG _ f * D b = refG _ f := by
    intro b
    have := congr_aeval hs.monic hs.deg hn 1 (d b)
    rw [map_one, mul_one] at this
    rw [this, hs.aeval_eq hn (q' := 1) fun i => ?_, map_one, mul_one]
    simp only [one_mul, eval_pow, hd, eval_one]; split_ifs <;> exact hsq _
  set Ks := univ.filter fun K : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) (ZMod p) =>
    Kᵀ * A * K = refG _ f
  have hKs : Ks.card ≤ 2 * so p r := by
    rw [← card_orth hp2 hA (by simp [hdet])]
    exact card_congr_le A (refG _ f) (by simp [hG]) Ks (by simp [Ks])
  choose! K hK1 hK2 using hS
  have hK0 : ∀ U ∈ S, (K U).det ≠ 0 := fun U hU h => by
    have := congrArg det (hK2 U hU); simp [h, hG] at this
  have : (S ×ˢ (univ : Finset (Bool × Bool))).card ≤ Ks.card := by
    refine card_le_card_of_injOn (fun x => K x.1 * D x.2) (fun x hx => ?_) (fun x hx y hy e => ?_)
    · simp only at hx ⊢
      have hx' := (mem_product.1 hx).1
      simp only [Ks, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      rw [← hDG x.2]
      conv_rhs => rw [← hK2 x.1 hx']
      simp only [transpose_mul, mul_assoc]
    · simp only at e
      have hx' := (mem_product.1 hx).1
      have hy' := (mem_product.1 hy).1
      have key : ∀ U ∈ S, ∀ b, U * (K U * D b) = K U * D b * cmp _ f := fun U hU b => by
        rw [← mul_assoc, hK1 U hU, mul_assoc, mul_assoc, commute_aeval]
      have h1 := key _ hx' x.2
      have h1' := key _ hy' y.2
      rw [← e] at h1'
      have hne : (K x.1 * D x.2).det ≠ 0 := by
        intro h
        have : ((K x.1 * D x.2)ᵀ * A * (K x.1 * D x.2)).det = 1 := by
          rw [← hG, ← hDG x.2]
          congr 1
          conv_rhs => rw [← hK2 x.1 hx']
          simp only [transpose_mul, mul_assoc]
        rw [det_mul, h, mul_zero] at this; exact zero_ne_one this
      have hU := eq_of_mul_eq_mul hne h1 h1'
      refine Prod.ext hU (hD ?_)
      rw [← hU] at e
      have := congrArg ((K x.1)⁻¹ * ·) e
      simpa [nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.2 (hK0 _ hx'))] using this
  simp only [card_product, card_univ, Fintype.card_prod, Fintype.card_bool] at this
  omega

/-! ### The number of forms of determinant one -/

theorem so_sq_le (p r : ℕ) (hp : 1 ≤ p) :
    so p r ^ 2 * p ^ (2 * r) * (p - 1) ≤ ∏ i : Fin (2 * r + 1), (p ^ (2 * r + 1) - p ^ (i : ℕ)) := by
  rw [Fin.prod_univ_eq_prod_range (fun i => p ^ (2 * r + 1) - p ^ i)]
  -- general statement
  have key : ∀ m : ℕ, (∏ i ∈ range (m + 1), (p ^ (m + 1) - p ^ i)) =
      p ^ (m * (m + 1) / 2) * ((p - 1) * ∏ k ∈ range m, (p ^ (k + 2) - 1)) := by
    intro m
    have gen : ∀ m : ℕ, (∏ i ∈ range m, (p ^ m - p ^ i)) =
        p ^ (∑ i ∈ range m, i) * ∏ k ∈ range m, (p ^ (k + 1) - 1) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [prod_range_succ', sum_range_succ, prod_range_succ, pow_add p (∑ i ∈ range m, i),
          pow_zero]
        have : ∀ i ∈ range m, p ^ (m + 1) - p ^ (i + 1) = p * (p ^ m - p ^ i) := fun i _ => by
          rw [pow_succ', pow_succ' p i, Nat.mul_sub]
        rw [prod_congr rfl this, prod_mul_distrib, ih, prod_const, card_range]
        ring
    rw [gen, sum_range_id, prod_range_succ', Nat.add_sub_cancel, mul_comm (m + 1)]
    simp [mul_comm]
  rw [key]
  have hprod : ∀ r : ℕ, p ^ r * (∏ i ∈ range r, (p ^ (2 * (i + 1)) - 1)) ^ 2 ≤
      ∏ k ∈ range (2 * r), (p ^ (k + 2) - 1) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [show 2 * (r + 1) = 2 * r + 1 + 1 by ring, prod_range_succ, prod_range_succ,
        prod_range_succ, pow_succ, mul_pow]
      have h1 : 1 ≤ p ^ (2 * (r + 1)) := Nat.one_le_pow _ _ hp
      have h3 : p * (p ^ (2 * (r + 1)) - 1) ≤ p ^ (2 * r + 1 + 2) - 1 := by
        rw [Nat.mul_sub, mul_one, show 2 * r + 1 + 2 = 2 * (r + 1) + 1 by ring, pow_succ']
        have : p ≤ p * p ^ (2 * (r + 1)) := Nat.le_mul_of_pos_right _ h1
        omega
      calc _ = (p ^ r * (∏ i ∈ range r, (p ^ (2 * (i + 1)) - 1)) ^ 2) *
            (p ^ (2 * r + 2) - 1) * (p * (p ^ (2 * (r + 1)) - 1)) := by ring
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ ih) h3
  have hexp : 2 * r * (2 * r + 1) / 2 = r ^ 2 * 2 + r := by
    rw [mul_assoc, Nat.mul_div_cancel_left _ two_pos]; ring
  rw [hexp, so]
  calc _ = p ^ (r ^ 2 * 2 + r) * ((p - 1) *
        (p ^ r * (∏ i ∈ range r, (p ^ (2 * (i + 1)) - 1)) ^ 2)) := by ring
    _ ≤ _ := by gcongr; exact hprod r

theorem so_mul_le_card (hp2 : p ≠ 2)
    {A : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) (ZMod p)} (hA : A.IsSymm) (hdet : A.det = 1)
    (V : Finset (Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) (ZMod p)))
    (hV : ∀ B, B.IsSymm → B.det = 1 → B ∈ V) : so p r * p ^ (2 * r) ≤ V.card := by
  set SL := univ.filter fun g : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) (ZMod p) => g.det = 1
  set SO := (orth A).filter fun g => g.det = 1
  have hSO : 2 * SO.card ≤ 2 * so p r := by
    rw [← card_orth hp2 hA (by simp [hdet])]
    have hne : (1 : ZMod p) ≠ -1 := fun h => two_ne hp2 (by linear_combination h)
    have hdisj : Disjoint SO (SO.image (- ·)) := by
      rw [Finset.disjoint_left]; intro g hg hg'
      obtain ⟨g', hg'', rfl⟩ := mem_image.1 hg'
      have h1 := (mem_filter.1 hg).2
      rw [det_neg, (mem_filter.1 hg'').2, Fintype.card_fin, Odd.neg_one_pow ⟨r, rfl⟩,
        mul_one] at h1
      exact hne h1.symm
    have hsub : SO ∪ SO.image (- ·) ⊆ orth A := by
      intro g hg
      rcases mem_union.1 hg with hg | hg
      · exact (mem_filter.1 hg).1
      · obtain ⟨g', hg'', rfl⟩ := mem_image.1 hg
        have := mem_orth.1 (mem_filter.1 hg'').1
        rw [mem_orth]; simpa using this
    have := card_le_card hsub
    rw [card_union_of_disjoint hdisj, card_image_of_injective _ neg_injective] at this
    omega
  have hSL : SL.card = (∏ i : Fin (2 * r + 1), (p ^ (2 * r + 1) - p ^ (i : ℕ))) / (p - 1) := by
    have := Matrix.card_SL_field (𝔽 := ZMod p) (2 * r + 1)
    rw [ZMod.card, Nat.card_eq_fintype_card] at this
    rw [← this]; exact (Fintype.card_subtype _).symm
  have hcount : SL.card ≤ so p r * V.card := by
    refine card_le_mul_card_image_of_maps_to (f := fun g => gᵀ * A * g) (fun g hg => ?_) _
      (fun B _ => ?_)
    · simp only [SL, mem_filter, mem_univ, true_and] at hg
      exact hV _ (isSymm_congr hA g) (by simp [hg, hdet])
    · refine le_trans ?_ (Nat.le_of_mul_le_mul_left hSO two_pos)
      set F := SL.filter fun g => gᵀ * A * g = B
      rcases F.eq_empty_or_nonempty with h | ⟨g0, hg0⟩
      · rw [h]; simp
      obtain ⟨hg1, rfl⟩ := mem_filter.1 (show g0 ∈ SL.filter fun g => gᵀ * A * g = B from hg0)
      have hg0 : g0.det = 1 := by simpa [SL] using hg1
      have hK : IsUnit g0.det := by rw [hg0]; exact isUnit_one
      refine card_le_card_of_injOn (fun g => g * g0⁻¹) (fun g hg => ?_) (fun g _ g' _ e => ?_)
      · simp only [F, SL, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hg
        simp only [SO, coe_filter, mem_orth, Set.mem_ofPred_eq]
        refine ⟨?_, by rw [det_mul, hg.1, det_nonsing_inv, hg0]; simp⟩
        calc (g * g0⁻¹)ᵀ * A * (g * g0⁻¹) = g0⁻¹ᵀ * (gᵀ * A * g) * g0⁻¹ := by
              simp only [transpose_mul, mul_assoc]
          _ = (g0 * g0⁻¹)ᵀ * A * (g0 * g0⁻¹) := by
              rw [hg.2]; simp only [transpose_mul, mul_assoc]
          _ = A := by rw [mul_nonsing_inv _ hK]; simp
      · simpa [nonsing_inv_mul_cancel_right _ _ hK] using congrArg (· * g0) e
  have hpos : 0 < so p r := by
    have := card_orth hp2 hA (by simp [hdet])
    have : 0 < (orth A).card := card_pos.2 ⟨1, by simp [orth]⟩
    omega
  have h1 : so p r ^ 2 * p ^ (2 * r) ≤ SL.card := by
    rw [hSL, Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hp.out.one_lt)]
    exact so_sq_le p r hp.out.pos
  refine Nat.le_of_mul_le_mul_left (c := so p r) ?_ hpos
  calc so p r * (so p r * p ^ (2 * r)) = so p r ^ 2 * p ^ (2 * r) := by ring
    _ ≤ _ := h1.trans hcount

end Count

end LayerPart.Pencil
