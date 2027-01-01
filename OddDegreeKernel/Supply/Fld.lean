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
public import OddDegreeKernel.Reduction.Roots
public import TauCeti.NumberTheory.NumberField.Index.Discriminant
import all OddDegreeKernel.Forms.Gen
import all TauCeti.Algebra.Polynomial.Degree.Operations
import all TauCeti.FieldTheory.IntermediateField.Adjoin.Defs
import all TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import all TauCeti.NumberTheory.NumberField.Discriminant.OfIntegralBasis
import all TauCeti.NumberTheory.NumberField.Index.Basic
import all TauCeti.NumberTheory.NumberField.Index.Discriminant
import all TauCeti.NumberTheory.NumberField.Index.PowerBasis
import all TauCeti.NumberTheory.NumberField.Minpoly
import all TauCeti.RingTheory.Polynomial.GaussLemma
import all TauCeti.RingTheory.Polynomial.Resultant.Basic
import all TauCeti.RingTheory.Polynomial.Resultant.Discriminant
import all TauCeti.RingTheory.Polynomial.RootEnumeration
import all TauCeti.RingTheory.PowerBasis

/-! # Discriminants of the fields of the family -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace LayerPart.Sup

noncomputable section

open NumberField Module Finset Polynomial Inputs

open TauCeti.NumberField LayerPart.Gen

/-! ## Polynomials -/

theorem aeval_hom {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (x : A) (g : ℤ[X]) :
    aeval (φ x) g = φ (aeval x g) := aeval_algHom_apply φ.toIntAlgHom x g

theorem eval₂_fPoly {R : Type} [CommRing R] (φ : ℤ →+* R) (N : ℕ) (g : ℤ[X]) (z : R) :
    (fPoly N g).eval₂ φ (1 + N * z) = (N : R) ^ g.natDegree * g.eval₂ φ z := by
  rw [fPoly, eval₂_comp]
  have : (X - 1 : ℤ[X]).eval₂ φ (1 + N * z) = φ N * z := by simp
  rw [this, scaleRoots_eval₂_mul]; simp

theorem eval_fPoly {R : Type} [CommRing R] (N : ℕ) (g : ℤ[X]) (z : R) :
    (castP R (fPoly N g)).eval (1 + N * z) = (N : R) ^ g.natDegree * (castP R g).eval z := by
  rw [castP, castP, eval_map, eval_map, eval₂_fPoly]

theorem aeval_fPoly' {R : Type} [CommRing R] (N : ℕ) (g : ℤ[X]) (z : R) :
    aeval (1 + N * z) (fPoly N g) = (N : R) ^ g.natDegree * aeval z g :=
  eval₂_fPoly _ N g z

theorem fPoly_inj {n N : ℕ} (hN : N ≠ 0) {g g' : ℤ[X]} (hg : g.natDegree = n)
    (hg' : g'.natDegree = n) (h : fPoly N g = fPoly N g') : g = g' := by
  have h' := congrArg (fun f : ℤ[X] => f.comp (Polynomial.X + 1)) h
  simp only [fPoly, comp_assoc, sub_comp, X_comp, one_comp, add_sub_cancel_right, comp_X] at h'
  ext i
  have := congrArg (fun f : ℤ[X] => f.coeff i) h'
  simp only [coeff_scaleRoots, hg, hg'] at this
  exact mul_right_cancel₀ (pow_ne_zero _ (by exact_mod_cast hN)) this

theorem castP_inj : Function.Injective (castP ℚ) :=
  Polynomial.map_injective _ Int.cast_injective

theorem two_mul_pairs (n : ℕ) : 2 * pairs n = n * (n - 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd

theorem pairs_pos {n : ℕ} (hn : 2 ≤ n) : 0 < pairs n :=
  Nat.div_pos (Nat.mul_le_mul hn (show 1 ≤ n - 1 by omega)) two_pos

/-! ## Products over pairs -/

/-- The product of the distances between the points `z i`. -/
def vdm {m : ℕ} (z : Fin m → ℝ) : ℝ := ∏ i, ∏ j ∈ Ioi i, |z j - z i|

theorem sum_card_Ioi (m : ℕ) : ∑ i : Fin m, (Ioi i).card = pairs m := by
  have : (∑ i : Fin m, (Ioi i).card) * 2 = m * (m - 1) := by
    simp only [Fin.card_Ioi, Nat.sub_sub, add_comm 1]
    rw [Fin.sum_univ_eq_sum_range (fun i => m - (i + 1)),
      show ∑ i ∈ range m, (m - (i + 1)) = ∑ i ∈ range m, i by
        rw [← sum_range_reflect]; exact sum_congr rfl fun i hi => by have := mem_range.1 hi; omega,
      sum_range_id_mul_two]
  unfold pairs; omega

theorem prod_pairs_const (m : ℕ) (a : ℝ) :
    ∏ i : Fin m, ∏ _j ∈ Ioi i, a = a ^ pairs m := by
  simp only [prod_const, prod_pow_eq_pow_sum, sum_card_Ioi]

theorem prod_pairs_le {m : ℕ} {f g : Fin m → Fin m → ℝ} (h0 : ∀ i j, 0 ≤ f i j)
    (h : ∀ i j, i ≠ j → f i j ≤ g i j) :
    ∏ i, ∏ j ∈ Ioi i, f i j ≤ ∏ i, ∏ j ∈ Ioi i, g i j :=
  prod_le_prod₀ (fun i _ => prod_nonneg fun j _ => h0 i j) fun i _ =>
    prod_le_prod₀ (fun j _ => h0 i j) fun j hj => h i j (mem_Ioi.1 hj).ne

theorem le_vdm {m : ℕ} {z : Fin m → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ i j, i ≠ j → a ≤ |z j - z i|) : a ^ pairs m ≤ vdm z := by
  rw [← prod_pairs_const]; exact prod_pairs_le (fun _ _ => ha) h

theorem vdm_le {m : ℕ} {z : Fin m → ℝ} {a : ℝ}
    (h : ∀ i j, i ≠ j → |z j - z i| ≤ a) : vdm z ≤ a ^ pairs m := by
  rw [← prod_pairs_const]; exact prod_pairs_le (fun _ _ => abs_nonneg _) h

/-! ## The field -/

variable {n : ℕ} {g : ℤ[X]} {L : Type} [Field L] [NumberField L] (E : Fld n g L)

/-- `u` as a generator. -/
def gen : IntegralPrimitiveElement L :=
  ⟨E.u, (IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic
    (IsAlgebraic.of_finite ℚ _)).1
    ((Field.primitive_element_iff_minpoly_natDegree_eq ℚ E.x).2 E.deg_minpoly)⟩

theorem gen_gen : (gen E).powerBasis.gen = E.x := IntegralPrimitiveElement.powerBasis_gen _

theorem idx_pos : 0 < idx E.u := Nat.pos_of_ne_zero E.idx_ne_zero

theorem discr_pb : Algebra.discr ℚ (gen E).powerBasis.basis = (idx E.u : ℚ) ^ 2 * discr L := by
  have e : (gen E).index = idx E.u := by
    rw [IntegralPrimitiveElement.index_def]; rfl
  rw [(gen E).discr_powerBasis_eq_minpoly_discr, (gen E).discr_minpoly_eq_index_sq_mul_discr, e]
  simp

theorem exists_emb {x : ℂ} (hx : aeval x g = 0) : ∃ σ : L →ₐ[ℚ] ℂ, σ E.x = x := by
  have hx' : aeval x (minpoly ℚ (gen E).powerBasis.gen) = 0 := by
    rw [gen_gen, E.minpolyQ, aeval_castP, hx]
  exact ⟨(gen E).powerBasis.lift x hx', by rw [← gen_gen, PowerBasis.lift_gen]⟩

/-- The discriminant of `g` in terms of its real roots. -/
theorem exists_vdm {z : Fin n → ℝ} (hz : Function.Injective z) (hr : ∀ i, aeval (z i) g = 0) :
    ∃ (m : ℕ) (w : Fin m → Fin n), m = n ∧ Function.Injective w ∧
      (idx E.u : ℝ) * √(discr L : ℝ) = vdm (z ∘ w) ∧ 0 < (discr L : ℝ) := by
  choose σ hσ using fun i => exists_emb E (x := (z i : ℂ)) (by
    have := aeval_hom Complex.ofRealHom (z i) g
    rw [hr, map_zero] at this; exact this)
  set pb := (gen E).powerBasis
  have hdim : pb.dim = n := by rw [← pb.finrank, E.rank]
  let w : Fin pb.dim ≃ Fin n := finCongr hdim
  have hinj : Function.Injective fun i => σ (w i) := fun i j e => w.injective (hz (by
    have := AlgHom.congr_fun e E.x
    simp only [hσ] at this
    exact Complex.ofReal_injective this))
  let e : Fin pb.dim ≃ (L →ₐ[ℚ] ℂ) := Equiv.ofBijective _ 
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, by rw [AlgHom.card, pb.finrank]; simp⟩)
  have h1 := Algebra.discr_powerBasis_eq_prod ℚ ℂ pb e
  have h2 : ∀ i, e i pb.gen = (z (w i) : ℂ) := fun i => by
    rw [gen_gen]; exact hσ _
  simp only [h2] at h1
  rw [discr_pb] at h1
  have h3 : (idx E.u : ℝ) ^ 2 * discr L = vdm (z ∘ w) ^ 2 := by
    have : (((idx E.u : ℝ) ^ 2 * discr L : ℝ) : ℂ) = ((vdm (z ∘ w) ^ 2 : ℝ) : ℂ) := by
      simp only [vdm, ← prod_pow, sq_abs, Function.comp]
      push_cast at h1 ⊢
      exact h1
    exact_mod_cast this
  have hv : 0 < vdm (z ∘ w) := prod_pos fun i _ => prod_pos fun j hj =>
    abs_pos.2 (sub_ne_zero.2 fun h => (mem_Ioi.1 hj).ne' (w.injective (hz h)))
  have hD : 0 < (discr L : ℝ) := by
    by_contra hD
    have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (idx E.u : ℝ)) (not_lt.1 hD)
    rw [h3] at this
    exact absurd this (not_le.2 (by positivity))
  refine ⟨_, w, hdim, w.injective, ?_, hD⟩
  rw [← Real.sqrt_sq (Nat.cast_nonneg (idx E.u)), ← Real.sqrt_mul (sq_nonneg _), h3,
    Real.sqrt_sq hv.le]

include E in
/-- `fPoly N g` is irreducible. -/
theorem irr_fPoly {N : ℕ} (hN : N ≠ 0) : Irreducible (castP ℚ (fPoly N g)) := by
  set t := tOf N E.u
  have ht : aeval t (castP ℚ (fPoly N g)) = 0 := by
    rw [aeval_castP, show t = 1 + N * E.x from rfl, aeval_fPoly', E.rootQ, mul_zero]
  have hint : IsIntegral ℚ t := IsIntegral.of_finite ℚ t
  have hdeg : (minpoly ℚ t).natDegree = finrank ℚ L := by
    rw [← Field.primitive_element_iff_minpoly_natDegree_eq, eq_top_iff,
      ← (Field.primitive_element_iff_minpoly_natDegree_eq ℚ E.x).2 E.deg_minpoly,
      IntermediateField.adjoin_simple_le_iff]
    have hN' : (N : L) ≠ 0 := Nat.cast_ne_zero.2 hN
    have : E.x = (t - 1) / N := by
      rw [show t = 1 + N * E.x from rfl]; field_simp; ring
    rw [this]
    exact div_mem (sub_mem (IntermediateField.mem_adjoin_simple_self ℚ t) (one_mem _))
      (natCast_mem _ N)
  have hm : (castP ℚ (fPoly N g)).Monic := (monic_fPoly N E.monic).map _
  rw [eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hm (minpoly.dvd ℚ t ht)
    (by rw [hdeg, E.rank, castP, (monic_fPoly N E.monic).natDegree_map, natDegree_fPoly, E.deg])]
  exact minpoly.irreducible hint

/-- In the region, `[O_L : ℤ[u]] √D` is comparable to `X ^ pairs n`. -/
theorem disc_bounds {N : ℕ} (hN : N ≠ 0) (hn : 3 ≤ n) {X : ℝ} (hX : 0 < X) {r : Fin n → ℝ}
    (hr : BB.Roots (1 / 4) X r) (hf : castP ℝ (fPoly N g) = ∏ i, (Polynomial.X - C (r i))) :
    (X / (2 * N)) ^ pairs n ≤ idx E.u * √(discr L : ℝ) ∧
      (idx E.u : ℝ) * √(discr L : ℝ) ≤ (2 * n * X) ^ pairs n ∧ 0 < (discr L : ℝ) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  let z : Fin n → ℝ := fun i => (r i - 1) / N
  have hz : ∀ i, aeval (z i) g = 0 := fun i => by
    have h : (castP ℝ (fPoly N g)).eval (1 + N * z i) = 0 := by
      rw [show 1 + N * z i = r i by simp only [z]; field_simp; ring, hf, eval_prod]
      exact prod_eq_zero (mem_univ i) (by simp)
    rw [eval_fPoly, eval_castP] at h
    exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hN0.ne')
  have hd : ∀ i j, |z j - z i| = |r j - r i| / N := fun i j => by
    rw [show z j - z i = (r j - r i) / N by simp only [z]; ring, abs_div, abs_of_pos hN0]
  have hinj : Function.Injective z := fun i j e => hr.inj hX le_rfl (by
    have := hd i j
    rw [e, sub_self, abs_zero] at this
    have := (div_eq_zero_iff.1 this.symm).resolve_right hN0.ne'
    exact (sub_eq_zero.1 (abs_eq_zero.1 this)).symm)
  obtain ⟨m, w, rfl, hw, he, hD⟩ := exists_vdm E hinj hz
  rw [he]
  refine ⟨le_vdm (by positivity) fun i j hij => ?_, vdm_le fun i j _ => ?_, hD⟩
  · simp only [Function.comp, hd]
    rw [show X / (2 * N) = X / 2 / N by ring]
    gcongr
    exact hr.sep hX.le le_rfl (hw.ne hij.symm)
  · simp only [Function.comp, hd]
    rw [div_le_iff₀ hN0]
    have a := hr.le hX.le (by norm_num) hn (w i)
    have b := hr.le hX.le (by norm_num) hn (w j)
    have c := abs_sub (r (w j)) (r (w i))
    have d := le_mul_of_one_le_right (show 0 ≤ 2 * (m : ℝ) * X by positivity) hN1
    linarith

end

end LayerPart.Sup
