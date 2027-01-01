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

public import CubicKernel.Base
public import CubicKernel.Sieve.Alg

@[expose] public section

/-! # The real embeddings of a totally real cubic field -/

set_option linter.all false

namespace CubicKernel.Arith.Sv

open NumberField Module Finset Filter CubicKernel.Core

noncomputable section

/-- The three real embeddings of a totally real cubic field. -/
structure Emb (L : Type) [Field L] [NumberField L] where
  deg : finrank ℚ L = 3
  σ : Fin 3 → (L →+* ℝ)
  inj : Function.Injective σ

/-- The complexification of a real embedding. -/
def cplx {L : Type} [Field L] (φ : L →+* ℝ) : L →+* ℂ := Complex.ofRealHom.comp φ

theorem cplx_apply {L : Type} [Field L] (φ : L →+* ℝ) (x : L) : cplx φ x = φ x := rfl

theorem cplx_inj {L : Type} [Field L] : Function.Injective (cplx (L := L)) := fun φ ψ h => by
  ext x; exact Complex.ofReal_injective (RingHom.congr_fun h x)

theorem isReal_cplx {L : Type} [Field L] (φ : L →+* ℝ) : ComplexEmbedding.IsReal (cplx φ) := by
  rw [ComplexEmbedding.isReal_iff]; ext x; simp [cplx_apply]

variable {L : Type} [Field L] [NumberField L]

/-- Embeddings from three distinct real roots. -/
def Emb.ofRoots (h3 : finrank ℚ L = 3) {a b c : ℤ} {u : L} (hno : NoRoot a b c)
    (hu : cub (a : L) b c u = 0) (r : Fin 3 → ℝ) (hr : Function.Injective r)
    (hroot : ∀ i, cub (a : ℝ) b c (r i) = 0) : Emb L where
  deg := h3
  σ i := (Classical.choose (exists_hom h3 hno hu (hroot i))).toRingHom
  inj i j h := hr (by
    have e : ∀ i, (Classical.choose (exists_hom h3 hno hu (hroot i))).toRingHom u = r i :=
      fun i => Classical.choose_spec (exists_hom h3 hno hu (hroot i))
    rw [← e i, ← e j]; exact RingHom.congr_fun h u)

theorem Emb.ofRoots_apply (h3 : finrank ℚ L = 3) {a b c : ℤ} {u : L} (hno : NoRoot a b c)
    (hu : cub (a : L) b c u = 0) (r : Fin 3 → ℝ) (hr : Function.Injective r)
    (hroot : ∀ i, cub (a : ℝ) b c (r i) = 0) (i : Fin 3) :
    (Emb.ofRoots h3 hno hu r hr hroot).σ i u = r i :=
  Classical.choose_spec (exists_hom h3 hno hu (hroot i))

/-- The determinant of the matrix of values of three triples. -/
def det3 {R : Type*} [CommRing R] (x y z : Fin 3 → R) : R :=
  x 0 * (y 1 * z 2 - y 2 * z 1) - x 1 * (y 0 * z 2 - y 2 * z 0) + x 2 * (y 0 * z 1 - y 1 * z 0)

namespace Emb

variable (E : Emb L)

/-- The `i`-th conjugate of an algebraic integer. -/
def v (i : Fin 3) : 𝓞 L →+* ℝ := (E.σ i).comp (algebraMap (𝓞 L) L)

theorem v_apply (i : Fin 3) (x : 𝓞 L) : E.v i x = E.σ i x := rfl

/-- The corresponding complex embeddings. -/
def eqv : Fin 3 ≃ (L →ₐ[ℚ] ℂ) :=
  Equiv.ofBijective (fun i => (cplx (E.σ i)).toRatAlgHom)
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun i j h => E.inj (cplx_inj (RingHom.ext fun x => AlgHom.congr_fun h x)),
        by rw [AlgHom.card, E.deg]; rfl⟩)

theorem eqv_apply (i : Fin 3) (x : L) : E.eqv i x = E.σ i x := rfl

include E in
theorem totallyReal : IsTotallyReal L := ⟨fun w => by
  obtain ⟨i, hi⟩ := E.eqv.surjective w.embedding.toRatAlgHom
  rw [InfinitePlace.isReal_iff, show w.embedding = cplx (E.σ i) from
    (congrArg AlgHom.toRingHom hi).symm]
  exact isReal_cplx _⟩

/-- The place of the `i`-th embedding. -/
def pl (i : Fin 3) : InfinitePlace L := InfinitePlace.mk (cplx (E.σ i))

theorem pl_apply (i : Fin 3) (x : 𝓞 L) : E.pl i (x : L) = |E.v i x| := by
  change ‖((E.v i x : ℝ) : ℂ)‖ = _
  simp

theorem pl_inj : Function.Injective E.pl := fun i j h => by
  rcases InfinitePlace.mk_eq_iff.1 h with h | h
  · exact E.inj (cplx_inj h)
  · rw [ComplexEmbedding.isReal_iff.1 (isReal_cplx _)] at h
    exact E.inj (cplx_inj h)

theorem pl_surj : Function.Surjective E.pl := fun w => by
  obtain ⟨i, hi⟩ := E.eqv.surjective w.embedding.toRatAlgHom
  refine ⟨i, ?_⟩
  rw [pl, show cplx (E.σ i) = w.embedding from congrArg AlgHom.toRingHom hi,
    InfinitePlace.mk_embedding]

/-! ### Invariants -/

def tr (x : L) : ℝ := E.σ 0 x + E.σ 1 x + E.σ 2 x
def nm (x : L) : ℝ := E.σ 0 x * E.σ 1 x * E.σ 2 x
def md (x : L) : ℝ := E.σ 0 x * E.σ 1 x + E.σ 0 x * E.σ 2 x + E.σ 1 x * E.σ 2 x

theorem tr_eq (x : L) : E.tr x = Algebra.trace ℚ L x := by
  apply Complex.ofReal_injective
  have := trace_eq_sum_embeddings (K := ℚ) (L := L) ℂ (x := x)
  rw [← E.eqv.sum_comp, Fin.sum_univ_three] at this
  simp only [eqv_apply] at this
  rw [show ((Algebra.trace ℚ L x : ℝ) : ℂ) = algebraMap ℚ ℂ (Algebra.trace ℚ L x) by simp, this,
    tr]
  push_cast; rfl

theorem nm_eq (x : L) : E.nm x = Algebra.norm ℚ x := by
  apply Complex.ofReal_injective
  have := Algebra.norm_eq_prod_embeddings ℚ ℂ x
  rw [← E.eqv.prod_comp, Fin.prod_univ_three] at this
  simp only [eqv_apply] at this
  rw [show ((Algebra.norm ℚ x : ℝ) : ℂ) = algebraMap ℚ ℂ (Algebra.norm ℚ x) by simp, this, nm]
  push_cast; rfl

theorem exists_tr (x : 𝓞 L) : ∃ n : ℤ, E.tr x = n :=
  ⟨Algebra.trace ℤ _ x, by rw [tr_eq, ← Algebra.coe_trace_int]; simp⟩

theorem exists_nm (x : 𝓞 L) : ∃ n : ℤ, E.nm x = n :=
  ⟨Algebra.norm ℤ x, by rw [nm_eq, ← Algebra.coe_norm_int]; simp⟩

theorem exists_md (x : 𝓞 L) : ∃ n : ℤ, E.md x = n := by
  obtain ⟨a, ha⟩ := E.exists_tr x
  obtain ⟨b, hb⟩ := E.exists_nm x
  obtain ⟨c, hc⟩ := E.exists_nm (x + 1)
  refine ⟨c - 1 - a - b, ?_⟩
  push_cast
  rw [← ha, ← hb, ← hc]
  simp only [tr, nm, md, map_add, map_one]; ring

theorem tr_mul (n : ℤ) (x : L) : E.tr (n * x) = n * E.tr x := by simp [tr]; ring
theorem md_mul (n : ℤ) (x : L) : E.md (n * x) = n ^ 2 * E.md x := by simp [md]; ring
theorem nm_mul (n : ℤ) (x : L) : E.nm (n * x) = n ^ 3 * E.nm x := by simp [nm]; ring

/-- Invariants of a multiple of `p`. -/
theorem dvd_inv {p : ℤ} {x : 𝓞 L} (h : (p : 𝓞 L) ∣ x) {T M N : ℤ} (hT : E.tr x = T)
    (hM : E.md x = M) (hN : E.nm x = N) : p ∣ T ∧ p ^ 2 ∣ M ∧ p ^ 3 ∣ N := by
  obtain ⟨y, rfl⟩ := h
  simp only [map_mul, map_intCast] at hT hM hN
  rw [tr_mul] at hT; rw [md_mul] at hM; rw [nm_mul] at hN
  obtain ⟨a, ha⟩ := E.exists_tr y
  obtain ⟨b, hb⟩ := E.exists_md y
  obtain ⟨c, hc⟩ := E.exists_nm y
  rw [ha] at hT; rw [hb] at hM; rw [hc] at hN
  exact ⟨⟨a, by exact_mod_cast hT.symm⟩, ⟨b, by exact_mod_cast hM.symm⟩,
    ⟨c, by exact_mod_cast hN.symm⟩⟩

/-- A nonzero algebraic integer has norm at least one. -/
theorem eq_zero_of_nm_lt {x : 𝓞 L} (h : |E.nm x| < 1) : x = 0 := by
  obtain ⟨n, hn⟩ := E.exists_nm x
  rw [hn] at h
  have : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h)
  subst this
  simp only [nm, Int.cast_zero, mul_eq_zero, map_eq_zero] at hn
  exact RingOfIntegers.coe_injective (by rcases hn with (h | h) | h <;> simpa using h)

/-- The conjugates of a generator are distinct. -/
theorem v_inj {a b c : ℤ} {u : L} (hno : NoRoot a b c) (hu : cub (a : L) b c u = 0) :
    Function.Injective fun i => E.σ i u := fun _ _ h => E.inj (hom_ext E.deg hno hu h)

theorem coeffs {a b c : ℤ} {u : L} (hno : NoRoot a b c) (hu : cub (a : L) b c u = 0) :
    (a : ℝ) = -E.tr u ∧ (b : ℝ) = E.md u ∧ (c : ℝ) = -E.nm u :=
  vieta3 ((E.v_inj hno hu).ne (show (0 : Fin 3) ≠ 1 by decide))
    ((E.v_inj hno hu).ne (show (0 : Fin 3) ≠ 2 by decide))
    ((E.v_inj hno hu).ne (show (1 : Fin 3) ≠ 2 by decide))
    (map_cub_int _ hu) (map_cub_int _ hu) (map_cub_int _ hu)

/-! ### Discriminants -/

/-- The determinant of the embedding matrix of three elements. -/
def dl (x y z : L) : ℝ := det3 (fun i => E.σ i x) (fun i => E.σ i y) (fun i => E.σ i z)

theorem dl_pow {a b c : ℤ} {u : L} (hno : NoRoot a b c) (hu : cub (a : L) b c u = 0) :
    E.dl 1 u (u ^ 2) ^ 2 = (dsc a b c : ℤ) := by
  obtain ⟨ha, hb, hc⟩ := E.coeffs hno hu
  rw [cast_dsc, ha, hb, hc, tr, md, nm, dsc_roots]
  simp only [dl, det3, map_one, map_pow]; ring

/-- The discriminant of any three algebraic integers is a square multiple of the field
discriminant. -/
theorem exists_dl (x y z : 𝓞 L) : ∃ m : ℤ, E.dl x y z ^ 2 = (m : ℝ) ^ 2 * discr L := by
  let B : Basis (Fin 3) ℤ (𝓞 L) := (RingOfIntegers.basis L).reindex
    (Fintype.equivFinOfCardEq (by rw [← finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank,
      E.deg]))
  have hB : E.dl (B 0) (B 1) (B 2) ^ 2 = discr L := by
    rw [← discr_eq_discr L B, Algebra.discr_def]
    have : ((Algebra.traceMatrix ℤ B).det : ℝ) =
        ((Int.castRingHom ℝ).mapMatrix (Algebra.traceMatrix ℤ B)).det :=
      (Int.castRingHom ℝ).map_det _
    rw [this, Matrix.det_fin_three]
    have hent : ∀ i j, (Int.castRingHom ℝ).mapMatrix (Algebra.traceMatrix ℤ B) i j =
        E.tr ((B i : L) * B j) := fun i j => by
      rw [tr_eq, ← map_mul, ← Algebra.coe_trace_int]; simp [Algebra.traceMatrix_apply,
        Algebra.traceForm_apply]
    simp only [hent, tr, dl, det3, map_mul]; ring
  have hrep : ∀ w : 𝓞 L, (w : L) = B.repr w 0 * B 0 + B.repr w 1 * B 1 + B.repr w 2 * B 2 :=
    fun w => by
      conv_lhs => rw [← B.sum_repr w]
      simp [Fin.sum_univ_three]
  refine ⟨det3 (fun i => B.repr x i) (fun i => B.repr y i) (fun i => B.repr z i), ?_⟩
  rw [← hB, ← mul_pow]
  congr 1
  rw [hrep x, hrep y, hrep z]
  simp only [dl, det3, map_add, map_mul, map_intCast]
  push_cast; ring

/-- If `p² δ² = D ≠ 0` then `p² |discr L| ≤ |D|`. -/
theorem discr_le {x y z : 𝓞 L} {p D : ℤ} (hD : D ≠ 0) (h : (p : ℝ) ^ 2 * E.dl x y z ^ 2 = D) :
    p ^ 2 * |discr L| ≤ |D| := by
  obtain ⟨m, hm⟩ := E.exists_dl x y z
  rw [hm] at h
  have h' : p ^ 2 * (m ^ 2 * discr L) = D := by exact_mod_cast h
  subst h'
  have hm0 : m ≠ 0 := by rintro rfl; simp at hD
  have h1 : 1 ≤ m ^ 2 := by have := sq_pos_of_ne_zero hm0; omega
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg p), abs_of_nonneg (sq_nonneg m)]
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (abs_nonneg _) h1) (sq_nonneg p)

end Emb

end

end CubicKernel.Arith.Sv
