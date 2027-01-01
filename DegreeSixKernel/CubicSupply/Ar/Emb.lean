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
public import DegreeSixKernel.CubicSupply.Ar.Alg
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # The embeddings of a cubic field -/

set_option autoImplicit false
set_option linter.all false

namespace CubicSupply.Ar

open NumberField Module Finset Filter

noncomputable section

/-- The three complex embeddings of a cubic field. -/
structure Emb (L : Type) [Field L] [NumberField L] where
  deg : finrank ℚ L = 3
  σ : Fin 3 → (L →+* ℂ)
  inj : Function.Injective σ

variable {L : Type} [Field L] [NumberField L]

/-- The embeddings of any cubic field, with `φ` first. -/
def Emb.ofFirst (h3 : finrank ℚ L = 3) (φ : L →+* ℂ) : Emb L :=
  let e : Fin 3 ≃ (L →+* ℂ) := (Fintype.equivFinOfCardEq ((Embeddings.card L ℂ).trans h3)).symm
  ⟨h3, fun i => e (Equiv.swap 0 (e.symm φ) i), e.injective.comp (Equiv.injective _)⟩

theorem Emb.ofFirst_zero (h3 : finrank ℚ L = 3) (φ : L →+* ℂ) : (Emb.ofFirst h3 φ).σ 0 = φ := by
  simp [Emb.ofFirst]

/-- The determinant of the matrix of values of three triples. -/
def det3 {R : Type*} [CommRing R] (x y z : Fin 3 → R) : R :=
  x 0 * (y 1 * z 2 - y 2 * z 1) - x 1 * (y 0 * z 2 - y 2 * z 0) + x 2 * (y 0 * z 1 - y 1 * z 0)

namespace Emb

variable (E : Emb L)

/-- The `i`-th conjugate of an algebraic integer. -/
def v (i : Fin 3) : 𝓞 L →+* ℂ := (E.σ i).comp (algebraMap (𝓞 L) L)

theorem v_apply (i : Fin 3) (x : 𝓞 L) : E.v i x = E.σ i x := rfl

/-- The corresponding complex embeddings. -/
def eqv : Fin 3 ≃ (L →ₐ[ℚ] ℂ) :=
  Equiv.ofBijective (fun i => (E.σ i).toRatAlgHom)
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun i j h => E.inj (RingHom.ext fun x => AlgHom.congr_fun h x),
        by rw [AlgHom.card, E.deg]; rfl⟩)

theorem eqv_apply (i : Fin 3) (x : L) : E.eqv i x = E.σ i x := rfl

/-! ### Invariants -/

def tr (x : L) : ℂ := E.σ 0 x + E.σ 1 x + E.σ 2 x
def nm (x : L) : ℂ := E.σ 0 x * E.σ 1 x * E.σ 2 x
def md (x : L) : ℂ := E.σ 0 x * E.σ 1 x + E.σ 0 x * E.σ 2 x + E.σ 1 x * E.σ 2 x

theorem tr_eq (x : L) : E.tr x = Algebra.trace ℚ L x := by
  have := trace_eq_sum_embeddings (K := ℚ) (L := L) ℂ (x := x)
  rw [← E.eqv.sum_comp, Fin.sum_univ_three] at this
  exact this.symm

theorem nm_eq (x : L) : E.nm x = Algebra.norm ℚ x := by
  have := Algebra.norm_eq_prod_embeddings ℚ ℂ x
  rw [← E.eqv.prod_comp, Fin.prod_univ_three] at this
  exact this.symm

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
theorem eq_zero_of_nm_lt {x : 𝓞 L} (h : ‖E.nm x‖ < 1) : x = 0 := by
  obtain ⟨n, hn⟩ := E.exists_nm x
  rw [hn, Complex.norm_intCast] at h
  have : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h)
  subst this
  simp only [nm, Int.cast_zero, mul_eq_zero, map_eq_zero] at hn
  exact RingOfIntegers.coe_injective (by rcases hn with (h | h) | h <;> simpa using h)

/-- The conjugates of a generator are distinct. -/
theorem v_inj {a b c : ℤ} {u : L} (hno : NoRoot a b c) (hu : cub (a : L) b c u = 0) :
    Function.Injective fun i => E.σ i u := fun _ _ h => E.inj (hom_ext E.deg hno hu h)

theorem coeffs {a b c : ℤ} {u : L} (hno : NoRoot a b c) (hu : cub (a : L) b c u = 0) :
    (a : ℂ) = -E.tr u ∧ (b : ℂ) = E.md u ∧ (c : ℂ) = -E.nm u :=
  vieta3 ((E.v_inj hno hu).ne (show (0 : Fin 3) ≠ 1 by decide))
    ((E.v_inj hno hu).ne (show (0 : Fin 3) ≠ 2 by decide))
    ((E.v_inj hno hu).ne (show (1 : Fin 3) ≠ 2 by decide))
    (map_cub_int _ hu) (map_cub_int _ hu) (map_cub_int _ hu)

/-! ### Discriminants -/

/-- The determinant of the embedding matrix of three elements. -/
def dl (x y z : L) : ℂ := det3 (fun i => E.σ i x) (fun i => E.σ i y) (fun i => E.σ i z)

theorem dl_pow {a b c : ℤ} {u : L} (hno : NoRoot a b c) (hu : cub (a : L) b c u = 0) :
    E.dl 1 u (u ^ 2) ^ 2 = (dsc a b c : ℤ) := by
  obtain ⟨ha, hb, hc⟩ := E.coeffs hno hu
  rw [cast_dsc, ha, hb, hc, tr, md, nm, dsc_roots]
  simp only [dl, det3, map_one, map_pow]; ring

/-- The discriminant of any three algebraic integers is a square multiple of the field
discriminant. -/
theorem exists_dl (x y z : 𝓞 L) : ∃ m : ℤ, E.dl x y z ^ 2 = (m : ℂ) ^ 2 * discr L := by
  let B : Basis (Fin 3) ℤ (𝓞 L) := (RingOfIntegers.basis L).reindex
    (Fintype.equivFinOfCardEq (by rw [← finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank,
      E.deg]))
  have hB : E.dl (B 0) (B 1) (B 2) ^ 2 = discr L := by
    rw [← discr_eq_discr L B, Algebra.discr_def]
    have : ((Algebra.traceMatrix ℤ B).det : ℂ) =
        ((Int.castRingHom ℂ).mapMatrix (Algebra.traceMatrix ℤ B)).det :=
      (Int.castRingHom ℂ).map_det _
    rw [this, Matrix.det_fin_three]
    have hent : ∀ i j, (Int.castRingHom ℂ).mapMatrix (Algebra.traceMatrix ℤ B) i j =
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
theorem discr_le {x y z : 𝓞 L} {p D : ℤ} (hD : D ≠ 0) (h : (p : ℂ) ^ 2 * E.dl x y z ^ 2 = D) :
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

end CubicSupply.Ar
end
