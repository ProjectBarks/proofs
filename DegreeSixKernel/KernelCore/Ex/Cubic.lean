/-
Part of the original code: https://github.com/constantterm/gln (anonymous), Apache License 2.0.
Copyright 2026 Brandon Barker (modifications).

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
public import DegreeSixKernel.KernelCore.Pre
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-!
# Existence of a cubic division algebra over `ℚ`

The cyclic algebra attached to `x³ + x² - 2x - 1` and the parameter `2`.
The general construction (`twisted`, `cyclic`, `exists_cyclic`, `exists_field`) is copied from
`GaussianModel/SteinbergRankThree/ArithmeticGroup/DivisionAlgebra/CyclicAlgebra.lean` of
https://github.com/constantterm/gln, licensed under Apache 2.0. Changes: module imports and namespace names, explicit binder types, and a
new choice of parameters in place of the omitted declarations; the file was given a `module` header and its declarations were made public.
-/

noncomputable section
namespace KernelCore.Ex.Example

open Polynomial Module

section
variable {F L : Type} [Field F] [Field L] [Algebra F L] (σ : L →ₐ[F] L) (a : F) (o : ∀ x, σ (σ (σ x)) = x)

def twisted : L × L × L →ₗ[F] Matrix (Fin 3) (Fin 3) L where
  toFun := fun (x, y, z) => !![x, y, z; algebraMap F L a * σ z, σ x, σ y; algebraMap F L a * σ (σ y), algebraMap F L a * σ (σ z), σ (σ x)]
  map_add' := by simp [mul_add]
  map_smul' := by simp

include o

theorem twisted_mul (x y z u v w : L) : twisted σ a (x, y, z) * twisted σ a (u, v, w) = twisted σ a (x * u + algebraMap F L a * (y * σ w + z * σ (σ v)),
    x * v + y * σ u + algebraMap F L a * z * σ (σ w), x * w + y * σ v + z * σ (σ u)) := by
  simp [twisted, o]; and_intros <;> ring

def cyclic : Subalgebra F (Matrix (Fin 3) (Fin 3) L) := (twisted σ a).range.toSubalgebra ⟨(1, 0, 0), by simp [twisted, Matrix.one_fin_three]⟩ <| by
  rintro _ _ ⟨_, rfl⟩ ⟨_, rfl⟩; exact ⟨_, (twisted_mul σ a o ..).symm⟩

theorem det_twisted (n : ∀ x, x * σ x * σ (σ x) ≠ algebraMap F L a) {u} (h : (twisted σ a u).det = 0) : u = 0 := by
  have l {x y} (h : (twisted σ a (x, y, 0)).det = 0) : x = 0 ∧ y = 0 := by
    simp [twisted, Matrix.det_fin_three] at h
    obtain rfl | z := eq_or_ne y 0
    · simpa using h
    refine (n (-x / y) ?_).elim
    simp only [map_div₀, map_neg, div_mul_div_comm]; rw [div_eq_iff (by simpa)]; linear_combination -h
  obtain ⟨x, y, z⟩ := u
  obtain rfl | e := eq_or_ne z 0
  · simpa using l h
  have : (twisted σ a (x / z, y / z, 1)).det = 0 := by
    have := Matrix.det_mul (twisted σ a (z⁻¹, 0, 0)) (twisted σ a (x, y, z))
    rw [twisted_mul σ a o, h] at this; simpa [e, div_eq_inv_mul] using this
  generalize x / z = x, y / z = y at this
  have h := Matrix.det_mul (twisted σ a (-σ y, 1, 0)) (twisted σ a (x, y, 1))
  rw [twisted_mul σ a o, this] at h
  obtain ⟨p, q⟩ := l (by simpa using h)
  replace q := congr(σ (σ $q))
  simp [o] at q
  exact (n y (by linear_combination -p - σ y * q)).elim

theorem exists_cyclic (d : finrank F L = 3) {θ} (m : σ θ ≠ θ) (n : ∀ x, x * σ x * σ (σ x) ≠ algebraMap F L a) :
    ∃ (D : Type) (_ : DivisionRing D) (_ : Algebra F D), Algebra.IsCentral F D ∧ finrank F D = 9 ∧ Nonempty (D →ₐ[F] Matrix (Fin 3) (Fin 3) L) := by
  have : FiniteDimensional F L := finite_of_finrank_eq_succ d
  have : NoZeroDivisors (cyclic σ a o) := ⟨by
    rintro ⟨_, u, rfl⟩ ⟨_, v, rfl⟩ h
    have : (twisted σ a u).det = 0 ∨ (twisted σ a v).det = 0 := by simpa using congr(($h).1.det)
    obtain h | h := this <;> simp [det_twisted σ a o n h, Subtype.ext_iff]⟩
  have := NoZeroDivisors.to_isDomain (cyclic σ a o)
  refine ⟨cyclic σ a o, divisionRingOfFiniteDimensional F _, (cyclic σ a o).algebra, ⟨?_⟩, ?_, ⟨(cyclic σ a o).val⟩⟩
  · rintro ⟨_, ⟨x, y, z⟩, rfl⟩ h
    have c u : twisted σ a u * twisted σ a (x, y, z) = twisted σ a (x, y, z) * twisted σ a u := congr($(Subalgebra.mem_center_iff.1 h ⟨_, u, rfl⟩).1)
    obtain rfl : y = 0 := by simpa [twisted, mul_comm θ, m.symm] using congr($(c (θ, 0, 0)) 0 1)
    obtain rfl : z = 0 := by
      simpa [twisted, mul_comm θ, show θ ≠ σ (σ θ) from fun e => m (by simpa [o] using congr(σ $e))] using congr($(c (θ, 0, 0)) 0 2)
    have f : x ∈ σ.equalizer (.id F L) := by simpa [twisted] using congr($(c (0, 1, 0)) 0 1)
    rw [((Subalgebra.isSimpleOrder_of_finrank_prime F L (d ▸ Nat.prime_three)).eq_bot_or_eq_top (σ.equalizer (.id F L))).resolve_right
      fun e => m (Algebra.eq_top_iff.1 e θ)] at f
    obtain ⟨r, rfl⟩ := f
    exact ⟨r, Subtype.ext (show algebraMap F _ r = _ by ext i j; fin_cases i <;> fin_cases j <;> simp [twisted, Matrix.algebraMap_matrix_apply])⟩
  · refine (LinearMap.finrank_range_of_inj (f := twisted σ a) fun u v h => congr(($h 0 0, $h 0 1, $h 0 2))).trans (by simp [d])

end

variable {F : Type} [Field F] {t : F}

def shanksCubic {R : Type} [CommRing R] (t x : R) : R := x ^ 3 - t * x ^ 2 - (t + 3) * x - 1

def normForm {R : Type} [CommRing R] (t x y z : R) : R :=
  !![x, y, z; z, x + (t + 3) * z, y + t * z; y + t * z, z + (t + 3) * (y + t * z), x + (t + 3) * z + t * (y + t * z)].det

theorem map_normForm {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (t x y z : R) : f (normForm t x y z) = normForm (f t) (f x) (f y) (f z) := by
  simp [normForm, Matrix.det_fin_three, map_ofNat]

theorem exists_field (h : ∀ x, shanksCubic t x ≠ 0) : (∀ x : Fin 3 → F, normForm t (x 0) (x 1) (x 2) = 0 → x = 0) ∧
    ∃ (L : Type) (_ : Field L) (_ : Algebra F L) (σ : L →ₐ[F] L), (∀ x, σ (σ (σ x)) = x) ∧ finrank F L = 3 ∧ (∃ θ, σ θ ≠ θ) ∧
      (∀ u, ∃ x : Fin 3 → F, u * σ u * σ (σ u) = algebraMap F L (normForm t (x 0) (x 1) (x 2))) ∧
      ∀ (K : Type) [Field K] [Algebra F K] (x : K), shanksCubic (algebraMap F K t) x = 0 → Nonempty (L →ₐ[F] K) := by
  obtain ⟨f, d, e⟩ : ∃ f : F[X], f.natDegree = 3 ∧ ∀ (K : Type) [CommRing K] [Algebra F K] (x : K), aeval x f = shanksCubic (algebraMap F K t) x :=
    ⟨shanksCubic (C t) X, by unfold shanksCubic; compute_degree!, by simp [shanksCubic, map_ofNat]⟩
  have i := Fact.mk (irreducible_of_degree_le_three_of_not_isRoot (p := f) (by simp [d]) fun x z => h x ((e F x).symm.trans z))
  let B := AdjoinRoot.powerBasis i.1.ne_zero
  let θ := AdjoinRoot.root f
  have r : shanksCubic (algebraMap F _ t) θ = 0 := by rw [← e]; simp [θ]
  unfold shanksCubic at r
  obtain ⟨σ, s⟩ : ∃ σ : AdjoinRoot f →ₐ[F] AdjoinRoot f, σ θ = θ ^ 2 - (algebraMap F _ t + 1) * θ - 2 :=
    ⟨AdjoinRoot.liftAlgHom f (Algebra.ofId ..) (θ ^ 2 - (algebraMap F _ t + 1) * θ - 2) ((e ..).trans (by unfold shanksCubic; grind only)), by simp [θ]⟩
  have s' : σ (σ θ) = algebraMap F _ t - θ - σ θ := by simp only [s, map_sub, map_mul, map_pow, map_add, σ.commutes, map_one, map_ofNat]; grind only
  obtain ⟨b, E⟩ : ∃ b : (Fin 3 → F) ≃ₗ[F] AdjoinRoot f, ∀ x, b x = algebraMap F _ (x 0) + algebraMap F _ (x 1) * θ + algebraMap F _ (x 2) * θ ^ 2 :=
    ⟨(B.basis.reindex (finCongr d)).equivFun.symm, fun x => by
      simp only [Basis.equivFun_symm_apply, Basis.reindex_apply, B.basis_eq_pow]
      show ∑ i : Fin 3, x i • θ ^ i.1 = _
      simp [Fin.sum_univ_three, Algebra.smul_def]⟩
  have n x : b x * σ (b x) * σ (σ (b x)) = algebraMap F _ (normForm t (x 0) (x 1) (x 2)) := by
    simp only [E, map_add, map_mul, map_pow, σ.commutes, s', map_normForm]
    simp [normForm, Matrix.det_fin_three, s, -AdjoinRoot.algebraMap_eq]; clear s s' E e; grind only
  refine ⟨fun x z => by simpa [z] using n x, AdjoinRoot f, inferInstance, inferInstance, σ, fun x => ?_, B.finrank.trans d, ⟨θ, fun z => ?_⟩,
    b.surjective.forall.2 fun x => ⟨x, n x⟩, fun K _ _ x z => ⟨AdjoinRoot.liftAlgHom f (Algebra.ofId ..) x ((e ..).trans z)⟩⟩
  · exact congr($(AdjoinRoot.algHom_ext (g₁ := σ.comp (σ.comp σ)) (g₂ := .id ..) (show σ (σ (σ θ)) = θ by
      simp only [s', map_sub, σ.commutes]; ring)) x)
  · simpa using b.map_eq_zero_iff.1 (show b ![-2, -t - 2, 1] = 0 by simp [E, map_ofNat, -AdjoinRoot.algebraMap_eq]; linear_combination z - s)

theorem shanks_mod_two : ∀ x : ZMod 2, shanksCubic (-1) x ≠ 0 := by
  unfold shanksCubic; decide

theorem normForm_mod_two : ∀ x y z : ZMod 2, normForm (-1) x y z = 0 → x = 0 ∧ y = 0 ∧ z = 0 := by
  simp only [normForm, Matrix.det_fin_three]; decide

theorem normForm_scale {R : Type} [CommRing R] (t c x y z : R) :
    normForm t (c * x) (c * y) (c * z) = c ^ 3 * normForm t x y z := by
  simp [normForm, Matrix.det_fin_three]; ring

theorem normForm_ne_int (k : ℕ) : 0 < k → ∀ x y z : ℤ, normForm (-1) x y z ≠ 2 * (k : ℤ) ^ 3 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk x y z h
  have h2 : normForm (-1) (x : ZMod 2) y z = 0 := by
    have := congrArg (Int.castRingHom (ZMod 2)) h
    rw [map_normForm] at this
    simp only [eq_intCast, Int.cast_neg, Int.cast_one, Int.cast_mul, Int.cast_ofNat] at this
    rw [this, show (2 : ZMod 2) = 0 from rfl, zero_mul]
  obtain ⟨hx, hy, hz⟩ := normForm_mod_two _ _ _ h2
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hx hy hz
  obtain ⟨x, rfl⟩ := hx
  obtain ⟨y, rfl⟩ := hy
  obtain ⟨z, rfl⟩ := hz
  push_cast at h
  rw [normForm_scale] at h
  have h3 : (k : ℤ) ^ 3 = 2 * (2 * normForm (-1) x y z) := by linarith
  obtain ⟨j, rfl⟩ : 2 ∣ k := Nat.prime_two.dvd_of_dvd_pow (n := 3)
    (Int.ofNat_dvd.1 (by push_cast; exact ⟨_, h3⟩))
  refine ih j (by omega) (by omega) x y z ?_
  push_cast at h
  linarith

theorem normForm_ne_two (x y z : ℚ) : normForm (-1) x y z ≠ 2 := by
  intro h
  let k := x.den * y.den * z.den
  have hk : 0 < k := by positivity
  refine normForm_ne_int k hk (x.num * y.den * z.den) (y.num * x.den * z.den)
    (z.num * x.den * y.den) (Int.cast_injective (α := ℚ) ?_)
  have := map_normForm (Int.castRingHom ℚ) (-1) (x.num * y.den * z.den) (y.num * x.den * z.den)
    (z.num * x.den * y.den)
  simp only [eq_intCast] at this
  rw [this]
  have e : ∀ q : ℚ, (q.num : ℚ) = q * q.den := fun q ↦ (Rat.mul_den_eq_num q).symm
  push_cast
  rw [show (x.num : ℚ) * y.den * z.den = k * x by rw [e]; simp only [k]; push_cast; ring,
    show (y.num : ℚ) * x.den * z.den = k * y by rw [e]; simp only [k]; push_cast; ring,
    show (z.num : ℚ) * x.den * y.den = k * z by rw [e]; simp only [k]; push_cast; ring,
    normForm_scale, h]
  ring

theorem shanks_ne_zero (x : ℚ) : shanksCubic (-1) x ≠ 0 := by
  intro h
  have hi : IsIntegral ℤ x := ⟨shanksCubic (C (-1)) X, by unfold shanksCubic; monicity!,
    by simpa [shanksCubic, map_ofNat] using h⟩
  obtain ⟨n, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi
  have hn : shanksCubic (-1) n = 0 := Int.cast_injective (α := ℚ) (by
    simp only [shanksCubic, algebraMap_int_eq, eq_intCast] at h
    simp only [shanksCubic]; push_cast; linear_combination h)
  have := congrArg (Int.castRingHom (ZMod 2)) hn
  simp only [shanksCubic, map_sub, map_mul, map_add, map_pow, map_neg, map_one, map_ofNat,
    map_zero] at this
  exact shanks_mod_two n this

end KernelCore.Ex.Example

namespace KernelCore.Ex

open Example in
/-- There is a central division algebra of degree 3 over `ℚ`. -/
theorem exists_cubic_division_algebra : ∃ (D : Type) (_ : DivisionRing D) (_ : Algebra ℚ D),
    Algebra.IsCentral ℚ D ∧ Module.finrank ℚ D = 9 := by
  obtain ⟨-, L, _, _, σ, o, d, ⟨θ, m⟩, n, -⟩ := exists_field shanks_ne_zero
  obtain ⟨D, _, _, c, d, -⟩ := exists_cyclic σ (2 : ℚ) o d m fun y h ↦ by
    obtain ⟨x, n⟩ := n y
    exact normForm_ne_two _ _ _ ((algebraMap ℚ L).injective (n.symm.trans h))
  exact ⟨D, _, _, c, d⟩

end KernelCore.Ex
end
end
