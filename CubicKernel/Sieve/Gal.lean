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
public import CubicKernel.Sieve.Crit

@[expose] public section

/-! # The fields of the family are not Galois -/

set_option linter.all false

namespace CubicKernel.Arith.Sv

open NumberField Module Finset Filter CubicKernel.Core

noncomputable section

/-- The product of two elements in coordinates. -/
def m0 {R : Type*} [CommRing R] (a b c i j k x y z : R) : R :=
  i * x - c * (j * z + k * y) + a * c * k * z
def m1 {R : Type*} [CommRing R] (a b c i j k x y z : R) : R :=
  i * y + j * x - b * (j * z + k * y) - c * k * z + a * b * k * z
def m2 {R : Type*} [CommRing R] (a b c i j k x y z : R) : R :=
  i * z + j * y + k * x - a * (j * z + k * y) - b * k * z + a ^ 2 * k * z

theorem el_mul {R : Type*} [CommRing R] {a b c t : R} (ht : cub a b c t = 0) (i j k x y z : R) :
    el t i j k * el t x y z = el t (m0 a b c i j k x y z) (m1 a b c i j k x y z)
      (m2 a b c i j k x y z) := by
  unfold el m0 m1 m2; unfold cub at ht
  linear_combination (j * z + k * y + k * z * (t - a)) * ht

variable {L : Type} [Field L] [NumberField L]

/-- Reduction of `O_L = ℤ[u]` at a root modulo `q`. -/
theorem exists_red {a b c : ℤ} {u : 𝓞 L} (hno : NoRoot a b c) (hu : cub (a : 𝓞 L) b c u = 0)
    (hm : Maximal u) {q : ℕ} {r : ZMod q} (hr : cub (a : ZMod q) b c r = 0) :
    ∃ ρ : 𝓞 L →+* ZMod q, ρ u = r := by
  choose I J K hIJK using hm
  let f : 𝓞 L → ZMod q := fun y => el r (I y) (J y) (K y)
  have hf : ∀ i j k : ℤ, f (z3 u i j k) = el r i j k := fun i j k => by
    obtain ⟨h1, h2, h3⟩ := el_inj' hno hu (hIJK (z3 u i j k)).symm
    simp only [f, h1, h2, h3]
  have ext : ∀ P : 𝓞 L → Prop, (∀ i j k, P (z3 u i j k)) → ∀ y, P y := fun P h y =>
    hIJK y ▸ h _ _ _
  refine ⟨{ toFun := f, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }, ?_⟩
  · rw [show (1 : 𝓞 L) = z3 u 1 0 0 by simp [z3, el], hf]; simp [el]
  · refine ext _ fun i j k => ext _ fun x y z => ?_
    rw [show z3 u i j k * z3 u x y z = z3 u (m0 a b c i j k x y z) (m1 a b c i j k x y z)
      (m2 a b c i j k x y z) by rw [z3, z3, el_mul hu]; simp [z3, m0, m1, m2], hf, hf, hf,
      el_mul hr]
    simp [m0, m1, m2]
  · rw [show (0 : 𝓞 L) = z3 u 0 0 0 by simp [z3, el], hf]; simp [el]
  · refine ext _ fun i j k => ext _ fun x y z => ?_
    rw [show z3 u i j k + z3 u x y z = z3 u (i + x) (j + y) (k + z) by
      unfold z3 el; push_cast; ring, hf, hf, hf]
    unfold el; push_cast; ring
  · change f u = r
    conv_lhs => rw [show u = z3 u 0 1 0 by simp [z3, el]]
    rw [hf]; simp [el]

/-- If `g` has exactly one root and nonzero discriminant modulo `q`, then `L` is not Galois. -/
theorem not_galois (h3 : finrank ℚ L = 3) {a b c : ℤ} {u : 𝓞 L} (hno : NoRoot a b c)
    (hu : cub (a : 𝓞 L) b c u = 0) (hm : Maximal u) {q : ℕ} (hq : q.Prime)
    (hroot : ∃! z : ZMod q, cub (a : ZMod q) b c z = 0) (hd : dsc (a : ZMod q) b c ≠ 0) :
    ¬ IsGalois ℚ L := by
  intro hG
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨r, hr, huniq⟩ := hroot
  obtain ⟨ρ, -⟩ := exists_red hno hu hm hr
  let e : Fin 3 ≃ (L ≃ₐ[ℚ] L) := Fintype.equivOfCardEq (by
    rw [Fintype.card_eq_nat_card (α := L ≃ₐ[ℚ] L), IsGalois.card_aut_eq_finrank, h3]; rfl)
  let w : Fin 3 → 𝓞 L := fun i => RingOfIntegers.mapRingHom (e i).toRingEquiv.toRingHom u
  have hw : ∀ i, (w i : L) = e i u := fun i => rfl
  have hne : ∀ i j, i ≠ j → (w i : L) ≠ w j := fun i j hij h => hij (e.injective
    (AlgEquiv.coe_toAlgHom_injective (AlgHom.toRingHom_injective
      (hom_ext h3 hno (cub_coe hu) (φ := (e i).toAlgHom.toRingHom)
        (ψ := (e j).toAlgHom.toRingHom) h))))
  have hrt : ∀ i, cub (a : 𝓞 L) b c (w i) = 0 := fun i => map_cub_int _ hu
  obtain ⟨ha, hb, hc⟩ := vieta3 (hne 0 1 (by decide)) (hne 0 2 (by decide))
    (hne 1 2 (by decide)) (cub_coe (hrt 0)) (cub_coe (hrt 1)) (cub_coe (hrt 2))
  have key : ((dsc a b c : ℤ) : 𝓞 L) = ((w 0 - w 1) * (w 0 - w 2) * (w 1 - w 2)) ^ 2 := by
    apply RingOfIntegers.coe_injective
    rw [map_intCast, map_pow, map_mul, map_mul, map_sub, map_sub, map_sub, cast_dsc, ha, hb, hc,
      dsc_roots]
  have hρ : ∀ i, ρ (w i) = r := fun i => huniq _ (map_cub_int ρ (hrt i))
  have := congrArg ρ key
  rw [map_intCast, cast_dsc] at this
  simp only [map_pow, map_mul, map_sub, hρ] at this
  exact hd (by simpa using this)

end

end CubicKernel.Arith.Sv
