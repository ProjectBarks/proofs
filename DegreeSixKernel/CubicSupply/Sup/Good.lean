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
public import DegreeSixKernel.CubicSupply.Sup.Loc
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Good double cosets -/

set_option autoImplicit false
set_option linter.all false

namespace CubicSupply.Sup

open NumberField Finset Polynomial DegreeSixKernel KernelCore KernelCore.Ord CubicSupply.Ar

noncomputable section
variable {Z : Setup} (I : Invol Z)

/-- `Good_v`. -/
abbrev Gd (level : ℕ) (v : Place) : Set Z.Gamma := I.Good level v

variable {I}

theorem elt_mul (x y : Z.Gamma) : Z.elt (x * y) = Z.elt x * Z.elt y := rfl

theorem elt_one : Z.elt (1 : Z.Gamma) = 1 := rfl

theorem elt_mul_inv (x : Z.Gamma) : Z.elt x * Z.elt x⁻¹ = 1 := by
  rw [← elt_mul, mul_inv_cancel, elt_one]

theorem elt_inv_mul (x : Z.Gamma) : Z.elt x⁻¹ * Z.elt x = 1 := by
  rw [← elt_mul, inv_mul_cancel, elt_one]

theorem comm_inv {x : Z.Gamma} (h : Commute (Z.elt x) I.s) : Commute (Z.elt x⁻¹) I.s := by
  rw [elt_inv]; exact h.inv_left₀

theorem self_mem (g : Z.Gamma) : g ∈ I.dcoset g :=
  ⟨1, 1, Commute.one_left _, Commute.one_left _, by group⟩

theorem mem_trans {g g' h : Z.Gamma} (h1 : g' ∈ I.dcoset g) (h2 : h ∈ I.dcoset g') :
    h ∈ I.dcoset g := by
  obtain ⟨x, y, hx, hy, rfl⟩ := h1
  obtain ⟨x', y', hx', hy', rfl⟩ := h2
  exact ⟨x' * x, y * y', hx'.mul_left hx, hy.mul_left hy', by group⟩

theorem mem_symm {g h : Z.Gamma} (h1 : h ∈ I.dcoset g) : g ∈ I.dcoset h := by
  obtain ⟨x, y, hx, hy, rfl⟩ := h1
  exact ⟨x⁻¹, y⁻¹, comm_inv hx, comm_inv hy, by group⟩

theorem tOf_mul {x y : Z.Gamma} (hx : Commute (Z.elt x) I.s) (hy : Commute (Z.elt y) I.s)
    (g : Z.Gamma) : I.tOf (x * g * y : Z.Gamma) = Z.elt x * I.tOf g * Z.elt x⁻¹ := by
  change Z.elt x * Z.elt g * Z.elt y * I.s * Z.elt (x * g * y)⁻¹ * I.s⁻¹ =
    Z.elt x * (Z.elt g * I.s * Z.elt g⁻¹ * I.s⁻¹) * Z.elt x⁻¹
  rw [mul_inv_rev, mul_inv_rev, elt_mul, elt_mul]
  calc _ = Z.elt x * Z.elt g * (Z.elt y * I.s) * Z.elt y⁻¹ * Z.elt g⁻¹ * (Z.elt x⁻¹ * I.s⁻¹) := by
        simp only [mul_assoc]
    _ = Z.elt x * Z.elt g * I.s * (Z.elt y * Z.elt y⁻¹) * Z.elt g⁻¹ * (I.s⁻¹ * Z.elt x⁻¹) := by
        rw [hy.eq, ((comm_inv hx).inv_right₀).eq]; simp only [mul_assoc]
    _ = _ := by rw [elt_mul_inv]; simp only [mul_assoc, mul_one]

/-- Conjugation by `x`. -/
def cjA (x : Z.Gamma) : Z.D →ₐ[ℚ] Z.D where
  toFun z := Z.elt x * z * Z.elt x⁻¹
  map_one' := by rw [mul_one, elt_mul_inv]
  map_mul' a b := by
    rw [show Z.elt x * a * Z.elt x⁻¹ * (Z.elt x * b * Z.elt x⁻¹) =
      Z.elt x * a * (Z.elt x⁻¹ * Z.elt x) * b * Z.elt x⁻¹ by simp only [mul_assoc],
      elt_inv_mul, mul_one]
    simp only [mul_assoc]
  map_zero' := by rw [mul_zero, zero_mul]
  map_add' a b := by rw [mul_add, add_mul]
  commutes' q := by rw [← Algebra.commutes, mul_assoc, elt_mul_inv, mul_one]

theorem cjA_apply (x : Z.Gamma) (z : Z.D) : cjA x z = Z.elt x * z * Z.elt x⁻¹ := rfl

theorem cjA_s {x : Z.Gamma} (hx : Commute (Z.elt x) I.s) : cjA x I.s = I.s := by
  rw [cjA_apply, hx.eq, mul_assoc, elt_mul_inv, mul_one]

theorem elt_conj (x t : Z.Gamma) : Z.elt (x * t * x⁻¹) = cjA x (Z.elt t) := rfl

variable {L : Type} [Field L] [NumberField L] {ψ : L →ₐ[ℚ] Z.D} {w : 𝓞 L}

theorem Cfg.conj {t : Z.D} (C : Cfg I ψ w t) {x : Z.Gamma} (hx : Commute (Z.elt x) I.s) :
    Cfg I ((cjA x).comp ψ) w (cjA x t) := by
  refine ⟨(_root_.map_ne_zero _).2 C.ne, ?_, ?_, ?_, C.ct.map (cjA x)⟩
  · rw [← map_inv₀, ← map_add, C.rel]; rfl
  · conv_lhs => rw [← cjA_s hx]
    rw [← map_mul, ← map_mul, C.sw, cjA_s hx]
  · rw [← cjA_s hx]; exact C.cs.map (cjA x)

/-- The whole double coset of an element over a detected cubic is good. -/
theorem dcoset_sub {f : Cub} (F : Cf f L w) {level : ℕ} (hl : level ≠ 0) {v : Place}
    (hv : TestPrime v.prime) (hg : Generic v.prime f) (hn : ¬ v.prime ∣ idx w)
    {ε : (𝓞 L)ˣ} (hε : NormOne ε) (hns : NonSqAt v.prime ε) {g t e : Z.Gamma}
    (ho : I.Over ψ w g) (hd : I.Deep level g t) (he : Z.elt e = ψ ((ε : 𝓞 L) : L)) :
    I.dcoset g ⊆ Gd I level v := by
  intro h hh
  obtain ⟨x, y, hx, hy, rfl⟩ := id hh
  obtain ⟨ht, hg0, ht0⟩ := hd
  have C := (cfg_of ho).conj hx
  rw [← ht] at C
  have he' : Z.elt (x * e * x⁻¹) = (cjA x).comp ψ ((ε : 𝓞 L) : L) := by
    rw [elt_conj, he]; rfl
  refine ⟨x * t * x⁻¹, x * e * x⁻¹, ?_, ⟨g, hh, hg0⟩, ?_, ?_, ?_,
    exists_goodAt hv hg F hn (t := x * t * x⁻¹) C hε hns he'⟩
  · rw [tOf_mul hx hy, elt_conj, ht]; rfl
  · rw [← mem_congSub hl] at ht0 ⊢
    exact (congSub_normal level).conj_mem t ht0 x
  · apply elt_inj
    have : Commute (Z.elt (x * e * x⁻¹)) (Z.elt (x * t * x⁻¹)) := by
      rw [he']; exact F.comm _ C.ct _
    exact this
  · rw [he']; exact F.comm _ C.cs _

theorem minpoly_cjA (x : Z.Gamma) (t : Z.D) : minpoly ℚ (cjA x t) = minpoly ℚ t :=
  minpoly.algHom_eq (cjA x) (cjA x).toRingHom.injective t

theorem minpoly_tOf {g h : Z.Gamma} (h1 : h ∈ I.dcoset g) :
    minpoly ℚ (I.hOf h - 1) = minpoly ℚ (I.hOf g - 1) := by
  obtain ⟨x, y, hx, hy, rfl⟩ := h1
  rw [← minpoly_cjA x (I.hOf g - 1)]
  congr 1
  rw [Invol.hOf, Invol.hOf, tOf_mul hx hy, ← cjA_apply, map_sub, map_smul, map_add, map_add,
    map_inv₀, map_ofNat, map_one]

theorem minpoly_hOf {f : Cub} (F : Cf f L w) {g : Z.Gamma} (ho : I.Over ψ w g) :
    minpoly ℚ (I.hOf g - 1) = pol (-f.a) f.b (-f.c) := by
  rw [ho.1, map_add, map_one, add_sub_cancel_left,
    minpoly.algHom_eq ψ ψ.toRingHom.injective, minpoly_eq F.nr F.rtL]

theorem pol_coeff (a b c : ℚ) : (cubicP a b c).coeff 2 = a ∧ (cubicP a b c).coeff 1 = b ∧
    (cubicP a b c).coeff 0 = c := by
  simp [cubicP, coeff_X, coeff_C]

/-- `h(g)` determines the cubic. -/
theorem cub_eq {f f' : Cub} {L' : Type} [Field L'] [NumberField L'] {w' : 𝓞 L'}
    {ψ' : L' →ₐ[ℚ] Z.D} (F : Cf f L w) (F' : Cf f' L' w') {g g' h : Z.Gamma}
    (ho : I.Over ψ w g) (ho' : I.Over ψ' w' g') (h1 : h ∈ I.dcoset g) (h2 : h ∈ I.dcoset g') :
    f = f' := by
  have e := (minpoly_tOf h1).symm.trans (minpoly_tOf h2)
  rw [minpoly_hOf F ho, minpoly_hOf F' ho', pol, pol] at e
  obtain ⟨a1, b1, c1⟩ := pol_coeff ((-f.a : ℤ) : ℚ) f.b ((-f.c : ℤ) : ℚ)
  obtain ⟨a2, b2, c2⟩ := pol_coeff ((-f'.a : ℤ) : ℚ) f'.b ((-f'.c : ℤ) : ℚ)
  rw [e, a2] at a1
  rw [e, b2] at b1
  rw [e, c2] at c1
  have a3 := neg_injective (Int.cast_injective a1)
  have b3 := Int.cast_injective b1
  have c3 := neg_injective (Int.cast_injective c1)
  exact Cub.ext a3.symm b3.symm c3.symm

end

end CubicSupply.Sup
end
