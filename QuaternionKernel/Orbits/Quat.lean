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

public import QuaternionKernel.Orbits.Core
public import QuaternionKernel.Algebra.Order

/-!
# Bridge to quaternion algebras: orders, centralizers and conjugate embeddings
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace QuaternionKernel.Orbits

open NumberField QuaternionKernel.Algebra

variable {K : Type} [Field K] [NumberField K] {a b : K}

theorem osm (r : 𝓞 K) (x : Quat a b) : r • x = sc (Quat a b) r * x := by
  rw [sc, ← Algebra.smul_def, algebraMap_smul]

theorem aniso_a (hD : Aniso a b) : a ≠ 0 := by
  rintro rfl
  exact one_ne_zero (congrArg (·.imI) (hD ⟨0, 1, 0, 0⟩ (by simp [nrd])))

theorem aniso_b (hD : Aniso a b) : b ≠ 0 := by
  rintro rfl
  exact one_ne_zero (congrArg (·.imJ) (hD ⟨0, 0, 1, 0⟩ (by simp [nrd])))

theorem isUnit_of_ne (hD : Aniso a b) {x : Quat a b} (hx : x ≠ 0) : IsUnit x :=
  isUnit_iff_nrd.2 fun h => hx (hD x h)

theorem toAlgOrder {O : Submodule (𝓞 K) (Quat a b)} (hO : QuaternionKernel.IsOrder O) :
    Algebra.IsOrder O :=
  ⟨⟨hO.fg, full_of_span hO.span⟩, hO.one_mem, fun x y hx hy => hO.mul_mem x hx y hy⟩

theorem ofAlgOrder {O : Submodule (𝓞 K) (Quat a b)} (hO : Algebra.IsOrder O) :
    QuaternionKernel.IsOrder O :=
  ⟨hO.fg, hO.one_mem, fun _ hx _ hy => hO.mul_mem hx hy, hO.span_eq_top⟩

theorem toAlgMax {O : Submodule (𝓞 K) (Quat a b)} (hO : QuaternionKernel.IsMaxOrder O) :
    Algebra.IsMaxOrder O :=
  ⟨toAlgOrder hO.1, fun _ hM hle => hO.2 (ofAlgOrder hM) hle⟩

/-- An order of a quaternion division algebra, with integer coordinates. -/
noncomputable def mkOrd (hD : Aniso a b) {O : Submodule (𝓞 K) (Quat a b)}
    (hO : QuaternionKernel.IsOrder O) : Ord (Quat a b) :=
  have : Module.Finite (𝓞 K) O := Module.Finite.iff_fg.2 hO.fg
  have : Module.Finite ℤ O := Module.Finite.trans (𝓞 K) O
  have : Module.IsTorsionFree ℤ (Quat a b) := by
    refine ⟨fun n hn x y h => ?_⟩
    have hn' : (n : K) ≠ 0 := by exact_mod_cast hn.ne_zero
    simp only at h
    rw [← Int.cast_smul_eq_zsmul K, ← Int.cast_smul_eq_zsmul K] at h
    exact smul_right_injective _ hn' h
  have : Module.IsTorsionFree ℤ O :=
    Function.Injective.moduleIsTorsionFree (Subtype.val : O → Quat a b) Subtype.val_injective
      fun _ _ => rfl
  have : Nontrivial O := ⟨⟨⟨1, hO.one_mem⟩, 0, fun h => one_ne_zero (congrArg Subtype.val h)⟩⟩
  { O := O.toAddSubgroup
    one_mem := hO.one_mem
    mul_mem := hO.mul_mem
    isUnit := fun _ => isUnit_of_ne hD
    n := Module.finrank ℤ O
    n_pos := Module.finrank_pos
    e := (Module.finBasis ℤ O).equivFun.symm.toAddEquiv }

theorem sc_mem {O : Submodule (𝓞 K) (Quat a b)} (hO : QuaternionKernel.IsOrder O) (r : 𝓞 K) :
    sc (Quat a b) r ∈ O := by
  rw [← mul_one (sc _ r), ← osm]; exact O.smul_mem r hO.one_mem

/-- The centralizer of a noncentral element is its `K`-span with `1`. -/
theorem centralizer (hD : Aniso a b) {x y : Quat a b}
    (hx : x ∉ Set.range (algebraMap K (Quat a b))) (hxy : y * x = x * y) :
    ∃ s t : K, y = s • (1 : Quat a b) + t • x := by
  let u : Quat a b := x - Algebra.sc x.re
  let w : Quat a b := y - Algebra.sc y.re
  have hu : u.re = 0 := by simp [u]
  have hw : w.re = 0 := by simp [w]
  have hn : nrd u ≠ 0 := fun h => hx ⟨x.re, (sub_eq_zero.1 (hD u h)).symm⟩
  have hc : w * u = u * w := by
    simp only [u, w, sub_mul, mul_sub, hxy, Algebra.sc_mul, mul_sc, sc_smul, mul_comm x.re]
    abel
  set t := -trd (w * u) / (2 * nrd u)
  have e : (2 * nrd u) • w = (-trd (w * u)) • u := by
    have e1 : (2 : K) • (w * u) = Algebra.sc (trd (w * u)) := by
      have : w * u + u * w = Algebra.sc (trd (w * u)) := by
        ext <;> simp [trd, hu, hw] <;> ring
      rw [two_smul]; nth_rw 2 [hc]; exact this
    have e2 : u * u = -Algebra.sc (nrd u) := by rw [sq_eq]; simp [trd, hu]
    have := congrArg (· * u) e1
    simp only [smul_mul_assoc, mul_assoc, e2, mul_neg, mul_sc, Algebra.sc_mul, smul_neg,
      smul_smul] at this
    rw [neg_smul, ← this, neg_neg]
  have h2 : (2 : K) * nrd u ≠ 0 := mul_ne_zero two_ne_zero hn
  have e3 : w = t • u := by
    rw [show t = (2 * nrd u)⁻¹ * -trd (w * u) from div_eq_inv_mul _ _, mul_smul, ← e,
      inv_smul_smul₀ h2]
  refine ⟨y.re - t * x.re, t, ?_⟩
  simp only [u, w, smul_sub, sc_smul, sub_eq_iff_eq_add] at e3
  conv_lhs => rw [e3]
  rw [← Algebra.sc_one (a := a) (b := b), sc_smul, mul_one, sc_sub]; abel

variable {L : Type} [Field L] [NumberField L] [Algebra K L]

theorem not_central (ψ : L →ₐ[K] Quat a b) {ω : L} (hω : ω ∉ Set.range (algebraMap K L)) :
    ψ ω ∉ Set.range (algebraMap K (Quat a b)) := by
  rintro ⟨s, hs⟩
  exact hω ⟨s, ψ.toRingHom.injective ((ψ.commutes s).trans hs)⟩

theorem centralizer_le (hD : Aniso a b) (ψ : L →ₐ[K] Quat a b) {ω : L}
    (hω : ω ∉ Set.range (algebraMap K L)) (c : Quat a b) (hc : c * ψ ω = ψ ω * c) :
    ∃ l, ψ l = c := by
  obtain ⟨s, t, rfl⟩ := centralizer hD (not_central ψ hω) hc
  exact ⟨s • (1 : L) + t • ω, by simp⟩

/-- The conjugate embedding `g⁻¹ ψ g`. -/
def cjHom (ψ : L →ₐ[K] Quat a b) (g : (Quat a b)ˣ) : L →ₐ[K] Quat a b where
  toFun x := cj g (ψ x)
  map_one' := by simp [cj]
  map_mul' x y := by simp [cj, mul_assoc]
  map_zero' := by simp [cj]
  map_add' x y := by simp [cj, mul_add, add_mul]
  commutes' r := by
    rw [AlgHom.commutes, cj, ← Algebra.commutes, mul_assoc, Units.inv_mul, mul_one]

theorem cjHom_apply (ψ : L →ₐ[K] Quat a b) (g : (Quat a b)ˣ) (x : L) :
    cjHom ψ g x = cj g (ψ x) := rfl

/-- A unit of the algebra from an element of `SL₁`. -/
def toU (γ : SL1 a b) : (Quat a b)ˣ :=
  ⟨γ.val, star γ.val, by rw [mul_star_self, γ.norm_eq, Algebra.sc_one],
    by rw [star_mul_self, γ.norm_eq, map_one]⟩

end QuaternionKernel.Orbits
