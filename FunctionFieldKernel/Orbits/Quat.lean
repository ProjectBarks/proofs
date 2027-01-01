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

public import FunctionFieldKernel.Orbits.Core
public import FunctionFieldKernel.Algebra.Order

/-!
# Bridge to quaternion algebras: orders, centralizers and conjugate embeddings
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace OrbitCount

open KernelCore

open KernelCore.Algebra

variable {K : Type} [Field K] [FFld K] {a b : K}

theorem osm (r : OInt K) (x : Quat a b) : r • x = sc (Quat a b) r * x := by
  rw [sc, ← _root_.Algebra.smul_def, algebraMap_smul]

theorem aniso_a (hD : Aniso a b) : a ≠ 0 := by
  rintro rfl
  exact one_ne_zero (congrArg (·.imI) (hD ⟨0, 1, 0, 0⟩ (by simp [nrd])))

theorem aniso_b (hD : Aniso a b) : b ≠ 0 := by
  rintro rfl
  exact one_ne_zero (congrArg (·.imJ) (hD ⟨0, 0, 1, 0⟩ (by simp [nrd])))

theorem isUnit_of_ne (hD : Aniso a b) {x : Quat a b} (hx : x ≠ 0) : IsUnit x :=
  isUnit_iff_nrd.2 fun h => hx (hD x h)

theorem toAlgOrder {O : Submodule (OInt K) (Quat a b)} (hO : KernelCore.IsOrder O) :
    Algebra.IsOrder O :=
  ⟨⟨hO.fg, full_of_span hO.span⟩, hO.one_mem, fun x y hx hy => hO.mul_mem x hx y hy⟩

theorem ofAlgOrder {O : Submodule (OInt K) (Quat a b)} (hO : Algebra.IsOrder O) :
    KernelCore.IsOrder O :=
  ⟨hO.fg, hO.one_mem, fun _ hx _ hy => hO.mul_mem hx hy, hO.span_eq_top⟩

theorem toAlgMax {O : Submodule (OInt K) (Quat a b)} (hO : KernelCore.IsMaxOrder O) :
    Algebra.IsMaxOrder O :=
  ⟨toAlgOrder hO.1, fun _ hM hle => hO.2 (ofAlgOrder hM) hle⟩

section Mk

variable [RatF K]

/-- Coordinates of a free module over `O_K`. -/
noncomputable def coordsO {M : Type} [AddCommGroup M] [Module (OInt K) M] {n : ℕ}
    (B : Module.Basis (Fin n) (OInt K) M) : (Fin n → Polynomial (Fq K)) ≃+ M :=
  (AddEquiv.piCongrRight fun _ => (RatF.poly (k := K)).toAddEquiv).trans
    B.equivFun.symm.toAddEquiv

theorem coordsO_smul {M : Type} [AddCommGroup M] [Module (OInt K) M] {n : ℕ}
    (B : Module.Basis (Fin n) (OInt K) M) (r : Polynomial (Fq K)) (x : Fin n → Polynomial (Fq K)) :
    coordsO B (r • x) = (ofPoly r : OInt K) • coordsO B x := by
  change B.equivFun.symm (fun i => RatF.poly (k := K) (r * x i)) =
    _ • B.equivFun.symm (fun i => RatF.poly (k := K) (x i))
  rw [← map_smul]; congr 1; exact funext fun i => map_mul (RatF.poly (k := K)) r (x i)

/-- The scalars `F[T] → (a, b)`. -/
noncomputable def sig : Polynomial (Fq K) →+* Quat a b :=
  (algebraMap K (Quat a b)).comp ((algebraMap (OInt K) K).comp (RatF.poly (k := K)).toRingHom)

theorem torsionFree_O (O : Submodule (OInt K) (Quat a b)) : Module.IsTorsionFree (OInt K) O := by
  refine ⟨fun n hn x y h => Subtype.ext ?_⟩
  have hn' : (n : K) ≠ 0 := OInt.coe_ne_zero_iff.2 hn.ne_zero
  have h' : n • (x : Quat a b) = n • (y : Quat a b) := congrArg Subtype.val h
  rw [← algebraMap_smul K n (x : Quat a b), ← algebraMap_smul K n (y : Quat a b)] at h'
  exact smul_right_injective _ hn' h'

/-- An order with a given basis. -/
noncomputable def ordOf (hD : Aniso a b) {O : Submodule (OInt K) (Quat a b)}
    (hO : KernelCore.IsOrder O) {n : ℕ} (hn : 0 < n) (B : Module.Basis (Fin n) (OInt K) O) :
    Ord (Fq K) (Quat a b) where
  O := O.toAddSubgroup
  one_mem := hO.one_mem
  mul_mem := hO.mul_mem
  isUnit _ := isUnit_of_ne hD
  n := n
  n_pos := hn
  e := coordsO (M := O) B
  σ := sig
  σ_comm r z := sc_comm (ofPoly r : OInt K) z
  e_smul r x := (congrArg Subtype.val (coordsO_smul (M := O) B r x)).trans (osm (ofPoly r) _)

/-- An order of a quaternion division algebra, with polynomial coordinates. -/
noncomputable def mkOrd (hD : Aniso a b) {O : Submodule (OInt K) (Quat a b)}
    (hO : KernelCore.IsOrder O) : Ord (Fq K) (Quat a b) :=
  have : Module.Finite (OInt K) O := Module.Finite.iff_fg.2 hO.fg
  have := torsionFree_O O
  have : Nontrivial O := ⟨⟨⟨1, hO.one_mem⟩, 0, fun h => one_ne_zero (congrArg Subtype.val h)⟩⟩
  ordOf hD hO Module.finrank_pos (Module.finBasis (OInt K) O)

theorem scal_mkOrd (hD : Aniso a b) {O : Submodule (OInt K) (Quat a b)}
    (hO : KernelCore.IsOrder O) : Scal K (mkOrd hD hO) := fun r =>
  congrArg (sc (Quat a b)) (ofPoly_toPoly r)

end Mk

theorem sc_mem {O : Submodule (OInt K) (Quat a b)} (hO : KernelCore.IsOrder O) (r : OInt K) :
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
  have h2 : (2 : K) * nrd u ≠ 0 := mul_ne_zero (KernelCore.two_ne_zero' K) hn
  have e3 : w = t • u := by
    rw [show t = (2 * nrd u)⁻¹ * -trd (w * u) from div_eq_inv_mul _ _, mul_smul, ← e,
      inv_smul_smul₀ h2]
  refine ⟨y.re - t * x.re, t, ?_⟩
  simp only [u, w, smul_sub, sc_smul, sub_eq_iff_eq_add] at e3
  conv_lhs => rw [e3]
  rw [← Algebra.sc_one (a := a) (b := b), sc_smul, mul_one, sc_sub]; abel

variable {L : Type} [Field L] [FFld L] [_root_.Algebra K L]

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
    rw [AlgHom.commutes, cj, ← _root_.Algebra.commutes, mul_assoc, Units.inv_mul, mul_one]

theorem cjHom_apply (ψ : L →ₐ[K] Quat a b) (g : (Quat a b)ˣ) (x : L) :
    cjHom ψ g x = cj g (ψ x) := rfl

/-- A unit of the algebra from an element of `SL₁`. -/
def toU (γ : SL1 a b) : (Quat a b)ˣ :=
  ⟨γ.val, star γ.val, by rw [mul_star_self, γ.norm_eq, Algebra.sc_one],
    by rw [star_mul_self, γ.norm_eq, map_one]⟩

end OrbitCount
