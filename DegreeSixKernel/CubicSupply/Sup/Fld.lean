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
public import DegreeSixKernel.CubicSupply.Ar.Tail
public import DegreeSixKernel.KernelCore.Ord.Level
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Norms in cubic subfields and the relations satisfied by `t(g)` -/

set_option autoImplicit false
set_option linter.all false

namespace CubicSupply.Sup

open NumberField Module Finset Polynomial DegreeSixKernel KernelCore KernelCore.Ord CubicSupply.Ar

noncomputable section
/-- The norm form of `i + j w + k w²`, where `w³ + a w² + b w + c = 0`. -/
def nf {R : Type*} [CommRing R] (a b c i j k : R) : R :=
  a^2 * i^2 * k - a * b * i * j * k - 2 * a * c * i * k^2 + a * c * j^2 * k - a * i^2 * j + b^2 * i * k^2 - b * c * j * k^2 - 2 * b * i^2 * k + b * i * j^2 + c^2 * k^3 + 3 * c * i * j * k - c * j^3 + i^3

theorem nf_roots {R : Type*} [CommRing R] (x y z i j k : R) :
    nf (-(x + y + z)) (x * y + x * z + y * z) (-(x * y * z)) i j k =
      el x i j k * el y i j k * el z i j k := by
  unfold nf el; ring

theorem map_nf {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a b c i j k : R) :
    φ (nf a b c i j k) = nf (φ a) (φ b) (φ c) (φ i) (φ j) (φ k) := by
  simp [nf, map_ofNat]

/-- A cubic field with a generator. -/
structure Cf (f : Cub) (L : Type) [Field L] [NumberField L] (w : 𝓞 L) : Prop where
  deg : finrank ℚ L = 3
  nr : NoRoot (-f.a) f.b (-f.c)
  rt : cub ((-f.a : ℤ) : 𝓞 L) f.b ((-f.c : ℤ) : 𝓞 L) w = 0

theorem cf_of {f : Cub} {L : Type} [Field L] [NumberField L] {w : 𝓞 L}
    (hi : Irreducible (f.poly ℚ)) (h : IsField L f w) : Cf f L w :=
  ⟨h.1, noRoot_of_irreducible (poly_eq_pol f ▸ hi), (aeval_poly f w).symm.trans h.2⟩

namespace Cf

variable {f : Cub} {L : Type} [Field L] [NumberField L] {w : 𝓞 L} (F : Cf f L w)
include F

theorem rtL : cub ((-f.a : ℤ) : L) f.b ((-f.c : ℤ) : L) (w : L) = 0 := cub_coe F.rt

theorem el_ex (y : L) : ∃ i j k : ℚ, y = el (w : L) (i : L) j k := exists_el F.deg F.nr F.rtL y

theorem norm_el (i j k : ℚ) : Algebra.norm ℚ (el (w : L) (i : L) j k) =
    nf ((-f.a : ℤ) : ℚ) f.b ((-f.c : ℤ) : ℚ) i j k := by
  let E := Emb.any F.deg
  apply (Rat.castHom ℂ).injective
  have h := E.nm_eq (el (w : L) (i : L) j k)
  rw [eq_ratCast, ← h, map_nf]
  simp only [eq_ratCast, Rat.cast_intCast]
  obtain ⟨ha, hb, hc⟩ := E.coeffs F.nr F.rtL
  rw [ha, hb, hc]
  unfold Emb.tr Emb.md Emb.nm
  rw [nf_roots]
  simp [el]

/-- Three distinct roots in any field compute the norm. -/
theorem norm_el' {K : Type} [Field K] [Algebra ℚ K] {x y z : K} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) (hx : cub ((-f.a : ℤ) : K) f.b ((-f.c : ℤ) : K) x = 0)
    (hy : cub ((-f.a : ℤ) : K) f.b ((-f.c : ℤ) : K) y = 0)
    (hz : cub ((-f.a : ℤ) : K) f.b ((-f.c : ℤ) : K) z = 0) (i j k : ℚ) :
    algebraMap ℚ K (Algebra.norm ℚ (el (w : L) (i : L) j k)) =
      el x (i : K) j k * el y (i : K) j k * el z (i : K) j k := by
  obtain ⟨ha, hb, hc⟩ := vieta3 hxy hxz hyz hx hy hz
  rw [F.norm_el, map_nf]
  simp only [map_intCast, eq_ratCast]
  rw [ha, hb, hc, nf_roots]

theorem norm_lin (p q : ℚ) : Algebra.norm ℚ ((p : L) - q * w) =
    p ^ 3 + ((-f.a : ℤ) : ℚ) * p ^ 2 * q + f.b * p * q ^ 2 + ((-f.c : ℤ) : ℚ) * q ^ 3 := by
  rw [show (p : L) - q * w = el (w : L) (p : L) ((-q : ℚ) : L) ((0 : ℚ) : L) by
    simp [el]; ring, F.norm_el, nf]; ring

/-- An element commuting with the image of `w` commutes with the image of `L`. -/
theorem comm {A : Type} [Ring A] [Algebra ℚ A] (ψ : L →ₐ[ℚ] A) {x : A}
    (h : Commute (ψ w) x) (y : L) : Commute (ψ y) x := by
  obtain ⟨i, j, k, rfl⟩ := F.el_ex y
  have hc : ∀ q : ℚ, Commute (ψ (q : L)) x := fun q => by
    rw [← eq_ratCast (algebraMap ℚ L), AlgHom.commutes]
    exact Algebra.commute_algebraMap_left q x
  simp only [el, map_add, map_mul, map_pow]
  exact ((hc i).add_left ((hc j).mul_left h)).add_left ((hc k).mul_left (h.pow_left 2))

/-- A multiple of any integer lies in `ℤ[w]`. -/
theorem ex_z3 (y : 𝓞 L) : ∃ i j k : ℤ, ((ord w).index : 𝓞 L) * y = z3 w i j k :=
  exists_z3 F.rt (by rw [← nsmul_eq_mul]; exact AddSubgroup.nsmul_index_mem _ y)

end Cf

/-! ## The algebra `D` -/

variable {Z : Setup} (I : Invol Z)

theorem elt_inj : Function.Injective (Z.elt) := fun _ _ e ↦
  Subtype.ext (Subtype.ext (Units.ext e))

theorem elt_inv (k : Z.Gamma) : Z.elt k⁻¹ = (Z.elt k)⁻¹ := by simp [Setup.elt]

theorem elt_ne (k : Z.Gamma) : Z.elt k ≠ 0 := Units.ne_zero _

/-- The reduced norm on a cubic subfield. -/
theorem nrd_emb {L : Type} [Field L] [NumberField L] (h3 : finrank ℚ L = 3)
    (ψ : L →ₐ[ℚ] Z.D) (z : L) : nrdQ (ψ z) ^ 6 = (Algebra.norm ℚ z ^ 2) ^ 6 := by
  let u : Module.End L (TauCeti.BaseChangeModule ψ) := algebraMap L _ z
  have hr : finrank L (TauCeti.BaseChangeModule ψ) = 12 := by
    have := TauCeti.BaseChangeModule.finrank_mul_finrank ψ
    rw [h3, Z.rank, Z.six] at this; omega
  have hu : LinearMap.det (LinearMap.mulRight ℚ (ψ z)) =
      LinearMap.det (u.restrictScalars ℚ) :=
    det_eq_of_conj (TauCeti.BaseChangeModule.of ψ) fun w ↦ by simp [u]
  have h12 : nrdQ (ψ z) ^ Z.n = LinearMap.det (u.restrictScalars ℚ) := by rw [← det_rmul, hu]
  rw [LinearMap.det_restrictScalars] at h12
  rw [← pow_mul, ← Z.six, h12]
  simp only [u, Algebra.algebraMap_eq_smul_one (A := Module.End L _), LinearMap.det_smul, hr,
    map_one, mul_one, map_pow]
  rw [Z.six]

theorem r_ne : ((I.r : ℤ) : Z.D) ≠ 0 := by
  rw [← map_intCast (algebraMap ℚ Z.D), _root_.map_ne_zero]; exact Int.cast_ne_zero.2 I.neg.ne

theorem s_ne : I.s ≠ 0 := fun h => r_ne I (by rw [← I.sq, h, zero_mul])

theorem r_inv : ((I.r : ℤ) : Z.D) * I.s⁻¹ = I.s := by
  rw [← I.sq, mul_inv_cancel_right₀ (s_ne I)]

theorem tOf_ne (g : Z.G) : I.tOf g ≠ 0 := by
  unfold Invol.tOf
  have := s_ne I
  have h1 : val g ≠ 0 := Units.ne_zero _
  have h2 : val g⁻¹ ≠ 0 := Units.ne_zero _
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h1 this) h2) (inv_ne_zero this)

theorem val_inv (g : Z.G) : val g⁻¹ = (val g)⁻¹ := by simp

theorem tOf_sw (g : Z.G) : I.tOf g * I.s * I.tOf g = I.s := by
  have hs := s_ne I
  have hg : val g ≠ 0 := Units.ne_zero _
  unfold Invol.tOf
  rw [val_inv]
  calc _ = val g * (I.s * ((val g)⁻¹ * (I.s⁻¹ * I.s) * val g) * I.s) * (val g)⁻¹ * I.s⁻¹ := by
        simp only [mul_assoc]
    _ = val g * ((I.r : ℤ) : Z.D) * (val g)⁻¹ * I.s⁻¹ := by
        rw [inv_mul_cancel₀ hs, mul_one, inv_mul_cancel₀ hg, mul_one, I.sq]
    _ = I.s := by
        rw [(Int.commute_cast (val g) I.r).eq, mul_inv_cancel_right₀ hg, r_inv]

/-- The relations between `t(g)`, the involution and the embedded cubic field. -/
structure Cfg {L : Type} [Field L] [NumberField L] (ψ : L →ₐ[ℚ] Z.D) (w : 𝓞 L) (t : Z.D) :
    Prop where
  ne : t ≠ 0
  rel : t + t⁻¹ = ψ (2 + 4 * (w : L))
  sw : t * I.s * t = I.s
  cs : Commute (ψ w) I.s
  ct : Commute (ψ w) t

variable {I} {L : Type} [Field L] [NumberField L] {ψ : L →ₐ[ℚ] Z.D} {w : 𝓞 L} {t : Z.D}

theorem cfg_of {g : Z.Gamma} (h : I.Over ψ w g) : Cfg I ψ w (I.tOf g) := by
  obtain ⟨h1, h2, y, hy, h3⟩ := h
  refine ⟨tOf_ne I g, ?_, tOf_sw I g, h2, ?_⟩
  · have : (2 : Z.D) + I.tOf g + (I.tOf g)⁻¹ = (4 : ℚ) • ψ (1 + (w : L)) := by
      rw [← h1, Invol.hOf, smul_smul]; norm_num
    rw [show (2 + 4 * (w : L)) = (4 : ℚ) • (1 + (w : L)) - 2 by rw [Rat.smul_def]; push_cast; ring,
      map_sub, map_smul, ← this, map_ofNat]; abel
  · have hy0 : val y ≠ 0 := Units.ne_zero _
    have e : I.tOf g = Z.elt g * val y * I.s * (Z.elt g * val y)⁻¹ * I.s⁻¹ := by
      rw [Invol.tOf, val_inv, mul_inv_rev]
      simp only [mul_assoc]
      rw [← mul_assoc (val y), hy.eq, mul_assoc, mul_inv_cancel_left₀ hy0]
    rw [e]
    exact ((h3.symm.mul_right h2).mul_right h3.symm.inv_right₀).mul_right h2.inv_right₀

theorem Cfg.nrd_inv (C : Cfg I ψ w t) (x : ℚ) :
    nrdQ (algebraMap ℚ Z.D x - t⁻¹) = nrdQ (algebraMap ℚ Z.D x - t) := by
  have h : I.s * t = t⁻¹ * I.s := by
    rw [eq_inv_mul_iff_mul_eq₀ C.ne, ← mul_assoc, C.sw]
  have h2 : I.s * (algebraMap ℚ Z.D x - t) = (algebraMap ℚ Z.D x - t⁻¹) * I.s := by
    rw [mul_sub, sub_mul, h, Algebra.commutes]
  have := congrArg nrdQ h2
  rw [map_mul, map_mul, mul_comm] at this
  exact (mul_right_cancel₀ (mt nrdQ_eq_zero.1 (s_ne I)) this).symm

/-- The value at `x` of the characteristic polynomial of `t`. -/
def sx {R : Type*} [CommRing R] (a b c x : R) : R :=
  ((x - 1) ^ 2) ^ 3 + a * ((x - 1) ^ 2) ^ 2 * (4 * x) + b * (x - 1) ^ 2 * (4 * x) ^ 2 +
    c * (4 * x) ^ 3

theorem sx_roots {R : Type*} [CommRing R] (p q r x : R) :
    sx (-(p + q + r)) (p * q + p * r + q * r) (-(p * q * r)) x =
      (x ^ 2 - (2 + 4 * p) * x + 1) * (x ^ 2 - (2 + 4 * q) * x + 1) *
        (x ^ 2 - (2 + 4 * r) * x + 1) := by
  unfold sx; ring

/-- The characteristic polynomial of `t`. -/
theorem Cfg.chr_eval {f : Cub} (F : Cf f L w) (C : Cfg I ψ w t) (x : ℚ) :
    (chr t).eval x ^ 12 = sx ((-f.a : ℤ) : ℚ) f.b ((-f.c : ℤ) : ℚ) x ^ 12 := by
  have e : (algebraMap ℚ Z.D x - t) * (algebraMap ℚ Z.D x - t⁻¹) =
      ψ ((((x - 1) ^ 2 : ℚ) : L) - ((4 * x : ℚ) : L) * w) := by
    have : (((x - 1) ^ 2 : ℚ) : L) - ((4 * x : ℚ) : L) * w =
        algebraMap ℚ L (x ^ 2 + 1) - algebraMap ℚ L x * (2 + 4 * w) := by
      simp only [eq_ratCast]; push_cast; ring
    rw [this, map_sub, map_mul, AlgHom.commutes, AlgHom.commutes, ← C.rel, map_add, map_pow,
      map_one]
    simp only [mul_sub, sub_mul, mul_add, mul_inv_cancel₀ C.ne, Algebra.commutes x t, sq]
    abel
  have := nrd_emb F.deg ψ ((((x - 1) ^ 2 : ℚ) : L) - ((4 * x : ℚ) : L) * w)
  rw [← e, map_mul, C.nrd_inv, ← eval_chr, F.norm_lin] at this
  rw [← sq, ← pow_mul, ← pow_mul] at this
  exact this

end

end CubicSupply.Sup
end
