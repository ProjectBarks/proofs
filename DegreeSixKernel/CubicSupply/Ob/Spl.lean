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
public import DegreeSixKernel.CubicSupply.Ob.Chr
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Splitting of the model at an auxiliary prime -/

set_option autoImplicit false
set_option linter.all false

namespace CubicSupply.Ob

open NumberField Module Finset Polynomial DegreeSixKernel KernelCore CubicSupply.Ar
open CubicSupply.Sup KernelCore.Ord KernelCore.Ap KernelCore.Ob

noncomputable section
variable {Z : Setup} {v : Place} {I : Invol Z} {L : Type} [Field L] [NumberField L] {w : 𝓞 L}
  {f : Cub} {e : ℕ}

/-! ## Interpolation -/

/-- The coefficients of the quadratic with values `a, b, c` at `x, y, z`. -/
def lq2 {K : Type} [Field K] (x y z a b c : K) : K :=
  ((a - b) * (x - y)⁻¹ - (b - c) * (y - z)⁻¹) * (x - z)⁻¹
def lq1 {K : Type} [Field K] (x y z a b c : K) : K :=
  (a - b) * (x - y)⁻¹ - lq2 x y z a b c * (x + y)
def lq0 {K : Type} [Field K] (x y z a b c : K) : K :=
  a - lq1 x y z a b c * x - lq2 x y z a b c * x ^ 2

section
variable {K : Type} [Field K] {x y z : K} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
include hxy hxz hyz

theorem lq_eval (a b c : K) :
    el x (lq0 x y z a b c) (lq1 x y z a b c) (lq2 x y z a b c) = a ∧
    el y (lq0 x y z a b c) (lq1 x y z a b c) (lq2 x y z a b c) = b ∧
    el z (lq0 x y z a b c) (lq1 x y z a b c) (lq2 x y z a b c) = c := by
  have h1 := sub_ne_zero.2 hxy
  have h2 := sub_ne_zero.2 hxz
  have h3 := sub_ne_zero.2 hyz
  refine ⟨by unfold lq0 el; ring, ?_, ?_⟩ <;> unfold lq0 lq1 lq2 el <;> field_simp <;> ring

theorem lq_inv (i j k : K) :
    lq0 x y z (el x i j k) (el y i j k) (el z i j k) = i ∧
    lq1 x y z (el x i j k) (el y i j k) (el z i j k) = j ∧
    lq2 x y z (el x i j k) (el y i j k) (el z i j k) = k := by
  have h1 := sub_ne_zero.2 hxy
  have h2 := sub_ne_zero.2 hxz
  have h3 := sub_ne_zero.2 hyz
  refine ⟨?_, ?_, ?_⟩ <;> (try unfold lq0) <;> (try unfold lq1) <;> unfold lq2 el <;>
    field_simp <;> ring
end

theorem lq_vd {x y z a b c : Kv v} (hx : VDeep v 0 x) (hy : VDeep v 0 y)
    (hxy : Ex v 0 (x - y)) (hxz : Ex v 0 (x - z)) (hyz : Ex v 0 (y - z))
    (ha : VDeep v 0 a) (hb : VDeep v 0 b) (hc : VDeep v 0 c) :
    VDeep v 0 (lq0 x y z a b c) ∧ VDeep v 0 (lq1 x y z a b c) ∧ VDeep v 0 (lq2 x y z a b c) := by
  have d1 := vd_mul' (vd_sub ha hb) hxy.inv
  have d2 := vd_mul' (vd_sub hb hc) hyz.inv
  have k2 : VDeep v 0 (lq2 x y z a b c) := vd_mul' (vd_sub d1 d2) hxz.inv
  have k1 : VDeep v 0 (lq1 x y z a b c) := vd_sub d1 (vd_mul' k2 (vd_add hx hy))
  exact ⟨vd_sub (vd_sub ha (vd_mul' k1 hx)) (vd_mul' k2 (vd_pow hx 2)), k1, k2⟩

theorem vd_el {n : ℤ} {x i j k : Kv v} (hx : VDeep v 0 x) (hi : VDeep v n i) (hj : VDeep v n j)
    (hk : VDeep v n k) : VDeep v n (el x i j k) :=
  vd_add (vd_add hi (vd_mul0' hj hx)) (vd_mul0' hk (vd_pow hx 2))

/-! ## The splitting -/

/-- The splitting of `L(√r)` at the auxiliary prime `v`. -/
structure Spl (I : Invol Z) (w : 𝓞 L) (f : Cub) (v : Place) (e : ℕ) where
  F : Cf f L w
  φ : Fin 3 → (L →ₐ[ℚ] Kv v)
  int : ∀ i, VDeep v 0 (φ i w)
  dist : ∀ i j, i ≠ j → Ex v 0 (φ i w - φ j w)
  h0 : VDeep v e (1 + φ 0 w)
  w1 : VDeep v e (φ 1 w)
  σ : Kv v
  hσ : σ ^ 2 = I.r
  hσ' : Ex v 0 σ

theorem exists_spl (F : Cf f L w) (H : AR v e f) {σ : Kv v} (hσ : σ ^ 2 = I.r)
    (hσ' : Ex v 0 σ) : ∃ S : Spl I w f v e, S.σ = σ := by
  obtain ⟨ρ, hρ, hd⟩ := H.exists_roots
  choose φ hφ using fun i => exists_hom F.deg F.nr F.rtL (hρ i).2.1
  exact ⟨⟨F, φ, fun i => hφ i ▸ (hρ i).1, fun i j h => by rw [hφ, hφ]; exact hd i j h,
    hφ 0 ▸ vd_h0 (hρ 0).2.2, hφ 1 ▸ vd_w1 (hρ 1).2.2, σ, hσ, hσ'⟩, rfl⟩

theorem map_el' {K : Type} [Field K] [Algebra ℚ K] (φ : L →ₐ[ℚ] K) (x : L) (i j k : ℚ) :
    φ (el x (i : L) j k) = el (φ x) (i : K) j k := by simp [el]

theorem nm3_eq {R : Type} [CommRing R] (f : Cub) (i j k : R) :
    nm3 f i j k = nf ((-f.a : ℤ) : R) f.b ((-f.c : ℤ) : R) i j k := by
  rw [nm3, Matrix.det_fin_three]
  simp [mulM, nf]; ring

theorem map_nm3 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (f : Cub) (i j k : R) :
    φ (nm3 f i j k) = nm3 f (φ i) (φ j) (φ k) := by
  rw [nm3_eq, nm3_eq, map_nf]; simp only [map_intCast]

namespace Spl
variable (S : Spl I w f v e)

theorem ne {i j : Fin 3} (h : i ≠ j) : S.φ i w ≠ S.φ j w := sub_ne_zero.1 (S.dist i j h).ne
theorem ne01 : S.φ 0 w ≠ S.φ 1 w := S.ne (by decide)
theorem ne02 : S.φ 0 w ≠ S.φ 2 w := S.ne (by decide)
theorem ne12 : S.φ 1 w ≠ S.φ 2 w := S.ne (by decide)
theorem d01 : Ex v 0 (S.φ 0 w - S.φ 1 w) := S.dist _ _ (by decide)
theorem d02 : Ex v 0 (S.φ 0 w - S.φ 2 w) := S.dist _ _ (by decide)
theorem d12 : Ex v 0 (S.φ 1 w - S.φ 2 w) := S.dist _ _ (by decide)

theorem vieta : ((-f.a : ℤ) : Kv v) = -(S.φ 0 w + S.φ 1 w + S.φ 2 w) ∧
    (f.b : Kv v) = S.φ 0 w * S.φ 1 w + S.φ 0 w * S.φ 2 w + S.φ 1 w * S.φ 2 w ∧
    ((-f.c : ℤ) : Kv v) = -(S.φ 0 w * S.φ 1 w * S.φ 2 w) :=
  vieta3 S.ne01 S.ne02 S.ne12 (map_cub_int (S.φ 0) S.F.rtL)
    (map_cub_int (S.φ 1) S.F.rtL) (map_cub_int (S.φ 2) S.F.rtL)

include S in
theorem not_dvd_idx : ¬ v.prime ∣ (ord w).index := fun h => by
  have h1 : Ex v 0 ((dsc (-f.a) f.b (-f.c) : ℤ) : Kv v) := by
    obtain ⟨ha, hb, hc⟩ := S.vieta
    rw [cast_dsc, ha, hb, hc, dsc_roots]
    exact ((S.d01.mul S.d02).mul S.d12).pow 2
  refine h1.not ?_
  rw [(Emb.any S.F.deg).dsc_eq_idx S.F.nr S.F.rt]
  have : (v.prime : ℤ) ∣ ((ord w).index : ℤ) := Int.natCast_dvd_natCast.2 h
  simpa using (Dg.deep_int _).2 ((this.pow two_ne_zero).mul_right (discr L))

theorem vd_coe (i : Fin 3) (y : 𝓞 L) : VDeep v 0 (S.φ i y) := by
  obtain ⟨a, b, c, h⟩ := S.F.ex_z3 y
  have h' : ((ord w).index : L) * y = el (w : L) a b c := by
    rw [← coe_z3, ← h]; simp
  have h'' := congrArg (S.φ i) h'
  simp only [el, map_add, map_mul, map_pow, map_intCast, map_natCast] at h''
  refine (ex_nat S.not_dvd_idx).of_mul0 ?_
  rw [h'']
  exact vd_el (S.int i) (vdeep_intCast a) (vdeep_intCast b) (vdeep_intCast c)

theorem coef {i j k : ℚ} (h : ∀ l, VDeep v 0 (S.φ l (el (w : L) (i : L) j k))) :
    GQ v 0 i ∧ GQ v 0 j ∧ GQ v 0 k := by
  simp only [map_el'] at h
  obtain ⟨a, b, c⟩ := lq_inv S.ne01 S.ne02 S.ne12 (i : Kv v) j k
  have := lq_vd (S.int 0) (S.int 1) S.d01 S.d02 S.d12 (h 0) (h 1) (h 2)
  rwa [a, b, c] at this

/-- Approximation of prescribed values. -/
theorem approx (t : Fin 3 → Kv v) (ht : ∀ i, VDeep v 0 (t i)) (n : ℕ) :
    ∃ y : L, ∀ i, VDeep v n (S.φ i y - t i) := by
  obtain ⟨a0, a1, a2⟩ := lq_vd (S.int 0) (S.int 1) S.d01 S.d02 S.d12 (ht 0) (ht 1) (ht 2)
  obtain ⟨b0, b1, b2⟩ := lq_eval S.ne01 S.ne02 S.ne12 (t 0) (t 1) (t 2)
  obtain ⟨i, hi⟩ := exists_zint_near a0 n
  obtain ⟨j, hj⟩ := exists_zint_near a1 n
  obtain ⟨k, hk⟩ := exists_zint_near a2 n
  have key : ∀ l, el (S.φ l w) (lq0 (S.φ 0 w) (S.φ 1 w) (S.φ 2 w) (t 0) (t 1) (t 2))
      (lq1 (S.φ 0 w) (S.φ 1 w) (S.φ 2 w) (t 0) (t 1) (t 2))
      (lq2 (S.φ 0 w) (S.φ 1 w) (S.φ 2 w) (t 0) (t 1) (t 2)) = t l := fun l => by
    fin_cases l
    exacts [b0, b1, b2]
  refine ⟨el (w : L) (i : L) j k, fun l => ?_⟩
  rw [← key l]
  simp only [el, map_add, map_mul, map_pow, map_intCast]
  have := vd_el (S.int l) (vd_swap hi) (vd_swap hj) (vd_swap hk)
  rw [el] at this
  convert this using 1
  ring

theorem norm_eq (y : L) : ((Algebra.norm ℚ y : ℚ) : Kv v) = S.φ 0 y * S.φ 1 y * S.φ 2 y := by
  obtain ⟨i, j, k, rfl⟩ := S.F.el_ex y
  rw [map_el', map_el', map_el', ← eq_ratCast (algebraMap ℚ (Kv v))]
  exact S.F.norm_el' S.ne01 S.ne02 S.ne12 (map_cub_int (S.φ 0) S.F.rtL)
    (map_cub_int (S.φ 1) S.F.rtL) (map_cub_int (S.φ 2) S.F.rtL) i j k

theorem nm3_roots (i j k : Kv v) :
    nm3 f i j k = el (S.φ 0 w) i j k * el (S.φ 1 w) i j k * el (S.φ 2 w) i j k := by
  obtain ⟨ha, hb, hc⟩ := S.vieta
  rw [nm3_eq, ha, hb, hc, nf_roots]

/-! ### Characters -/

/-- The first character in the plane `i`. -/
def P (i : Fin 3) : EE I L →+* Kv v := chq (S.φ i).toRingHom S.σ S.hσ

/-- The second character in the plane `i`. -/
def N (i : Fin 3) (z : EE I L) : Kv v := S.P i (cjq z)

/-- The character of `k0`. -/
def K : K0 I →+* Kv v := chk S.σ S.hσ

theorem P_ofq (i : Fin 3) (x : L) : S.P i (ofq x) = S.φ i x := chq_ofq _ _ x
theorem N_ofq (i : Fin 3) (x : L) : S.N i (ofq x) = S.φ i x := by rw [N, cjq_ofq, P_ofq]
theorem P_cjq (i : Fin 3) (z : EE I L) : S.P i (cjq z) = S.N i z := rfl
theorem N_cjq (i : Fin 3) (z : EE I L) : S.N i (cjq z) = S.P i z := by rw [N, cjq_cjq]
theorem N_mul (i : Fin 3) (z u : EE I L) : S.N i (z * u) = S.N i z * S.N i u := by
  rw [N, cjq_mul, map_mul]; rfl
theorem N_add (i : Fin 3) (z u : EE I L) : S.N i (z + u) = S.N i z + S.N i u := by
  rw [N, cjq_add, map_add]; rfl
theorem N_sub (i : Fin 3) (z u : EE I L) : S.N i (z - u) = S.N i z - S.N i u := by
  rw [N, cjq_sub, map_sub]; rfl
theorem N_one (i : Fin 3) : S.N i 1 = 1 := by rw [N, cjq_one, map_one]
theorem N_zero (i : Fin 3) : S.N i 0 = 0 := by
  rw [N, show cjq (0 : EE I L) = 0 from cjq_ofq 0, map_zero]
theorem N_pow (i : Fin 3) (z : EE I L) (n : ℕ) : S.N i (z ^ n) = S.N i z ^ n := by
  rw [N, cjq_pow, map_pow]; rfl
theorem P_ivq (i : Fin 3) {z : EE I L} (h : nmq z ≠ 0) : S.P i (ivq z) = (S.P i z)⁻¹ :=
  chq_ivq _ _ h
theorem N_ivq (i : Fin 3) {z : EE I L} (h : nmq z ≠ 0) : S.N i (ivq z) = (S.N i z)⁻¹ :=
  chq_cjq_ivq _ _ h
theorem P_mul_N (i : Fin 3) (z : EE I L) : S.P i z * S.N i z = S.φ i (nmq z) :=
  chq_mul_cjq _ _ z

theorem P_upq (i : Fin 3) (z : K0 I) : S.P i (upq I.r L z) = S.K z := by
  change S.φ i (z.re : L) + S.φ i (z.im : L) * S.σ = (z.re : Kv v) + z.im * S.σ
  rw [map_ratCast, map_ratCast]
theorem N_upq (i : Fin 3) (z : K0 I) : S.N i (upq I.r L z) = S.K (cjq z) := by
  rw [N, ← upq_cjq, P_upq]

theorem coef2 (G : GoodPl I v) {z : EE I L} (h : ∀ i, VDeep v 0 (S.P i z) ∧ VDeep v 0 (S.N i z))
    (i : Fin 3) : VDeep v 0 (S.φ i z.re) ∧ VDeep v 0 (S.φ i z.im) := by
  obtain ⟨h1, h2⟩ := h i
  change VDeep v 0 (S.φ i z.re + S.φ i z.im * S.σ) at h1
  rw [N, P, chq_cjq] at h2
  change VDeep v 0 (S.φ i z.re - S.φ i z.im * S.σ) at h2
  have h22 := ex_two G.two
  constructor
  · refine h22.of_mul0 ?_
    convert vd_add h1 h2 using 1; ring
  · refine (h22.mul S.hσ').of_mul0 ?_
    convert vd_sub h1 h2 using 1; ring

end Spl

end

end CubicSupply.Ob
end
