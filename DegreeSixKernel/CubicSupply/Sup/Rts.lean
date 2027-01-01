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
public import DegreeSixKernel.CubicSupply.Sup.Fld
public import DegreeSixKernel.CubicSupply.Sup.Dg
public import DegreeSixKernel.CubicSupply.Sup.Gen
public import DegreeSixKernel.CubicSupply.Sup.Mat
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Lifting the roots of a generic cubic to `ℤ_v` -/

set_option autoImplicit false
set_option linter.all false

namespace CubicSupply.Sup

open NumberField Finset Polynomial DegreeSixKernel KernelCore KernelCore.Ord CubicSupply.Ar CubicSupply.Dg
open CubicSupply.Gen (GenT Adm)

noncomputable section
/-- `f(z)` in any ring. -/
def cv {R : Type} [CommRing R] (f : Cub) (z : R) : R := cub ((-f.a : ℤ) : R) f.b ((-f.c : ℤ) : R) z

theorem cv_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (f : Cub) (z : R) :
    φ (cv f z) = cv f (φ z) := by simp [cv, map_cub]

theorem cv_map0 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {f : Cub} {z : R}
    (h : cv f z = 0) : cv f (φ z) = 0 := by rw [← cv_map, h, map_zero]

/-- `X² - (2 + 4r) X + 1`. -/
def qp {R : Type} [CommRing R] (r : R) : R[X] := X ^ 2 - C (2 + 4 * r) * X + 1

theorem qp_monic {R : Type} [CommRing R] (r : R) : (qp r).Monic := by unfold qp; monicity!

theorem qp_eval {R : Type} [CommRing R] (r x : R) : (qp r).eval x = x ^ 2 - (2 + 4 * r) * x + 1 := by
  simp [qp]

theorem qp_der {R : Type} [CommRing R] (r x : R) :
    (derivative (qp r)).eval x = 2 * x - (2 + 4 * r) := by simp [qp]; ring

theorem qp_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (r : R) :
    (qp r).map φ = qp (φ r) := by simp [qp, map_ofNat]

/-- `f` over any ring. -/
def cp {R : Type} [CommRing R] (f : Cub) : R[X] :=
  cubicP ((-f.a : ℤ) : R) f.b ((-f.c : ℤ) : R)

theorem cp_eval {R : Type} [CommRing R] (f : Cub) (x : R) : (cp f).eval x = cv f x := by
  simp [cp, cubicP, cv, cub]

theorem cp_der {R : Type} [CommRing R] (f : Cub) (x : R) :
    (derivative (cp (R := R) f)).eval x = 3 * x ^ 2 + 2 * ((-f.a : ℤ) : R) * x + f.b := by
  simp [cp, cubicP]; ring

theorem cp_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (f : Cub) :
    (cp (R := R) f).map φ = cp f := by simp [cp, cubicP]

section Res

variable {p : ℕ} [Fact p.Prime]

theorem hl_eq (l : ZMod p) : hl l = Gen.hl l := (div_eq_mul_inv _ _).symm

theorem hl_rel (h4 : p % 4 = 1) (l : ZMod p) : l + l⁻¹ = 2 + 4 * (Gen.hl l - 1) := by
  have := mul_div_cancel₀ (l + 2 + l⁻¹) (Gen.four_ne h4)
  unfold Gen.hl; linear_combination -this

theorem genT_of {f : Cub} (h : Generic p f) : ∃ l : Fin 3 → ZMod p, GenT l ∧
    ∀ i, cv f (Gen.hl (l i) - 1) = 0 := by
  obtain ⟨l, ha, hi, hp, ⟨i, hi'⟩, j, hj⟩ := h
  simp only [hl_eq] at hi hp
  refine ⟨l, ⟨ha, hi, ⟨i, (quadraticChar_one_iff_isSquare (ha i).1).2 hi'⟩,
    j, quadraticChar_neg_one_iff_not_isSquare.2 hj⟩, fun a => ?_⟩
  have : (f.poly (ZMod p)).eval (Gen.hl (l a) - 1) = 0 := by
    rw [hp, eval_prod]; exact prod_eq_zero (mem_univ a) (by simp)
  rw [← cp_eval, cp, ← this, poly_eq]; simp

theorem pr_inj (h4 : p % 4 = 1) {l : Fin 3 → ZMod p} (h : GenT l) :
    Function.Injective (pr l fun i => (l i)⁻¹) := by
  have key : ∀ q : Fin 3 × Fin 2, Gen.hl (pr l (fun i => (l i)⁻¹) q) = Gen.hl (l q.1) := by
    rintro ⟨i, a⟩; fin_cases a
    · rfl
    · exact Gen.hl_inv _
  rintro ⟨i, a⟩ ⟨j, b⟩ e
  obtain rfl : i = j := h.inj ((key (i, a)).symm.trans ((congrArg Gen.hl e).trans (key (j, b))))
  fin_cases a <;> fin_cases b
  · rfl
  · exact absurd e (h.adm i).ne_inv
  · exact absurd e.symm (h.adm i).ne_inv
  · rfl

theorem rt_inj {l : Fin 3 → ZMod p} (h : GenT l) :
    Function.Injective fun i => Gen.hl (l i) - 1 := fun _ _ e => h.inj (sub_left_injective e)

/-- The roots of `f` are the three given ones, and they are simple. -/
theorem three_roots {K : Type} [Field K] {f : Cub} {r : Fin 3 → K} (hr : Function.Injective r)
    (h : ∀ i, cv f (r i) = 0) :
    (∀ z, cv f z = 0 → ∃ i, r i = z) ∧
      ∀ i, 3 * r i ^ 2 + 2 * ((-f.a : ℤ) : K) * r i + f.b ≠ 0 := by
  have h01 : r 0 ≠ r 1 := hr.ne (by decide)
  have h02 : r 0 ≠ r 2 := hr.ne (by decide)
  have h12 : r 1 ≠ r 2 := hr.ne (by decide)
  obtain ⟨ha, hb, hc⟩ := vieta3 h01 h02 h12 (h 0) (h 1) (h 2)
  refine ⟨fun z hz => ?_, fun i => ?_⟩
  · unfold cv at hz
    rw [ha, hb, hc] at hz
    rcases root_cases hz with e | e | e
    exacts [⟨0, e.symm⟩, ⟨1, e.symm⟩, ⟨2, e.symm⟩]
  · rw [ha, hb]
    have a1 := sub_ne_zero.2 h01
    have a2 := sub_ne_zero.2 h02
    have a3 := sub_ne_zero.2 h12
    have key : ∀ (x y z : K), x - y ≠ 0 → x - z ≠ 0 →
        3 * x ^ 2 + 2 * -(x + y + z) * x + (x * y + x * z + y * z) ≠ 0 := fun x y z u w => by
      rw [show 3 * x ^ 2 + 2 * -(x + y + z) * x + (x * y + x * z + y * z) = (x - y) * (x - z) by
        ring]
      exact mul_ne_zero u w
    fin_cases i
    · exact key _ _ _ a1 a2
    · have := key (r 1) (r 0) (r 2) (sub_ne_zero.2 h01.symm) a3
      convert this using 1
      change 3 * r 1 ^ 2 + _ * r 1 + _ = _
      ring
    · have := key (r 2) (r 0) (r 1) (sub_ne_zero.2 h02.symm) (sub_ne_zero.2 h12.symm)
      convert this using 1
      change 3 * r 2 ^ 2 + _ * r 2 + _ = _
      ring

end Res

/-- Lifts to `ℤ_v` of the roots of a generic cubic and of the eigenvalues of `t`. -/
structure Rts (v : Place) [Fact v.prime.Prime] (f : Cub) where
  h4 : v.prime % 4 = 1
  l : Fin 3 → ZMod v.prime
  gen : GenT l
  r : Fin 3 → Zv v
  a : Fin 3 → Zv v
  b : Fin 3 → Zv v
  root : ∀ i, cv f (r i) = 0
  rr : ∀ i, red v (r i) = Gen.hl (l i) - 1
  ra : ∀ i, red v (a i) = l i
  ab : ∀ i, a i * b i = 1
  sum : ∀ i, a i + b i = 2 + 4 * r i

variable {v : Place} [Fact v.prime.Prime] {f : Cub}

theorem lift_one (h4 : v.prime % 4 = 1) {l : ZMod v.prime} (hl : Adm l) {r : Zv v}
    (hr : red v r = Gen.hl l - 1) :
    ∃ a b : Zv v, red v a = l ∧ a * b = 1 ∧ a + b = 2 + 4 * r := by
  have e := hl_rel h4 l
  have e1 := mul_inv_cancel₀ hl.1
  obtain ⟨a, ha, ha'⟩ := hensel (qp_monic r) (a₀ := l)
    (by rw [qp_map, qp_eval, hr, ← e]; linear_combination -e1)
    (by
      rw [← derivative_map, qp_map, qp_der, hr, ← e]
      intro h; exact hl.ne_inv (by linear_combination h))
  rw [qp_eval] at ha
  exact ⟨a, 2 + 4 * r - a, ha', by linear_combination -ha, by ring⟩

theorem rts_of (h4 : v.prime % 4 = 1) (h : Generic v.prime f) : Nonempty (Rts v f) := by
  obtain ⟨l, hg, hl⟩ := genT_of h
  have hd := (three_roots (rt_inj hg) hl).2
  have : ∀ i, ∃ r : Zv v, cv f r = 0 ∧ red v r = Gen.hl (l i) - 1 := fun i => by
    obtain ⟨r, h1, h2⟩ := hensel (f := cp f) (cubicP_monic _ _ _)
      (by rw [cp_map, cp_eval]; exact hl i) (by rw [← derivative_map, cp_map, cp_der]; exact hd i)
    exact ⟨r, by rwa [cp_eval] at h1, h2⟩
  choose r hr hr' using this
  choose a b ha hab hs using fun i => lift_one h4 (hg.adm i) (hr' i)
  exact ⟨⟨h4, l, hg, r, a, b, hr, hr', ha, hab, hs⟩⟩

namespace Rts

variable (R : Rts v f)

theorem rb (i : Fin 3) : red v (R.b i) = (R.l i)⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [← R.ra, ← map_mul, R.ab, map_one])

theorem red_pr (p : Fin 3 × Fin 2) : red v (pr R.a R.b p) = pr R.l (fun i => (R.l i)⁻¹) p := by
  rw [map_pr (red v)]; simp only [R.ra, R.rb]

theorem ne_pr {p q : Fin 3 × Fin 2} (h : p ≠ q) : red v (pr R.a R.b p - pr R.a R.b q) ≠ 0 := by
  rw [map_sub, R.red_pr, R.red_pr, sub_ne_zero]; exact (pr_inj R.h4 R.gen).ne h

/-- The roots in `ℚ_v`. -/
def rk (i : Fin 3) : Kv v := R.r i

/-- The eigenvalues in `ℚ_v`. -/
def ak (i : Fin 3) : Kv v := R.a i

theorem rk_root (i : Fin 3) : cv f (R.rk i) = 0 := cv_map0 (Ov v).subtype (R.root i)

theorem rk_inj : Function.Injective R.rk := fun i j e => rt_inj R.gen (by
  change Gen.hl _ - 1 = Gen.hl _ - 1
  rw [← R.rr, ← R.rr, show R.r i = R.r j from Subtype.ext e])

theorem ak_mul (i : Fin 3) : R.ak i * (R.b i : Kv v) = 1 := congrArg Subtype.val (R.ab i)

theorem ak_add (i : Fin 3) : R.ak i + (R.b i : Kv v) = 2 + 4 * R.rk i :=
  congrArg Subtype.val (R.sum i)

theorem coe_pr (p : Fin 3 × Fin 2) :
    ((pr R.a R.b p : Zv v) : Kv v) = pr R.ak (fun i => (R.b i : Kv v)) p := map_pr _ _ _ _

theorem eig6_eq (p : Fin 3 × Fin 2) : eig6 R.ak p = pr R.ak (fun i => (R.b i : Kv v)) p := by
  unfold eig6 pr; split_ifs
  · rfl
  · exact (eq_inv_of_mul_eq_one_right (R.ak_mul _)).symm

theorem k_inj : Function.Injective (pr R.ak fun i => (R.b i : Kv v)) := fun p q e => by
  by_contra h
  rw [← R.coe_pr, ← R.coe_pr] at e
  exact R.ne_pr h (by rw [Subtype.ext e, sub_self, map_zero])

theorem distinct (p q : Fin 3 × Fin 2) (h : p ≠ q) :
    ¬ VDeep v 1 (eig6 R.ak p - eig6 R.ak q) := by
  rw [R.eig6_eq, R.eig6_eq, ← R.coe_pr, ← R.coe_pr]
  exact fun h' => R.ne_pr h (red_zero.2 h')

theorem no_neg (m : ℕ) : ∃ i, ¬ VDeep v 1 (R.ak i ^ m + 1) := by
  by_contra h
  push Not at h
  refine R.gen.no_neg R.h4 m fun i => ?_
  have : red v (R.a i ^ m + 1) = 0 := red_zero.2 (h i)
  rw [map_add, map_pow, map_one, R.ra] at this
  exact eq_neg_of_add_eq_zero_left this

end Rts

theorem nonSqMod {x : Zv v} (h : ¬ IsSquare (red v x)) : NonSqMod v x := by
  refine ⟨vdeep_coe x, fun h' => h (by rw [red_zero.2 h']; exact IsSquare.zero), ?_⟩
  rintro ⟨y, hy, h'⟩
  let y' : Zv v := ⟨y, mem_Zv.2 hy⟩
  have : red v (y' ^ 2 - x) = 0 := red_zero.2 h'
  rw [map_sub, map_pow, sub_eq_zero] at this
  exact h ⟨red v y', by rw [← this, sq]⟩

end

end CubicSupply.Sup
end
