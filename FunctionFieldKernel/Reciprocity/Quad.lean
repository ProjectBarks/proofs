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

import all FunctionFieldKernel.ClassField.Exposed

public import FunctionFieldKernel.Quadratic.PairDef
public import FunctionFieldKernel.Inputs.Defs

/-! Conjugation in `K(√f)`, its action on places, and the choice of the first element. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.haveILetI false

namespace Reciprocity

open Inputs ClassField Inputs.Quadratic

noncomputable section

attribute [local instance] algC

open Classical in
/-- An element close to `1` on `T`, of order one at `a`, `b` and zero at `c`, `d`. -/
theorem exists_four {F K : Type} [Field F] [Field K] [_root_.Algebra F K] {a b c d : Pl F K}
    (h1 : c ≠ a) (h2 : d ≠ b) (h3 : d ≠ a) (h4 : c ≠ b) (T : Finset (Pl F K))
    (ha : a ∉ T) (hb : b ∉ T) (hc : c ∉ T) (hd : d ∉ T) (e : ℕ) :
    ∃ x : Kˣ, x ∈ cong T e ∧ a.ord x = 1 ∧ b.ord x = 1 ∧ c.ord x = 0 ∧ d.ord x = 0 := by
  let U : Finset (Pl F K) := {a, b, c, d}
  have hU : ∀ u ∈ U, u ∉ T := fun u hu => by
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> assumption
  obtain ⟨g, hg⟩ := exists_ord_eq U fun u => if u = a ∨ u = b then 1 else 0
  obtain ⟨x, hx⟩ := exists_approx (U ∪ T) e fun u => if u ∈ U then g else 1
  have hord : ∀ u ∈ U, u.ord x = if u = a ∨ u = b then 1 else 0 := fun u hu => by
    have := ord_of_div_cong (hx u (Finset.mem_union_left _ hu))
    rwa [ite_eq_left hu, hg u hu] at this
  refine ⟨x, mem_cong.2 fun u hu => ?_, ?_, ?_, ?_, ?_⟩
  · have := hx u (Finset.mem_union_right _ hu)
    rw [ite_eq_right fun h => hU u h hu, div_one] at this
    exact mem_cong1.1 this
  · rw [hord a (by simp [U]), ite_eq_left (.inl rfl)]
  · rw [hord b (by simp [U]), ite_eq_left (.inr rfl)]
  · rw [hord c (by simp [U]), ite_eq_right (not_or.2 ⟨h1, h4⟩)]
  · rw [hord d (by simp [U]), ite_eq_right (not_or.2 ⟨h3, h2⟩)]

section Gen
variable {F K L : Type} [Field F] [Field K] [_root_.Algebra F K] [Field L] [_root_.Algebra F L]
  [_root_.Algebra K L] [IsScalarTower F K L] [FiniteDimensional K L]

/-- An embedding into the completion, on units. -/
def eU {v : Pl F K} (ρ : L →ₐ[K] v.Completion) : Lˣ →* v.Completionˣ :=
  Units.map (ρ.toRingHom : L →* v.Completion)

@[simp] theorem coe_eU {v : Pl F K} (ρ : L →ₐ[K] v.Completion) (x : Lˣ) :
    (eU ρ x : v.Completion) = ρ x := rfl

theorem ord_embPl {v : Pl F K} (ρ : L →ₐ[K] v.Completion) (x : L) :
    (embPl ρ).ord x = (cp v).ord (ρ x) := by
  rw [TauCeti.Place.ord_def, TauCeti.Place.ord_def]; rfl

theorem eU_inc {v : Pl F K} (ρ : L →ₐ[K] v.Completion) (x : Kˣ) : eU ρ (inc K L x) = toC v x :=
  Units.ext (ρ.commutes _)

/-- Pulling back a tame symbol along an embedding. -/
theorem tsym_pull {v : Pl F K} {q : ℕ} {c : v.Completionˣ → v.Completionˣ → ZMod q}
    (C : TSym q (cp v) c) (ρ : L →ₐ[K] v.Completion) :
    TSym q (embPl ρ) fun x y => c (eU ρ x) (eU ρ y) where
  mr x y z := by rw [map_mul, C.mr]
  skew x y := C.skew _ _
  stein x y h := C.stein _ _ (by rw [coe_eU, coe_eU, ← map_add, h, map_one])
  units x y hx hy := C.units _ _ (by rwa [coe_eU, ← ord_embPl]) (by rwa [coe_eU, ← ord_embPl])
  deep x y h := C.deep _ _ (by
    rw [mem_cong11] at h ⊢
    rw [coe_eU, ← map_one ρ, ← map_sub]; exact h)

/-- A tame symbol vanishing on the image of an embedding vanishes. -/
theorem zero_of_pull {v : Pl F K} {q : ℕ} {c : v.Completionˣ → v.Completionˣ → ZMod q}
    (C : TSym q (cp v) c) (ρ : L →ₐ[K] v.Completion) (h : ∀ x y, c (eU ρ x) (eU ρ y) = 0)
    (x y : v.Completionˣ) : c x y = 0 := by
  obtain ⟨x', hx⟩ := exists_near_mul v x 1
  obtain ⟨y', hy⟩ := exists_near_mul v y 1
  rw [C.congr_r x (C.deep x _ hy), C.skew, C.congr_r _ (C.deep _ _ hx), ← C.skew,
    ← eU_inc ρ, ← eU_inc ρ]
  exact h _ _

end Gen

section Alg
variable {K : Type} [Field K] {f : K}

/-- Coordinates. -/
def crd (z : QE f) : K × K := (z.re, z.im)

/-- Conjugation. -/
def cj : QE f ≃ₐ[K] QE f := QuadraticAlgebra.starAlgEquiv

@[simp] theorem cj_re (z : QE f) : (cj z).re = z.re := by simp [cj]
@[simp] theorem cj_im (z : QE f) : (cj z).im = -z.im := by simp [cj]
@[simp] theorem cj_cj (z : QE f) : cj (cj z) = z := star_star z

theorem crd_cj (z : QE f) : crd (cj z) = qconj (crd z) := by simp [crd, qconj]

theorem add_cj (z : QE f) : z + cj z = algebraMap K _ (2 * z.re) := by
  apply QuadraticAlgebra.ext <;> simp [two_mul]

theorem sub_cj (z : QE f) : (z - cj z) * qe f 0 1 = algebraMap K _ (2 * f * z.im) := by
  apply QuadraticAlgebra.ext <;> simp [qe]; ring

theorem mul_cj (z : QE f) : z * cj z = algebraMap K _ (qnrd f (crd z)) := by
  rw [qnrd, sq, sq]
  apply QuadraticAlgebra.ext <;> simp [crd] <;> ring

theorem map_crd {A : Type} [CommRing A] [_root_.Algebra K A] (ρ : QE f →ₐ[K] A) (z : QE f) :
    ρ z = algebraMap K A z.re + algebraMap K A z.im * ρ (qe f 0 1) := by
  conv_lhs => rw [← qe_eta z, qe_eq]
  rw [map_add, map_mul, ρ.commutes, ρ.commutes]

variable [Fact (¬ IsSquare f)]

theorem qnrd_ne_zero (z : (QE f)ˣ) : qnrd f (crd (z : QE f)) ≠ 0 := fun h => by
  have := mul_cj (z : QE f)
  rw [h, map_zero] at this
  exact mul_ne_zero z.ne_zero ((map_ne_zero cj).2 z.ne_zero) this

/-- Conjugation on units. -/
def cjU : (QE f)ˣ →* (QE f)ˣ := gal cj

@[simp] theorem coe_cjU (z : (QE f)ˣ) : (cjU z : QE f) = cj (z : QE f) := rfl

@[simp] theorem cjU_cjU (z : (QE f)ˣ) : cjU (cjU z) = z := Units.ext (cj_cj _)

/-- `z / z̄`. -/
def quo (z : (QE f)ˣ) : (QE f)ˣ := z / cjU z

theorem cjU_quo (z : (QE f)ˣ) : cjU (quo z) = (quo z)⁻¹ := by
  rw [quo, map_div, cjU_cjU, inv_div]

theorem qnrd_quo (z : (QE f)ˣ) : qnrd f (crd ((quo z : (QE f)ˣ) : QE f)) = 1 := by
  apply (algebraMap K (QE f)).injective
  rw [← mul_cj, ← coe_cjU, cjU_quo, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]

end Alg

section Pl
variable {F K : Type} [Field F] [Field K] [_root_.Algebra F K] {f : Kˣ}
  [Fact (¬ IsSquare (f : K))]

/-- The conjugate place. -/
def cjP (w : Pl F (QE (f : K))) : Pl F (QE (f : K)) := (cj : QE (f : K) ≃ₐ[K] _) • w

theorem ord_cjP (w : Pl F (QE (f : K))) (x : QE (f : K)) : (cjP w).ord x = w.ord (cj x) := by
  rw [cjP, TauCeti.Place.ord_smul]; rfl

theorem deep_cjP {w : Pl F (QE (f : K))} {a : ℤ} {x : QE (f : K)} :
    Deep (cjP w) a x ↔ Deep w a (cj x) := by
  rw [Deep, Deep, cjP, TauCeti.Place.valuation_smul]; rfl

theorem dn_cjP (w : Pl F (QE (f : K))) : dn K (cjP w) = dn K w := dn_smul _ w

theorem ord_cjU (w : Pl F (QE (f : K))) (x : (QE (f : K))ˣ) : w.ord (cjU x) = (cjP w).ord x :=
  (ord_cjP w x).symm

theorem ord_quo (w : Pl F (QE (f : K))) (x : (QE (f : K))ˣ) :
    w.ord (quo x) = w.ord x - (cjP w).ord x := by rw [quo, ord_divU, ord_cjU]

theorem cong_cjU {w : Pl F (QE (f : K))} {e : ℕ} {x : (QE (f : K))ˣ} :
    cjU x ∈ cong {w} e ↔ x ∈ cong {cjP w} e := by
  rw [mem_cong1, mem_cong1, deep_cjP, map_sub, map_one, coe_cjU]

theorem lpow_cjU {w : Pl F (QE (f : K))} {q : ℕ} {x : (QE (f : K))ˣ} :
    cjU x ∈ lpow q w ↔ x ∈ lpow q (cjP w) := by
  rw [mem_lpow, mem_lpow]
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨cjU r, by rwa [← cong_cjU, map_div, map_pow, cjU_cjU]⟩
  · rintro ⟨r, hr⟩
    exact ⟨cjU r, by rwa [← map_pow, ← map_div, cong_cjU]⟩

theorem odv_cjU {w : Pl F (QE (f : K))} {q : ℕ} {x : (QE (f : K))ˣ} :
    cjU x ∈ odv q w ↔ x ∈ odv q (cjP w) := by rw [mem_odv, mem_odv, ord_cjU]

theorem orth_cjU {w : Pl F (QE (f : K))} {q : ℕ} {x y : (QE (f : K))ˣ}
    (h : Orth q (cjP w) x y) : Orth q w (cjU x) (cjU y) := by
  simpa only [Orth, lpow_cjU, odv_cjU] using h

/-- Orthogonality at both places above gives orthogonality with `b / b̄`. -/
theorem orth_quo {w : Pl F (QE (f : K))} {q : ℕ} {x b : (QE (f : K))ˣ}
    (h : Orth q w (quo x) b) (h' : Orth q (cjP w) (quo x) b) : Orth q w (quo x) (quo b) := by
  have := (orth_cjU h').inv
  rw [cjU_quo, inv_inv] at this
  rw [quo, div_eq_mul_inv]; exact h.mul this

theorem ord_rt (w : Pl F (QE (f : K))) :
    2 * w.ord (qe (f : K) 0 1) = ram K w * (dn K w).ord f := by
  have := congrArg (fun x : (QE (f : K))ˣ => w.ord x) (rtU_sq (g := f))
  simp only [ord_powU, coe_inc, ord_alg] at this
  exact this

theorem deep_of_two {v : Pl F K} {a : ℤ} {x : K} (h2 : (2 : K) ≠ 0) (h : Deep v a (2 * x)) :
    Deep v a x := by
  by_cases hx : x = 0
  · exact hx ▸ deep_zero
  rw [deep_iff hx]
  have := h.le (mul_ne_zero h2 hx)
  rwa [v.ord_mul h2 hx, ord_ofNat, zero_add] at this

variable [FF F K]

/-- Coordinates are controlled by depth at one place above. -/
theorem deep_crd [NeZero (2 : K)] (w : Pl F (QE (f : K))) {a : ℤ} (ha : 0 ≤ a) {z : QE (f : K)}
    (h : Deep w (2 * a + |(dn K w).ord f|) z) (h' : Deep w (2 * a + |(dn K w).ord f|) (cj z)) :
    Deep (dn K w) a z.re ∧ Deep (dn K w) a z.im := by
  have hr : (ram K w : ℤ) ≤ 2 := by exact_mod_cast (rank_QE (f := (f : K)) ▸ ram_le (K := K) w)
  have hr1 : (1 : ℤ) ≤ ram K w := by exact_mod_cast ram_pos (K := K) w
  have hra : ram K w * a ≤ 2 * a := mul_le_mul_of_nonneg_right hr ha
  have h0 := abs_nonneg ((dn K w).ord f)
  constructor
  · have := h.add h'
    rw [add_cj] at this
    exact deep_of_two (NeZero.ne 2) ((deep_alg (w := w)).1 (this.mono (by omega)))
  · have := (h.sub h').mul (deep_ord (v := w) (qe (f : K) 0 1))
    rw [sub_cj] at this
    by_cases hx : z.im = 0
    · rw [hx]; exact deep_zero
    have h2 : (2 : K) ≠ 0 := NeZero.ne 2
    have hfx := mul_ne_zero f.ne_zero hx
    have h3 := this.le ((map_ne_zero _).2 (mul_ne_zero (mul_ne_zero h2 f.ne_zero) hx))
    rw [ord_alg, mul_assoc, (dn K w).ord_mul h2 hfx, ord_ofNat, zero_add,
      (dn K w).ord_mul f.ne_zero hx] at h3
    have ho := ord_rt w
    have := le_abs_self ((dn K w).ord f)
    rw [deep_iff hx]
    have hcases : (ram K w : ℤ) = 1 ∨ (ram K w : ℤ) = 2 := by omega
    rcases hcases with e | e <;> rw [e] at ho h3 <;> omega

/-- The depth above `v` that gives depth `n` in coordinates. -/
def dep (f : Kˣ) (v : Pl F K) (n : ℕ) : ℕ := 2 * n + (v.ord f).natAbs

theorem crd_of_cong [NeZero (2 : K)] {w : Pl F (QE (f : K))} {n e : ℕ} (he : dep f (dn K w) n ≤ e)
    {x : (QE (f : K))ˣ} (h : x ∈ cong {w} e) (h' : x ∈ cong {cjP w} e) :
    Deep (dn K w) n ((x : QE (f : K)).re - 1) ∧ Deep (dn K w) n (x : QE (f : K)).im := by
  have hle : 2 * (n : ℤ) + |(dn K w).ord f| ≤ (max e 1 : ℕ) := by
    have : ((dep f (dn K w) n : ℕ) : ℤ) ≤ (max e 1 : ℕ) := by exact_mod_cast he.trans (le_max_left _ _)
    simpa [dep] using this
  have h2 := mem_cong1.1 (cong_cjU.2 h')
  rw [coe_cjU, ← map_one (cj : QE (f : K) ≃ₐ[K] _), ← map_sub] at h2
  simpa only [QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, QuadraticAlgebra.re_one,
    QuadraticAlgebra.im_one, sub_zero] using deep_crd w (Int.natCast_nonneg n) ((mem_cong1.1 h).mono hle) (h2.mono hle)

theorem quo_mem_cong {w : Pl F (QE (f : K))} {e : ℕ} {x : (QE (f : K))ˣ}
    (h : x ∈ cong {w} e) (h' : x ∈ cong {cjP w} e) : quo x ∈ cong {w} e :=
  div_mem h (cong_cjU.2 h')

theorem cjP_cjP (w : Pl F (QE (f : K))) : cjP (cjP w) = w :=
  TauCeti.Place.ext (Valuation.ext fun x => by
    simp only [cjP, TauCeti.Place.valuation_smul]
    exact congrArg w.valuation (cj_cj x))

theorem cjP_mem_up {S : Finset (Pl F K)} {w : Pl F (QE (f : K))} (h : w ∈ up (QE (f : K)) S) :
    cjP w ∈ up (QE (f : K)) S := mem_up.2 ((dn_cjP w).symm ▸ mem_up.1 h)

theorem cjP_embPl_ne [NeZero (2 : K)] {v : Pl F K} (ρ : QE (f : K) →ₐ[K] v.Completion) :
    cjP (embPl ρ) ≠ embPl ρ := fun e => by
  have e' : embPl (ρ.comp (cj : QE (f : K) ≃ₐ[K] _).toAlgHom) = embPl ρ := by
    rw [← e]
    exact TauCeti.Place.ext (Valuation.ext fun x => by
      rw [cjP, TauCeti.Place.valuation_smul]; rfl)
  have := congrArg (fun σ : QE (f : K) →ₐ[K] v.Completion => σ (qe (f : K) 0 1)) (embPl_inj e')
  have hn : cj (qe (f : K) 0 1) = -qe (f : K) 0 1 := by apply QuadraticAlgebra.ext <;> simp
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hn, map_neg] at this
  have h0 := KernelCore.eq_zero_of_add_self (neg_eq_iff_add_eq_zero.1 this)
  have hs := rt_map ρ
  rw [h0, mul_zero] at hs
  exact (map_ne_zero _).2 f.ne_zero hs.symm

theorem mem_up_cjP {S : Finset (Pl F K)} {w : Pl F (QE (f : K))} :
    cjP w ∈ up (QE (f : K)) S ↔ dn K w ∈ S := by rw [mem_up, dn_cjP]

theorem ne_of_dn {w r : Pl F (QE (f : K))} (h : dn K w ≠ dn K r) : w ≠ r :=
  fun e => h (congrArg _ e)

theorem ne_cjP_of_dn {w r : Pl F (QE (f : K))} (h : dn K w ≠ dn K r) : cjP w ≠ r :=
  ne_of_dn (by rwa [dn_cjP])

/-- An element `x`, close to `1` above `S`, with `x / x̄` of order one at `w` and `r`. -/
theorem exists_first {w r : Pl F (QE (f : K))} (hw : cjP w ≠ w) (hr : cjP r ≠ r)
    (hwr : dn K w ≠ dn K r) {S : Finset (Pl F K)} (hwS : dn K w ∉ S) (hrS : dn K r ∉ S) (e : ℕ) :
    ∃ x : (QE (f : K))ˣ, x ∈ cong (up (QE (f : K)) S) e ∧ w.ord (quo x) = 1 ∧
      r.ord (quo x) = 1 := by
  obtain ⟨x, hx, h1, h2, h3, h4⟩ := exists_four hw hr
    (ne_of_dn (w := cjP r) (r := w) (by rw [dn_cjP]; exact hwr.symm))
    (ne_of_dn (w := cjP w) (r := r) (by rw [dn_cjP]; exact hwr)) _
    (fun h => hwS (mem_up.1 h)) (fun h => hrS (mem_up.1 h))
    (fun h => hwS (mem_up_cjP.1 h)) (fun h => hrS (mem_up_cjP.1 h)) e
  exact ⟨x, hx, by rw [ord_quo, h1, h3, sub_zero], by rw [ord_quo, h2, h4, sub_zero]⟩

variable [Finite F]

theorem card_cjP (w : Pl F (QE (f : K))) :
    Nat.card (cjP w).ResidueField = Nat.card w.ResidueField := by
  rw [card_res, card_res, cjP, TauCeti.Place.degree_smul]

theorem card_up {w : Pl F (QE (f : K))} (h : Split (QE (f : K)) (dn K w)) :
    Nat.card w.ResidueField = Nat.card (dn K w).ResidueField := by
  rw [card_res, card_res, deg_up (K := K) w, ine_of_split h rfl, mul_one]

/-- **The pair on the torus.** -/
theorem pair_torus (P : PairAt F (QE (f : K))) {q : ℕ} (hq : q.Prime)
    {w r : Pl F (QE (f : K))} (hw : cjP w ≠ w) (hr : cjP r ≠ r)
    (hwr : dn K w ≠ dn K r) {S : Finset (Pl F K)} (hwS : dn K w ∉ S) (hrS : dn K r ∉ S) (e : ℕ)
    (hd : q ∣ Nat.card w.ResidueField - 1) :
    ∃ x b : (QE (f : K))ˣ, x ∈ cong (up (QE (f : K)) S) e ∧ b ∈ cong (up (QE (f : K)) S) e ∧
      w.ord (quo x) = 1 ∧ w.ord b = 0 ∧ b ∉ lpow q w ∧ Orth q w (quo x) (cjU b)⁻¹ ∧
      ∀ u : Pl F (QE (f : K)), dn K u ≠ dn K w → dn K u ≠ dn K r → dn K u ∉ S →
        q ∣ Nat.card u.ResidueField - 1 → Orth q u (quo x) (quo b) := by
  obtain ⟨x, hx, hxw, hxr⟩ := exists_first hw hr hwr hwS hrS e
  have nd : ∀ u : Pl F (QE (f : K)), u.ord (quo x) = 1 → quo x ∉ odv q u := fun u h h' =>
    not_dvd_one hq (h ▸ mem_odv.1 h')
  obtain ⟨b, hb, hb0, hbn, hbo⟩ := P q hq (quo x) w r _ e (ne_of_dn hwr)
    (nd w hxw) (nd r hxr) (fun h => hwS (mem_up.1 h)) (fun h => hrS (mem_up.1 h)) hd
  have hc : ∀ u : Pl F (QE (f : K)), cjP u ≠ w → cjP u ≠ r → dn K u ∉ S →
      q ∣ Nat.card u.ResidueField - 1 → Orth q (cjP u) (quo x) b := fun u h1 h2 h3 h4 =>
    hbo _ h1 h2 (fun h => h3 (mem_up_cjP.1 h)) ((card_cjP u).symm ▸ h4)
  refine ⟨x, b, hx, hb, hxw, hb0, hbn, ?_, fun u h1 h2 h3 h4 => orth_quo ?_ ?_⟩
  · have := (orth_cjU (hc w hw (ne_cjP_of_dn hwr) hwS hd)).inv
    rwa [cjU_quo, inv_inv] at this
  · exact hbo u (ne_of_dn h1) (ne_of_dn h2) (fun h => h3 (mem_up.1 h)) h4
  · exact hc u (ne_cjP_of_dn h1) (ne_cjP_of_dn h2) h3 h4

end Pl

end

end Reciprocity
