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
public import CubicKernel.Metaplectic.Desc
public import CubicKernel.Algebra.Ram

@[expose] public section

/-!
# Cyclic cubic fields with prescribed splitting

Shanks' cubic `X³ - t X² - (t + 3) X - 1` with `t = a / b`, scaled to the monic integral
cubic `X³ - a X² - (a + 3b) b X - b³`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
set_option linter.style.haveILetI false
set_option linter.style.openClassical false

noncomputable section

namespace CubicKernel.Layers.NC

open WithZero IsDedekindDomain NumberField Polynomial CubicKernel.Defs CubicKernel.Core CubicKernel.Arith
open CubicKernel.Core.BN (Pl vl Abv Sm Nr Cyc3 cval cpoly Irr3)

/-! ### The polynomial -/

/-- The scaled Shanks cubic. -/
def sh {R : Type} [CommRing R] (a b x : R) : R :=
  x ^ 3 - a * x ^ 2 - (a + 3 * b) * b * x - b ^ 3

/-- Its coefficients in the convention of `cub`. -/
def shA (a : ℤ) : ℤ := -a
def shB (a b : ℤ) : ℤ := -((a + 3 * b) * b)
def shC (b : ℤ) : ℤ := -(b ^ 3)

theorem cub_sh {R : Type} [CommRing R] (a b : ℤ) (x : R) :
    cub ((shA a : ℤ) : R) (shB a b) (shC b) x = sh (a : R) b x := by
  simp only [cub, sh, shA, shB, shC]; push_cast; ring

/-- The polynomial. -/
def shP (a b : ℤ) : ℚ[X] := cpoly (a : ℚ) (-(((a : ℚ) + 3 * b) * b)) ((b : ℚ) ^ 3)

theorem aeval_shP {K : Type} [CommRing K] [Algebra ℚ K] (a b : ℤ) (x : K) :
    aeval x (shP a b) = sh (a : K) b x := by
  rw [shP, BN.aeval_cpoly]; simp only [cval, sh, map_neg, map_mul, map_add, map_pow,
    map_intCast, map_ofNat]; ring

/-- The second root. -/
def sh2 {K : Type} [Field K] (a b x : K) : K := (x ^ 2 - (a + b) * x - 2 * b ^ 2) / b

section Id
variable {K : Type} [Field K] {a b x : K}

theorem sh2_mul (hb : b ≠ 0) : b * sh2 a b x = x ^ 2 - (a + b) * x - 2 * b ^ 2 :=
  mul_div_cancel₀ _ hb

theorem sh_sh2 (hb : b ≠ 0) (h : sh a b x = 0) : sh a b (sh2 a b x) = 0 := by
  have e := sh2_mul (a := a) (x := x) hb
  generalize sh2 a b x = y at e ⊢
  unfold sh at h ⊢
  refine (mul_eq_zero.1 (?_ : b ^ 3 * _ = 0)).resolve_left (pow_ne_zero _ hb)
  rw [show b ^ 3 * (y ^ 3 - a * y ^ 2 - (a + 3 * b) * b * y - b ^ 3) =
    (b * y) ^ 3 - a * b * (b * y) ^ 2 - (a + 3 * b) * b * b ^ 2 * (b * y) - b ^ 6 by ring, e]
  linear_combination (x ^ 3 + (-2 * a - 3 * b) * x ^ 2 + (a ^ 2 + 3 * a * b) * x +
    (2 * a * b ^ 2 + 3 * b ^ 3)) * h

theorem sh_sh3 (hb : b ≠ 0) (h : sh a b x = 0) : sh a b (a - x - sh2 a b x) = 0 := by
  have e := sh2_mul (a := a) (x := x) hb
  generalize sh2 a b x = y at e ⊢
  unfold sh at h ⊢
  refine (mul_eq_zero.1 (?_ : b ^ 3 * _ = 0)).resolve_left (pow_ne_zero _ hb)
  rw [show b ^ 3 * ((a - x - y) ^ 3 - a * (a - x - y) ^ 2 - (a + 3 * b) * b * (a - x - y) - b ^ 3) =
    (b * a - b * x - b * y) ^ 3 - a * b * (b * a - b * x - b * y) ^ 2 -
      (a + 3 * b) * b * b ^ 2 * (b * a - b * x - b * y) - b ^ 6 by ring, e]
  linear_combination (-x ^ 3 + 2 * a * x ^ 2 + (-a ^ 2 + a * b + 3 * b ^ 2) * x +
    (-a ^ 2 * b - 3 * a * b ^ 2 - b ^ 3)) * h

/-- The three roots are distinct when the discriminant does not vanish. -/
theorem sh_ne (hb : b ≠ 0) (hd : a ^ 2 + 3 * a * b + 9 * b ^ 2 ≠ 0) (h : sh a b x = 0) :
    x ≠ sh2 a b x ∧ x ≠ a - x - sh2 a b x ∧ sh2 a b x ≠ a - x - sh2 a b x := by
  have e := sh2_mul (a := a) (x := x) hb
  generalize sh2 a b x = y at e ⊢
  unfold sh at h
  have e2 : x * y + x * (a - x - y) + y * (a - x - y) = -((a + 3 * b) * b) := by
    refine mul_left_cancel₀ (pow_ne_zero 2 hb) ?_
    rw [show b ^ 2 * (x * y + x * (a - x - y) + y * (a - x - y)) =
      b ^ 2 * (a * x - x ^ 2) + (a * b - b * x) * (b * y) - (b * y) ^ 2 by ring, e]
    linear_combination (a + b - x) * h
  have e3 : x * y * (a - x - y) = b ^ 3 := by linear_combination h + x * e2
  have key := BN.cdisc_eq x y (a - x - y)
  rw [show x + y + (a - x - y) = a by ring, e2, e3,
    show BN.cdisc a (-((a + 3 * b) * b)) (b ^ 3) = (b * (a ^ 2 + 3 * a * b + 9 * b ^ 2)) ^ 2 by
      unfold BN.cdisc; ring] at key
  have := pow_ne_zero 2 (mul_ne_zero hb hd)
  rw [key] at this
  simp only [ne_eq, pow_eq_zero_iff, mul_eq_zero, sub_eq_zero, not_or, OfNat.ofNat_ne_zero,
    not_false_eq_true] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

end Id

theorem sh_disc_ne (a : ℤ) {b : ℤ} (hb : b ≠ 0) : a ^ 2 + 3 * a * b + 9 * b ^ 2 ≠ 0 := by
  intro h
  have : 0 < b ^ 2 := by positivity
  nlinarith [sq_nonneg (2 * a + 3 * b)]

/-! ### Residue classes -/

/-- For every prime some Shanks cubic has no root. -/
theorem exists_inert (p : ℕ) [hp : Fact p.Prime] :
    ∃ t : ZMod p, ∀ x : ZMod p, sh t 1 x ≠ 0 := by
  classical
  by_contra! H
  choose x hx using H
  have hx' : ∀ t, x t ≠ 0 ∧ x t ≠ -1 := fun t => by
    have := hx t; unfold sh at this
    constructor <;> rintro e <;> rw [e] at this <;> exact one_ne_zero (by first | linear_combination -this | linear_combination this)
  have hinj : Function.Injective x := fun t s e => by
    have h1 := hx t; have h2 := hx s
    rw [← e] at h2
    unfold sh at h1 h2
    have : (t - s) * (x t * (x t + 1)) = 0 := by linear_combination h2 - h1
    rcases mul_eq_zero.1 this with h | h
    · exact sub_eq_zero.1 h
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd h (hx' t).1
      · exact absurd (eq_neg_of_add_eq_zero_left h) (hx' t).2
  obtain ⟨t, ht⟩ := Finite.injective_iff_surjective.1 hinj 0
  exact (hx' t).1 ht

theorem sh_scale {K : Type} [CommRing K] (t b x : K) : sh (t * b) b (b * x) = b ^ 3 * sh t 1 x := by
  unfold sh; ring

theorem inert_sh {p : ℕ} [Fact p.Prime] {a b : ℤ} {t : ZMod p}
    (ht : ∀ x : ZMod p, sh t 1 x ≠ 0) (hb : (b : ZMod p) ≠ 0) (ha : (a : ZMod p) = t * b) :
    InertMod p (shA a) (shB a b) (shC b) := fun z hz => by
  rw [cub_sh, ha, show z = b * (z / b) by field_simp, sh_scale] at hz
  exact ht _ ((mul_eq_zero.1 hz).resolve_left (pow_ne_zero _ hb))

theorem sh_no_root {p : ℕ} {a b : ℤ} (h : InertMod p (shA a) (shB a b) (shC b)) (x : ℚ) :
    sh (a : ℚ) b x ≠ 0 := fun hx => by
  have hi : IsIntegral ℤ x := BN.isIntegral_of_cval (a := (a : ℚ)) (b := -(((a : ℚ) + 3 * b) * b))
    (c := (b : ℚ) ^ 3) (isIntegral_intCast a)
    (by exact_mod_cast isIntegral_intCast (R := ℤ) (B := ℚ) (-((a + 3 * b) * b)))
    ((isIntegral_intCast b).pow 3) (by unfold cval; unfold sh at hx; linear_combination hx)
  obtain ⟨n, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi
  have hn : sh a b n = 0 := Int.cast_injective (α := ℚ) (by
    simp only [sh, algebraMap_int_eq, eq_intCast] at hx ⊢; push_cast; exact hx)
  refine h n ?_
  rw [cub_sh]
  have := congrArg (Int.castRingHom (ZMod p)) hn
  simpa [sh] using this

/-! ### The field -/

/-- A cyclic cubic field cut out by a scaled Shanks cubic. -/
structure CycF where
  L : Type
  [fld : Field L]
  [nf : NumberField L]
  σ : L ≃ₐ[ℚ] L
  cyc : Cyc3 σ
  a : ℤ
  b : ℤ
  θ : L
  root : sh (a : L) b θ = 0
  irr : Irr3 (shP a b)

attribute [instance] CycF.fld CycF.nf

theorem isGalois_of_three {L : Type} [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L]
    (hL : Module.finrank ℚ L = 3) {f g h : L →ₐ[ℚ] L} {θ : L} (h1 : f θ ≠ g θ)
    (h2 : f θ ≠ h θ) (h3 : g θ ≠ h θ) : IsGalois ℚ L := by
  classical
  apply IsGalois.of_card_aut_eq_finrank
  let S : Finset (L →ₐ[ℚ] L) := {f, g, h}
  have hS : S.card = 3 := Finset.card_eq_three.2 ⟨f, g, h, fun e => h1 (by rw [e]),
    fun e => h2 (by rw [e]), fun e => h3 (by rw [e]), rfl⟩
  rw [Nat.card_eq_fintype_card]
  refine le_antisymm AlgEquiv.card_le ?_
  rw [Fintype.card_congr (algEquivEquivAlgHom ℚ L).toEquiv, hL, ← hS]
  exact Finset.card_le_univ S

theorem irr3_shP {a b : ℤ} (h : ∀ x : ℚ, sh (a : ℚ) b x ≠ 0) : Irr3 (shP a b) :=
  BN.C3.irr3 (p := ⟨(a : ℚ), -(((a : ℚ) + 3 * b) * b), (b : ℚ) ^ 3⟩) fun x hx =>
    h x (by unfold cval at hx; unfold sh; simp only at hx; linear_combination hx)

theorem exists_hom_root {f : ℚ[X]} (hf : Irr3 f) {L : Type} [Field L] [Algebra ℚ L]
    (hL : Module.finrank ℚ L = 3) {θ : L} (hθ : aeval θ f = 0) {A : Type} [Field A]
    [Algebra ℚ A] {x : A} (hx : aeval x f = 0) : ∃ g : L →ₐ[ℚ] A, g θ = x := by
  refine ⟨(BN.liftR x hx).comp (BN.equivR hf hL θ hθ).symm.toAlgHom, ?_⟩
  have : (BN.equivR hf hL θ hθ).symm θ = AdjoinRoot.root f :=
    (AlgEquiv.symm_apply_eq _).2 (BN.liftR_root θ hθ).symm
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, this, BN.liftR_root]

theorem exists_adj {f : ℚ[X]} (hf : Irr3 f) : ∃ (L : Type) (_ : Field L) (_ : NumberField L)
    (θ : L), Module.finrank ℚ L = 3 ∧ aeval θ f = 0 := by
  have : Fact (Irreducible f) := ⟨hf.irr⟩
  have : Module.Finite ℚ (AdjoinRoot f) := (AdjoinRoot.powerBasis hf.monic.ne_zero).finite
  exact ⟨AdjoinRoot f, inferInstance, .of_module_finite ℚ _, AdjoinRoot.root f,
    BN.finrank_adjoinRoot hf, BN.aeval_root' _⟩

theorem isGalois_sh {a b : ℤ} (hb : b ≠ 0) (hf : Irr3 (shP a b)) {L : Type} [Field L]
    [NumberField L] (hL : Module.finrank ℚ L = 3) {θ : L} (hθ' : aeval θ (shP a b) = 0) :
    IsGalois ℚ L := by
  have hθ := (aeval_shP a b θ).symm.trans hθ'
  have hb' : (b : L) ≠ 0 := Int.cast_ne_zero.2 hb
  have hd : (a : L) ^ 2 + 3 * a * b + 9 * b ^ 2 ≠ 0 := by exact_mod_cast sh_disc_ne a hb
  obtain ⟨n1, n2, n3⟩ := sh_ne hb' hd hθ
  obtain ⟨g, hg⟩ := exists_hom_root hf hL hθ' ((aeval_shP a b _).trans (sh_sh2 hb' hθ))
  obtain ⟨k, hk⟩ := exists_hom_root hf hL hθ' ((aeval_shP a b _).trans (sh_sh3 hb' hθ))
  exact isGalois_of_three hL (f := AlgHom.id ℚ L) (g := g) (h := k) (θ := θ)
    (by rw [hg]; exact n1) (by rw [hk]; exact n2) (by rw [hg, hk]; exact n3)

theorem exists_cycF_of {a b : ℤ} (hb : b ≠ 0) (h : ∀ x : ℚ, sh (a : ℚ) b x ≠ 0) :
    ∃ E : CycF, E.a = a ∧ E.b = b := by
  have hf := irr3_shP h
  obtain ⟨L, _, _, θ, hL, hθ⟩ := exists_adj hf
  have := isGalois_sh hb hf hL hθ
  obtain ⟨σ, hσ⟩ := BN.exists_cyc3 (F := ℚ) (K := L) hL
  exact ⟨⟨L, σ, hσ, a, b, θ, (aeval_shP a b θ).symm.trans hθ, hf⟩, rfl, rfl⟩

namespace CycF

variable (E : CycF)

theorem aeval_θ : aeval E.θ (shP E.a E.b) = 0 := (aeval_shP _ _ _).trans E.root

theorem spl_of {v : Place} {r : Kv v} (hr : sh (E.a : Kv v) E.b r = 0) : BN.Spl ℚ E.L v :=
  BN.spl_of_root E.irr E.cyc.rank E.aeval_θ ((aeval_shP _ _ _).trans hr)

theorem exists_real : Nonempty (E.L →+* ℝ) := by
  have h0 : sh (E.a : ℝ) E.b 0 * sh (E.a : ℝ) E.b (-E.b) ≤ 0 := by
    rw [show sh (E.a : ℝ) E.b 0 * sh (E.a : ℝ) E.b (-E.b) = -((E.b : ℝ) ^ 3) ^ 2 by
      unfold sh; ring]
    exact neg_nonpos.2 (sq_nonneg _)
  have hc : ContinuousOn (sh (E.a : ℝ) E.b) (Set.uIcc 0 (-E.b)) := by unfold sh; fun_prop
  obtain ⟨r, -, hr⟩ : ∃ r ∈ Set.uIcc (0 : ℝ) (-E.b), sh (E.a : ℝ) E.b r = 0 := by
    refine intermediate_value_uIcc hc ?_
    rcases mul_nonpos_iff.1 h0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    exacts [Set.mem_uIcc.2 (.inr ⟨h2, h1⟩), Set.mem_uIcc.2 (.inl ⟨h1, h2⟩)]
  obtain ⟨g, -⟩ := exists_hom_root E.irr E.cyc.rank E.aeval_θ ((aeval_shP _ _ _).trans hr)
  exact ⟨g.toRingHom⟩

end CycF

/-! ### Choice of parameters -/

theorem exists_root_of_dvd {v : Place} {a b : ℤ} (ha : ¬ (v.prime : ℤ) ∣ a)
    (hb : (v.prime : ℤ) ∣ b) : ∃ r : Kv v, sh (a : Kv v) b r = 0 := by
  have hA : Valued.v (a : Kv v) = 1 := valued_eq_one (vdeep_intCast a) (mt vdeep_int_one.1 ha)
  have hB : VDeep v 1 (b : Kv v) := vdeep_int_one.2 hb
  have hB0 := vdeep_intCast (v := v) b
  have hl : VDeep v 0 ((a : Kv v) + 3 * b) :=
    VDeep.add (vdeep_intCast a) (VDeep.mul' (vdeep_ofNat 3) hB0)
  have hl1 : VDeep v 1 (((a : Kv v) + 3 * b) * b) := VDeep.mul0 hl hB
  have hc1 : VDeep v 1 ((b : Kv v) ^ 3) := by
    rw [pow_three]; exact VDeep.mul0' hB (VDeep.mul' hB0 hB0)
  obtain ⟨r, hr, -⟩ := hensel_monic (a := (a : Kv v)) (b := -(((a : Kv v) + 3 * b) * b))
    (c := (b : Kv v) ^ 3) (r := a) (vdeep_intCast a) (VDeep.neg (vdeep0_of_one hl1))
    (vdeep0_of_one hc1) (vdeep_intCast a)
    (by convert VDeep.sub (VDeep.neg (VDeep.mul0' hl1 (vdeep_intCast a))) hc1 using 1; ring)
    (by
      convert valued_eq_one_add (x := (a : Kv v) * (a : Kv v)) (by rw [map_mul, hA, one_mul])
        (VDeep.neg hl1) using 2
      ring)
  exact ⟨r, by unfold sh; linear_combination hr⟩

/-- A cyclic cubic field inert modulo the primes in `I` and split at the places in `S`. -/
theorem exists_cycF (I S : Finset Place) (hIS : ∀ v ∈ S, v ∉ I) :
    ∃ E : CycF, (∀ v ∈ I, InertMod v.prime (shA E.a) (shB E.a E.b) (shC E.b)) ∧
      ∀ v ∈ S, BN.Spl ℚ E.L v := by
  classical
  set b : ℕ := ∏ v ∈ S, v.prime with hbdef
  have hb : b ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => (prime_prime v).ne_zero
  obtain ⟨p₀, hp₀, hpp⟩ := Nat.exists_infinite_primes (b + 1)
  have hbS : ∀ v, v.prime ∣ b ↔ v ∈ S := fun v => by
    rw [hbdef, (prime_prime v).prime.dvd_finsetProd_iff]
    exact ⟨fun ⟨w, hw, h⟩ => prime_injective
      ((Nat.prime_dvd_prime_iff_eq (prime_prime v) (prime_prime w)).1 h) ▸ hw,
      fun h => ⟨v, h, dvd_rfl⟩⟩
  set I' := insert (placeOf p₀ hpp) I
  have hI' : ∀ v ∈ I', ¬ v.prime ∣ b := fun v hv hd => by
    rcases Finset.mem_insert.1 hv with rfl | hv
    · rw [prime_placeOf] at hd; have := Nat.le_of_dvd (Nat.pos_of_ne_zero hb) hd; omega
    · exact hIS v ((hbS v).1 hd) hv
  have key : ∀ v : Place, ∃ c : ℕ, (v ∈ S → c = 1) ∧
      (v ∉ S → InertMod v.prime (shA c) (shB c b) (shC b)) := fun v => by
    by_cases hv : v ∈ S
    · exact ⟨1, fun _ => rfl, fun h => absurd hv h⟩
    have := Fact.mk (prime_prime v)
    obtain ⟨t, ht⟩ := exists_inert v.prime
    refine ⟨(t * b).val, fun h => absurd h hv, fun _ => inert_sh ht ?_ (by simp)⟩
    rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]; exact mt (hbS v).1 hv
  choose c hc using key
  obtain ⟨a, ha⟩ := Nat.chineseRemainderOfFinset c Place.prime (I' ∪ S)
    (fun v _ => (prime_prime v).ne_zero)
    (fun v _ w _ h => (Nat.coprime_primes (prime_prime v) (prime_prime w)).2
      (mt prime_injective.eq_iff.1 h))
  have hcast : ∀ v ∈ I' ∪ S, (((a : ℤ)) : ZMod v.prime) = ((c v : ℤ) : ZMod v.prime) :=
    fun v hv => by
      rw [Int.cast_natCast, Int.cast_natCast, ZMod.natCast_eq_natCast_iff]; exact ha v hv
  have hin : ∀ v ∈ I', InertMod v.prime (shA a) (shB a b) (shC b) := fun v hv z => by
    rw [cub_sh, hcast v (Finset.mem_union_left _ hv), ← cub_sh]
    exact (hc v).2 (mt (hbS v).2 (hI' v hv)) z
  obtain ⟨E, hEa, hEb⟩ := exists_cycF_of (a := a) (b := b) (by exact_mod_cast hb)
    (sh_no_root (hin _ (Finset.mem_insert_self _ _)))
  refine ⟨E, fun v hv => hEa ▸ hEb ▸ hin v (Finset.mem_insert_of_mem hv), fun v hv => ?_⟩
  have h1 := hcast v (Finset.mem_union_right _ hv)
  rw [(hc v).1 hv] at h1
  have := Fact.mk (prime_prime v)
  obtain ⟨r, hr⟩ := exists_root_of_dvd (v := v) (a := a) (b := b)
    (ndvd_of_ne (by rw [h1]; simp)) (Int.natCast_dvd_natCast.2 ((hbS v).2 hv))
  exact E.spl_of (hEa ▸ hEb ▸ hr)

end CubicKernel.Layers.NC

end
