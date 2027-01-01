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
public import DegreeSixKernel.KernelCore.Defs
public import DegreeSixKernel.KernelCore.Gr.Group
public import DegreeSixKernel.KernelCore.Gr.Abs.Build
public import DegreeSixKernel.KernelCore.Ord.Norm
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-!
# The local groups and the adelic system of a setup
-/

set_option linter.unusedSectionVars false

set_option autoImplicit false

namespace KernelCore.Gr

open DegreeSixKernel KernelCore NumberField IsDedekindDomain Module TensorProduct Filter Topology
open Abs

noncomputable section

/-! ## Valuations -/

theorem natCast_ne_zero' (v : Place) {n : ℕ} (hn : n ≠ 0) : (n : Kv v) ≠ 0 := by
  rw [← map_natCast (algebraMap ℚ (Kv v))]
  exact (map_ne_zero _).2 (Nat.cast_ne_zero.2 hn)

theorem prime_prime (v : Place) : v.prime.Prime := Rat.HeightOneSpectrum.prime_natGenerator v

theorem prime_ne_zero (v : Place) : (v.prime : Kv v) ≠ 0 :=
  natCast_ne_zero' v (prime_prime v).ne_zero

theorem valued_natCast (v : Place) (n : ℕ) :
    Valued.v (n : Kv v) = v.intValuation (n : 𝓞 ℚ) := by
  rw [← valued_algebraMap]; simp

theorem valued_prime (v : Place) : Valued.v (v.prime : Kv v) = WithZero.exp (-1 : ℤ) := by
  rw [valued_natCast]
  refine v.intValuation_singleton (Nat.cast_ne_zero.2 (prime_prime v).ne_zero) ?_
  ext r
  obtain ⟨z, rfl⟩ := (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).symm.surjective r
  rw [Ideal.mem_span_singleton, ← map_natCast (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).symm,
    map_dvd_iff, ← Ideal.mem_span_singleton, Rat.HeightOneSpectrum.span_natGenerator]
  have := Ideal.apply_mem_of_equiv_iff (f := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ))
    (I := v.asIdeal) (x := (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).symm z)
  rw [RingEquiv.apply_symm_apply] at this
  exact this.symm

theorem valued_prime_pow (v : Place) (k : ℕ) :
    Valued.v ((v.prime : Kv v) ^ k) = WithZero.exp (-(k : ℤ)) := by
  rw [map_pow, valued_prime, ← WithZero.exp_nsmul]; simp

theorem valued_of_factorization (v : Place) {n : ℕ} (hn : n ≠ 0) :
    Valued.v (n : Kv v) = WithZero.exp (-(n.factorization v.prime : ℤ)) := by
  have hnd := Nat.not_dvd_ordCompl (prime_prime v) hn
  conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self n v.prime]
  rw [Nat.cast_mul, Nat.cast_pow, map_mul, valued_prime_pow, valued_natCast,
    HeightOneSpectrum.intValuation_eq_one_iff.2 (mt (prime_dvd_iff v _).2 hnd), mul_one]

theorem vdeep_zero {v : Place} {x : Kv v} : VDeep v 0 x ↔ x ∈ Ov v := by
  simp [VDeep, HeightOneSpectrum.mem_adicCompletionIntegers]

theorem vdeep_iff {v : Place} {k : ℕ} {t : Kv v} (ht : Valued.v t = WithZero.exp (-(k : ℤ)))
    (x : Kv v) : VDeep v k x ↔ t⁻¹ * x ∈ Ov v := by
  rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_mul, map_inv₀, ht, VDeep,
    inv_mul_le_iff₀ (zero_lt_iff.2 WithZero.exp_ne_zero), mul_one]

theorem vdeep_pow_iff {v : Place} (k : ℕ) (x : Kv v) :
    VDeep v k x ↔ ((v.prime : Kv v) ^ k)⁻¹ * x ∈ Ov v := vdeep_iff (valued_prime_pow v k) x

theorem vdeep_add {v : Place} {k : ℤ} {x y : Kv v} (hx : VDeep v k x) (hy : VDeep v k y) :
    VDeep v k (x + y) := (Valuation.map_add _ _ _).trans (max_le hx hy)

theorem vdeep_neg {v : Place} {k : ℤ} {x : Kv v} (hx : VDeep v k x) : VDeep v k (-x) := by
  rwa [VDeep, Valuation.map_neg]

theorem vdeep_mul_right {v : Place} {k : ℤ} {x y : Kv v} (hx : VDeep v k x) (hy : y ∈ Ov v) :
    VDeep v k (x * y) := by
  rw [VDeep, map_mul]; exact (mul_le_of_le_one_right' hy).trans hx

theorem vdeep_null {v : Place} (k : ℤ) : VDeep v k 0 := by simp [VDeep]

open Classical in
/-- The places dividing `n`. -/
def placesOf (n : ℕ) : Finset Place :=
  n.primeFactors.attach.image fun p =>
    Rat.HeightOneSpectrum.primesEquiv.symm ⟨p.1, Nat.prime_of_mem_primeFactors p.2⟩

open Classical in
theorem mem_placesOf {n : ℕ} (hn : n ≠ 0) {v : Place} : v ∈ placesOf n ↔ v.prime ∣ n := by
  simp only [placesOf, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Nat.mem_primeFactors]
  constructor
  · rintro ⟨p, ⟨hp, hd, -⟩, rfl⟩
    have : Place.prime (Rat.HeightOneSpectrum.primesEquiv.symm ⟨p, hp⟩ : Place) = p :=
      congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply _)
    rwa [this]
  · intro h
    exact ⟨v.prime, ⟨prime_prime v, h, hn⟩, Rat.HeightOneSpectrum.primesEquiv.symm_apply_apply v⟩

/-! ## Local coordinates -/

namespace Frame

variable {D : Type} [DivisionRing D] [Algebra ℚ D] {O : Submodule ℤ D} (F : Frame O)

/-- Coordinates on `R ⊗ D`. -/
def lc (R : Type) [CommRing R] [Algebra ℚ R] : R ⊗[ℚ] D ≃ₗ[R] (Fin F.n → R) :=
  (F.b.baseChange R).equivFun

variable {R : Type} [CommRing R] [Algebra ℚ R]

theorem lc_tmul (r : R) (x : D) (i : Fin F.n) :
    F.lc R (r ⊗ₜ x) i = r * algebraMap ℚ R (F.b.repr x i) := by
  simp [lc, Algebra.smul_def, mul_comm]

theorem sum_lc (x : R ⊗[ℚ] D) : ∑ i, F.lc R x i • ((1 : R) ⊗ₜ[ℚ] F.b i) = x := by
  conv_rhs => rw [← (F.b.baseChange R).sum_repr x]
  simp only [Basis.baseChange_apply]; rfl

theorem lc_b_mem {v : Place} {x : D} (hx : x ∈ O) (i : Fin F.n) :
    algebraMap ℚ (Kv v) (F.b.repr x i) ∈ Ov v := by
  obtain ⟨z, hz⟩ := (F.mem_iff x).1 hx i
  rw [← hz, map_intCast]; exact intCast_mem _ z

end Frame

variable (Z : Setup)

/-- The basis of `O`. -/
abbrev fr : Frame Z.O := frame Z.maxO.1

/-- Local coordinates. -/
abbrev lco (v : Place) : Z.Dv v ≃ₗ[Kv v] (Fin (fr Z).n → Kv v) := (fr Z).lc (Kv v)

variable {Z} {v : Place}

theorem lco_loc (x : Z.D) (i) : lco Z v (Z.loc v x) i = algebraMap ℚ (Kv v) ((fr Z).b.repr x i) :=
  ((fr Z).lc_tmul 1 x i).trans (one_mul _)

theorem inOv_iff {k : ℕ} {x : Z.Dv v} : Z.InOv v k x ↔ ∀ i, VDeep v k (lco Z v x i) := by
  constructor
  · intro h
    induction h using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨r, hr, y, hy, rfl⟩ := hx
      intro i
      rw [map_smul, Pi.smul_apply, smul_eq_mul, lco_loc]
      exact vdeep_mul_right hr ((fr Z).lc_b_mem hy i)
    | zero => intro i; rw [map_zero]; exact vdeep_null _
    | add x y _ _ hx hy => intro i; rw [map_add]; exact vdeep_add (hx i) (hy i)
    | neg x _ hx => intro i; rw [map_neg]; exact vdeep_neg (hx i)
  · intro h
    rw [← (fr Z).sum_lc x]
    exact sum_mem fun i _ => AddSubgroup.subset_closure ⟨_, h i, _, (fr Z).b_mem i, rfl⟩

theorem inOv_zero (k : ℕ) : Z.InOv v k 0 := zero_mem _

theorem inOv_add {k : ℕ} {x y : Z.Dv v} (hx : Z.InOv v k x) (hy : Z.InOv v k y) :
    Z.InOv v k (x + y) := add_mem hx hy

theorem inOv_neg {k : ℕ} {x : Z.Dv v} (hx : Z.InOv v k x) : Z.InOv v k (-x) := neg_mem hx

theorem inOv_sub {k : ℕ} {x y : Z.Dv v} (hx : Z.InOv v k x) (hy : Z.InOv v k y) :
    Z.InOv v k (x - y) := sub_mem hx hy

theorem inOv_smul {k : ℕ} {r : Kv v} (hr : VDeep v k r) {x : Z.D} (hx : x ∈ Z.O) :
    Z.InOv v k (r • Z.loc v x) := AddSubgroup.subset_closure ⟨r, hr, x, hx, rfl⟩

theorem inOv_loc {x : Z.D} (hx : x ∈ Z.O) : Z.InOv v 0 (Z.loc v x) := by
  simpa using inOv_smul (v := v) (k := 0) (r := 1) (vdeep_zero.2 (one_mem _)) hx

theorem inOv_one : Z.InOv v 0 1 := inOv_loc Z.maxO.1.one_mem

/-- `p^k O_v`. -/
theorem inOv_iff_smul {k : ℕ} {t : Kv v} (ht : Valued.v t = WithZero.exp (-(k : ℤ)))
    {x : Z.Dv v} : Z.InOv v k x ↔ Z.InOv v 0 (t⁻¹ • x) := by
  rw [inOv_iff, inOv_iff]
  refine forall_congr' fun i => ?_
  rw [vdeep_iff ht, map_smul, Nat.cast_zero, vdeep_zero]; rfl

theorem inOv_pow_iff {k : ℕ} {x : Z.Dv v} :
    Z.InOv v k x ↔ Z.InOv v 0 (((v.prime : Kv v) ^ k)⁻¹ • x) :=
  inOv_iff_smul (valued_prime_pow v k)

theorem inOv_smul_mem {r : Kv v} (hr : r ∈ Ov v) {x : Z.Dv v} (hx : Z.InOv v 0 x) :
    Z.InOv v 0 (r • x) := by
  rw [inOv_iff] at hx ⊢
  intro i
  rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  exact vdeep_mul_right (hx i) hr

theorem inOv_mul {x y : Z.Dv v} (hx : Z.InOv v 0 x) (hy : Z.InOv v 0 y) : Z.InOv v 0 (x * y) := by
  rw [inOv_iff] at hx hy
  rw [← (fr Z).sum_lc x, ← (fr Z).sum_lc y, Finset.sum_mul_sum]
  refine sum_mem (f := fun i => _) fun i _ => sum_mem fun j _ => ?_
  rw [smul_mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  exact inOv_smul (k := 0) (vdeep_mul_right (hx i) (vdeep_zero.1 (hy j)))
    (Z.maxO.1.mul_mem _ ((fr Z).b_mem i) _ ((fr Z).b_mem j))

theorem inOv_mul_left {k : ℕ} {x y : Z.Dv v} (hx : Z.InOv v 0 x) (hy : Z.InOv v k y) :
    Z.InOv v k (x * y) := by
  rw [inOv_pow_iff] at hy ⊢; rw [← mul_smul_comm]; exact inOv_mul hx hy

theorem inOv_mul_right {k : ℕ} {x y : Z.Dv v} (hx : Z.InOv v k x) (hy : Z.InOv v 0 y) :
    Z.InOv v k (x * y) := by
  rw [inOv_pow_iff] at hx ⊢; rw [← smul_mul_assoc]; exact inOv_mul hx hy

theorem exists_pow_smul_inOv (x : Z.Dv v) : ∃ k : ℕ, Z.InOv v 0 ((v.prime : Kv v) ^ k • x) := by
  choose k hk using fun i => exists_pow_mul_mem_Ov v (lco Z v x i)
  refine ⟨Finset.univ.sup k, inOv_iff.2 fun i => ?_⟩
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := k) (Finset.mem_univ i))
  rw [map_smul, Nat.cast_zero, vdeep_zero, hj, pow_add, Pi.smul_apply, smul_eq_mul,
    mul_right_comm]
  exact mul_mem (hk i) (pow_mem (natCast_mem _ _) _)

theorem eq_zero_of_inOv {x : Z.Dv v} (h : ∀ k, Z.InOv v k x) : x = 0 := by
  refine (lco Z v).map_eq_zero_iff.1 (funext fun i => ?_)
  by_contra hne
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 hne) (norm_prime_lt_one v)
  have : ‖lco Z v x i‖ ≤ ‖(v.prime : Kv v) ^ k‖ := by
    rw [Valued.toNormedField.norm_le_iff, valued_prime_pow]; exact inOv_iff.1 (h k) i
  rw [norm_pow] at this
  exact absurd (this.trans_lt hk) (lt_irrefl _)

/-! ## Local groups -/

@[simp] theorem lval_mul (g h : Z.Gv v) : Z.lval (g * h) = Z.lval g * Z.lval h := rfl
@[simp] theorem lval_one : Z.lval (1 : Z.Gv v) = 1 := rfl
@[simp] theorem lval_mul_inv (g : Z.Gv v) : Z.lval g * Z.lval g⁻¹ = 1 := (g : (Z.Dv v)ˣ).mul_inv
@[simp] theorem lval_inv_mul (g : Z.Gv v) : Z.lval g⁻¹ * Z.lval g = 1 := (g : (Z.Dv v)ˣ).inv_mul
@[simp] theorem lval_toLoc (g : Z.G) : Z.lval (Z.toLoc v g) = Z.loc v (val g) := rfl

theorem Gv_ext {g h : Z.Gv v} (e : Z.lval g = Z.lval h) : g = h := Subtype.ext (Units.ext e)

theorem inK_zero_iff {g : Z.Gv v} : Z.InK v 0 g ↔ Z.InOv v 0 (Z.lval g) :=
  ⟨fun h => by simpa using inOv_add h inOv_one, fun h => inOv_sub h inOv_one⟩

theorem conj_sub_one (g h : Z.Gv v) :
    Z.lval (g * h * g⁻¹) - 1 = Z.lval g * (Z.lval h - 1) * Z.lval g⁻¹ := by
  rw [mul_sub, sub_mul, mul_one, lval_mul_inv]; rfl

theorem inK_inv_mul_iff {k : ℕ} {g h : Z.Gv v} (hg : Z.InK v 0 g) (hg' : Z.InK v 0 g⁻¹) :
    Z.InK v k (g⁻¹ * h) ↔ Z.InOv v k (Z.lval h - Z.lval g) := by
  constructor
  · intro H
    have : Z.lval h - Z.lval g = Z.lval g * (Z.lval (g⁻¹ * h) - 1) := by
      rw [mul_sub, mul_one, ← lval_mul, mul_inv_cancel_left]
    rw [this]; exact inOv_mul_left (inK_zero_iff.1 hg) H
  · intro H
    have : Z.lval (g⁻¹ * h) - 1 = Z.lval g⁻¹ * (Z.lval h - Z.lval g) := by
      rw [mul_sub, lval_inv_mul]; rfl
    rw [Setup.InK, this]; exact inOv_mul_left (inK_zero_iff.1 hg') H

theorem exists_conj_inK (g : Z.Gv v) (k : ℕ) :
    ∃ l : ℕ, ∀ h, Z.InK v l h → Z.InK v k (g * h * g⁻¹) := by
  obtain ⟨a, ha⟩ := exists_pow_smul_inOv (Z.lval g)
  obtain ⟨b, hb⟩ := exists_pow_smul_inOv (Z.lval g⁻¹)
  refine ⟨a + b + k, fun h hh => ?_⟩
  have hp := prime_ne_zero v
  have := inOv_mul_right (inOv_mul_left ha (inOv_pow_iff.1 hh)) hb
  rw [Setup.InK, conj_sub_one, inOv_pow_iff]
  convert this using 1
  rw [smul_mul_smul_comm, smul_mul_smul_comm]
  congr 1
  field_simp
  ring

/-- `K_v(k)` as a subgroup. -/
def Kloc (hO : OrderApi Z) (v : Place) (k : ℕ) : Subgroup (Z.Gv v) := (hO.subgroup v k).choose

theorem mem_Kloc {hO : OrderApi Z} {k : ℕ} {g : Z.Gv v} : g ∈ Kloc hO v k ↔ Z.InK v k g :=
  (hO.subgroup v k).choose_spec.1 g

theorem conj_mem_Kloc {hO : OrderApi Z} {k : ℕ} {c g : Z.Gv v} (hc : Z.InK v 0 c)
    (hg : g ∈ Kloc hO v k) : c * g * c⁻¹ ∈ Kloc hO v k :=
  (hO.subgroup v k).choose_spec.2 c g hc hg

/-- A level: a nonzero natural number. -/
abbrev Lev : Type := {n : ℕ // n ≠ 0}

/-- The level `1`. -/
def lev1 : Lev := ⟨1, one_ne_zero⟩

/-- The level `p^k`. -/
def levPow (v : Place) (k : ℕ) : Lev := ⟨v.prime ^ k, pow_ne_zero _ (prime_prime v).ne_zero⟩

theorem levPow_fac (v : Place) (k : ℕ) : (levPow v k).1.factorization v.prime = k := by
  simp [levPow, Nat.factorization_pow, (prime_prime v).factorization_self]

theorem inKn_one {g : Z.Gv v} : Z.InKn v 1 g ↔ Z.InK v 0 g := by simp [Setup.InKn]

theorem fac_le_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (p : ℕ) :
    m.factorization p ≤ (m * n).factorization p := by
  rw [Nat.factorization_mul hm hn]; simp

theorem finite_not_inOv (x : Z.D) : {v : Place | ¬ Z.InOv v 0 (Z.loc v x)}.Finite := by
  obtain ⟨m, hm, hx⟩ := (fr Z).exists_zsmul_mem x
  refine (placesOf m).finite_toSet.subset fun v hv => (mem_placesOf hm).2 (by_contra fun hd => ?_)
  have := inOv_smul_mem (inv_natCast_mem_Ov hd) (inOv_loc (Z := Z) hx)
  have hm' : (m : Kv v) ≠ 0 := natCast_ne_zero' v hm
  rw [natCast_zsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul (Kv v), smul_smul,
    inv_mul_cancel₀ hm', one_smul] at this
  exact hv this

variable (Z) in
/-- The adelic system of `Z`. -/
def sys (hO : OrderApi Z) : Sys Place Lev Z.G Z.Gv where
  K v n := Kloc hO v (n.1.factorization v.prime)
  one := lev1
  le_one v n g hg := mem_Kloc.2 (hO.anti v _ _ g (by simp [lev1]) (mem_Kloc.1 hg))
  inter m n := ⟨⟨m.1 * n.1, mul_ne_zero m.2 n.2⟩, fun v g hg =>
    ⟨mem_Kloc.2 (hO.anti v _ _ g (fac_le_mul m.2 n.2 _) (mem_Kloc.1 hg)),
      mem_Kloc.2 (hO.anti v _ _ g (by
        change _ ≤ (m.1 * n.1).factorization _
        rw [mul_comm]; exact fac_le_mul n.2 m.2 _) (mem_Kloc.1 hg))⟩⟩
  supp n := placesOf n.1
  supp_spec n v hv := by
    rw [Nat.factorization_eq_zero_of_not_dvd (mt (mem_placesOf n.2).2 hv)]
    simp [lev1]
  normal v n k hk h hh := conj_mem_Kloc (inKn_one.1 (mem_Kloc.1 hk)) hh
  conj v g n := by
    obtain ⟨l, hl⟩ := exists_conj_inK g (n.1.factorization v.prime)
    exact ⟨levPow v l, fun h hh => mem_Kloc.2 (hl h (by
      have := mem_Kloc.1 hh; rwa [levPow_fac] at this))⟩
  sep v g hg := Gv_ext (sub_eq_zero.1 (eq_zero_of_inOv fun k => by
    have := mem_Kloc.1 (hg (levPow v k)); rwa [levPow_fac] at this))
  loc := Z.toLoc
  fin g := (finite_not_inOv (Z := Z) (val g)).subset fun v hv h =>
    hv (mem_Kloc.2 (inKn_one.2 (inK_zero_iff.2 h)))

variable {hO : OrderApi Z}

theorem mem_sysK {n : Lev} {g : Z.Gv v} : g ∈ (sys Z hO).K v n ↔ Z.InKn v n.1 g := mem_Kloc (hO := hO)

theorem mem_sysK1 {g : Z.Gv v} : g ∈ (sys Z hO).K v (sys Z hO).one ↔ Z.InK v 0 g :=
  (mem_Kloc (hO := hO)).trans inKn_one

theorem sys_loc (v : Place) (g : Z.G) : (sys Z hO).loc v g = Z.toLoc v g := rfl

theorem inNO_iff_inOv (hO : OrderApi Z) {n : ℕ} (hn : n ≠ 0) (x : Z.D) :
    Z.InNO n x ↔ ∀ v, Z.InOv v (n.factorization v.prime) (Z.loc v x) := hO.inNO_iff n hn x

theorem gamma_eq (hO : OrderApi Z) : arith Z.φ Z.maxO.1 ∅ = (sys Z hO).gam (sys Z hO).one := by
  ext g
  rw [hO.mem_gamma, hO.inNO_iff 1 one_ne_zero, Sys.mem_gam]
  refine forall_congr' fun v => ?_
  rw [mem_sysK1, inK_zero_iff, Nat.factorization_one]; rfl

theorem mem_gam_iff (n : Lev) (g : Z.G) :
    g ∈ (sys Z hO).gam n ↔ Z.InNO n.1 (val g - 1) := by
  rw [hO.inNO_iff n.1 n.2
, Sys.mem_gam]
  refine forall_congr' fun v => ?_
  rw [mem_sysK, sys_loc, Setup.InKn, Setup.InK, lval_toLoc, map_sub, map_one]

/-! ## Compactness -/

/-- The reduced norm in coordinates is continuous. -/
theorem continuous_nrd (Z : Setup) (v : Place) :
    Continuous fun c : Fin (fr Z).n → Kv v => KernelCore.Ord.nrdB ((lco Z v).symm c) := by
  let _ : TopologicalSpace (Z.Dv v) := moduleTopology (Kv v) (Z.Dv v)
  have : IsModuleTopology (Kv v) (Z.Dv v) := ⟨rfl⟩
  have : IsTopologicalRing (Z.Dv v) := IsModuleTopology.isTopologicalRing (Kv v) (Z.Dv v)
  have h1 : Continuous ((lco Z v).symm : _ → Z.Dv v) :=
    IsModuleTopology.continuous_of_linearMap (lco Z v).symm.toLinearMap
  have h2 : Continuous (KernelCore.Ord.co (Z := Z) (Kv v) : Z.Dv v → _) :=
    IsModuleTopology.continuous_of_linearMap (KernelCore.Ord.co (Z := Z) (Kv v)).toLinearMap
  simp only [KernelCore.Ord.nrdB_apply, ← MvPolynomial.eval_map]
  exact (MvPolynomial.continuous_eval _).comp (h2.comp h1)

/-- The local coordinates of integral elements. -/
def box0 (Z : Setup) (v : Place) : Set (Fin (fr Z).n → Kv v) := Set.univ.pi fun _ => Ov v

theorem lco_mem_box0 {x : Z.Dv v} : lco Z v x ∈ box0 Z v ↔ Z.InOv v 0 x := by
  simp [box0, inOv_iff, vdeep_zero]

theorem isOpen_box0 : IsOpen (box0 Z v) :=
  isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ov v

variable (Z) in
/-- Compactness of the groups `K_v`. -/
def cpt (hO : OrderApi Z) : (sys Z hO).Cpt :=
  { W := fun v => Fin (fr Z).n → Kv v
    emb := fun v g => lco Z v (Z.lval g)
    C := fun v => box0 Z v ∩ {c | KernelCore.Ord.nrdB ((lco Z v).symm c) = 1}
    compact := fun v => (isCompact_univ_pi fun _ => isCompact_Ov v).inter_right
      (isClosed_eq (continuous_nrd Z v) continuous_const)
    mem := fun v g hg => ⟨lco_mem_box0.2 (inK_zero_iff.1 (mem_sysK1.1 hg)), by
      simp only [Set.mem_ofPred_eq, LinearEquiv.symm_apply_apply]
      exact (KernelCore.Ord.nrdBase_eq_one_iff _).1 g.2⟩
    lift := fun v w hw => by
      have hc : IsClosed (box0 Z v ∩ {c | KernelCore.Ord.nrdB ((lco Z v).symm c) = 1}) :=
        (isClosed_set_pi fun _ _ => (isCompact_Ov v).isClosed).inter
          (isClosed_eq (continuous_nrd Z v) continuous_const)
      obtain ⟨h1, h2⟩ := closure_minimal (t := box0 Z v ∩
        {c | KernelCore.Ord.nrdB ((lco Z v).symm c) = 1}) (by
          rintro _ ⟨g, hg, rfl⟩
          refine ⟨lco_mem_box0.2 (inK_zero_iff.1 (mem_sysK1.1 hg)), ?_⟩
          simp only [Set.mem_ofPred_eq, LinearEquiv.symm_apply_apply]
          exact (KernelCore.Ord.nrdBase_eq_one_iff _).1 g.2) hc hw
      have h2 : KernelCore.Ord.nrdB ((lco Z v).symm w) = 1 := h2
      obtain ⟨u, hu⟩ := KernelCore.Ord.isUnit_of_nrdB (x := (lco Z v).symm w) (by rw [h2]; exact one_ne_zero)
      refine ⟨⟨u, (KernelCore.Ord.nrdBase_eq_one_iff _).2 (by
        change KernelCore.Ord.nrdB (u : Z.Dv v) = 1; rw [hu, h2])⟩, mem_sysK1.2 (inK_zero_iff.2 ?_), ?_⟩
      · change Z.InOv v 0 (u : Z.Dv v)
        rw [hu, ← lco_mem_box0, LinearEquiv.apply_symm_apply]; exact h1
      · change lco Z v (u : Z.Dv v) = w
        rw [hu, LinearEquiv.apply_symm_apply]
    ind := fun v n g hg => by
      let t : Kv v := (v.prime : Kv v) ^ n.1.factorization v.prime
      refine ⟨(fun c => t⁻¹ • (c - lco Z v (Z.lval g))) ⁻¹' box0 Z v,
        (isOpen_box0.preimage (by fun_prop)).mem_nhds ?_, fun h _ hh => ?_⟩
      · simp only [Set.mem_preimage, sub_self, smul_zero]
        exact fun i _ => zero_mem (Ov v)
      · have hg' := mem_sysK1.1 (inv_mem hg)
        refine mem_sysK.2 ((inK_inv_mul_iff (mem_sysK1.1 hg) hg').2 (inOv_pow_iff.2 ?_))
        rw [← lco_mem_box0, map_smul, map_sub]; exact hh }

end

end KernelCore.Gr
end
