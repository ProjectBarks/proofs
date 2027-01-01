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

public import OddDegreeKernel.Covers.Sym
public import OddDegreeKernel.Orders.Val
public import TauCeti.NumberTheory.LocalField.PowerSubgroup.Basic
public import TauCeti.NumberTheory.LocalField.PowerSubgroup.Open
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import all OddDegreeKernel.Orders.Val
import all TauCeti.Algebra.Algebra.NatCast
import all TauCeti.Algebra.CharP.LocalRing
import all TauCeti.Algebra.Group.Hom.Instances
import all TauCeti.Algebra.Group.Hom.Lift
import all TauCeti.Algebra.Group.PowMonoidHom
import all TauCeti.Algebra.Group.PowerClassGroup.Basic
import all TauCeti.Algebra.Group.Subgroup.Map
import all TauCeti.Algebra.GroupWithZero.Units.Basic
import all TauCeti.Algebra.Order.Floor.Div
import all TauCeti.Algebra.Ring.Subgroup
import all TauCeti.Data.Int.WithZero
import all TauCeti.Data.Nat.Factorization.MulDvd
import all TauCeti.GroupTheory.Index.Basic
import all TauCeti.GroupTheory.Index.Map
import all TauCeti.GroupTheory.Index.NSmul
import all TauCeti.GroupTheory.OrderOfElement.Basic
import all TauCeti.GroupTheory.QuotientGroup.PowMonoidHom
import all TauCeti.NumberTheory.LocalField.AlgebraicExtension.Basic
import all TauCeti.NumberTheory.LocalField.FiniteExtension.Basic
import all TauCeti.NumberTheory.LocalField.GaloisAction
import all TauCeti.NumberTheory.LocalField.Henselian
import all TauCeti.NumberTheory.LocalField.IntegerRing.Basic
import all TauCeti.NumberTheory.LocalField.MultiplicativeGroup
import all TauCeti.NumberTheory.LocalField.NatCastValuation
import all TauCeti.NumberTheory.LocalField.NormalizedValuation
import all TauCeti.NumberTheory.LocalField.NormedField
import all TauCeti.NumberTheory.LocalField.PowerSubgroup.Basic
import all TauCeti.NumberTheory.LocalField.PowerSubgroup.Open
import all TauCeti.NumberTheory.LocalField.RamificationIndex
import all TauCeti.NumberTheory.LocalField.Teichmuller
import all TauCeti.NumberTheory.LocalField.Uniformizer
import all TauCeti.NumberTheory.LocalField.UnitFiltration.Basic
import all TauCeti.NumberTheory.LocalField.UnitFiltration.Graded
import all TauCeti.NumberTheory.LocalField.UnitFiltration.Pow.Basic
import all TauCeti.NumberTheory.LocalField.UnitsDecomposition
import all TauCeti.NumberTheory.Padics.PadicValNat
import all TauCeti.RingTheory.AdicCompletion.Pi
import all TauCeti.RingTheory.AdicCompletion.Pow
import all TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import all TauCeti.RingTheory.DiscreteValuationRing.Basic
import all TauCeti.RingTheory.DiscreteValuationRing.Uniformizer
import all TauCeti.RingTheory.Henselian.Teichmuller
import all TauCeti.RingTheory.Ideal.Operations
import all TauCeti.RingTheory.Regular.Pair
import all TauCeti.RingTheory.RootsOfUnity.Basic
import all TauCeti.RingTheory.RootsOfUnity.Finite
import all TauCeti.RingTheory.RootsOfUnity.Henselian
import all TauCeti.RingTheory.RootsOfUnity.IntegrallyClosed
import all TauCeti.RingTheory.RootsOfUnity.LocalRing
import all TauCeti.RingTheory.Subring.Torsion
import all TauCeti.RingTheory.Valuation.AbsoluteValue
import all TauCeti.RingTheory.Valuation.Discrete.Order
import all TauCeti.RingTheory.Valuation.Orthogonality
import all TauCeti.RingTheory.Valuation.RootMonic
import all TauCeti.RingTheory.Valuation.ValuativeRel.Action
import all TauCeti.RingTheory.Valuation.ValuativeRel.Basic
import all TauCeti.RingTheory.Valuation.ValuativeRel.Extension
import all TauCeti.Topology.Algebra.Group.Shear

/-! # Tame symbols on `ℚ_v` -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

noncomputable section

namespace CoverPart

open WithZero IsDedekindDomain OddDegreeKernel Inputs LayerPart.Ord

theorem vdeep_iff {v : Place} {n : ℤ} {x : Kv v} : VDeep v n x ↔ Valued.v x ≤ exp (-n) := Iff.rfl

theorem vdeep_swap {v : Place} {n : ℤ} {x y : Kv v} : VDeep v n (x - y) ↔ VDeep v n (y - x) := by
  rw [VDeep, VDeep, Valuation.map_sub_swap]

/-! ## Generic helpers -/

section Generic

variable {F : Type} [Field F] {n : ℕ}

open Classical in
/-- `x` as a unit, and `1` if `x = 0`. -/
def mkU (x : F) : Fˣ := if h : x = 0 then 1 else Units.mk0 x h

theorem coe_mkU {x : F} (h : x ≠ 0) : (mkU x : F) = x := by simp [mkU, h]

@[simp] theorem mkU_coe (x : Fˣ) : mkU (x : F) = x := Units.ext (coe_mkU x.ne_zero)

/-- `x` is an `n`-th power. -/
def Pw (n : ℕ) (x : Fˣ) : Prop := ∃ y : Fˣ, y ^ n = x

theorem pw_one : Pw n (1 : Fˣ) := ⟨1, one_pow _⟩
theorem Pw.mul {x y : Fˣ} (hx : Pw n x) (hy : Pw n y) : Pw n (x * y) :=
  let ⟨a, ha⟩ := hx; let ⟨b, hb⟩ := hy; ⟨a * b, by rw [mul_pow, ha, hb]⟩
theorem Pw.inv {x : Fˣ} (hx : Pw n x) : Pw n x⁻¹ := let ⟨a, ha⟩ := hx; ⟨a⁻¹, by rw [inv_pow, ha]⟩
theorem Pw.div {x y : Fˣ} (hx : Pw n x) (hy : Pw n y) : Pw n (x / y) := by
  rw [div_eq_mul_inv]; exact hx.mul hy.inv
theorem Pw.zpow {x : Fˣ} (hx : Pw n x) (k : ℤ) : Pw n (x ^ k) :=
  let ⟨a, ha⟩ := hx; ⟨a ^ k, by rw [← ha, ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul,
    ← _root_.zpow_mul, mul_comm]⟩

theorem pw_iff_range {x : Fˣ} : Pw n x ↔ x ∈ (powMonoidHom n : Fˣ →* Fˣ).range := Iff.rfl

theorem pw_iff {x : Fˣ} (hn : n ≠ 0) : Pw n x ↔ ∃ y : F, y ^ n = x := by
  refine ⟨fun ⟨y, h⟩ => ⟨y, by rw [← h]; simp⟩, fun ⟨y, h⟩ => ⟨Units.mk0 y ?_, Units.ext ?_⟩⟩
  · rintro rfl; rw [zero_pow hn] at h; exact x.ne_zero h.symm
  · simpa using h

/-- The symbol vanishes. -/
def SymZ (c : Fˣ → Fˣ → ZMod n) : Prop := ∀ s t, c s t = 0

namespace Sym

variable {c : Fˣ → Fˣ → ZMod n} (S : Sym c)
include S

theorem pw_right (s : Fˣ) {t : Fˣ} (h : Pw n t) : c s t = 0 := by
  obtain ⟨y, rfl⟩ := h; rw [S.pow_right, ZMod.natCast_self, zero_mul]

theorem pw_left {s : Fˣ} (h : Pw n s) (t : Fˣ) : c s t = 0 := by
  rw [S.skew, S.pw_right t h, neg_zero]

theorem cong_right (s : Fˣ) {t t' : Fˣ} (h : Pw n (t / t')) : c s t = c s t' := by
  have := S.pw_right s h; rwa [S.div_right, sub_eq_zero] at this

theorem cong_left {s s' : Fˣ} (h : Pw n (s / s')) (t : Fˣ) : c s t = c s' t := by
  rw [S.skew, S.cong_right t h, ← S.skew]

theorem self_odd (hodd : Odd n) (s : Fˣ) : c s s = 0 := by
  obtain ⟨k, hk⟩ := hodd
  have : (-1 : Fˣ) ^ n = -1 := Odd.neg_one_pow ⟨k, hk⟩
  rw [S.self_eq]; exact S.pw_right s ⟨-1, this⟩

end Sym

end Generic

/-! ## Units of `ℚ_v` -/

variable {v : Place} {q : ℕ}

/-- `x` is a unit of `ℤ_v`. -/
def IsU (x : (Kv v)ˣ) : Prop := Valued.v (x : Kv v) = 1

/-- The additive valuation. -/
def od (x : (Kv v)ˣ) : ℤ := -log (Valued.v (x : Kv v))

theorem valued_od (x : (Kv v)ˣ) : Valued.v (x : Kv v) = exp (-od x) := by
  rw [od, neg_neg, exp_log (by simp)]

theorem od_eq {x : (Kv v)ˣ} {k : ℤ} (h : Valued.v (x : Kv v) = exp (-k)) : od x = k := by
  rw [od, h, log_exp, neg_neg]

theorem od_mul (x y : (Kv v)ˣ) : od (x * y) = od x + od y :=
  od_eq (by rw [Units.val_mul, map_mul, valued_od x, valued_od y, neg_add, exp_add])

theorem od_zpow (x : (Kv v)ˣ) (k : ℤ) : od (x ^ k) = k * od x :=
  od_eq (by rw [Units.val_zpow_eq_zpow_val, map_zpow₀, valued_od x, ← exp_zsmul]; simp)

theorem od_pow (x : (Kv v)ˣ) (k : ℕ) : od (x ^ k) = k * od x := by
  rw [← zpow_natCast, od_zpow]

theorem od_one : od (1 : (Kv v)ˣ) = 0 := od_eq (by simp)

theorem od_inv (x : (Kv v)ˣ) : od x⁻¹ = -od x := by
  have := od_mul x x⁻¹; rw [mul_inv_cancel, od_one] at this; omega

theorem od_div (x y : (Kv v)ˣ) : od (x / y) = od x - od y := by
  rw [div_eq_mul_inv, od_mul, od_inv, sub_eq_add_neg]

theorem isU_iff {x : (Kv v)ˣ} : IsU x ↔ od x = 0 := by
  rw [IsU, valued_od x, ← exp_zero, exp_inj, neg_eq_zero]

theorem IsU.mul {x y : (Kv v)ˣ} (hx : IsU x) (hy : IsU y) : IsU (x * y) := by
  rw [isU_iff] at *; rw [od_mul, hx, hy, add_zero]
theorem IsU.inv {x : (Kv v)ˣ} (hx : IsU x) : IsU x⁻¹ := by
  rw [isU_iff] at *; rw [od_inv, hx, neg_zero]
theorem IsU.div {x y : (Kv v)ˣ} (hx : IsU x) (hy : IsU y) : IsU (x / y) := by
  rw [isU_iff] at *; rw [od_div, hx, hy, sub_zero]
theorem IsU.pow {x : (Kv v)ˣ} (hx : IsU x) (k : ℕ) : IsU (x ^ k) := by
  rw [isU_iff] at *; rw [od_pow, hx, mul_zero]
theorem isU_one : IsU (1 : (Kv v)ˣ) := isU_iff.2 od_one
theorem IsU.neg {x : (Kv v)ˣ} (hx : IsU x) : IsU (-x) := by
  rw [IsU, Units.val_neg, Valuation.map_neg]; exact hx
theorem IsU.int {x : (Kv v)ˣ} (hx : IsU x) : VDeep v 0 (x : Kv v) := vdeep_zero_iff.2 (le_of_eq hx)

theorem Pw.dvd_od {x : (Kv v)ˣ} (h : Pw q x) : (q : ℤ) ∣ od x := by
  obtain ⟨y, rfl⟩ := h; rw [od_pow]; exact dvd_mul_right _ _

/-- The uniformizer `p`. -/
def pu (v : Place) : (Kv v)ˣ := Units.mk0 (v.prime : Kv v) prime_ne_zero'

theorem coe_pu : (pu v : Kv v) = v.prime := rfl

theorem od_pu : od (pu v) = 1 := od_eq valued_prime

theorem isU_div_pu (x : (Kv v)ˣ) : IsU (x / pu v ^ od x) := by
  rw [isU_iff, od_div, od_zpow, od_pu]; ring

theorem isU_of_prin {x : (Kv v)ˣ} (h : VDeep v 1 ((x : Kv v) - 1)) : IsU x := by
  have h0 : VDeep v 0 (x : Kv v) := by simpa using vd_add (vd_mono h zero_le_one) vdeep_one
  refine valued_eq_one h0 fun h1 => not_vdeep_one (x := (1 : Kv v)) (map_one _) ?_
  simpa using vd_sub h1 h

/-! ## Powers -/

theorem pw_of_filt {i : ℕ} (hi : 1 ≤ i)
    (hle : TauCeti.unitFiltration (Kv v) i ≤ (powMonoidHom q : (Kv v)ˣ →* (Kv v)ˣ).range)
    {x : (Kv v)ˣ} (h : VDeep v i ((x : Kv v) - 1)) : Pw q x :=
  hle ((HeightOneSpectrum.mem_unitFiltration_adicCompletion_iff v).2
    ⟨isU_of_prin (vd_mono h (by exact_mod_cast hi)), h⟩)

/-- Sufficiently deep principal units are `q`-th powers. -/
theorem exists_pw_depth (v : Place) (hq : q ≠ 0) :
    ∃ k : ℕ, ∀ x : (Kv v)ˣ, VDeep v k ((x : Kv v) - 1) → Pw q x := by
  have hn : (q : Kv v) ≠ 0 := Nat.cast_ne_zero.2 hq
  set e := TauCeti.natCastValuation (Kv v) q hn
  exact ⟨e + 1 + e, fun x => pw_of_filt (by omega)
    (TauCeti.unitFiltration_le_range_powMonoidHom hn (i := e + 1) fun p hp hpK hpn =>
      TauCeti.natCastValuation_lt_sub_one_mul_of_lt_of_dvd hn (Nat.lt_succ_self _) hp hpK hpn)⟩

theorem tame_of_ne (hq : q.Prime) (h : v.prime ≠ q) : ¬ v.prime ∣ q :=
  fun hd => h ((Nat.prime_dvd_prime_iff_eq (prime_prime v) hq).1 hd)

theorem pw_of_prin (hq : ¬ v.prime ∣ q) {x : (Kv v)ˣ} (h : VDeep v 1 ((x : Kv v) - 1)) :
    Pw q x := by
  refine pw_of_filt (i := 1) le_rfl
    (TauCeti.unitFiltration_one_le_range_powMonoidHom_of_isUnit ?_) (by exact_mod_cast h)
  rw [HeightOneSpectrum.isUnit_natCast_integer_adicCompletion_iff, asIdeal_eq,
    Ideal.mem_span_singleton]
  intro hd
  apply hq
  have := map_dvd Rat.ringOfIntegersEquiv hd
  rw [map_natCast, map_natCast] at this
  exact_mod_cast this

/-- Congruence modulo `p`. -/
def Cg (x y : (Kv v)ˣ) : Prop := VDeep v 1 ((x : Kv v) - y)

theorem Cg.refl (x : (Kv v)ˣ) : Cg x x := by simp [Cg, VDeep]
theorem Cg.symm {x y : (Kv v)ˣ} (h : Cg x y) : Cg y x := vdeep_swap.1 h
theorem Cg.trans {x y z : (Kv v)ˣ} (h : Cg x y) (h' : Cg y z) : Cg x z := by
  simpa [Cg] using vd_add h h'
theorem Cg.mul {x y x' y' : (Kv v)ˣ} (h : Cg x y) (h' : Cg x' y') (hx' : IsU x') (hy : IsU y) :
    Cg (x * x') (y * y') := by
  unfold Cg at *
  rw [Units.val_mul, Units.val_mul, show (x : Kv v) * x' - y * y' =
    (x - y) * x' + y * (x' - y') by ring]
  exact vd_add (vd_mul0' h hx'.int) (vd_mul0 hy.int h')
theorem Cg.neg {x y : (Kv v)ˣ} (h : Cg x y) : Cg (-x) (-y) := by
  unfold Cg at *; rw [Units.val_neg, Units.val_neg, neg_sub_neg]; exact vdeep_swap.1 h
theorem Cg.pow {x y : (Kv v)ˣ} (h : Cg x y) (hx : IsU x) (hy : IsU y) (k : ℕ) :
    Cg (x ^ k) (y ^ k) := by
  induction k with
  | zero => simpa using Cg.refl (1 : (Kv v)ˣ)
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul h hx (hy.pow k)

theorem prin_div {x y : (Kv v)ˣ} {k : ℤ} (hy : IsU y) :
    VDeep v k (((x / y : (Kv v)ˣ) : Kv v) - 1) ↔ VDeep v k ((x : Kv v) - y) := by
  rw [Units.val_div_eq_div_val, div_sub_one y.ne_zero, VDeep, VDeep, map_div₀,
    show Valued.v (y : Kv v) = 1 from hy, div_one]

theorem Cg.pw (hq : ¬ v.prime ∣ q) {x y : (Kv v)ˣ} (h : Cg x y) (hy : IsU y) : Pw q (x / y) :=
  pw_of_prin hq ((prin_div hy).2 h)

theorem Cg.pw_iff (hq : ¬ v.prime ∣ q) {x y : (Kv v)ˣ} (h : Cg x y) (hy : IsU y) :
    Pw q x ↔ Pw q y :=
  ⟨fun hx => by simpa using hx.div (h.pw hq hy), fun hx => by simpa using (h.pw hq hy).mul hx⟩

/-! ## Residues -/

/-- An integer as a unit of `ℚ_v`. -/
def iu (v : Place) (z : ℤ) : (Kv v)ˣ := mkU (z : Kv v)

theorem ne_zero_of_ndvd {z : ℤ} (h : ¬ (v.prime : ℤ) ∣ z) : (z : Kv v) ≠ 0 := by
  rw [Int.cast_ne_zero]; rintro rfl; exact h (dvd_zero _)

theorem coe_iu {z : ℤ} (h : ¬ (v.prime : ℤ) ∣ z) : (iu v z : Kv v) = z :=
  coe_mkU (ne_zero_of_ndvd h)

theorem vdeep_int_one {z : ℤ} : VDeep v 1 (z : Kv v) ↔ (v.prime : ℤ) ∣ z := by
  simpa using vdeep_intCast_iff (v := v) z 1

theorem isU_iu {z : ℤ} (h : ¬ (v.prime : ℤ) ∣ z) : IsU (iu v z) := by
  rw [IsU, coe_iu h]; exact valued_eq_one (vdeep_intCast z) (mt vdeep_int_one.1 h)

theorem cg_iu {z w : ℤ} (hz : ¬ (v.prime : ℤ) ∣ z) (hw : ¬ (v.prime : ℤ) ∣ w) :
    Cg (iu v z) (iu v w) ↔ (z : ZMod v.prime) = w := by
  rw [Cg, coe_iu hz, coe_iu hw, ← Int.cast_sub, vdeep_int_one,
    ZMod.intCast_eq_intCast_iff_dvd_sub, dvd_sub_comm]

theorem ndvd_of_ne {z : ℤ} (h : (z : ZMod v.prime) ≠ 0) : ¬ (v.prime : ℤ) ∣ z :=
  mt (ZMod.intCast_zmod_eq_zero_iff_dvd z v.prime).2 h

theorem ne_of_ndvd {z : ℤ} (h : ¬ (v.prime : ℤ) ∣ z) : (z : ZMod v.prime) ≠ 0 :=
  mt (ZMod.intCast_zmod_eq_zero_iff_dvd z v.prime).1 h

/-- A lift of a residue class. -/
def lfU (v : Place) (r : (ZMod v.prime)ˣ) : (Kv v)ˣ := iu v ((r : ZMod v.prime).val : ℕ)

theorem cast_val [NeZero v.prime] (r : ZMod v.prime) : (((r.val : ℕ) : ℤ) : ZMod v.prime) = r := by
  simp

section Res

variable [Fact v.prime.Prime]

theorem ndvd_val (r : (ZMod v.prime)ˣ) : ¬ (v.prime : ℤ) ∣ (((r : ZMod v.prime).val : ℕ) : ℤ) :=
  ndvd_of_ne (by rw [cast_val]; exact r.ne_zero)

theorem isU_lfU (r : (ZMod v.prime)ˣ) : IsU (lfU v r) := isU_iu (ndvd_val r)

theorem coe_lfU (r : (ZMod v.prime)ˣ) : (lfU v r : Kv v) = ((r : ZMod v.prime).val : ℕ) := by
  rw [lfU, coe_iu (ndvd_val r), Int.cast_natCast]

/-- `r` is the residue of `x`. -/
def Rs (x : (Kv v)ˣ) (r : (ZMod v.prime)ˣ) : Prop := Cg x (lfU v r)

theorem cg_int {z w : ℤ} {x y : (Kv v)ˣ} (hx : (x : Kv v) = z) (hy : (y : Kv v) = w)
    (h : (z : ZMod v.prime) = w) : Cg x y := by
  rw [Cg, hx, hy, ← Int.cast_sub, vdeep_int_one]
  exact dvd_sub_comm.1 ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h)

theorem coe_lfU' (r : (ZMod v.prime)ˣ) :
    (lfU v r : Kv v) = ((((r : ZMod v.prime).val : ℕ) : ℤ) : Kv v) := coe_iu (ndvd_val r)

theorem rs_int {z : ℤ} {x : (Kv v)ˣ} {r : (ZMod v.prime)ˣ} (hx : (x : Kv v) = z)
    (h : (z : ZMod v.prime) = r) : Rs x r := cg_int hx (coe_lfU' r) (by rw [cast_val, h])

theorem rs_one : Rs (1 : (Kv v)ˣ) 1 := rs_int (z := 1) (by simp) (by simp)

theorem Rs.mul {x y : (Kv v)ˣ} {r s : (ZMod v.prime)ˣ} (hx : Rs x r) (hy : Rs y s)
    (hyu : IsU y) : Rs (x * y) (r * s) :=
  (Cg.mul hx hy hyu (isU_lfU r)).trans (cg_int (z := ((r : ZMod v.prime).val : ℕ) *
    ((s : ZMod v.prime).val : ℕ)) (by rw [Units.val_mul, coe_lfU', coe_lfU', Int.cast_mul])
    (coe_lfU' _) (by rw [Int.cast_mul, cast_val, cast_val, cast_val, Units.val_mul]))

theorem Rs.pow {x : (Kv v)ˣ} {r : (ZMod v.prime)ˣ} (hx : Rs x r) (hxu : IsU x) (k : ℕ) :
    Rs (x ^ k) (r ^ k) := by
  induction k with
  | zero => simpa using rs_one
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul hx hxu

theorem Rs.neg {x : (Kv v)ˣ} {r : (ZMod v.prime)ˣ} (hx : Rs x r) : Rs (-x) (-r) :=
  (Cg.neg hx).trans (cg_int (z := -((r : ZMod v.prime).val : ℕ))
    (by rw [Units.val_neg, coe_lfU', Int.cast_neg]) (coe_lfU' _)
    (by rw [Int.cast_neg, cast_val, cast_val, Units.val_neg]))

theorem Rs.cg {x y : (Kv v)ˣ} {r : (ZMod v.prime)ˣ} (hx : Rs x r) (hy : Rs y r) : Cg x y :=
  Cg.trans hx (Cg.symm hy)

theorem Rs.unique {x : (Kv v)ˣ} {r s : (ZMod v.prime)ˣ} (hx : Rs x r) (hy : Rs x s) : r = s := by
  have := (cg_iu (ndvd_val r) (ndvd_val s)).1 ((Cg.symm hx).trans hy)
  rw [cast_val, cast_val] at this; exact Units.ext this

theorem exists_rs {x : (Kv v)ˣ} (hx : IsU x) : ∃ r, Rs x r := by
  obtain ⟨z, hz⟩ := exists_zint_near hx.int 1
  rw [Nat.cast_one] at hz
  have hnd : ¬ (v.prime : ℤ) ∣ z := fun hd =>
    not_vdeep_one hx (by simpa using vd_add hz (vdeep_int_one.2 hd))
  refine ⟨Units.mk0 _ (ne_of_ndvd hnd), Cg.trans (y := iu v z) ?_ (rs_int (coe_iu hnd) rfl)⟩
  rwa [Cg, coe_iu hnd]

theorem Rs.pw_iff (hq : ¬ v.prime ∣ q) (hq0 : q ≠ 0) {x : (Kv v)ˣ} {r : (ZMod v.prime)ˣ}
    (hx : Rs x r) : Pw q x ↔ ∃ s, s ^ q = r := by
  constructor
  · rintro ⟨y, rfl⟩
    have hy : IsU y := by
      rw [isU_iff]
      have hxu : IsU (y ^ q) := by
        have h0 : VDeep v 0 ((y ^ q : (Kv v)ˣ) : Kv v) := by
          simpa using vd_add (vd_mono hx zero_le_one) (isU_lfU r).int
        exact valued_eq_one h0 fun h1 => not_vdeep_one (isU_lfU r) (by simpa using vd_sub h1 hx)
      rw [isU_iff, od_pow] at hxu
      exact (mul_eq_zero.1 hxu).resolve_left (by exact_mod_cast hq0)
    obtain ⟨s, hs⟩ := exists_rs hy
    exact ⟨s, (hs.pow hy q).unique hx⟩
  · rintro ⟨s, rfl⟩
    have hs : Rs (lfU v s) s := Cg.refl _
    exact (Cg.pw_iff hq (hx.cg (hs.pow (isU_lfU s) q)) ((isU_lfU s).pow q)).2 ⟨_, rfl⟩

end Res

section Res2

variable [Fact v.prime.Prime]

theorem exists_gen (v : Place) [Fact v.prime.Prime] :
    ∃ g : (ZMod v.prime)ˣ, ∀ r, ∃ m : ℕ, g ^ m = r := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod v.prime)ˣ)
  exact ⟨g, fun r => (Submonoid.mem_powers_iff _ _).1 (mem_powers_iff_mem_zpowers.2 (hg r))⟩

theorem card_res : Nat.card (ZMod v.prime)ˣ = v.prime - 1 := by
  rw [Nat.card_units, Nat.card_zmod]

theorem pow_card_res (r : (ZMod v.prime)ˣ) : r ^ (v.prime - 1) = 1 := by
  rw [← card_res]; exact pow_card_eq_one'

/-- If `q ∤ p - 1`, every unit is a `q`-th power. -/
theorem pw_of_not_dvd' (hq : q.Prime) (ht : ¬ v.prime ∣ q) (hd : ¬ q ∣ v.prime - 1)
    {x : (Kv v)ˣ} (hx : IsU x) : Pw q x := by
  obtain ⟨r, hr⟩ := exists_rs hx
  refine (hr.pw_iff ht hq.ne_zero).2 ?_
  have hc : Nat.Coprime q (Nat.card (ZMod v.prime)ˣ) := by
    rw [card_res]; exact (Nat.Prime.coprime_iff_not_dvd hq).2 hd
  exact (powCoprime hc.symm).surjective r

end Res2

theorem pw_of_not_dvd (hq : q.Prime) (ht : ¬ v.prime ∣ q) (hd : ¬ q ∣ v.prime - 1)
    {x : (Kv v)ˣ} (hx : IsU x) : Pw q x :=
  have := Fact.mk (prime_prime v); pw_of_not_dvd' hq ht hd hx

namespace Sym

variable {c : (Kv v)ˣ → (Kv v)ˣ → ZMod q} (S : Sym c)
include S

section
variable [Fact v.prime.Prime]

theorem rs_right (ht : ¬ v.prime ∣ q) (s : (Kv v)ˣ) {x : (Kv v)ˣ} {r : (ZMod v.prime)ˣ}
    (hx : Rs x r) : c s x = c s (lfU v r) := S.cong_right s (Cg.pw ht hx (isU_lfU r))

theorem rs_left (ht : ¬ v.prime ∣ q) {x : (Kv v)ˣ} {r : (ZMod v.prime)ˣ}
    (hx : Rs x r) (t : (Kv v)ˣ) : c x t = c (lfU v r) t := S.cong_left (Cg.pw ht hx (isU_lfU r)) t

theorem lf_pow_right (ht : ¬ v.prime ∣ q) (s : (Kv v)ˣ) (r : (ZMod v.prime)ˣ) (m : ℕ) :
    c s (lfU v (r ^ m)) = m * c s (lfU v r) := by
  have hs : Rs (lfU v r) r := Cg.refl _
  rw [← S.rs_right ht s (hs.pow (isU_lfU r) m), S.pow_right]

theorem lf_pow_left (ht : ¬ v.prime ∣ q) (r : (ZMod v.prime)ˣ) (m : ℕ) (t : (Kv v)ˣ) :
    c (lfU v (r ^ m)) t = m * c (lfU v r) t := by
  have hs : Rs (lfU v r) r := Cg.refl _
  rw [← S.rs_left ht (hs.pow (isU_lfU r) m), S.pow_left]

theorem lf_one_right (ht : ¬ v.prime ∣ q) (s : (Kv v)ˣ) : c s (lfU v 1) = 0 := by
  rw [← S.rs_right ht s rs_one, S.one_right]

theorem lf_mul_right (ht : ¬ v.prime ∣ q) (s : (Kv v)ˣ) (r r' : (ZMod v.prime)ˣ) :
    c s (lfU v (r * r')) = c s (lfU v r) + c s (lfU v r') := by
  have h : ∀ r, Rs (lfU v r) r := fun r => Cg.refl _
  rw [← S.rs_right ht s ((h r).mul (h r') (isU_lfU r')), S.mul_right]

end
end Sym

/-- For `q = 2`, the symbol of a generator with itself vanishes. -/
theorem gen_self_two [Fact v.prime.Prime] (ht : ¬ v.prime ∣ 2) {c : (Kv v)ˣ → (Kv v)ˣ → ZMod 2}
    (S : Sym c) {g : (ZMod v.prime)ˣ} (hg : ∀ r, ∃ m : ℕ, g ^ m = r) :
    c (lfU v g) (lfU v g) = 0 := by
  classical
  by_contra hne
  let χ : (ZMod v.prime)ˣ → ZMod 2 := fun r => c (lfU v g) (lfU v r)
  have hχ : ∀ r s, χ (r * s) = χ r + χ s := S.lf_mul_right ht _
  have hχ1 : χ 1 = 0 := S.lf_one_right ht _
  have hχn : χ (-1) = 1 := by
    have : χ (-1) ≠ 0 := by
      change c _ _ ≠ 0; rwa [← S.rs_right ht _ rs_one.neg, ← S.self_eq]
    revert this; generalize χ (-1) = z; revert z; decide
  -- `χ` determines the symbol
  have hdet : ∀ r s, c (lfU v r) (lfU v s) = χ r * χ s := by
    intro r s
    obtain ⟨m, rfl⟩ := hg r
    obtain ⟨l, rfl⟩ := hg s
    have hgg : c (lfU v g) (lfU v g) = 1 := by
      revert hne; generalize c (lfU v g) (lfU v g) = z; revert z; decide
    simp only [χ, S.lf_pow_left ht, S.lf_pow_right ht, hgg]; ring
  let χ' : ZMod v.prime → ZMod 2 := fun x => if h : x = 0 then 0 else χ (Units.mk0 x h)
  have hχ' : ∀ r : (ZMod v.prime)ˣ, χ' r = χ r := fun r => by simp [χ', r.ne_zero]
  have hex : ∃ k : ℕ, χ' k = 1 := ⟨((g : ZMod v.prime)).val, by
    rw [ZMod.natCast_zmod_val, hχ']
    change c _ _ = 1
    revert hne; generalize c (lfU v g) (lfU v g) = z; revert z; decide⟩
  have hk : χ' (Nat.find hex) = 1 := Nat.find_spec hex
  have hklt : Nat.find hex < v.prime := lt_of_le_of_lt (Nat.find_min' hex (m :=
    ((g : ZMod v.prime)).val) (by
    rw [ZMod.natCast_zmod_val, hχ']
    change c _ _ = 1
    revert hne; generalize c (lfU v g) (lfU v g) = z; revert z; decide)) (ZMod.val_lt _)
  have hprev : ∀ j < Nat.find hex, χ' j = 0 := fun j hj => by
    have := Nat.find_min hex hj
    revert this; generalize χ' j = z; revert z; decide
  generalize Nat.find hex = k at hk hklt hprev
  obtain _ | _ | j := k
  · simp [χ'] at hk
  · rw [Nat.cast_one, ← Units.val_one, hχ', hχ1] at hk; exact zero_ne_one hk
  have hj := hprev (j + 1) (by omega)
  have hk0 : ((j + 1 + 1 : ℕ) : ZMod v.prime) ≠ 0 := fun h => by simp [χ', h] at hk
  have hj0 : ((j + 1 : ℕ) : ZMod v.prime) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => by have := Nat.le_of_dvd (by omega) h; omega
  let r := Units.mk0 _ hk0
  let t := Units.mk0 _ hj0
  have hr : χ r = 1 := (hχ' r).symm.trans hk
  have ht' : χ t = 0 := (hχ' t).symm.trans hj
  have hnd : ¬ (v.prime : ℤ) ∣ ((j + 1 + 1 : ℕ) : ℤ) := ndvd_of_ne (by rwa [Int.cast_natCast])
  have hnd' : ¬ (v.prime : ℤ) ∣ -((j + 1 : ℕ) : ℤ) :=
    ndvd_of_ne (by rwa [Int.cast_neg, Int.cast_natCast, neg_ne_zero])
  have h1 : Rs (iu v ((j + 1 + 1 : ℕ) : ℤ)) r := rs_int (coe_iu hnd) (Int.cast_natCast _)
  have h2 : Rs (iu v (-((j + 1 : ℕ) : ℤ))) (-1 * t) := rs_int (coe_iu hnd') (by simp [t])
  have h3 := S.st _ _ (show ((iu v (-((j + 1 : ℕ) : ℤ)) : (Kv v)ˣ) : Kv v) =
    1 - (iu v ((j + 1 + 1 : ℕ) : ℤ) : (Kv v)ˣ) by rw [coe_iu hnd, coe_iu hnd']; push_cast; ring)
  rw [S.rs_left ht h1, S.rs_right ht _ h2, hdet, hr, hχ, hχn, ht'] at h3
  exact absurd h3 (by decide)

namespace Sym

variable {c : (Kv v)ˣ → (Kv v)ˣ → ZMod q} (S : Sym c)
include S

/-- Tame symbols vanish on pairs of units. -/
theorem units (hq : q.Prime) (ht : ¬ v.prime ∣ q) {x y : (Kv v)ˣ} (hx : IsU x) (hy : IsU y) :
    c x y = 0 := by
  have := Fact.mk (prime_prime v)
  obtain ⟨g, hg⟩ := exists_gen v
  have h0 : c (lfU v g) (lfU v g) = 0 := by
    rcases hq.eq_two_or_odd' with rfl | hodd
    · exact gen_self_two ht S hg
    · exact S.self_odd hodd _
  obtain ⟨r, hr⟩ := exists_rs hx
  obtain ⟨s, hs⟩ := exists_rs hy
  obtain ⟨m, rfl⟩ := hg r
  obtain ⟨l, rfl⟩ := hg s
  rw [S.rs_left ht hr, S.rs_right ht _ hs, S.lf_pow_left ht, S.lf_pow_right ht, h0]; simp

theorem unit_right (hq : q.Prime) (ht : ¬ v.prime ∣ q) (x : (Kv v)ˣ) {y : (Kv v)ˣ}
    (hy : IsU y) : c x y = od x * c (pu v) y := by
  have := S.units hq ht (isU_div_pu x) hy
  rwa [S.div_left, S.zpow_left, sub_eq_zero] at this

theorem unit_left (hq : q.Prime) (ht : ¬ v.prime ∣ q) {x : (Kv v)ˣ} (hx : IsU x)
    (y : (Kv v)ˣ) : c x y = od y * c x (pu v) := by
  rw [S.skew, S.unit_right hq ht y hx, S.skew (pu v) x]; ring

theorem zero_of_dvd (hq : q.Prime) (ht : ¬ v.prime ∣ q) {x y : (Kv v)ˣ}
    (hx : (q : ℤ) ∣ od x) (hy : (q : ℤ) ∣ od y) : c x y = 0 := by
  have h1 := S.unit_right hq ht x (isU_div_pu y)
  have h2 := S.unit_left hq ht (isU_div_pu x) (pu v ^ od y)
  rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hx, zero_mul, S.div_right, sub_eq_zero] at h1
  rw [od_zpow, od_pu, mul_one, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hy, zero_mul,
    S.div_left, sub_eq_zero] at h2
  rw [h1, h2]
  obtain ⟨k, hk⟩ := hx
  rw [hk, S.zpow_left, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self]; simp

theorem symZ_of_pu (hq : q.Prime) (ht : ¬ v.prime ∣ q)
    (h : ∀ u, IsU u → c (pu v) u = 0) : SymZ c := by
  have hR : ∀ x u, IsU u → c x u = 0 := fun x u hu => by
    rw [S.unit_right hq ht x hu, h u hu, mul_zero]
  have hL : ∀ u y, IsU u → c u y = 0 := fun u y hu => by rw [S.skew, hR y u hu, neg_zero]
  have hpp : c (pu v) (pu v) = 0 := by rw [S.self_eq]; exact h _ isU_one.neg
  intro x y
  have h1 := hR x _ (isU_div_pu y)
  have h2 := hL _ (pu v ^ od y) (isU_div_pu x)
  rw [S.div_right, sub_eq_zero] at h1
  rw [S.div_left, sub_eq_zero] at h2
  rw [h1, h2, S.zpow_left, S.zpow_right, hpp]; simp

theorem symZ_of_not_dvd (hq : q.Prime) (ht : ¬ v.prime ∣ q) (hd : ¬ q ∣ v.prime - 1) :
    SymZ c := S.symZ_of_pu hq ht fun _ hu => S.pw_right _ (pw_of_not_dvd hq ht hd hu)

/-- A tame symbol vanishing on a pair of valuation prime to `q` and a unit that is no
`q`-th power vanishes. -/
theorem symZ_of (hq : q.Prime) (ht : ¬ v.prime ∣ q) {a u : (Kv v)ˣ} (ha : ¬ (q : ℤ) ∣ od a)
    (hu : IsU u) (hnu : ¬ Pw q u) (h0 : c a u = 0) : SymZ c := by
  have := Fact.mk (prime_prime v)
  have := Fact.mk hq
  rw [S.unit_right hq ht a hu] at h0
  have h0' := (mul_eq_zero.1 h0).resolve_left (mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ha)
  obtain ⟨g, hg⟩ := exists_gen v
  obtain ⟨r, hr⟩ := exists_rs hu
  rw [hr.pw_iff ht hq.ne_zero] at hnu
  obtain ⟨m, rfl⟩ := hg r
  rw [S.rs_right ht _ hr, S.lf_pow_right ht] at h0'
  have hm : (m : ZMod q) ≠ 0 := fun e => by
    obtain ⟨j, rfl⟩ := (ZMod.natCast_eq_zero_iff _ _).1 e
    exact hnu ⟨g ^ j, by rw [← pow_mul, mul_comm]⟩
  have hg0 := (mul_eq_zero.1 h0').resolve_left hm
  refine S.symZ_of_pu hq ht fun w hw => ?_
  obtain ⟨s, hs⟩ := exists_rs hw
  obtain ⟨l, rfl⟩ := hg s
  rw [S.rs_right ht _ hs, S.lf_pow_right ht, hg0, mul_zero]

end Sym

end CoverPart

end
