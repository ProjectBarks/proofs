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

public import SuperApproximation.Adjoint.Group
public import SuperApproximation.Adjoint.Center
public import SuperApproximation.SumProduct.Quot

/-!
# Places: `p`-adic fields with a normalized valuation and an integral basis
-/

@[expose] public section

set_option linter.all false

namespace SumProduct

open Finset
open Calculus.Ad (Ds Dv PVec sn sn_mul sn_one sn_nonneg sn_pow sn_smul sn_zsmul sn_inv sn_pos
  sn_add_le ds_trace EvB exists_nat_ds)
open Calculus (p_pos one_lt_p p_ne)
set_option linter.style.openClassical false
open scoped Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

/-! ### The valuation of `ℚ_p` -/

/-- The valuation of `ℚ_p`. -/
def vq (p : ℕ) [Fact p.Prime] : VF ℚ_[p] where
  D := Ds
  π := p
  π_ne := p_ne
  mono := Ds.mono
  add := Ds.add
  neg := Ds.neg
  mul := Ds.mul
  one := Ds.one
  inv := Ds.inv
  zpow := Ds.zpow
  sep h := by
    by_contra h0
    obtain ⟨i, -, hi⟩ := Ds.exists_val h0
    exact hi (h _)
  bdd := Ds.exists_bound

/-! ### The interface -/

/-- A `p`-adic field with normalized valuation `V`, ramification index `e`, degree `d`,
residue field size `q` and coordinates `co` identifying `O` with `ℤ_p^d`. -/
structure Pl where
  p : ℕ
  [hp : Fact p.Prime]
  L : Type
  [fld : Field L]
  [alg : Algebra ℚ_[p] L]
  V : VF L
  d : ℕ
  e : ℕ
  d_pos : 0 < d
  e_pos : 0 < e
  e_le : e ≤ d
  co : L ≃ₗ[ℚ_[p]] PVec p d
  co_iff : ∀ (n : ℤ) (x : L), V.D (e * n) x ↔ Dv n (co x)
  smul : ∀ (n i : ℤ) (r : ℚ_[p]) (x : L), Ds n r → V.D i x → V.D (e * n + i) (r • x)

attribute [instance] Pl.hp Pl.fld Pl.alg

namespace Pl
variable (P : Pl)

/-- The size of the residue field. -/
def q : ℕ := Nat.card (P.V.Q 0 1)

/-- `log p / e`: the logarithmic size of one step of the valuation, per unit of residue degree. -/
def lp : ℝ := Real.log P.p / P.e

theorem d_iff0 (x : P.L) : P.V.D 0 x ↔ Dv 0 (P.co x) := by simpa using P.co_iff 0 x

theorem co_symm_iff (n : ℤ) (r : PVec P.p P.d) : P.V.D (P.e * n) (P.co.symm r) ↔ Dv n r := by
  rw [P.co_iff, LinearEquiv.apply_symm_apply]

theorem ex_p : P.V.Ex P.e (P.p : P.L) := by
  have h1 : (P.p : P.L) = (P.p : ℚ_[P.p]) ^ (1 : ℤ) • (1 : P.L) := by simp [Algebra.smul_def]
  have h2 : (P.p : ℚ_[P.p]) ^ (-1 : ℤ) • (P.p : P.L) = 1 := by
    rw [h1, smul_smul, ← zpow_add₀ p_ne]; simp
  refine ⟨by rw [h1]; simpa using P.smul 1 0 _ _ (Ds.zpow 1) P.V.one, fun h => P.V.not_one ?_⟩
  have := P.smul (-1) _ _ _ (Ds.zpow (-1)) h
  rwa [h2, show (P.e : ℤ) * -1 + (P.e + 1) = 1 by ring] at this

end Pl

/-! ### Reduction of `ℤ_p` modulo `p^n` -/

section Red
variable {p : ℕ} [hp : Fact p.Prime]

/-- Reduction modulo `p^n`. -/
def zred (n : ℕ) (r : ℚ_[p]) : ZMod (p ^ n) :=
  if h : ‖r‖ ≤ 1 then PadicInt.toZModPow n ⟨r, h⟩ else 0

theorem zred_coe (n : ℕ) (z : ℤ_[p]) : zred n (z : ℚ_[p]) = PadicInt.toZModPow n z := by
  rw [zred, dite_eq_left (show ‖(z : ℚ_[p])‖ ≤ 1 from z.2)]; rfl

theorem zred_add (n : ℕ) {r s : ℚ_[p]} (hr : Ds 0 r) (hs : Ds 0 s) :
    zred n (r + s) = zred n r + zred n s := by
  obtain ⟨r, rfl⟩ := hr.toPint; obtain ⟨s, rfl⟩ := hs.toPint
  rw [← PadicInt.coe_add, zred_coe, zred_coe, zred_coe, map_add]

theorem zred_eq_zero (n : ℕ) {r : ℚ_[p]} (hr : Ds 0 r) : zred n r = 0 ↔ Ds n r := by
  obtain ⟨r, rfl⟩ := hr.toPint
  rw [zred_coe, ← RingHom.mem_ker, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow]
  simp [Ds, _root_.zpow_neg]

instance (n : ℕ) : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩

end Red

namespace Pl
variable (P : Pl)

/-- Coordinates modulo `p^n`. -/
def coQ (n : ℕ) : P.V.Q 0 (P.e * n) →+ (Fin P.d → ZMod (P.p ^ n)) :=
  VF.liftQ (fun x j => zred n (P.co x j))
    (fun x y hx hy => funext fun j => by
      rw [map_add]; exact zred_add n ((P.d_iff0 x).1 hx j) ((P.d_iff0 y).1 hy j))
    (fun x hx hx' => funext fun j => (zred_eq_zero n ((P.d_iff0 x).1 hx j)).2 ((P.co_iff n x).1 hx' j))

theorem coQ_red (n : ℕ) {x : P.L} (hx : P.V.D 0 x) : P.coQ n (VF.red 0 _ x) = fun j => zred n (P.co x j) :=
  VF.liftQ_red _ _ _ hx

theorem coQ_bij (n : ℕ) : Function.Bijective (P.coQ n) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro g hg
    rw [← VF.red_rep g, P.coQ_red n (VF.rep_mem g)] at hg
    rw [← VF.red_rep g, VF.red_eq_zero (VF.rep_mem g), P.co_iff]
    exact fun j => (zred_eq_zero n ((P.d_iff0 _).1 (VF.rep_mem g) j)).1 (congrFun hg j)
  · intro z
    have hz : P.V.D 0 (P.co.symm fun j => ((z j).val : ℚ_[P.p])) :=
      (P.d_iff0 _).2 (by rw [LinearEquiv.apply_symm_apply]; exact fun j => Ds.nat _)
    refine ⟨VF.red 0 _ (P.co.symm fun j => ((z j).val : ℚ_[P.p])), ?_⟩
    rw [P.coQ_red n hz, LinearEquiv.apply_symm_apply]
    funext j
    have := zred_coe n ((z j).val : ℤ_[P.p])
    rw [PadicInt.coe_natCast] at this
    rw [this]; simp

/-- The isomorphism `O / p^n O ≃ (ℤ/p^n)^d`. -/
def coE (n : ℕ) : P.V.Q 0 (P.e * n) ≃+ (Fin P.d → ZMod (P.p ^ n)) :=
  AddEquiv.ofBijective _ (P.coQ_bij n)

theorem card_e (n : ℕ) : Nat.card (P.V.Q 0 (P.e * n)) = P.p ^ (n * P.d) := by
  rw [Nat.card_congr (P.coE n).toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_fin, pow_mul]

theorem q_pow : P.q ^ P.e = P.p ^ P.d := by
  have := P.card_e 1
  rw [Nat.cast_one, mul_one, VF.card_Q_nat, one_mul] at this
  exact this

theorem two_le_q : 2 ≤ P.q := by
  have h := P.q_pow
  have h2 : 2 ≤ P.p ^ P.d := (P.hp.out.two_le).trans (Nat.le_self_pow P.d_pos.ne' _)
  by_contra hc
  interval_cases hq : P.q
  · rw [zero_pow P.e_pos.ne'] at h; omega
  · rw [one_pow] at h; omega

instance (n : ℕ) : Finite (P.V.Q 0 n) :=
  Nat.finite_of_card_ne_zero (by rw [VF.card_Q_nat]; exact pow_ne_zero _ (by have := P.two_le_q; unfold q at this; omega))

instance (n : ℕ) : Fintype (P.V.Q 0 n) := Fintype.ofFinite _

theorem card_Q (n : ℕ) : Fintype.card (P.V.Q 0 n) = P.q ^ n := by
  rw [← Nat.card_eq_fintype_card, VF.card_Q_nat]; rfl

theorem log_q : Real.log P.q = P.d * P.lp := by
  have h := congrArg (fun n : ℕ => Real.log n) P.q_pow
  simp only [Nat.cast_pow, Real.log_pow] at h
  have : (P.e : ℝ) ≠ 0 := by exact_mod_cast P.e_pos.ne'
  rw [lp]; field_simp; linarith

theorem lp_pos : 0 < P.lp :=
  div_pos (Real.log_pos one_lt_p) (by exact_mod_cast P.e_pos)

theorem e_mul_lp : P.e * P.lp = Real.log P.p := by
  have : (P.e : ℝ) ≠ 0 := by exact_mod_cast P.e_pos.ne'
  rw [lp]; field_simp

theorem q_pow_eq (n : ℕ) : ((P.q : ℝ) ^ n) = Real.exp (P.d * (n * P.lp)) := by
  rw [mul_left_comm, ← P.log_q, Real.exp_nat_mul, Real.exp_log]
  exact_mod_cast (show 0 < P.q by have := P.two_le_q; omega)

end Pl

end

end SumProduct
