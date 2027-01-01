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

public import OddDegreeKernel.NonabelianLayers.Loc
import all OddDegreeKernel.NonabelianLayers.Loc

/-! # The integral diagonal torus of `SL_n(ℚ_v)` and its action on `Ξ` -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace LayerPart.NA

noncomputable section

open OddDegreeKernel Inputs Matrix

variable {v : Place}

variable (v) in
/-- Reduction `ℤ_v → ℤ/p^n`. -/
def redHom (n : ℕ) : Ov v →+* ZMod (v.prime ^ n) where
  toFun x := red v n x
  map_one' := red_one n
  map_zero' := red_zero n
  map_mul' x y := red_mul x.2 y.2
  map_add' x y := red_add x.2 y.2

theorem redHom_apply (n : ℕ) (x : Ov v) : redHom v n x = red v n x := rfl

/-- The product of the entries. -/
def prodH (ι G : Type*) [Fintype ι] [CommGroup G] : (ι → G) →* G where
  toFun d := ∏ i, d i
  map_one' := by simp
  map_mul' d d' := by simp [Finset.prod_mul_distrib]

variable {Z : Setup}

/-- The integral diagonal torus. -/
abbrev Tor (Z : Setup) (v : Place) : Type := (prodH (Option (Ix Z)) (Ov v)ˣ).ker

/-- The image of a unit of `ℤ_v`. -/
def uval : (Ov v)ˣ →* Kv v := (Ov v).subtype.toMonoidHom.comp (Units.coeHom _)

namespace Tor

/-- The entries. -/
def ent (t : Tor Z v) (i : Option (Ix Z)) : Kv v := ((t.1 i : Ov v) : Kv v)

theorem ent_mem (t : Tor Z v) (i : Option (Ix Z)) : t.ent i ∈ Ov v := (t.1 i : Ov v).2

theorem det (t : Tor Z v) : ∏ i, t.1 i = 1 := t.2

theorem ent_det (t : Tor Z v) : ∏ i, t.ent i = 1 := by
  have := congrArg uval t.det
  rwa [map_prod, map_one] at this

@[simp] theorem ent_mul (t t' : Tor Z v) : (t * t').ent = t.ent * t'.ent := rfl

theorem ent_inv (t : Tor Z v) (i : Option (Ix Z)) : (t⁻¹).ent i = (t.ent i)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by
    change ((t⁻¹ * t).ent) i = 1; rw [inv_mul_cancel]; rfl)

variable (v) in
/-- The embedding into `SL_n(ℚ_v)`. -/
def emb : Tor Z v →* G3 Z v where
  toFun t := ⟨diagonal t.ent, by rw [det_diagonal, t.ent_det]⟩
  map_one' := sl_ext diagonal_one
  map_mul' t t' := sl_ext (diagonal_mul_diagonal t.ent t'.ent).symm

theorem isDiag (t : Tor Z v) : IsDg (emb v t) t.ent := rfl

theorem emb_mem (t : Tor Z v) : emb v t ∈ Cg Z v 0 :=
  (isDiag_mem_Cg t.isDiag).2 fun i => Dp.zero_iff.2 (sub_mem (t.ent_mem i) (one_mem _))

/-- The torus element with given integral entries. -/
def mk' {g : G3 Z v} {d : Option (Ix Z) → Kv v} (h : IsDg g d) (hg : g ∈ Cg Z v 0) : Tor Z v :=
  let u : Option (Ix Z) → (Ov v)ˣ := fun i => ⟨⟨d i, isDiag_apply h i ▸ mem_Cg0.1 hg i i⟩,
    ⟨(d i)⁻¹, isDiag_apply (isDiag_inv h) i ▸ mem_Cg0.1 (inv_mem hg) i i⟩,
    Subtype.ext (mul_inv_cancel₀ (isDiag_ne h i)),
    Subtype.ext (inv_mul_cancel₀ (isDiag_ne h i))⟩
  ⟨u, show ∏ i, u i = 1 from Units.ext (Subtype.ext
    (show uval (∏ i, u i) = 1 from (map_prod uval u _).trans (isDiag_det h)))⟩

theorem emb_mk' {g : G3 Z v} {d : Option (Ix Z) → Kv v} (h : IsDg g d) (hg : g ∈ Cg Z v 0) :
    emb v (mk' h hg) = g := sl_ext h.symm

/-- The ratios. -/
def r (t : Tor Z v) : Vc Z v := rt t.ent

theorem r_mem' (t : Tor Z v) (i : Ix Z) : t.r i ∈ Ov v := by
  rw [r, rt, div_eq_mul_inv, ← ent_inv]
  exact mul_mem (t.ent_mem _) (ent_mem _ _)

theorem emb_mul_un (t : Tor Z v) (x : Vc Z v) :
    emb v t * un x = un (sc t.r x) * emb v t :=
  isDiag_mul_un t.isDiag x

variable (v) in
/-- Reduction modulo `p^n`. -/
def rd (n : ℕ) : Tor Z v →* (Option (Ix Z) → (ZMod (v.prime ^ n))ˣ) :=
  (MonoidHom.pi fun i => (Units.map (redHom v n).toMonoidHom).comp
    (Pi.evalMonoidHom (fun _ => (Ov v)ˣ) i)).comp (Subgroup.subtype _)

theorem rd_apply (n : ℕ) (t : Tor Z v) (i : Option (Ix Z)) :
    (rd v n t i : ZMod (v.prime ^ n)) = red v n (t.ent i) := rfl

theorem rd_det (n : ℕ) (t : Tor Z v) : ∏ i, rd v n t i = 1 := by
  change ∏ i, Units.map (redHom v n).toMonoidHom (t.1 i) = 1
  rw [← map_prod, t.det, map_one]

theorem rd_eq_one_iff (n : ℕ) (t : Tor Z v) : rd v n t = 1 ↔ emb v t ∈ Cg Z v n := by
  rw [isDiag_mem_Cg t.isDiag, funext_iff]
  refine forall_congr' fun i => ?_
  rw [Units.ext_iff, rd_apply, Pi.one_apply, Units.val_one, ← red_one n,
    red_eq_iff (t.ent_mem i) (one_mem _)]

/-- The ratios as a homomorphism. -/
def ratioHom (ι : Type) (G : Type*) [CommGroup G] : (Option ι → G) →* (ι → G) where
  toFun := ratio
  map_one' := by ext; simp [ratio]
  map_mul' d d' := by ext; simp [ratio, mul_div_mul_comm]

variable (v) in
/-- The action on `Ξ`. -/
def rr (n : ℕ) : Tor Z v →* Xi (Ix Z) v.prime n := (ratioHom _ _).comp (rd v n)

theorem rr_apply (n : ℕ) (t : Tor Z v) : rr v n t = ratio (rd v n t) := rfl

theorem rr_coe (n : ℕ) (t : Tor Z v) (i : Ix Z) :
    (rr v n t i : ZMod (v.prime ^ n)) = red v n (t.r i) := by
  rw [r, rt, div_eq_mul_inv, ← ent_inv, red_mul (t.ent_mem _) (ent_mem _ _)]
  change ((rd v n t none / rd v n t (some i) : (ZMod (v.prime ^ n))ˣ) : ZMod (v.prime ^ n)) = _
  rw [div_eq_mul_inv]; rfl

end Tor

/-! ## Good elements -/

theorem seven_le (h : Z.n < v.prime) : 7 ≤ v.prime := by
  have := Z.five_le
  by_contra h7
  obtain h6 : v.prime = 6 := by omega
  have := prime_prime v
  rw [h6] at this; exact absurd this (by decide)

theorem Tor.goodT {k n : ℕ} (hv : Z.n < v.prime) (hk : 1 ≤ k) (hkn : k < n) {t : Tor Z v}
    (h1 : ∀ i, VDeep v k (t.ent i - 1))
    (h2 : ∀ i j, i ≠ j → Valued.v (t.ent i - t.ent j) = WithZero.exp (-(k : ℤ))) :
    GoodT k (Tor.rd v n t) where
  det := t.rd_det n
  one i := by
    rw [rd_apply, ← red_one, ← red_sub (t.ent_mem i) (one_mem _),
      dvd'_red_iff (by omega) (sub_mem (t.ent_mem i) (one_mem _))]
    exact (Dp.vdeep.2 (h1 i)).mono hk
  diff i j hij := by
    rw [rd_apply, rd_apply, ← red_sub (t.ent_mem i) (t.ent_mem j), Exact,
      dvd'_red_iff hkn.le (sub_mem (t.ent_mem i) (t.ent_mem j)),
      dvd'_red_iff hkn (sub_mem (t.ent_mem i) (t.ent_mem j))]
    exact dp_of_exact (h2 i j hij)
  card := four_le_card Z
  lt := (card_ix Z).symm ▸ hv
  seven := seven_le hv

theorem Tor.goodS {n : ℕ} (hn : 1 ≤ n) {s : Tor Z v}
    (h : ∃ i j, ¬ VDeep v 1 (s.ent i - s.ent j)) : GoodS (Tor.rd v n s) := by
  intro H
  obtain ⟨i, j, hij⟩ := h
  have all : ∀ j, Dp v 1 (s.ent none - s.ent j) := by
    rintro (_ | j)
    · simpa using Dp.zero (v := v) 1
    · have H := H j
      rw [ratio, coe_div_sub_one, rd_apply, rd_apply, ← red_sub (s.ent_mem _) (s.ent_mem _)] at H
      exact (dvd'_red_iff hn (sub_mem (s.ent_mem _) (s.ent_mem _))).1
        (H.of_mul_left (Units.isUnit _))
  exact hij (Dp.vdeep.1 ((all i).symm.trans (all j)))

/-- A good pair in diagonal form. -/
structure GPair (k : ℕ) (t s : Tor Z v) : Prop where
  hv : Z.n < v.prime
  hk : 1 ≤ k
  one : ∀ i, VDeep v k (t.ent i - 1)
  diff : ∀ i j, i ≠ j → Valued.v (t.ent i - t.ent j) = WithZero.exp (-(k : ℤ))
  ns : ∃ i j, ¬ VDeep v 1 (s.ent i - s.ent j)

namespace GPair

variable {k n : ℕ} {t s : Tor Z v} (P : GPair k t s)
include P

theorem goodT (hkn : k < n) : GoodT k (Tor.rd v n t) := Tor.goodT P.hv P.hk hkn P.one P.diff

theorem orderOf_rr (hkn : k < n) : orderOf (Tor.rr v n t) = v.prime ^ (n - k) :=
  (P.goodT hkn).orderOf_ratio P.hk hkn

theorem pow_mem (hkn : k < n) : Tor.emb v t ^ v.prime ^ (n - k) ∈ Cg Z v n := by
  rw [← map_pow, ← Tor.rd_eq_one_iff, map_pow]; exact (P.goodT hkn).pow_eq_one P.hk hkn

theorem not_mem (hkn : k < n) : Tor.rr v n s ∉ Subgroup.zpowers (Tor.rr v n t) :=
  (P.goodT hkn).not_mem_zpowers P.hk (Tor.goodS (by omega) P.ns)

theorem cycles (hkn : k < n) : 5 * v.prime ^ n ≤ Nat.card (Cycles (Tor.rr v n t)) :=
  (P.goodT hkn).le_card_cycles P.hk hkn

end GPair

/-! ## Lifts of points of `Ξ` -/

/-- The standard lift of a point of `Ξ`. -/
def liftX {n : ℕ} (x : Xi (Ix Z) v.prime n) : Vc Z v :=
  fun i => ((x i : ZMod (v.prime ^ n)).val : Kv v)

theorem liftX_mem {n : ℕ} (x : Xi (Ix Z) v.prime n) : Dp2 0 (liftX x) :=
  fun _ => Dp.zero_iff.2 (natCast_mem _ _)

theorem Dp2.symm {n : ℕ} {x y : Vc Z v} (h : Dp2 n (x - y)) : Dp2 n (y - x) :=
  fun i => (h i).symm

theorem liftX_eq_iff {n : ℕ} (x y : Xi (Ix Z) v.prime n) :
    Dp2 n (liftX x - liftX y) ↔ x = y := by
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  rw [Pi.sub_apply, liftX, liftX, ← red_eq_iff (natCast_mem _ _) (natCast_mem _ _)]
  simp only [red_val, Units.ext_iff]

theorem liftX_mul {n : ℕ} (t : Tor Z v) (x : Xi (Ix Z) v.prime n) :
    Dp2 n (sc t.r (liftX x) - liftX (Tor.rr v n t * x)) := fun i => by
  rw [Pi.sub_apply, sc, liftX, liftX,
    ← red_eq_iff (mul_mem (t.r_mem' i) (natCast_mem _ _)) (natCast_mem _ _),
    red_mul (t.r_mem' i) (natCast_mem _ _), red_val, red_val, ← Tor.rr_coe]; rfl

end

end LayerPart.NA
