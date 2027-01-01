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
public import CubicKernel.Windows.Loc

@[expose] public section

/-!
# The integral diagonal torus of `SL₃(ℚ_v)` and its action on `Ξ`
-/

set_option linter.unusedSectionVars false

namespace CubicKernel.Layers

open CubicKernel.Defs CubicKernel.Core Matrix

noncomputable section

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

/-- The product of the three entries. -/
def prod3 (G : Type*) [CommGroup G] : (Fin 3 → G) →* G where
  toFun d := d 0 * d 1 * d 2
  map_one' := by simp
  map_mul' d d' := by simp only [Pi.mul_apply, mul_mul_mul_comm]

variable (v) in
/-- The integral diagonal torus. -/
abbrev Tor : Type := (prod3 (Ov v)ˣ).ker

namespace Tor

/-- The entries. -/
def ent (t : Tor v) (i : Fin 3) : Kv v := ((t.1 i : Ov v) : Kv v)

theorem ent_mem (t : Tor v) (i : Fin 3) : t.ent i ∈ Ov v := (t.1 i : Ov v).2

theorem det (t : Tor v) : t.1 0 * t.1 1 * t.1 2 = 1 := t.2

theorem ent_det (t : Tor v) : t.ent 0 * t.ent 1 * t.ent 2 = 1 := by
  have := congrArg (fun u : (Ov v)ˣ => ((u : Ov v) : Kv v)) t.det
  simpa [ent] using this

@[simp] theorem ent_mul (t t' : Tor v) : (t * t').ent = t.ent * t'.ent := rfl
@[simp] theorem ent_one : (1 : Tor v).ent = 1 := rfl

theorem ent_pow (t : Tor v) (n : ℕ) : (t ^ n).ent = t.ent ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, pow_succ, ent_mul, ih]

theorem ent_inv (t : Tor v) (i : Fin 3) : (t⁻¹).ent i = (t.ent i)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by
    change ((t⁻¹ * t).ent) i = 1; rw [inv_mul_cancel]; rfl)

theorem ext' {t t' : Tor v} (h : t.ent = t'.ent) : t = t' :=
  Subtype.ext (funext fun i => Units.ext (Subtype.ext (congrFun h i)))

variable (v) in
/-- The embedding into `SL₃(ℚ_v)`. -/
def emb : Tor v →* G3 v where
  toFun t := dg t.ent t.ent_det
  map_one' := sl_ext diagonal_one
  map_mul' t t' := sl_ext (isDiag_mul (g := dg t.ent t.ent_det) (g' := dg t'.ent t'.ent_det)
    rfl rfl).symm

theorem isDiag (t : Tor v) : IsDiag (emb v t) t.ent := rfl

theorem emb_mem (t : Tor v) : emb v t ∈ Cg v 0 :=
  (isDiag_mem_Cg t.isDiag).2 fun i => Dp.zero_iff.2 (sub_mem (t.ent_mem i) (one_mem _))

/-- The torus element with given integral entries. -/
def mk' {g : G3 v} {d : Fin 3 → Kv v} (h : IsDiag g d) (hg : g ∈ Cg v 0) : Tor v :=
  ⟨fun i => ⟨⟨d i, isDiag_apply h i ▸ mem_Cg0.1 hg i i⟩,
    ⟨(d i)⁻¹, isDiag_apply (isDiag_inv h) i ▸ mem_Cg0.1 (inv_mem hg) i i⟩,
    Subtype.ext (mul_inv_cancel₀ (isDiag_ne h i)),
    Subtype.ext (inv_mul_cancel₀ (isDiag_ne h i))⟩,
    Units.ext (Subtype.ext (isDiag_det h))⟩

theorem emb_mk' {g : G3 v} {d : Fin 3 → Kv v} (h : IsDiag g d) (hg : g ∈ Cg v 0) :
    emb v (mk' h hg) = g := sl_ext h.symm

/-- The ratios. -/
def r (t : Tor v) : Kv v × Kv v := rt t.ent

theorem r_mem (t : Tor v) : Dp2 0 t.r := by
  simp only [r, rt, Dp2, Dp.zero_iff, div_eq_mul_inv, ← ent_inv]
  exact ⟨mul_mem (t.ent_mem 0) (ent_mem _ 1), mul_mem (t.ent_mem 0) (ent_mem _ 2)⟩

theorem emb_mul_un (t : Tor v) (x : Kv v × Kv v) : emb v t * un x = un (sc t.r x) * emb v t :=
  isDiag_mul_un t.isDiag x

theorem r_mul (t t' : Tor v) : (t * t').r = sc t.r t'.r := by
  simp [r, rt, sc, mul_div_mul_comm]

theorem r_one : (1 : Tor v).r = (1, 1) := by simp [r, rt]

theorem r_inv_mul (t : Tor v) : sc (t⁻¹).r t.r = (1, 1) := by
  rw [← r_mul, inv_mul_cancel, r_one]

variable (v) in
/-- Reduction modulo `p^n`. -/
def rd (n : ℕ) : Tor v →* (Fin 3 → (ZMod (v.prime ^ n))ˣ) :=
  (MonoidHom.pi fun i => (Units.map (redHom v n).toMonoidHom).comp
    (Pi.evalMonoidHom (fun _ => (Ov v)ˣ) i)).comp (Subgroup.subtype _)

theorem rd_apply (n : ℕ) (t : Tor v) (i : Fin 3) :
    (rd v n t i : ZMod (v.prime ^ n)) = red v n (t.ent i) := rfl

theorem rd_det (n : ℕ) (t : Tor v) : rd v n t 0 * rd v n t 1 * rd v n t 2 = 1 := by
  change Units.map _ (t.1 0) * Units.map _ (t.1 1) * Units.map _ (t.1 2) = 1
  rw [← map_mul, ← map_mul, t.det, map_one]

theorem rd_eq_one_iff (n : ℕ) (t : Tor v) : rd v n t = 1 ↔ emb v t ∈ Cg v n := by
  rw [isDiag_mem_Cg t.isDiag, funext_iff]
  refine forall_congr' fun i => ?_
  rw [Units.ext_iff, rd_apply, Pi.one_apply, Units.val_one, ← red_one n,
    red_eq_iff (t.ent_mem i) (one_mem _)]

/-- Reduction of the ratios. -/
def ratioHom (G : Type*) [CommGroup G] : (Fin 3 → G) →* G × G where
  toFun := ratio
  map_one' := by simp [ratio]
  map_mul' d d' := by simp [ratio, mul_div_mul_comm]

variable (v) in
/-- The action on `Ξ`. -/
def rr (n : ℕ) : Tor v →* Xi v.prime n := (ratioHom _).comp (rd v n)

theorem rr_apply (n : ℕ) (t : Tor v) : rr v n t = ratio (rd v n t) := rfl

theorem rd_div (n : ℕ) (t : Tor v) (i j : Fin 3) :
    ((rd v n t i / rd v n t j : (ZMod (v.prime ^ n))ˣ) : ZMod (v.prime ^ n)) =
      red v n (t.ent i / t.ent j) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, ← ent_inv, red_mul (t.ent_mem i) (ent_mem _ j)]; rfl

theorem rr_fst (n : ℕ) (t : Tor v) : ((rr v n t).1 : ZMod (v.prime ^ n)) = red v n t.r.1 :=
  rd_div n t 0 1

theorem rr_snd (n : ℕ) (t : Tor v) : ((rr v n t).2 : ZMod (v.prime ^ n)) = red v n t.r.2 :=
  rd_div n t 0 2

theorem rr_eq_iff (n : ℕ) (t t' : Tor v) : rr v n t = rr v n t' ↔ Dp2 n (t.r - t'.r) := by
  rw [Prod.ext_iff, Units.ext_iff, Units.ext_iff, rr_fst, rr_fst, rr_snd, rr_snd,
    red_eq_iff (Dp.zero_iff.1 t.r_mem.1) (Dp.zero_iff.1 t'.r_mem.1),
    red_eq_iff (Dp.zero_iff.1 t.r_mem.2) (Dp.zero_iff.1 t'.r_mem.2)]
  rfl

/-! ### Lifting -/

theorem not_dp_val {n : ℕ} (hn : 1 ≤ n) (u : (ZMod (v.prime ^ n))ˣ) :
    ¬ Dp v 1 ((u : ZMod (v.prime ^ n)).val : Kv v) := by
  rw [← dvd'_red_iff hn (natCast_mem _ _), red_val]; exact not_dvd'_of_isUnit u.isUnit hn

/-- A lift of a unit. -/
def liftU {n : ℕ} (hn : 1 ≤ n) (u : (ZMod (v.prime ^ n))ˣ) : (Ov v)ˣ :=
  ⟨⟨_, natCast_mem _ _⟩, ⟨_, inv_mem_of_not_dp (natCast_mem _ _) (not_dp_val hn u)⟩,
    Subtype.ext (mul_inv_cancel₀ (ne_zero_of_not_dp (not_dp_val hn u))),
    Subtype.ext (inv_mul_cancel₀ (ne_zero_of_not_dp (not_dp_val hn u)))⟩

theorem red_liftU {n : ℕ} (hn : 1 ≤ n) (u : (ZMod (v.prime ^ n))ˣ) :
    Units.map (redHom v n).toMonoidHom (liftU hn u) = u := Units.ext (red_val _)

/-- The torus element with first two entries `a`, `b`. -/
def of2 (a b : (Ov v)ˣ) : Tor v :=
  ⟨![a, b, (a * b)⁻¹], show a * b * (a * b)⁻¹ = 1 from mul_inv_cancel _⟩

theorem exists_rd {n : ℕ} (hn : 1 ≤ n) (d : Fin 3 → (ZMod (v.prime ^ n))ˣ)
    (hd : d 0 * d 1 * d 2 = 1) : ∃ t : Tor v, rd v n t = d := by
  refine ⟨of2 (liftU hn (d 0)) (liftU hn (d 1)), ?_⟩
  have h0 : rd v n (of2 (liftU hn (d 0)) (liftU hn (d 1))) 0 = d 0 := red_liftU hn _
  have h1 : rd v n (of2 (liftU hn (d 0)) (liftU hn (d 1))) 1 = d 1 := red_liftU hn _
  have h2 := rd_det n (of2 (liftU hn (d 0)) (liftU hn (d 1)))
  rw [h0, h1, ← hd] at h2
  funext i
  fin_cases i
  exacts [h0, h1, mul_left_cancel h2]

end Tor

/-! ## The subgroup of ratios -/

variable (v) in
/-- The ratios of torus elements in `Ξ`. -/
abbrev RG (n : ℕ) : Type := (Tor.rr v n).range

theorem mem_range_iff {n : ℕ} (hn : 1 ≤ n) (x : Xi v.prime n) :
    x ∈ (Tor.rr v n).range ↔ ∃ c, x.1 * x.2 = c ^ 3 := by
  rw [← exists_ratio_iff]
  constructor
  · rintro ⟨t, rfl⟩; exact ⟨_, t.rd_det n, rfl⟩
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨t, rfl⟩ := Tor.exists_rd hn d hd
    exact ⟨t, rfl⟩

/-- The ratios have index at most `3`. -/
theorem card_Xi_le {n : ℕ} (hv2 : v.prime ≠ 2) (hn : 1 ≤ n) :
    Nat.card (Xi v.prime n) ≤ 3 * Nat.card (RG v n) := by
  have := ZMod.isCyclic_units_of_prime_pow v.prime (prime_prime v) hv2 n
  let f : (ZMod (v.prime ^ n))ˣ →* (ZMod (v.prime ^ n))ˣ := powMonoidHom 3
  let g : Xi v.prime n →* _ ⧸ f.range := (QuotientGroup.mk' f.range).comp mulMonoidHom
  have hle : g.ker ≤ (Tor.rr v n).range := fun x hx => by
    obtain ⟨c, hc⟩ := (QuotientGroup.eq_one_iff _).1 (MonoidHom.mem_ker.1 hx)
    exact (mem_range_iff hn x).2 ⟨c, hc.symm⟩
  have hq : Nat.card (_ ⧸ f.range) ≤ 3 := by
    change f.range.index ≤ 3
    rw [IsCyclic.index_powMonoidHom_range]
    exact Nat.le_of_dvd (by norm_num) (Nat.gcd_dvd_right _ _)
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup g.ker,
    Nat.card_congr (QuotientGroup.quotientKerEquivRange g).toEquiv]
  exact Nat.mul_le_mul ((Subgroup.card_le_card_group _).trans hq) (Subgroup.card_le_of_le hle)

/-- The number of cycles of `t` on the ratios. -/
theorem le_card_cycles_RG {k n : ℕ} (hv7 : 7 ≤ v.prime) (hk : 1 ≤ k) (hkn : k < n) {t : Tor v}
    (ht : GoodT k (Tor.rd v n t)) :
    v.prime ^ n ≤ Nat.card (Cycles ((Tor.rr v n).rangeRestrict t)) := by
  have h1 := ht.le_card_cycles hv7 hk hkn
  have e1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.zpowers (ratio (Tor.rd v n t)))
  have e2 := Subgroup.card_eq_card_quotient_mul_card_subgroup
    (Subgroup.zpowers ((Tor.rr v n).rangeRestrict t))
  have e3 : Nat.card (Subgroup.zpowers ((Tor.rr v n).rangeRestrict t)) =
      Nat.card (Subgroup.zpowers (ratio (Tor.rd v n t))) := by
    rw [Nat.card_zpowers, Nat.card_zpowers, ← Subgroup.orderOf_coe]; rfl
  have e4 := card_Xi_le (v := v) (n := n) (by omega) (by omega)

  rw [e3] at e2
  rw [e1, e2] at e4
  have hpos : 0 < Nat.card (Subgroup.zpowers (ratio (Tor.rd v n t))) := Nat.card_pos
  have h5 : Nat.card (Cycles (ratio (Tor.rd v n t))) ≤
      3 * Nat.card (Cycles ((Tor.rr v n).rangeRestrict t)) :=
    Nat.le_of_mul_le_mul_right (by rwa [mul_assoc]) hpos
  omega

/-! ## Good elements -/

theorem Tor.goodT {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n) {t : Tor v}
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

theorem Tor.goodS {n : ℕ} (hn : 1 ≤ n) {s : Tor v}
    (h : ∃ i j, ¬ VDeep v 1 (s.ent i - s.ent j)) : GoodS (Tor.rd v n s) := by
  rintro ⟨h1, h2⟩
  obtain ⟨i, j, hij⟩ := h
  have key : ∀ j, Dvd' v.prime 1 (((Tor.rd v n s 0 / Tor.rd v n s j : (ZMod (v.prime ^ n))ˣ) :
      ZMod (v.prime ^ n)) - 1) → Dp v 1 (s.ent 0 - s.ent j) := fun j H => by
    rw [coe_div_sub_one, rd_apply, rd_apply, ← red_sub (s.ent_mem 0) (s.ent_mem j)] at H
    exact (dvd'_red_iff hn (sub_mem (s.ent_mem 0) (s.ent_mem j))).1
      (H.of_mul_left (Units.isUnit _))
  have all : ∀ j, Dp v 1 (s.ent 0 - s.ent j) := fun j => by
    fin_cases j
    · simpa using Dp.zero (v := v) 1
    · exact key 1 h1
    · exact key 2 h2
  exact hij (Dp.vdeep.1 ((all i).symm.trans (all j)))

/-- A good pair in diagonal form. -/
structure GPair (k : ℕ) (t s : Tor v) : Prop where
  hv : 7 ≤ v.prime
  hk : 1 ≤ k
  one : ∀ i, VDeep v k (t.ent i - 1)
  diff : ∀ i j, i ≠ j → Valued.v (t.ent i - t.ent j) = WithZero.exp (-(k : ℤ))
  ns : ∃ i j, ¬ VDeep v 1 (s.ent i - s.ent j)

namespace GPair

variable {k n : ℕ} {t s : Tor v} (P : GPair k t s)
include P

theorem goodT (hkn : k < n) : GoodT k (Tor.rd v n t) := Tor.goodT P.hk hkn P.one P.diff

theorem goodS (hn : 1 ≤ n) : GoodS (Tor.rd v n s) := Tor.goodS hn P.ns

theorem orderOf_rr (hkn : k < n) : orderOf (Tor.rr v n t) = v.prime ^ (n - k) :=
  (P.goodT hkn).orderOf_ratio P.hv P.hk hkn

theorem pow_mem (hkn : k < n) : Tor.emb v t ^ v.prime ^ (n - k) ∈ Cg v n := by
  rw [← map_pow, ← Tor.rd_eq_one_iff, map_pow]; exact (P.goodT hkn).pow_eq_one P.hv P.hk hkn

theorem not_mem (hkn : k < n) : Tor.rr v n s ∉ Subgroup.zpowers (Tor.rr v n t) :=
  (P.goodT hkn).not_mem_zpowers P.hk (P.goodS (by omega))

theorem cycles (hkn : k < n) : 5 * v.prime ^ n ≤ Nat.card (Cycles (Tor.rr v n t)) :=
  (P.goodT hkn).le_card_cycles P.hv P.hk hkn

end GPair

/-! ## Lifts of points of `Ξ` -/

/-- The standard lift of a point of `Ξ`. -/
def liftX {n : ℕ} (x : Xi v.prime n) : Kv v × Kv v :=
  (((x.1 : ZMod (v.prime ^ n)).val : Kv v), ((x.2 : ZMod (v.prime ^ n)).val : Kv v))

theorem liftX_mem {n : ℕ} (x : Xi v.prime n) : Dp2 0 (liftX x) :=
  ⟨Dp.zero_iff.2 (natCast_mem _ _), Dp.zero_iff.2 (natCast_mem _ _)⟩

theorem sc_mem {c x : Kv v × Kv v} (hc : Dp2 0 c) (hx : Dp2 0 x) : Dp2 0 (sc c x) :=
  ⟨hx.1.mul_left hc.1.mem, hx.2.mul_left hc.2.mem⟩

theorem Dp2.mul_left {n : ℕ} {c x : Kv v × Kv v} (hx : Dp2 n x) (hc : Dp2 0 c) : Dp2 n (sc c x) :=
  ⟨hx.1.mul_left (Dp.zero_iff.1 hc.1), hx.2.mul_left (Dp.zero_iff.1 hc.2)⟩

theorem Dp2.sub {n : ℕ} {x y : Kv v × Kv v} (hx : Dp2 n x) (hy : Dp2 n y) : Dp2 n (x - y) :=
  ⟨hx.1.sub hy.1, hx.2.sub hy.2⟩

theorem Dp2.add {n : ℕ} {x y : Kv v × Kv v} (hx : Dp2 n x) (hy : Dp2 n y) : Dp2 n (x + y) :=
  ⟨hx.1.add hy.1, hx.2.add hy.2⟩

theorem Dp2.mono {m n : ℕ} {x : Kv v × Kv v} (h : m ≤ n) (hx : Dp2 n x) : Dp2 m x :=
  ⟨hx.1.mono h, hx.2.mono h⟩

theorem sc_sub (c x y : Kv v × Kv v) : sc c (x - y) = sc c x - sc c y := by
  ext <;> simp [sc, mul_sub]

theorem sc_add (c x y : Kv v × Kv v) : sc c (x + y) = sc c x + sc c y := by
  ext <;> simp [sc, mul_add]

theorem sc_sc (c c' x : Kv v × Kv v) : sc c (sc c' x) = sc (sc c c') x := by
  ext <;> simp [sc, mul_assoc]

theorem sc_comm (c x : Kv v × Kv v) : sc c x = sc x c := by ext <;> simp [sc, mul_comm]

theorem sc_one (x : Kv v × Kv v) : sc (1, 1) x = x := by ext <;> simp [sc]

theorem sc_smul (c : Kv v × Kv v) (a : Kv v) (x : Kv v × Kv v) : sc c (a • x) = a • sc c x := by
  ext <;> simp [sc, mul_left_comm]

theorem liftX_eq_iff {n : ℕ} (x y : Xi v.prime n) : Dp2 n (liftX x - liftX y) ↔ x = y := by
  rw [Dp2, Prod.fst_sub, Prod.snd_sub, liftX, liftX, ← red_eq_iff (natCast_mem _ _)
    (natCast_mem _ _), ← red_eq_iff (natCast_mem _ _) (natCast_mem _ _)]
  simp only [red_val, Prod.ext_iff, Units.ext_iff]

theorem liftX_mul {n : ℕ} (t : Tor v) (x : Xi v.prime n) :
    Dp2 n (sc t.r (liftX x) - liftX (Tor.rr v n t * x)) := by
  constructor
  · rw [Prod.fst_sub, ← red_eq_iff (Dp.zero_iff.1 (sc_mem t.r_mem (liftX_mem x)).1)
      (Dp.zero_iff.1 (liftX_mem _).1), sc, liftX, liftX,
      red_mul (Dp.zero_iff.1 t.r_mem.1) (natCast_mem _ _), red_val, red_val, ← Tor.rr_fst]; rfl
  · rw [Prod.snd_sub, ← red_eq_iff (Dp.zero_iff.1 (sc_mem t.r_mem (liftX_mem x)).2)
      (Dp.zero_iff.1 (liftX_mem _).2), sc, liftX, liftX,
      red_mul (Dp.zero_iff.1 t.r_mem.2) (natCast_mem _ _), red_val, red_val, ← Tor.rr_snd]; rfl

end

end CubicKernel.Layers
