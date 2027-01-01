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

public import TernaryKernel.Quaternion.TameCover.Tame
public import TernaryKernel.Quaternion.Inputs.Defs
public import TernaryKernel.Quaternion.Local.Global

/-!
# Tame symbols and local `q`-th powers

Hensel's lemma for `q`-th roots of units, primitive `q`-th roots of unity in `k_v`, and the
nondegeneracy of a nonzero tame symbol on pairs (uniformizer, unit that is no `q`-th power).
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

noncomputable section

namespace QTameCover

open Full.Local
open Full (Kv Place VUnit VDeep resCard)
open QInputs (TameSym SymZero Good)

section Local

variable {F : Type} [Field F] [LField F] {n : ℕ}

theorem sm_pow0 {x : F} (hx : Sm 0 x) (m : ℕ) : Sm 0 (x ^ m) := by simpa using hx.pow m

theorem red_pow {x : F} (hx : Sm 0 x) (m : ℕ) : red (x ^ m) = red x ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, pow_succ, red_mul (sm_pow0 hx _) hx, ih]

theorem unit_of_pow {x : F} (hn : n ≠ 0) (h : vl (x ^ n) = 1) : vl x = 1 := by
  obtain ⟨hx, ho⟩ := vl_eq_one_iff.1 h
  rw [ord_pow] at ho
  exact vl_eq_one_iff.2 ⟨fun e => hx (by rw [e, zero_pow hn]),
    (mul_eq_zero.1 ho).resolve_left (by exact_mod_cast hn)⟩

theorem sm_pow_sub_pow {k : ℤ} {x y : F} (hx : Sm 0 x) (hy : Sm 0 y) (h : Sm k (x - y))
    (m : ℕ) : Sm k (x ^ m - y ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show x ^ (m + 1) - y ^ (m + 1) = (x ^ m - y ^ m) * x + y ^ m * (x - y) by ring]
    exact (ih.mul' hx (by omega)).add ((sm_pow0 hy m).mul' h (by omega))

/-- Second order expansion of a power. -/
theorem sm_add_pow {k : ℤ} {x t : F} (hx : Sm 0 x) (ht : Sm 0 t) (hk : Sm k t) (m : ℕ) :
    Sm (k + k) ((x + t) ^ m - x ^ m - m * x ^ (m - 1) * t) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : (x + t) ^ (m + 1) - x ^ (m + 1) - ((m + 1 : ℕ) : F) * x ^ (m + 1 - 1) * t =
        ((x + t) ^ m - x ^ m - m * x ^ (m - 1) * t) * (x + t) +
          (m * x ^ (m - 1)) * (t * t) := by
      cases m with
      | zero => simp
      | succ m => simp only [Nat.add_sub_cancel]; push_cast; ring
    rw [e]
    exact (ih.mul' (hx.add ht) (by omega)).add
      (((Sm.natCast m).mul' (sm_pow0 hx _) (m := 0) (by omega)).mul' (hk.mul hk) (by omega))

/-- One Newton step for `n`-th roots. -/
theorem root_step (hn : vl (n : F) = 1) {d a : F} {i : ℤ} (ha : vl a = 1) (hi : 0 ≤ i)
    (h : Sm (1 + i) (a ^ n - d)) :
    ∃ a', Sm (1 + i) (a' - a) ∧ Sm (1 + i + 1) (a' ^ n - d) := by
  have hD : vl ((n : F) * a ^ (n - 1)) = 1 := unit_mul hn (unit_pow ha _)
  obtain ⟨t, hte⟩ : ∃ t, t * ((n : F) * a ^ (n - 1)) = a ^ n - d :=
    ⟨_, inv_mul_cancel_right₀ (ne_zero_of_unit hD) _⟩
  have hts : Sm (1 + i) t := (sm_unit_mul_iff hD).1 (hte ▸ h)
  refine ⟨a + -t, by simpa using hts.neg, ?_⟩
  have := sm_add_pow (sm_of_unit ha) (hts.neg.mono (by omega)) hts.neg n
  rw [show (a + -t) ^ n - d =
    (a + -t) ^ n - a ^ n - n * a ^ (n - 1) * -t by linear_combination -hte]
  exact this.mono (by omega)

/-- **Hensel's lemma** for `n`-th roots of units, `n` prime to the residue characteristic. -/
theorem exists_root_near (hn : vl (n : F) = 1) {d a : F} (ha : vl a = 1)
    (h : Sm 1 (a ^ n - d)) : ∃ z : F, z ^ n = d ∧ Sm 1 (z - a) := by
  obtain ⟨f, hf0, hf, hs⟩ := exists_chain
    (fun i x => Sm 1 (x - a) ∧ Sm (1 + i) (x ^ n - d))
    (fun i x y => Sm (1 + i) (y - x)) (x₀ := a) ⟨by simp, by simpa using h⟩
    fun i x hx => by
      obtain ⟨y, hy1, hy2⟩ := root_step hn (unit_of_sm_sub ha hx.1) (Int.natCast_nonneg i) hx.2
      exact ⟨y, ⟨sm_trans (hy1.mono (by omega)) hx.1, hy2.mono (by push_cast; omega)⟩, hy1⟩
  obtain ⟨z, hz⟩ := exists_limit (c := 1) f hs
  have hza : Sm 1 (z - a) := by simpa [hf0] using hz 0
  refine ⟨z, sub_eq_zero.1 (eq_zero_of_forall_sm fun m => ?_), hza⟩
  have h1 := sm_pow_sub_pow (sm_of_unit (unit_of_sm_sub ha hza))
    (sm_of_unit (unit_of_sm_sub ha (hf m).1)) (hz m) n
  exact (sm_trans h1 (hf m).2).mono (by omega)

theorem unit_lift {r : Res F} (hr : r ≠ 0) : vl (lift r) = 1 :=
  (unit_iff_red (sm_lift r)).2 (by rwa [red_lift])

theorem exists_root_of_red (hn : vl (n : F) = 1) {d : F} (hd : vl d = 1) {r : Res F}
    (hr : r ^ n = red d) : ∃ z : F, z ^ n = d ∧ red z = r := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact (unit_iff_red (sm_of_unit hd)).1 hd (by rw [← hr, zero_pow hn0])
  obtain ⟨z, hz, hza⟩ := exists_root_near hn (unit_lift hr0) (d := d) (by
    rw [← red_eq_iff (sm_pow0 (sm_lift r) n) (sm_of_unit hd), red_pow (sm_lift r), red_lift, hr])
  refine ⟨z, hz, ?_⟩
  rw [(red_eq_iff (sm_of_unit (unit_of_sm_sub (unit_lift hr0) hza)) (sm_lift r)).2 hza, red_lift]

/-- A unit is an `n`-th power iff its residue is. -/
theorem exists_root_iff (hn : vl (n : F) = 1) {d : F} (hd : vl d = 1) :
    (∃ z : F, z ^ n = d) ↔ ∃ r : Res F, r ^ n = red d := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨red z, (red_pow (sm_of_unit (unit_of_pow hn0 hd)) n).symm⟩
  · rintro ⟨r, hr⟩
    obtain ⟨z, hz, -⟩ := exists_root_of_red hn hd hr
    exact ⟨z, hz⟩

theorem card_units_res : Nat.card (Res F)ˣ = q F - 1 := by
  rw [Nat.card_units, q]

/-- Primitive `n`-th roots of unity exist when `n ∣ |Res F| - 1`. -/
theorem exists_primRoot (hp : n.Prime) (hn : vl (n : F) = 1) (hd : n ∣ q F - 1) :
    ∃ ζ : F, IsPrimitiveRoot ζ n := by
  have := Fact.mk hp
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := (Res F)ˣ) n (by rwa [card_units_res (F := F)])
  have hr : IsPrimitiveRoot (g : Res F) n := by
    rw [IsPrimitiveRoot.iff_orderOf, orderOf_units, hg]
  obtain ⟨z, hz, hzr⟩ := exists_root_of_red hn (d := (1 : F)) (by simp) (r := (g : Res F))
    (by rw [hr.pow_eq_one, red_one])
  refine ⟨z, IsPrimitiveRoot.iff_orderOf.2 (orderOf_eq_prime hz fun e => ?_)⟩
  rw [e, red_one] at hzr
  exact hr.ne_one hp.one_lt hzr.symm

/-- Distinct `n`-th roots of unity have distinct residues. -/
theorem eq_of_sm_sub_root (hn : vl (n : F) = 1) {x y : F} (hx : x ^ n = 1) (hy : y ^ n = 1)
    (h : Sm 1 (x - y)) : x = y := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hxu : vl x = 1 := unit_of_pow hn0 (by rw [hx, map_one])
  have hyu : vl y = 1 := unit_of_pow hn0 (by rw [hy, map_one])
  have hred : red x = red y := (red_eq_iff (sm_of_unit hxu) (sm_of_unit hyu)).2 h
  have key : ∀ m : ℕ, Sm 0 (∑ i ∈ Finset.range m, x ^ i * y ^ (m - 1 - i)) ∧
      red (∑ i ∈ Finset.range m, x ^ i * y ^ (m - 1 - i)) = m * red y ^ (m - 1) := by
    intro m
    have aux : ∀ (e : ℕ → ℕ) (s : Finset ℕ), Sm 0 (∑ i ∈ s, x ^ i * y ^ e i) ∧
        red (∑ i ∈ s, x ^ i * y ^ e i) = ∑ i ∈ s, red y ^ (i + e i) := by
      intro e s
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        have h1 := sm_pow0 (sm_of_unit hxu) i
        have h2 := sm_pow0 (sm_of_unit hyu) (e i)
        have h3 : Sm 0 (x ^ i * y ^ e i) := h1.mul' h2 le_rfl
        rw [Finset.sum_insert hi, Finset.sum_insert hi, red_add h3 ih.1, red_mul h1 h2,
          red_pow (sm_of_unit hxu), red_pow (sm_of_unit hyu), ih.2, hred, pow_add]
        exact ⟨h3.add ih.1, rfl⟩
    refine ⟨(aux _ _).1, (aux _ _).2.trans ?_⟩
    rw [Finset.sum_congr rfl (g := fun _ => red y ^ (m - 1)) fun i hi => by
      rw [Finset.mem_range] at hi; congr 1; omega]
    simp
  have hS : vl (∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i)) = 1 := by
    rw [unit_iff_red (key n).1, (key n).2]
    refine mul_ne_zero ?_ (pow_ne_zero _ ((unit_iff_red (sm_of_unit hyu)).1 hyu))
    rw [← red_natCast]; exact (unit_iff_red (Sm.natCast n)).1 hn
  have := geom_sum₂_mul x y n
  rw [hx, hy, sub_self] at this
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (ne_zero_of_unit hS))

/-- In a finite cyclic group, a homomorphism to `𝔽_n` vanishing at a non-`n`-th power
vanishes. -/
theorem hom_eq_zero_of_nonpow {G : Type} [CommGroup G] [Finite G] [IsCyclic G] (hp : n.Prime)
    (φ : G → ZMod n) (hφ : ∀ x y, φ (x * y) = φ x + φ y) {u : G} (hu : ¬ ∃ g : G, g ^ n = u)
    (h0 : φ u = 0) (g : G) : φ g = 0 := by
  have := Fact.mk hp
  obtain ⟨g₀, hg₀⟩ := IsCyclic.exists_generator (α := G)
  have h1 : φ 1 = 0 := by have := hφ 1 1; rw [mul_one] at this; linear_combination -this
  have hpow : ∀ m : ℕ, φ (g₀ ^ m) = m * φ g₀ := fun m => by
    induction m with
    | zero => simp [h1]
    | succ m ih => rw [pow_succ, hφ, ih]; push_cast; ring
  have hgen : ∀ x : G, ∃ m : ℕ, g₀ ^ m = x := fun x =>
    (Submonoid.mem_powers_iff _ _).1 (mem_powers_iff_mem_zpowers.2 (hg₀ x))
  obtain ⟨m, rfl⟩ := hgen u
  obtain ⟨l, rfl⟩ := hgen g
  have hm : (m : ZMod n) ≠ 0 := fun e => by
    obtain ⟨j, rfl⟩ := (ZMod.natCast_eq_zero_iff _ _).1 e
    exact hu ⟨g₀ ^ j, by rw [← pow_mul, mul_comm]⟩
  rw [hpow] at h0 ⊢
  rw [(mul_eq_zero.1 h0).resolve_left hm, mul_zero]

end Local

/-! ### Tame symbols on `k_v` -/

section Sym

variable {k : Type} [Field k] [NumberField k] {v : Place k} {n : ℕ}
  {c : Kv v → Kv v → ZMod n}

/-- The symbol restricted to units. -/
def cU (c : Kv v → Kv v → ZMod n) (x y : (Kv v)ˣ) : ZMod n := c x y

theorem vl_natCast_good (hg : Good n v) : vl (n : Kv v) = 1 :=
  unit_natCast (mt (rc_dvd_iff v).1 hg.2.1)

theorem rc_good (hg : Good n v) : rc (Kv v) ≠ 2 := (rc_ne_two_iff v).2 hg.1

namespace TS

variable (C : TameSym v c)
include C

theorem one_right (x : (Kv v)ˣ) : cU c x 1 = 0 := by
  have := C.mul_right x 1 1 x.ne_zero one_ne_zero one_ne_zero
  rw [mul_one] at this
  change c x 1 = 0
  linear_combination -this

theorem mul_right (x y z : (Kv v)ˣ) : cU c x (y * z) = cU c x y + cU c x z :=
  C.mul_right _ _ _ x.ne_zero y.ne_zero z.ne_zero

theorem mul_left (x y z : (Kv v)ˣ) : cU c (x * y) z = cU c x z + cU c y z :=
  C.mul_left _ _ _ x.ne_zero y.ne_zero z.ne_zero

theorem skew (x y : (Kv v)ˣ) : cU c y x = -cU c x y := C.skew _ _ x.ne_zero y.ne_zero

theorem one_left (x : (Kv v)ˣ) : cU c 1 x = 0 := by rw [skew C, one_right C, neg_zero]

theorem inv_right (x y : (Kv v)ˣ) : cU c x y⁻¹ = -cU c x y := by
  have := mul_right C x y y⁻¹
  rw [mul_inv_cancel, one_right C] at this
  linear_combination -this

theorem inv_left (x y : (Kv v)ˣ) : cU c x⁻¹ y = -cU c x y := by
  rw [skew C, inv_right C, skew C x y, neg_neg]

theorem neg_self (d : (Kv v)ˣ) : cU c d (-d) = 0 := by
  by_cases hd : (d : Kv v) = 1
  · rw [show d = 1 from Units.ext hd, one_left C]
  have h1 : (1 : Kv v) - d ≠ 0 := sub_ne_zero.2 (Ne.symm hd)
  let f : (Kv v)ˣ := Units.mk0 _ h1
  have e1 : cU c d f = 0 := C.steinberg _ _ d.ne_zero h1 (by simp [f])
  have e2 : ((f * (-d)⁻¹ : (Kv v)ˣ) : Kv v) = 1 - (d⁻¹ : (Kv v)ˣ) := by
    have := d.ne_zero
    simp only [f, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_neg, Units.val_mk0]
    field_simp; ring
  have e3 : cU c d⁻¹ (f * (-d)⁻¹) = 0 :=
    C.steinberg _ _ (Units.ne_zero _) (Units.ne_zero _) (by rw [e2]; ring)
  rw [inv_left C, mul_right C, inv_right C, e1] at e3
  linear_combination e3

theorem tame : Tame (cU c) where
  coc s t u := by rw [mul_left C, mul_right C]; ring
  one_left := one_left C
  one_right := one_right C
  sq t a := by rw [mul_right C, skew C t a]; ring
  neg d r := by rw [← neg_mul, mul_right C, neg_self C, zero_add]
  st d f hf t := by
    rw [mul_right C, show cU c d f = 0 from C.steinberg _ _ d.ne_zero f.ne_zero (by rw [hf]; ring),
      zero_add]
  unit s t hs ht := C.units _ _ hs ht

theorem pow_self (hp : rc (Kv v) ≠ 2) (x y : (Kv v)ˣ) : cU c x (y ^ n) = 0 := by
  rw [(tame C).pow_right hp, ZMod.natCast_self, zero_mul]

theorem of_pow (hp : rc (Kv v) ≠ 2) (hn : n ≠ 0) {x y z : Kv v} (hx : x ≠ 0) (hy : y ≠ 0)
    (hz : z ^ n = y) : c x y = 0 := by
  subst hz
  have hz0 : z ≠ 0 := fun e => hy (by rw [e, zero_pow hn])
  have := pow_self C hp (Units.mk0 x hx) (Units.mk0 z hz0)
  rwa [cU, Units.val_pow_eq_pow_val] at this

theorem of_deep_left {x y : Kv v} (hx : x ≠ 0) (hy : y ≠ 0) (h : Sm 1 (x - 1)) : c x y = 0 := by
  rw [C.skew y x hy hx, C.deep y x hy h, neg_zero]

/-- A tame symbol vanishing on a uniformizer and a unit that is no `n`-th power vanishes. -/
theorem symZero_of (hp : n.Prime) (hg : Good n v) {a u : Kv v} (ha : a ≠ 0) (ha1 : ord a = 1)
    (hu : vl u = 1) (hnu : ¬ ∃ z : Kv v, z ^ n = u) (h0 : c a u = 0) : SymZero c := by
  have hodd := rc_good hg
  have hn := vl_natCast_good hg
  let A : (Kv v)ˣ := Units.mk0 a ha
  have hA : ∀ w : (Kv v)ˣ, IsU w → cU c A w = cU c πu w := fun w hw => by
    rw [(tame C).unit_right hodd hw, show od A = 1 from ha1, Int.cast_one, one_mul]
  let L : (Res (Kv v))ˣ → (Kv v)ˣ := fun g => Units.mk0 _ (ne_zero_of_unit (unit_lift g.ne_zero))
  have hL : ∀ g, IsU (L g) := fun g => unit_lift g.ne_zero
  have hcong : ∀ w : (Kv v)ˣ, IsU w → ∀ g : (Res (Kv v))ˣ, (g : Res (Kv v)) = red (w : Kv v) →
      cU c πu w = cU c πu (L g) := fun w hw g hg' => by
    have h1 : Sm 1 (((w / L g : (Kv v)ˣ) : Kv v) - 1) := by
      rw [Units.val_div_eq_div_val, div_sub_one (L g).ne_zero, div_eq_mul_inv,
        sm_unit_mul_iff (unit_inv (hL g)), ← red_eq_iff (sm_of_unit hw) (sm_of_unit (hL g))]
      change _ = red (lift _); rw [red_lift, hg']
    have := (tame C).prin_right hodd h1 πu
    rw [div_eq_mul_inv, mul_right C, inv_right C] at this
    linear_combination this
  have hmul : ∀ g h, cU c πu (L (g * h)) = cU c πu (L g) + cU c πu (L h) := fun g h => by
    rw [← mul_right C, hcong _ ((hL g).mul (hL h)) (g * h)]
    change _ = red (lift _ * lift _)
    rw [red_mul (sm_lift _) (sm_lift _), red_lift, red_lift, Units.val_mul]
  let U : (Kv v)ˣ := Units.mk0 u (ne_zero_of_unit hu)
  let g : (Res (Kv v))ˣ := Units.mk0 _ (red_ne (x := U) hu)
  have hg0 : cU c πu (L g) = 0 := by
    rw [← hcong U hu g rfl, ← hA U hu]; exact h0
  have hng : ¬ ∃ h : (Res (Kv v))ˣ, h ^ n = g := fun ⟨h, hh⟩ =>
    hnu ((exists_root_iff hn hu).2 ⟨h, by rw [← Units.val_pow_eq_pow_val, hh]; rfl⟩)
  intro x y hx hy
  refine (tame C).eq_zero_of_πu hodd (fun w hw => ?_) (Units.mk0 x hx) (Units.mk0 y hy)
  rw [hcong w hw (Units.mk0 _ (red_ne hw)) rfl]
  exact hom_eq_zero_of_nonpow hp (fun g => cU c πu (L g)) hmul hng hg0 _

end TS

end Sym

end QTameCover

end
