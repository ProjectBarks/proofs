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

public import FunctionFieldKernel.ClassField.IGrp
public import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-! Local norms in Kummer extensions of prime degree. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace ClassField

open TauCeti Filter
open scoped Topology

noncomputable section

open Polynomial (C X eval_sub eval_C eval_pow eval_X derivative_sub derivative_C
  derivative_X_pow eval_mul)

variable {F K L : Type} [Field F] [Field K] [Field L] [Algebra F K] [Algebra F L] [Algebra K L]
  [IsScalarTower F K L] [FiniteDimensional K L]
attribute [local instance] algC

/-! ### Roots of units -/

theorem deepP_X_powA {E : Type} [Field E] [Algebra F E] (P : Pl F E) (n : ℕ) :
    ClassField.Nw.DeepP P.valuation 0 (X ^ n) := fun i => by
  rw [Polynomial.coeff_X_pow]
  split_ifs
  · exact ClassField.Nw.Deep.one
  · exact ClassField.Nw.Deep.zero _

theorem natCast_ne_zero_of_root {E : Type} [Field E] {ζ : E} {l : ℕ} (hl : 0 < l)
    (hζ : IsPrimitiveRoot ζ l) : (l : E) ≠ 0 := by
  have : NeZero l := ⟨hl.ne'⟩
  exact hζ.neZero'.out

theorem ord_natCast {E : Type} [Field E] [Algebra F E] (P : Pl F E) (n : ℕ) :
    P.ord (n : E) = 0 := by
  simpa using P.ord_eq_zero_of_isAlgebraic (isAlgebraic_algebraMap (R := F) (A := E) (n : F))

/-- An approximate `l`-th root of a unit lifts to a root in the completion. -/
theorem exists_root_C (v : Pl F K) {l : ℕ} (hl : 0 < l) (hl0 : (l : K) ≠ 0) (a : Kˣ) {t : K}
    (hao : v.ord a = 0) (ht : Deep v 0 t) (hta : Deep v 1 (t ^ l - a)) :
    ∃ s : v.Completionˣ, s ^ l = toC v a ∧
      Deep (cp v) 1 ((s : v.Completion) - algebraMap K _ t) := by
  have ha := a.ne_zero
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [zero_pow hl.ne', zero_sub] at hta
    have := (show Deep v 1 a by simpa using hta.neg).le ha; omega
  have hto : v.ord t = 0 := by
    have h1 := (ord_eq_of_deep_sub (x := t ^ l) ha (by rw [hao]; exact hta)).2
    rw [v.ord_pow, hao] at h1
    exact (mul_eq_zero.1 h1).resolve_left (by exact_mod_cast hl.ne')
  set A := algebraMap K v.Completion (a : K)
  set T := algebraMap K v.Completion t
  have hA : Deep (cp v) 0 A := deep_C.2 (deep_of_le_ord hao.ge)
  have hT : Deep (cp v) 0 T := deep_C.2 ht
  have hder : ((X ^ l - C A : Polynomial v.Completion)).derivative.eval T =
      algebraMap K _ ((l : K) * t ^ (l - 1)) := by
    simp [T, Polynomial.derivative_X_pow]
  have hD : (l : K) * t ^ (l - 1) ≠ 0 := mul_ne_zero hl0 (pow_ne_zero _ ht0)
  obtain ⟨x, hx, hx', -⟩ := newton_fix v (f := X ^ l - C A) ((deepP_X_powA _ l).sub
    (ClassField.Nw.DeepP.C hA)) hT (d := 0) (by rw [hder]; exact (map_ne_zero _).2 hD) le_rfl
    (by rw [hder, ord_C, v.ord_mul hl0 (pow_ne_zero _ ht0), ord_natCast, v.ord_pow, hto]; simp)
    (by rw [eval_sub, eval_pow, eval_X, eval_C]; simpa [A, T] using deep_C.2 hta)
  rw [eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [zero_pow hl.ne'] at hx
    exact (map_ne_zero _).2 ha hx.symm
  exact ⟨Units.mk0 x hx0, Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hx), by simpa using hx'⟩

theorem exists_pow_root {E : Type} [Field E] {ζ ξ : E} {l : ℕ} (hl : 0 < l)
    (hζ : IsPrimitiveRoot ζ l) (hξ : ξ ^ l = 1) : ∃ i : ℕ, ζ ^ i = ξ :=
  have : NeZero l := ⟨hl.ne'⟩
  (hζ.eq_pow_of_pow_eq_one hξ).imp fun _ h => h.2

/-- An `l`-th root of unity in the completion congruent to one is one. -/
theorem eq_one_of_root_C {v : Pl F K} {ζ : K} {l : ℕ} (hl : 0 < l) (hζ : IsPrimitiveRoot ζ l)
    {ξ : v.Completion} (hξ : ξ ^ l = 1) (h : Deep (cp v) 1 (ξ - 1)) : ξ = 1 := by
  obtain ⟨i, rfl⟩ := exists_pow_root hl (hζ.map_of_injective (algebraMap K v.Completion).injective) hξ
  rw [← map_pow, ← map_one (algebraMap K v.Completion), ← map_sub, deep_C] at h
  rw [← map_pow, eq_of_cst (pow_mem (cst_of_pow hl hζ.pow_eq_one) i) (one_mem _) h, map_one]

theorem deep_div_one {v : Pl F K} {x y : K} (hy : y ≠ 0) (ho : v.ord y = 0)
    (h : Deep v 1 (x - y)) : Deep v 1 (x / y - 1) := by
  rw [div_sub_one hy, div_eq_mul_inv]
  have : Deep v 0 y⁻¹ := deep_of_le_ord (by rw [v.ord_inv, ho]; simp)
  simpa using h.mul this

theorem deep_sub_of_div {v : Pl F K} {x y : K} (hy : y ≠ 0) (ho : v.ord y = 0)
    (h : Deep v 1 (x / y - 1)) : Deep v 1 (x - y) := by
  have := h.mul (deep_of_le_ord (v := v) ho.ge)
  rwa [sub_mul, div_mul_cancel₀ _ hy, one_mul, add_zero] at this

theorem ord_of_pow {v : Pl F K} {x : K} {l : ℕ} (hl : 0 < l) (h : v.ord (x ^ l) = 0) :
    v.ord x = 0 := by
  rw [v.ord_pow] at h
  exact (mul_eq_zero.1 h).resolve_left (by exact_mod_cast hl.ne')

/-- Two congruent `l`-th roots of a unit coincide. -/
theorem root_unique {v : Pl F K} {ζ : K} {l : ℕ} (hl : 0 < l) (hζ : IsPrimitiveRoot ζ l)
    {x y : v.Completionˣ} (hxy : x ^ l = y ^ l) (ho : (cp v).ord y = 0)
    (h : Deep (cp v) 1 ((x : v.Completion) - y)) : x = y := by
  rw [← div_eq_one]
  refine Units.ext ?_
  rw [Units.val_div_eq_div_val, Units.val_one]
  refine eq_one_of_root_C hl hζ ?_ (deep_div_one y.ne_zero ho h)
  rw [← Units.val_div_eq_div_val, ← Units.val_pow_eq_pow_val, div_pow, hxy, div_self',
    Units.val_one]

theorem root_fix {w : Pl F L} {g : Gal(L/K)} (hg : g • w = w) {ζ : L} {l : ℕ} (hl : 0 < l)
    (hζ : IsPrimitiveRoot ζ l) {a : Lˣ} (ha : gal g a = a) (hao : w.ord a = 0)
    {s : w.Completionˣ} (hs : s ^ l = toC w a) {t : L}
    (hst : Deep (cp w) 1 ((s : w.Completion) - algebraMap L _ t)) (ht : Deep w 1 (g t - t)) :
    au (cAut g hg) s = s := by
  refine root_unique hl hζ (by rw [← map_pow, hs, au_cAut, ha])
    (ord_of_pow hl (by rw [← Units.val_pow_eq_pow_val, hs, ord_toC, hao])) ?_
  have h1 := (cAut_iso hg).deep.2 hst
  rw [map_sub, cAut_apply] at h1
  have h2 := deep_C.2 ht
  rw [map_sub] at h2
  simpa using (h1.add h2).sub hst

/-- A unit congruent to one is an `l`-th power in the completion. -/
theorem exists_root_one (v : Pl F K) {l : ℕ} (hl : 0 < l) (hl0 : (l : K) ≠ 0) (a : Kˣ)
    (ha : Deep v 1 ((a : K) - 1)) : ∃ s : v.Completionˣ, s ^ l = toC v a := by
  obtain ⟨s, hs, -⟩ := exists_root_C v hl hl0 a (ord_eq_zero_of_deep ha le_rfl) (deep_one' v)
    (by rw [one_pow, ← neg_sub]; exact ha.neg)
  exact ⟨s, hs⟩

/-! ### Transfer with a twisted preimage -/

theorem exists_fix_ord' {w : Pl F L} {g : Gal(L/K)} (hg : g • w = w) {n f : ℕ} (hn : 0 < n)
    (ho : orderOf g = n) {g' : Gal(L/K)}
    (hg' : g' • w = w) (hcomm : g * g' = g' * g) (hf : g' ^ f = 1) {a x y d : Lˣ}
    (T : Tr (gal g) (gal g') n a x y) {c : w.Completionˣ}
    (hc : cn (au (cAut g hg)) n c = toC w a)
    (hc' : au (cAut g' hg') c / c = toC w (gal g d / d)) :
    ∃ z : L, g z = z ∧ w.ord y = w.ord z + w.ord d := by
  have ho' := (orderOf_cAut hg).trans ho
  have T' := T.map (toC w) (fun x => (au_cAut hg x).symm) (fun x => (au_cAut hg' x).symm)
  obtain ⟨z, hz⟩ := h90 _ hn ho' (toC w x / c) (by rw [map_div, T'.nrm, hc, div_self'])
  obtain ⟨h1, -⟩ := Tr.fixed (f := f) (d := toC w d) T'
    (fun x => Units.ext (cAut_comm hg hg' hcomm x))
    (au_pow_self ((cAut_pow_eq_one hg').2 hf)) hz (by rw [hc', map_div, au_cAut])
  set u := toC w y / (au (cAut g' hg') z / z * toC w d) with hu
  have hord : (cp w).ord u = w.ord y - w.ord d := by
    rw [hu, ord_divU, ord_mulU, ord_divU, coe_au, (cAut_iso hg').ord, sub_self, ord_toC,
      ord_toC]; simp
  obtain ⟨z', hz1, hz2⟩ := exists_near_fix hg hn ho (au_fix.1 h1) ((cp w).ord u + 1)
  refine ⟨z', hz1, ?_⟩
  rw [← ord_C w z', (ord_eq_of_deep_sub u.ne_zero (by simpa using hz2.neg)).2, hord]
  ring

/-! ### Kummer generators -/

theorem iter_twist {G : Type} [CommGroup G] {s : G →* G} {θ ζ : G} (hζ : s ζ = ζ)
    (hθ : s θ / θ = ζ) (i : ℕ) : s^[i] θ / θ = ζ ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 : s (s^[i] θ) / s θ = ζ ^ i := by
      rw [← map_div, ih, map_pow, hζ]
    rw [Function.iterate_succ_apply', pow_succ, ← h1, ← hθ, div_mul_div_cancel]

theorem twist_pow {G : Type} [CommGroup G] {s : G →* G} {θ ζ : G} (hθ : s θ / θ = ζ) (k : ℕ) :
    s (θ ^ k) / θ ^ k = ζ ^ k := by rw [map_pow, ← div_pow, hθ]

theorem exists_kummer {E : Type} [Field E] (s : E ≃+* E) {l : ℕ} (hl : 0 < l)
    (hs : orderOf s = l) (ζ : Eˣ) (hζ : au s ζ = ζ) (hl1 : ζ ^ l = 1) :
    ∃ θ : Eˣ, au s θ / θ = ζ := h90 s hl hs ζ (by rw [cn_fixed _ hζ, hl1])

/-- If `l` does not divide `c`, every integer is congruent to a multiple of `c`. -/
theorem exists_mult {l : ℕ} (hl : l.Prime) {c : ℤ} (hc : ¬ (l : ℤ) ∣ c) (A : ℤ) :
    ∃ j : ℕ, (l : ℤ) ∣ A - j * c := by
  have := Fact.mk hl
  have hc' : (c : ZMod l) ≠ 0 := fun h => hc ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h)
  refine ⟨((A : ZMod l) / c).val, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ?_⟩
  push_cast
  rw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ hc', sub_self]

theorem dvd_of_dvd_mul {l : ℕ} (hl : l.Prime) {c k : ℤ} (hc : ¬ (l : ℤ) ∣ c)
    (h : (l : ℤ) ∣ k * c) : (l : ℤ) ∣ k :=
  ((Nat.prime_iff_prime_int.1 hl).dvd_or_dvd h).resolve_right hc

/-! ### Residue fields -/

/-- In a cyclic group of order `N (q - 1)` with `l ∣ N`, elements killed by `q - 1` are
`l`-th powers. -/
theorem exists_pow_cyc {G : Type} [CommGroup G] [Finite G] [IsCyclic G] {l r N : ℕ}
    (hr : 0 < r) (hG : Nat.card G = r * N) (hN : l ∣ N) (x : G) (hx : x ^ r = 1) :
    ∃ y : G, y ^ l = x := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  obtain ⟨k, rfl⟩ := mem_powers_iff_mem_zpowers.2 (hg x)
  have ho : orderOf g = r * N := (orderOf_eq_card_of_forall_mem_zpowers hg).trans hG
  rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one, ho, mul_comm k] at hx
  obtain ⟨j, rfl⟩ := hN.trans (Nat.dvd_of_mul_dvd_mul_left hr hx)
  exact ⟨g ^ j, by simp only; rw [← pow_mul, mul_comm]⟩

theorem dvd_geom {q l : ℕ} (h : (l : ℤ) ∣ (q : ℤ) - 1) (n : ℕ) :
    (l : ℤ) ∣ (∑ i ∈ Finset.range n, (q : ℤ) ^ i) - n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 : (l : ℤ) ∣ (q : ℤ) ^ n - 1 := h.trans (by simpa using sub_dvd_pow_sub_pow (q : ℤ) 1 n)
    have := dvd_add ih h1
    convert this using 1
    push_cast; ring

variable [FF F K] [Finite F]

theorem res_ne_zero_of_ord {v : Pl F K} {x : K} (hx : x ≠ 0) (ho : v.ord x = 0) :
    res v x ≠ 0 := (res_ne_zero (deep_of_le_ord ho.ge)).2 fun h => by have := h.le hx; omega

theorem dvd_card_res {v : Pl F K} {ζ : K} {l : ℕ} (hl : 0 < l) (hζ : IsPrimitiveRoot ζ l) :
    l ∣ Nat.card v.ResidueField - 1 := by
  have := finite_res v
  let := Fintype.ofFinite v.ResidueField
  have hc : ζ ∈ cst F := cst_of_pow hl hζ.pow_eq_one
  have hd := deep_cst v hc
  have hζ0 := hζ.ne_zero hl.ne'
  have hr : IsPrimitiveRoot (res v ζ) l := by
    refine ⟨by rw [← (res_powA hd l).2, hζ.pow_eq_one, res_one], fun i hi => ?_⟩
    rw [← (res_powA hd i).2, ← res_one v, res_eq_iff (res_powA hd i).1 (deep_one' v)] at hi
    exact hζ.dvd_of_pow_eq_one i (eq_of_cst (pow_mem hc i) (one_mem _) hi)
  rw [hr.eq_orderOf, Nat.card_eq_fintype_card]
  exact orderOf_dvd_of_pow_eq_one (FiniteField.pow_card_sub_one_eq_one _ (hr.ne_zero hl.ne'))

variable [FF F L]

/-- An approximate `l`-th root upstairs when `l` divides the residue degree. -/
theorem exists_approx_root (w : Pl F L) {ζ : K} {l : ℕ} (hl : 0 < l) (hζ : IsPrimitiveRoot ζ l)
    (hw : l ∣ ine K w) (a : Kˣ) (ha : (dn K w).ord a = 0) :
    ∃ t : L, Deep w 0 t ∧ Deep w 1 (t ^ l - algebraMap K L a) := by
  have := finite_res w
  have := finite_res (dn K w)
  let := Fintype.ofFinite w.ResidueField
  let := Fintype.ofFinite (dn K w).ResidueField
  classical
  have hd : Deep (dn K w) 0 a := deep_of_le_ord ha.ge
  set x := res (dn K w) a with hx
  have hx0 : x ≠ 0 := res_ne_zero_of_ord a.ne_zero ha
  set q := Nat.card (dn K w).ResidueField with hq
  have hq1 : 1 < q := Finite.one_lt_card
  have hN : Nat.card w.ResidueField = q ^ ine K w := by
    rw [hq, card_res, card_res, deg_up (K := K) w, pow_mul]
  set N := ∑ i ∈ Finset.range (ine K w), q ^ i with hNdef
  have hgeom : (q - 1) * N = q ^ ine K w - 1 := by
    have := geom_sum_mul (q : ℤ) (ine K w)
    have h2 : ((q - 1) * N : ℕ) = ((q ^ ine K w - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_sub hq1.le, Nat.cast_sub (Nat.one_le_pow _ _ (Nat.zero_lt_of_lt hq1))]
      push_cast [hNdef]
      rw [mul_comm, this]
    exact_mod_cast h2
  have hlN : l ∣ N := by
    have h1 : (l : ℤ) ∣ (q : ℤ) - 1 := by
      have := Int.natCast_dvd_natCast.2 (dvd_card_res (v := dn K w) hl hζ)
      rwa [Nat.cast_sub hq1.le, Nat.cast_one] at this
    have h2 := (dvd_sub_left (Int.natCast_dvd_natCast.2 hw)).1 (dvd_geom h1 (ine K w))
    rw [← Int.natCast_dvd_natCast]
    simpa [hNdef] using h2
  set y := algebraMap (dn K w).ResidueField w.ResidueField x
  obtain ⟨z, hz⟩ := exists_pow_cyc (G := w.ResidueFieldˣ) (r := q - 1) (N := N)
    (Nat.sub_pos_of_lt hq1) (by rw [Nat.card_units, hN, hgeom]) hlN
    (Units.mk0 y ((map_ne_zero _).2 hx0)) (Units.ext (by
      rw [Units.val_pow_eq_pow_val, Units.val_mk0, ← map_pow, hq, Nat.card_eq_fintype_card,
        FiniteField.pow_card_sub_one_eq_one _ hx0, map_one, Units.val_one]))
  obtain ⟨t, ht, htz⟩ := exists_res w z
  refine ⟨t, ht, (res_eq_iff (res_powA ht l).1 (deep_alg0.2 hd)).1 ?_⟩
  rw [(res_powA ht l).2, htz, res_alg w hd, ← Units.val_pow_eq_pow_val, hz]; rfl

/-- A residue fixed by Frobenius comes from below. -/
theorem exists_res_below (w : Pl F L) {t : L} (ht : Deep w 0 t)
    (h : Deep w 1 (t ^ Nat.card F ^ (dn K w).degree - t)) :
    ∃ r : K, Deep (dn K w) 0 r ∧ Deep w 1 (t - algebraMap K L r) := by
  have := finite_res (dn K w)
  let := Fintype.ofFinite (dn K w).ResidueField
  rw [← res_eq_iff (res_powA ht _).1 ht, (res_powA ht _).2, ← card_res,
    Nat.card_eq_fintype_card, TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap] at h
  obtain ⟨c, hc⟩ := h
  obtain ⟨r, hr, rfl⟩ := exists_res _ c
  exact ⟨r, hr, (res_eq_iff ht (deep_alg0.2 hr)).1 (by rw [res_alg w hr, hc])⟩

theorem deep_pow_sub {v : Pl F K} {x y : K} (hx : Deep v 0 x) (hy : Deep v 0 y)
    (h : Deep v 1 (x - y)) (n : ℕ) : Deep v 1 (x ^ n - y ^ n) :=
  (res_eq_iff (res_powA hx n).1 (res_powA hy n).1).1 (by
    rw [(res_powA hx n).2, (res_powA hy n).2, (res_eq_iff hx hy).2 h])

end

end ClassField
