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

public import FunctionFieldKernel.Quadratic.Sym
public import Mathlib.FieldTheory.KummerExtension

/-! The Kummer pair: a global element pairing nontrivially with `a` at exactly two places. -/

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

namespace Inputs.Quadratic

open ClassField
open KernelCore.Embed (IsNorm Rep nrms mem_nrms isNorm_sq isNorm_of_isSquare isNorm_neg_self)

noncomputable section

open Polynomial (C X)

/-! ### Ideles -/

section Idl
variable (F K : Type) [Field F] [Field K] [_root_.Algebra F K]

/-- Ideles. -/
def idG : Subgroup (∀ v : Pl F K, v.Completionˣ) where
  carrier := {f | {v | (cp v).ord (f v) ≠ 0}.Finite}
  one_mem' := by simp
  mul_mem' {f g} hf hg := (hf.union hg).subset fun v hv => by
    by_contra h
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at h
    exact hv (by rw [Pi.mul_apply, ord_mulU, h.1, h.2, add_zero])
  inv_mem' {f} hf := hf.subset fun v hv h => hv (by rw [Pi.inv_apply, ord_invU, h, neg_zero])

/-- The idele structure. -/
def idl : Idl F K (idG F K) where
  ev v := (Pi.evalMonoidHom (fun v : Pl F K => v.Completionˣ) v).comp (idG F K).subtype
  fin x := x.2
  mk' f hf := ⟨⟨f, hf⟩, fun _ => rfl⟩

end Idl

/-- In a group of prime order `q`, two nontrivial elements generate each other. -/
theorem exists_cancel {G : Type} [CommGroup G] {q : ℕ} (hq : q.Prime) (hG : Nat.card G = q)
    {x y : G} (hy : y ≠ 1) : ∃ j : ℕ, x * y ^ j = 1 := by
  have := Fact.mk hq
  have : Finite G := Nat.finite_of_card_ne_zero (hG ▸ hq.ne_zero)
  obtain ⟨j, hj⟩ := (Submonoid.mem_powers_iff _ _).1
    (mem_powers_iff_mem_zpowers.2 (mem_zpowers_of_prime_card hG (g' := x⁻¹) hy))
  exact ⟨j, by rw [show y ^ j = x⁻¹ from hj, mul_inv_cancel]⟩

theorem div_div_cancel_left_aux {G : Type} [CommGroup G] (x y z : G) :
    x / y / z / x = (y * z)⁻¹ := by
  rw [div_right_comm, div_right_comm x, div_self', one_div, div_eq_mul_inv, mul_inv]

variable {F K L : Type} [Field F] [Field K] [Field L] [_root_.Algebra F K] [_root_.Algebra F L]
  [_root_.Algebra K L] [IsScalarTower F K L] [FiniteDimensional K L]
attribute [local instance] algC

/-! ### Transfer along places of residue degree one -/

theorem cong_of_inc1 {w : Pl F L} {x : Kˣ} (h : inc K L x ∈ cong {w} 1) :
    x ∈ cong {dn K w} 1 := by
  rw [mem_cong11] at h ⊢
  rwa [← deep_alg1 (w := w), map_sub, map_one]

variable [FF F K] [FF F L] [Finite F]

theorem ord_of_root {q : ℕ} (hq : 0 < q) {w : Pl F L} {α : Lˣ} {a : Kˣ}
    (hα : α ^ q = inc K L a) (ha : (dn K w).ord a = 0) : w.ord α = 0 :=
  ord_of_pow hq (by rw [← Units.val_pow_eq_pow_val, hα]; exact ord_inc_eq_zero.2 ha)

/-- At a place of residue degree one every residue comes from below. -/
theorem exists_below {w : Pl F L} (hf : ine K w = 1) {t : L} (ht : Deep w 0 t) :
    ∃ r : K, Deep (dn K w) 0 r ∧ Deep w 1 (t - algebraMap K L r) := by
  refine exists_res_below w ht ?_
  have := deep_pow_card ht
  rwa [deg_up (K := K) w, hf, mul_one] at this

theorem exists_belowU {w : Pl F L} (hf : ine K w = 1) {t : Lˣ} (ht : w.ord t = 0) :
    ∃ r : Kˣ, (dn K w).ord r = 0 ∧ t / inc K L r ∈ cong {w} 1 := by
  obtain ⟨r, hr, h⟩ := exists_below hf (deep_of_ord0 ht)
  obtain ⟨h0, ho⟩ := ord_eq_of_deep_sub t.ne_zero (by rw [ht, zero_add]; exact dswap h)
  rw [ht] at ho
  refine ⟨Units.mk0 r fun e => h0 (by rw [e, map_zero]), ord_inc_eq_zero.1 ho, div_cong1 ?_⟩
  rw [coe_inc, Units.val_mk0, ho, zero_add]; exact h

/-- Being a local power descends along a place of local degree one. -/
theorem lpow_of_inc {q : ℕ} (hq : 0 < q) {w : Pl F L} (he : ram K w = 1) (hf : ine K w = 1)
    {x : Kˣ} (h : inc K L x ∈ lpow q w) : x ∈ lpow q (dn K w) := by
  have ho : ∀ y : Kˣ, w.ord (inc K L y) = (dn K w).ord y := fun y => by
    rw [ord_inc, he, Nat.cast_one, one_mul]
  obtain ⟨s, hs⟩ := exists_unit_of_odv (q := q) (v := dn K w) (x := x)
    (by rw [mem_odv, ← ho]; exact dvd_ord_of_lpow h)
  rw [← div_pow_mem_iff pws_le_lpow x s]
  rw [← div_pow_mem_iff pws_le_lpow (inc K L x) (inc K L s), ← map_pow, ← map_div] at h
  generalize x / s ^ q = y at hs h ⊢
  obtain ⟨t, ht⟩ := mem_lpow.1 h
  have ht0 : w.ord t = 0 := ord_of_pow hq (by
    rw [← Units.val_pow_eq_pow_val, ← ord_of_div_cong ht, ho, hs])
  obtain ⟨r, -, hr⟩ := exists_belowU hf ht0
  refine mem_lpow.2 ⟨r, cong_of_inc1 (w := w) ?_⟩
  rw [map_div, map_pow, ← div_mul_div_cancel _ (t ^ q), ← div_pow]
  exact mul_mem ht (pow_mem hr q)

/-! ### Local norms in a Kummer extension -/

variable [IsGalois K L] [IsCyclic Gal(L/K)]

variable (L) in
/-- Global elements that are local norms at `v`. -/
def lN (v : Pl F K) : Subgroup Kˣ := (lnrm L v).comap (toC v)

theorem mem_lN {v : Pl F K} {x : Kˣ} : x ∈ lN L v ↔ toC v x ∈ lnrm L v := Iff.rfl

theorem nrm_mem_lN (v : Pl F K) (y : Lˣ) : nrm K L y ∈ lN L v := nrm_mem_lnrm v y

theorem exists_near_lN {v : Pl F K} {x : Kˣ} (h : x ∈ lN L v) :
    ∃ y : Lˣ, x / nrm K L y ∈ cong {v} 1 :=
  (exists_nrm_near (mem_lN.1 h) 1).imp fun y hy => toC_mem_cC.1 (by rwa [map_div])

/-- Data of a Kummer extension of prime degree. -/
structure Kum (q : ℕ) (ζ a : Kˣ) (α : Lˣ) : Prop where
  prime : q.Prime
  rank : Module.finrank K L = q
  root : IsPrimitiveRoot (ζ : K) q
  pow : α ^ q = inc K L a
  gen : ∀ g : Gal(L/K), gal g α = α → g = 1

namespace Kum
variable {q : ℕ} {ζ a : Kˣ} {α : Lˣ} (D : Kum q ζ a α)
include D

theorem prime' : (Module.finrank K L).Prime := D.rank ▸ D.prime

theorem root' : IsPrimitiveRoot (ζ : K) (Module.finrank K L) := D.rank ▸ D.root

theorem rootL : IsPrimitiveRoot ((inc K L ζ : Lˣ) : L) q :=
  D.root.map_of_injective (algebraMap K L).injective

theorem cst0 : (q : K) ≠ 0 := natCast_ne_zero_of_root D.prime.pos D.root

theorem twist (g : Gal(L/K)) : ∃ i : ℕ, gal g α / α = inc K L (ζ ^ i) := by
  obtain ⟨i, hi⟩ := exists_pow_rootU D.prime.pos D.rootL (ξ := gal g α / α)
    (by rw [div_pow, ← map_pow, D.pow, gal_inc, div_self'])
  exact ⟨i, by rw [map_pow, hi]⟩

theorem cst_twist (i : ℕ) : ((inc K L (ζ ^ i) : Lˣ) : L) ∈ cst F :=
  cst_of_pow D.prime.pos (by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, ← pow_mul, mul_comm, pow_mul,
      show ζ ^ q = 1 from Units.ext (by simpa using D.root.pow_eq_one), one_pow, map_one]; rfl)

/-- An automorphism whose twist is congruent to one is trivial. -/
theorem eq_one_of_twist {w : Pl F L} {g : Gal(L/K)} (h : gal g α / α ∈ cong {w} 1) : g = 1 := by
  obtain ⟨i, hi⟩ := D.twist g
  refine D.gen g ?_
  rw [← div_eq_one, hi]
  rw [hi] at h
  exact Units.ext (eq_of_cst (cst_twist D i) (one_mem _) (mem_cong11.1 h))

omit D in
theorem twist_div (g : Gal(L/K)) (α : Lˣ) (r : Kˣ) :
    gal g (α / inc K L r) / (α / inc K L r) = gal g α / α := by
  rw [map_div, gal_inc, div_div_div_cancel_right]

theorem ram_one {w : Pl F L} (h : a ∈ odv q (dn K w)) : ram K w = 1 := by
  by_contra he
  obtain ⟨r, hr⟩ := exists_unit_of_odv h
  have hβ : (α / inc K L r) ^ q = inc K L (a / r ^ q) := by rw [div_pow, D.pow, map_div, map_pow]
  have h0 := ord_of_root D.prime.pos hβ hr
  obtain ⟨g, hg, -, hI⟩ := exists_inertia (K := K) w he
  refine hg (D.eq_one_of_twist (w := w) ?_)
  rw [← twist_div g α r]
  exact div_cong1 (by rw [h0, zero_add]; exact hI _ (deep_of_ord0 h0))

theorem not_mem_rams {v : Pl F K} (h : a ∈ odv q v) : v ∉ rams K L := fun hv => by
  obtain ⟨w, rfl⟩ : ∃ w : Pl F L, dn K w = v := ⟨_, dn_abv v⟩
  exact (mem_rams w).1 hv (D.ram_one h)

theorem ram_eq_q {w : Pl F L} (h : a ∉ odv q (dn K w)) : ram K w = q := by
  have h1 : (q : ℤ) ∣ ram K w * (dn K w).ord a := ⟨w.ord α, by rw [← ord_inc, ← D.pow, ord_powU]⟩
  have h2 := ((Nat.prime_iff_prime_int.1 D.prime).dvd_or_dvd h1).resolve_right h
  exact ((Nat.dvd_prime D.prime).1 (D.rank ▸ ram_dvd (K := K) w)).resolve_left fun e =>
    D.prime.not_dvd_one (e ▸ Int.natCast_dvd_natCast.1 h2)

theorem ine_one {w : Pl F L} (h : a ∉ odv q (dn K w)) : ine K w = 1 := by
  have := card_fib_mul (K := K) w
  rw [D.ram_eq_q h, D.rank] at this
  have h2 : (fib L (dn K w)).card * ine K w * q = 1 * q := by linarith
  exact Nat.eq_one_of_mul_eq_one_left (Nat.eq_of_mul_eq_mul_right D.prime.pos h2)

theorem split {v : Pl F K} (h : a ∈ lpow q v) : Split L v := by
  obtain ⟨w, rfl⟩ : ∃ w : Pl F L, dn K w = v := ⟨_, dn_abv v⟩
  refine split_of_dec w fun g hg => D.eq_one_of_twist (w := w) ?_
  obtain ⟨r, hr⟩ := mem_lpow.1 h
  set β := α / inc K L r with hβd
  have hβ : β ^ q ∈ cong {w} 1 := by
    rw [hβd, div_pow, D.pow, ← map_pow, ← map_div]; exact inc_cong hr
  have h0 : w.ord β = 0 := ord_of_pow D.prime.pos (by
    rw [← Units.val_pow_eq_pow_val]; exact ord_of_cong hβ)
  have : NeZero q := ⟨D.prime.ne_zero⟩
  have hζ1 : inc K L ζ ^ q = 1 := Units.ext (by simpa using D.rootL.pow_eq_one)
  have hz0 : w.ord (inc K L ζ) = 0 := ord_of_pow D.prime.pos (by
    rw [D.rootL.pow_eq_one]; exact w.ord_one)
  have hprim : IsPrimitiveRoot (rU w (inc K L ζ) hz0) q := by
    refine IsPrimitiveRoot.iff_orderOf.2 ?_
    have := Fact.mk D.prime
    refine orderOf_eq_prime ?_ fun e => D.rootL.ne_one D.prime.one_lt ?_
    · rw [← rU_pow hz0 q (ord0_pow hz0 q)]
      apply Units.ext
      simp only [rU, Units.val_mk0, hζ1, Units.val_one, res_one]
    · have h1 : inc K L ζ / 1 ∈ cong {w} 1 := cong_of_rU hz0 (ord_oneU w) (by
        rw [e]; exact Units.ext (res_one w).symm)
      rw [div_one] at h1
      exact eq_of_cst (cst_of_pow D.prime.pos D.rootL.pow_eq_one) (one_mem _) (mem_cong11.1 h1)
  have hb1 : rU w β h0 ^ q = 1 := by
    rw [← rU_pow h0 q (ord0_pow h0 q)]
    have := (res_eq_iff (deep_of_ord0 (ord_of_cong hβ)) (deep_one' w)).2 (mem_cong11.1 hβ)
    exact Units.ext (by simpa [rU, res_one] using this)
  obtain ⟨i, -, hi⟩ := (IsPrimitiveRoot.coe_units_iff.2 hprim).eq_pow_of_pow_eq_one
    (ξ := (rU w β h0 : w.ResidueField)) (by rw [← Units.val_pow_eq_pow_val, hb1]; rfl)
  have hγ : β / inc K L (ζ ^ i) ∈ cong {w} 1 := by
    rw [map_pow]; exact cong_of_rU h0 (ord0_pow hz0 i) (Units.ext (by rw [rU_pow hz0 i, Units.val_pow_eq_pow_val, hi]))
  have hgγ : gal g (β / inc K L (ζ ^ i)) ∈ cong {w} 1 := by
    rw [mem_cong11] at hγ ⊢
    rwa [coe_gal, ← map_one g, ← map_sub, deep_fix hg]
  have := div_mem hgγ hγ
  rwa [twist_div, hβd, twist_div] at this

theorem cC_le (v : Pl F K) : cC v 1 ≤ lnrm L v :=
  cC_le_lnrm_kum D.rank.symm D.prime.pos D.cst0 v

theorem lpow_le (v : Pl F K) : lpow q v ≤ lN L v := by
  refine sup_le ?_ fun x hx => mem_lN.2 (D.cC_le v (toC_mem_cC.2 hx))
  rintro _ ⟨x, rfl⟩
  change toC v (x ^ q) ∈ lnrm L v
  rw [map_pow]
  have := pow_mem_lnrm (L := L) v (toC v x)
  rwa [D.rank] at this

theorem mem_of_split {v : Pl F K} (h : Split L v) (x : Kˣ) : x ∈ lN L v := by
  obtain ⟨ρ, -⟩ := exists_emb (dn_abv (L := L) v) (ram_of_split h (dn_abv v))
    (ine_of_split h (dn_abv v))
  rw [mem_lN, lnrm_eq_top ρ]; trivial

theorem orth {v : Pl F K} {b : Kˣ} (h : a ∈ odv q v) (hb : b ∈ lN L v) : Orth q v a b := by
  have hd := fv_dvd_lnrm (mem_lN.1 hb)
  rw [ord_toC] at hd
  have hw : dn K (abv L v) = v := dn_abv v
  rcases (Nat.dvd_prime D.prime).1 (D.rank ▸ ine_dvd (K := K) (abv L v)) with e | e
  · have := (split_dn_iff (K := K) (abv L v)).2 ⟨ram_eq_one (by rw [hw]; exact D.not_mem_rams h), e⟩
    rw [hw] at this
    obtain ⟨ρ, -⟩ := exists_emb hw (ram_of_split this hw) e
    refine .inl ((toC_mem_pws D.prime.pos D.cst0).1 ⟨Units.map ρ.toRingHom.toMonoidHom α, ?_⟩)
    change Units.map ρ.toRingHom.toMonoidHom α ^ q = _
    rw [← map_pow, D.pow]
    exact Units.ext (ρ.commutes _)
  · exact .inr (.inr ⟨h, by rw [mem_odv, ← e]; exact hd⟩)

theorem prod_div_pow (f : Gal(L/K) → Lˣ) (x : Lˣ) :
    ∏ g, f g / x = (∏ g, f g) / x ^ q := by
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, D.rank]

theorem fix {w : Pl F L} (h : a ∉ odv q (dn K w)) (g : Gal(L/K)) : g • w = w := by
  by_cases h1 : g = 1
  · rw [h1, one_smul]
  · exact fix_of_ram (gen_of_ne D.prime' h1) D.prime' (D.ram_eq_q h ▸ D.prime.ne_one)

theorem ord_N {w : Pl F L} (h : a ∉ odv q (dn K w)) (y : Lˣ) :
    (dn K w).ord (nrm K L y) = w.ord y := by
  obtain ⟨g, hg⟩ := exists_ne_one D.prime'
  have h2 := ord_cn_inv w (gal g) (fun x => ord_dec (D.fix h g) x) (Module.finrank K L) y
  rw [← inc_nrm_cn (gen_of_ne D.prime' hg), ord_inc, D.ram_eq_q h, D.rank] at h2
  exact mul_left_cancel₀ (by exact_mod_cast D.prime.ne_zero) h2

/-- At a ramified place every order is the order of a norm. -/
theorem exists_N_ord {v : Pl F K} (h : a ∉ odv q v) (m : ℤ) :
    ∃ y : Lˣ, v.ord (nrm K L y) = m := by
  obtain ⟨w, rfl⟩ : ∃ w : Pl F L, dn K w = v := ⟨_, dn_abv v⟩
  obtain ⟨y, hy⟩ := exists_ord_C w m
  exact ⟨y, (D.ord_N h y).trans hy⟩

/-- At a ramified place a unit that is a local norm is a local power. -/
theorem lpow_of_lN {v : Pl F K} (h : a ∉ odv q v) {b : Kˣ} (hb0 : v.ord b = 0)
    (hb : b ∈ lN L v) : b ∈ lpow q v := by
  obtain ⟨w, rfl⟩ : ∃ w : Pl F L, dn K w = v := ⟨_, dn_abv v⟩
  obtain ⟨y, hy⟩ := exists_near_lN hb
  have hy0 : w.ord y = 0 := by rw [← D.ord_N h, ← ord_of_div_cong hy]; exact hb0
  obtain ⟨s, -, hs⟩ := exists_belowU (D.ine_one h) hy0
  refine (lpow_iff_of_div hy).2 (mem_lpow.2 ⟨s, cong_of_inc1 (w := w) ?_⟩)
  rw [map_div, map_pow, inc_nrm, ← D.prod_div_pow]
  refine prod_mem fun g _ => ?_
  by_cases h1 : g = 1
  · subst h1; exact hs
  · have hI := inr_of_ram D.prime' h1 (D.ram_eq_q h ▸ D.prime.ne_one)
    have h2 : gal g y / y ∈ cong {w} 1 :=
      div_cong1 (by rw [hy0, zero_add]; exact hI.2 _ (deep_of_ord0 hy0))
    simpa using mul_mem h2 hs

/-- **The Kummer pair** inside a fixed extension. -/
theorem pair' {p r : Pl F K} (hpr : p ≠ r) (hp : a ∉ odv q p) (hr : a ∉ odv q r)
    (V : Finset (Pl F K)) (hpV : p ∉ V) (hrV : r ∉ V) (e : ℕ) :
    ∃ b : Kˣ, b ∈ cong V e ∧ p.ord b = 0 ∧ b ∉ lpow q p ∧
      ∀ w, w ≠ p → w ≠ r → w ∉ V → Orth q w a b ∧ (a ∉ odv q w → w.ord b = 0) := by
  classical
  obtain ⟨G⟩ := nonempty_good (F := F) (K := K) (L := L)
  obtain ⟨Φ, -, hker, -⟩ := G.exists_cls (idl F K)
  have hcard := dvd_card_res (v := p) D.prime.pos D.root
  obtain ⟨u, hu0, hu⟩ := exists_nonpow_unit D.prime hcard
  obtain ⟨u', hu0', hu'⟩ := exists_nonpow_unit (v := r) D.prime
    (dvd_card_res D.prime.pos D.root)
  obtain ⟨x, hx, hx'⟩ := (idl F K).exists_single p (toC p u)
  obtain ⟨y, hy, hy'⟩ := (idl F K).exists_single r (toC r u')
  have hy1 : Φ y ≠ 1 := fun h => hu' (D.lpow_of_lN hr hu0' (mem_lN.2 (hy ▸
    (idl F K).inj D.prime' D.root' hy' (hker ▸ MonoidHom.mem_ker.2 h))))
  obtain ⟨j, hj⟩ := exists_cancel D.prime (G.card_Q.trans D.rank) (x := Φ x) hy1
  obtain ⟨b₀, hb₀⟩ := (idl F K).exists_of_grp (x := x * y ^ j) (hker ▸ MonoidHom.mem_ker.2
    (by rwa [map_mul, map_pow]))
  have hb₀p : u / b₀ ∈ lN L p := mem_lN.2 (by
    have := hb₀ p; rwa [map_mul, map_pow, hx, hy' p hpr, one_pow, mul_one, ← map_div] at this)
  have hb₀w : ∀ w, w ≠ p → w ≠ r → b₀ ∈ lN L w := fun w h1 h2 => by
    have := hb₀ w
    rw [map_mul, map_pow, hx' w h1, hy' w h2, one_pow, mul_one, one_div, inv_mem_iff] at this
    exact this
  obtain ⟨z, hz⟩ := exists_nrm_approx V e b₀ fun w hw =>
    hb₀w w (fun h => hpV (h ▸ hw)) fun h => hrV (h ▸ hw)
  set b₁ := b₀ / nrm K L z with hb₁
  -- make `b₁` a unit at the ramified places outside `V` and `r`
  set T := insert p ((pdiv F a).support.filter fun w => a ∉ odv q w ∧ w ∉ V ∧ w ≠ r) with hT
  have hTm : ∀ w, w ∈ T ↔ a ∉ odv q w ∧ w ∉ V ∧ w ≠ r := fun w => by
    rw [hT, Finset.mem_insert, Finset.mem_filter, Finsupp.mem_support_iff, pdiv_apply]
    constructor
    · rintro (rfl | h)
      · exact ⟨hp, hpV, hpr⟩
      · exact h.2
    · intro h
      exact .inr ⟨fun h0 => h.1 (odv_of_ord0 h0), h⟩
  choose! t ht using fun w (hw : w ∈ T) => D.exists_N_ord ((hTm w).1 hw).1 (w.ord b₁)
  set E := max e 1 * Module.finrank K L
  obtain ⟨z', hz'⟩ := exists_approx (up L (T ∪ V)) E fun w => if dn K w ∈ T then t (dn K w) else 1
  have key : ∀ w ∈ T ∪ V, nrm K L (z' / if w ∈ T then t w else 1) ∈ cong {w} e := fun w hw =>
    nrm_mem_cong fun W hW => by
      have e' : dn K W = w := Finset.mem_singleton.1 (mem_up.1 hW)
      have := hz' W (mem_up.2 (e' ▸ hw))
      simp only [e'] at this
      exact this W (Finset.mem_singleton_self W)
  have h0 : ∀ w ∈ T, w.ord ((b₁ / nrm K L z' : Kˣ) : K) = 0 := fun w hw => by
    have := key w (Finset.mem_union_left _ hw)
    rw [if_pos hw, map_div] at this
    rw [ord_divU, ord_of_div_cong this, ht w hw, sub_self]
  have hdiff : ∀ w : Pl F K, (b₁ / nrm K L z') / b₀ ∈ lN L w := fun w => by
    rw [show b₁ / nrm K L z' / b₀ = (nrm K L (z * z'))⁻¹ by
      rw [hb₁, map_mul, div_div_cancel_left_aux]]
    exact inv_mem (nrm_mem_lN w _)
  refine ⟨b₁ / nrm K L z', cong_of_forall fun w hw => ?_, h0 p (Finset.mem_insert_self _ _),
    fun h => hu ?_, fun w h1 h2 h3 => ?_⟩
  · have := key w (Finset.mem_union_right _ hw)
    rw [if_neg fun h => ((hTm w).1 h).2.1 hw, div_one] at this
    exact div_mem (cong_single hz hw) this
  · have := D.lpow_of_lN hp (ord0_div hu0 (h0 p (Finset.mem_insert_self _ _)))
      (by rw [← div_div_div_cancel_right u _ b₀]; exact div_mem hb₀p (hdiff p))
    exact (mem_iff_of_div' this).2 h
  · have hN := (mem_iff_of_div' (hdiff w)).2 (hb₀w w h1 h2)
    by_cases ha : a ∈ odv q w
    · exact ⟨D.orth ha hN, fun h => absurd ha h⟩
    · have := h0 w ((hTm w).2 ⟨ha, h3, h2⟩)
      exact ⟨.inr (.inl (D.lpow_of_lN ha this hN)), fun _ => this⟩

end Kum

/-- **The Kummer pair** in any splitting field. -/
theorem kummer_pair_aux' {q : ℕ} (hq : q.Prime) {ζ : Kˣ} (hζ : IsPrimitiveRoot (ζ : K) q) (a : Kˣ)
    {p r : Pl F K} (hpr : p ≠ r) (hp : a ∉ odv q p) (hr : a ∉ odv q r)
    (V : Finset (Pl F K)) (hpV : p ∉ V) (hrV : r ∉ V) (e : ℕ)
    (hirr : Irreducible (X ^ q - C (a : K))) (M : Type) [Field M] [_root_.Algebra K M]
    [FiniteDimensional K M] [Polynomial.IsSplittingField K M (X ^ q - C (a : K))] :
    ∃ b : Kˣ, b ∈ cong V e ∧ p.ord b = 0 ∧ b ∉ lpow q p ∧
      ∀ w, w ≠ p → w ≠ r → w ∉ V → Orth q w a b ∧ (a ∉ odv q w → w.ord b = 0) := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have hne : (primitiveRoots q K).Nonempty := ⟨ζ, (mem_primitiveRoots hq.pos).2 hζ⟩
  let _ : _root_.Algebra F M := ((algebraMap K M).comp (algebraMap F K)).toAlgebra
  have : IsScalarTower F K M := IsScalarTower.of_algebraMap_eq' rfl
  have := ff_ext F K M
  have : IsGalois K M := isGalois_of_isSplittingField_X_pow_sub_C hne hirr M
  have : IsCyclic Gal(M/K) := isCyclic_of_isSplittingField_X_pow_sub_C hne hirr M
  have hα := rootOfSplitsXPowSubC_pow (n := q) (a : K) M
  let α : Mˣ := Units.mk0 (rootOfSplitsXPowSubC hq.pos (a : K) M) fun h =>
    (map_ne_zero (algebraMap K M)).2 a.ne_zero (by rw [← hα, h, zero_pow hq.ne_zero])
  have D : Kum q ζ a α := ⟨hq, finrank_of_isSplittingField_X_pow_sub_C hne hirr M, hζ,
    Units.ext hα, fun g hg => AlgEquiv.coe_toAlgHom_injective (AlgHom.ext_of_adjoin_eq_top
      (_root_.Algebra.adjoin_root_eq_top_of_isSplittingField hne hirr hα) fun x hx => by
        rw [Set.mem_singleton_iff.1 hx]; exact congrArg Units.val hg)⟩
  exact D.pair' hpr hp hr V hpV hrV e

/-- **The Kummer pair.** -/
theorem kummer_pair' {q : ℕ} (hq : q.Prime) {ζ : Kˣ} (hζ : IsPrimitiveRoot (ζ : K) q) (a : Kˣ)
    {p r : Pl F K} (hpr : p ≠ r) (hp : a ∉ odv q p) (hr : a ∉ odv q r)
    (V : Finset (Pl F K)) (hpV : p ∉ V) (hrV : r ∉ V) (e : ℕ) :
    ∃ b : Kˣ, b ∈ cong V e ∧ p.ord b = 0 ∧ b ∉ lpow q p ∧
      ∀ w, w ≠ p → w ≠ r → w ∉ V → Orth q w a b ∧ (a ∉ odv q w → w.ord b = 0) :=
  kummer_pair_aux' hq hζ a hpr hp hr V hpV hrV e (irreducible_X_pow_sub_C_of_prime hq fun b hb =>
    hp ⟨p.ord b, by rw [← hb, p.ord_pow]⟩) (X ^ q - C (a : K)).SplittingField

theorem kummer_pair {q : ℕ} (hq : q.Prime) {ζ : Kˣ} (hζ : IsPrimitiveRoot (ζ : K) q) (a : Kˣ)
    {p r : Pl F K} (hpr : p ≠ r) (hp : a ∉ odv q p) (hr : a ∉ odv q r)
    (V : Finset (Pl F K)) (hpV : p ∉ V) (hrV : r ∉ V) (e : ℕ) :
    ∃ b : Kˣ, b ∈ cong V e ∧ p.ord b = 0 ∧ b ∉ lpow q p ∧
      ∀ w, w ≠ p → w ≠ r → w ∉ V → Orth q w a b :=
  (kummer_pair' hq hζ a hpr hp hr V hpV hrV e).imp fun _ h =>
    ⟨h.1, h.2.1, h.2.2.1, fun w h1 h2 h3 => (h.2.2.2 w h1 h2 h3).1⟩

end

end Inputs.Quadratic
