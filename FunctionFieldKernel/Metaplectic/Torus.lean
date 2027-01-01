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

public import FunctionFieldKernel.Metaplectic.Shift
public import FunctionFieldKernel.Algebra.Api

/-!
# The product formula on a quadratic torus

For a pure quaternion `r` with `r² = d` we enlarge the set of bad places by the places at
which `r` is not a unit of the local order. On the torus `k(r)` the shifts are the terms of
`TorusRecip`, so every counted symbol at a place split in `k(r)` vanishes.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

open KernelCore KernelCore.Group Inputs IsDedekindDomain
open KernelCore.Algebra (qinv sc sc_eq qmap_smul qmap_sc nrd_add nrd_smul trd_smul emb val_emb pi
  norm_pi_lt norm_pi_pos norm_le_pi_pow_iff exists_pi_pow_le nle_one_iff nadd_le_of
  norm_eq_of_sub_lt isMaxOrder_ocomp not_sq_of_not_splits aniso_iff)

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.openClassical false

namespace Metaplectic

noncomputable section

open Classical

/-! ## Pure quaternions -/

section Pure

variable {R : Type} [CommRing R] {a b : R} {r : Quat a b}

theorem telt_eq (r : Quat a b) (x : R × R) : telt r x = sc x.1 + x.2 • r := rfl

theorem trd_pure (hr : r.re = 0) : trd r = 0 := by rw [trd, hr, mul_zero]

theorem sq_pure (hr : r.re = 0) : r * r = sc (-nrd r) := by
  rw [KernelCore.Algebra.sq_eq, trd_pure hr, zero_smul, zero_sub]; ext <;> simp

theorem nrd_telt (hr : r.re = 0) (x : R × R) : nrd (telt r x) = qnrd (-nrd r) x := by
  rw [telt_eq, KernelCore.Algebra.nrd_sc_add, trd_smul, trd_pure hr, nrd_smul, qnrd]; ring

theorem telt_comm (r : Quat a b) (x y : R × R) : telt r x * telt r y = telt r y * telt r x := by
  simp only [telt_eq]; ext <;> simp <;> ring

theorem telt_sub_one (r : Quat a b) (x : R × R) :
    telt r x - 1 = (x.1 - 1) • (1 : Quat a b) + x.2 • r := by
  rw [telt_eq, sub_smul, one_smul, ← KernelCore.Algebra.sc_mul x.1, mul_one]; abel

end Pure

/-! ## Depth in the local orders -/

section Depth

variable {k : Type} [Field k] [FFld k]

theorem ordGe_iff {v : Place k} {n : ℕ} {x : k} : OrdGe v n x ↔ ‖emb v x‖ ≤ ‖pi v‖ ^ n := by
  rw [norm_le_pi_pow_iff, val_emb]; rfl

theorem ordGe_zero {v : Place k} {x : k} : OrdGe v 0 x ↔ ‖emb v x‖ ≤ 1 := by
  simpa using ordGe_iff (v := v) (n := 0) (x := x)

theorem norm_uv_pow (v : Place k) (n : ℕ) : ‖uv v ^ n‖ = ‖pi v‖ ^ n := by
  rw [norm_pow]; rfl

end Depth

variable {Z : Setup} {X : Completion Z} {q : ℕ}

/-- `x ∈ ϖ_v^n (O ⊗ O_v)`. -/
abbrev Dp (v : Place Z.k) (n : ℕ) (x : Z.Dv v) : Prop := (locOrd Z.isOrder v).In (uv v ^ n) x

theorem dp_mono {v : Place Z.k} {m n : ℕ} (h : m ≤ n) {x : Z.Dv v} (hx : Dp v n x) : Dp v m x :=
  hx.mono (uv_pow_ne v m) (by
    rw [norm_uv_pow, norm_uv_pow]; exact pow_le_pow_of_le_one (norm_nonneg _) (norm_pi_lt v).le h)

theorem dp_mem {v : Place Z.k} {n : ℕ} {x : Z.Dv v} (hx : Dp v n x) : x ∈ Z.Ocomp v :=
  hx.mem (norm_uv_pow_le v n)

theorem dp_smul {v : Place Z.k} {n : ℕ} {c : Kv v} (hc : ‖c‖ ≤ 1) {x : Z.Dv v} (hx : Dp v n x) :
    Dp v n (c • x) :=
  let ⟨y, hy, e⟩ := hx
  ⟨c • y, smul_mem_cpl hc hy, by rw [e, smul_comm]⟩

theorem integral_cpl {v : Place Z.k} {x : Z.Dv v} (hx : x ∈ Z.Ocomp v) :
    ‖nrd x‖ ≤ 1 ∧ ‖trd x‖ ≤ 1 := (isMaxOrder_ocomp Z v).1.integral hx

/-- Small multiples of a fixed element are deep. -/
theorem exists_dp_smul {v : Place Z.k} (z : Z.Dv v) (n : ℕ) :
    ∃ N, ∀ c : Kv v, ‖c‖ ≤ ‖pi v‖ ^ N → Dp v n (c • z) := by
  obtain ⟨t, ht, hz⟩ := absorb_cpl (isLat_of_isOrder Z.isOrder) z
  obtain ⟨N, hN⟩ := exists_pi_pow_le (v := v)
    (mul_pos (pow_pos (norm_pi_pos v) n) (norm_pos_iff.2 ht))
  refine ⟨N, fun c hc => LocOrd.In.mono (s := c / t) (uv_pow_ne v n) ?_ ⟨t • z, hz, ?_⟩⟩
  · rw [norm_div, norm_uv_pow, div_le_iff₀ (norm_pos_iff.2 ht)]
    rw [norm_pow] at hN; exact hc.trans hN
  · rw [smul_smul, div_mul_cancel₀ _ ht]

/-- The norm is continuous on the local order. -/
theorem norm_nrd_sub_le {v : Place Z.k} {n : ℕ} {x y : Z.Dv v} (hy : y ∈ Z.Ocomp v)
    (h : Dp v n (x - y)) : ‖nrd x - nrd y‖ ≤ ‖pi v‖ ^ n := by
  obtain ⟨z, hz, e⟩ := h
  have e' : nrd x - nrd y = uv v ^ n * (uv v ^ n * nrd z + trd (z * star y)) := by
    rw [← sub_add_cancel x y, e, nrd_add, nrd_smul, smul_mul_assoc, trd_smul]; ring
  have h1 : ‖uv v ^ n * nrd z‖ ≤ 1 := by
    rw [norm_mul]
    exact KernelCore.Algebra.mle1 (norm_uv_pow_le v n) (integral_cpl hz).1
  have h2 := (integral_cpl (mul_mem_cpl Z.isOrder hz (star_mem_cpl Z.isOrder hy))).2
  rw [e', norm_mul, norm_uv_pow]
  exact mul_le_of_le_one_right (by positivity) (nadd_le_of h1 h2)

theorem norm_one_of_sub {v : Place Z.k} {x : Kv v} (h : ‖x - 1‖ < 1) : ‖x‖ = 1 := by
  simpa using norm_eq_of_sub_lt (x := x) (y := 1) (by simpa using h)

/-! ## Tori -/

/-- A quadratic torus `k(r)` of `D`. -/
structure Tor (Z : Setup) where
  r : Z.D
  re : r.re = 0
  ne : nrd r ≠ 0

namespace Tor

variable (τ : Tor Z)

/-- `r²`. -/
def d : Z.k := -nrd τ.r

theorem d_ne : τ.d ≠ 0 := neg_ne_zero.2 τ.ne

theorem sq : τ.r * τ.r = sc τ.d := sq_pure τ.re

theorem not_sq : ¬ IsSquare τ.d := fun ⟨c, hc⟩ => by
  obtain ⟨ha, hb⟩ := aniso_ne_zero Z.aniso
  refine not_sq_of_not_splits ha hb ((aniso_iff ha hb).1 Z.aniso) (x := τ.r) (fun e => τ.ne ?_)
    τ.sq c (by rw [pow_two, ← hc])
  rw [e, τ.re]; simp

theorem nrd_elt (x : Z.k × Z.k) : nrd (telt τ.r x) = qnrd τ.d x := nrd_telt τ.re x

/-- The norm-one element with coordinates `y`. -/
def elt {y : Z.k × Z.k} (hy : qnrd τ.d y = 1) : Z.G := ⟨telt τ.r y, (τ.nrd_elt y).trans hy⟩

theorem re_loc (v : Place Z.k) : (Z.loc v τ.r).re = 0 := by
  change emb v τ.r.re = 0; rw [τ.re, map_zero]

theorem sq_loc (v : Place Z.k) : Z.loc v τ.r * Z.loc v τ.r = sc (emb v τ.d) := by
  rw [← map_mul, τ.sq]; rfl

theorem loc_telt (v : Place Z.k) (x : Z.k × Z.k) :
    Z.loc v (telt τ.r x) = telt (Z.loc v τ.r) (qloc v x) := by
  rw [telt_eq, telt_eq, map_add]; congr 1; exact qmap_smul _ _ _

/-- The places at which `r` is not a unit of the local order. -/
def bad : Finset (Place Z.k) := usupp τ.ne

theorem of_notMem_bad {v : Place Z.k} (h : v ∉ τ.bad) :
    Z.loc v τ.r ∈ Z.Ocomp v ∧ v.valuation Z.k τ.d = 1 := by
  obtain ⟨h1, h2⟩ := of_notMem_usupp τ.ne h
  rw [nrd_loc, vunit_iff] at h2
  exact ⟨h1, by rwa [d, Valuation.map_neg]⟩

theorem mem_of_qunit {v : Place Z.k} (hv : v ∉ τ.bad) {x : Z.k × Z.k} (hx : QUnit v τ.d x) :
    Z.loc v (telt τ.r x) ∈ Z.Ocomp v := by
  rw [loc_telt, ← sub_add_cancel (telt _ _) 1, telt_sub_one]
  have h1 : ‖emb v x.1 - 1‖ ≤ 1 := KernelCore.Algebra.nsub_le_of (ordGe_zero.1 hx.1) (by simp)
  exact add_mem (add_mem (smul_mem_cpl h1 (one_mem_cpl Z.isOrder))
    (smul_mem_cpl (ordGe_zero.1 hx.2.1) (τ.of_notMem_bad hv).1)) (one_mem_cpl Z.isOrder)

theorem exists_near (v : Place Z.k) (n : ℕ) : ∃ N, ∀ N', N ≤ N' → ∀ x, QNear v N' x →
    Dp v n (Z.loc v (telt τ.r x) - 1) := by
  obtain ⟨N₁, h₁⟩ := exists_dp_smul (v := v) 1 n
  obtain ⟨N₂, h₂⟩ := exists_dp_smul (Z.loc v τ.r) n
  refine ⟨max N₁ N₂, fun N' hN x hx => ?_⟩
  have hle : ∀ M, M ≤ N' → ‖pi v‖ ^ N' ≤ ‖pi v‖ ^ M := fun M h =>
    pow_le_pow_of_le_one (norm_nonneg _) (norm_pi_lt v).le h
  rw [loc_telt, telt_sub_one]
  refine (h₁ _ ?_).add (h₂ _ ((ordGe_iff.1 hx.2).trans (hle _ (le_of_max_le_right hN))))
  have := (ordGe_iff.1 hx.1).trans (hle _ (le_of_max_le_left hN))
  rwa [map_sub, map_one] at this

end Tor

/-- Elements close to `1` are units of the local order. -/
theorem unit_of_dp {α : Z.D} {v : Place Z.k} (h : Dp v 1 (Z.loc v α - 1)) :
    Z.loc v α ∈ Z.Ocomp v ∧ Z.loc v (qinv α) ∈ Z.Ocomp v := by
  have h1 : Z.loc v α ∈ Z.Ocomp v := by
    simpa using add_mem (dp_mem h) (one_mem_cpl Z.isOrder)
  have h2 := norm_nrd_sub_le (one_mem_cpl Z.isOrder) h
  rw [nrd_one, pow_one] at h2
  have h3 := norm_one_of_sub (h2.trans_lt (norm_pi_lt v))
  refine ⟨h1, ?_⟩
  change qmap (emb v) ((nrd α)⁻¹ • star α) ∈ _
  rw [qmap_smul, KernelCore.Algebra.qmap_star, map_inv₀, ← nrd_loc]
  exact smul_mem_cpl (by rw [norm_inv, h3, inv_one]) (star_mem_cpl Z.isOrder h1)

/-! ## Reciprocity -/

theorem rootAt_spec {v : Place Z.k} {d : Z.k} (h : LocSq v d) :
    rootAt v d * rootAt v d = emb v d :=
  (Classical.epsilon_spec (p := fun s : Kv v => s * s = emb v d) (h.imp fun _ e => e.symm))

theorem rootAt_ne {v : Place Z.k} {d : Z.k} (hd : d ≠ 0) (h : LocSq v d) : rootAt v d ≠ 0 :=
  fun e => (map_ne_zero (emb v)).2 hd (by rw [← rootAt_spec h, e, mul_zero])

theorem evAt_ne {v : Place Z.k} {d : Z.k} (h : LocSq v d) {x : Z.k × Z.k} (hx : qnrd d x ≠ 0) :
    evAt v d x ≠ 0 ∧ evAt v d (qconj x) ≠ 0 := by
  have : evAt v d x * evAt v d (qconj x) ≠ 0 := by
    rw [show evAt v d x * evAt v d (qconj x) = emb v (qnrd d x) by
      simp only [evAt, qloc, qconj, qnrd, map_sub, map_mul, map_pow, map_neg, ← rootAt_spec h]
      ring]
    exact (map_ne_zero _).2 hx
  exact mul_ne_zero_iff.1 this

namespace Dec

variable {P : PrimeQuot X q} (D : Dec P)

/-- The same local data with more bad places. -/
def ext (E : Finset (Place Z.k)) : Dec P where
  B := D.B ∪ E.filter (· ∉ Z.S)
  out v hv := (Finset.mem_union.1 hv).elim (D.out v) fun h => (Finset.mem_filter.1 h).2
  ram v h := Finset.mem_union_left _ (D.ram v h)
  good v hv h := D.good v hv fun h' => h (Finset.mem_union_left _ h')
  m := D.m
  hm v hv := by
    by_cases h : v ∈ D.B
    · exact D.hm v h
    · rw [(D.good v (Finset.mem_filter.1 ((Finset.mem_union.1 hv).resolve_left h)).2 h).2]
      exact Nat.zero_le _
  L v h := D.L v fun h' => h (Finset.mem_union_left _ h')

variable {D}

theorem ok_ext {E : Finset (Place Z.k)} {v : Place Z.k} : (D.ext E).Ok v ↔ D.Ok v ∧ v ∉ E := by
  simp only [Ok, ext, Finset.mem_union, Finset.mem_filter, not_or, not_and_or, not_not]
  tauto

theorem sym_ext {E : Finset (Place Z.k)} {v : Place Z.k} (h : (D.ext E).Ok v) :
    (D.ext E).sym v = D.sym v := by
  rw [(D.ext E).sym_of h, D.sym_of (ok_ext.1 h).1]; rfl

variable (τ : Tor Z)

/-- On the torus the shift is the term of the product formula. -/
theorem sh_eq_term {v : Place Z.k} (hv : D.Ok v) (hb : v ∉ τ.bad) {x y : Z.k × Z.k}
    (hx : qnrd τ.d x ≠ 0) (hy : qnrd τ.d y = 1) :
    D.sh v (telt τ.r x) (τ.elt hy) = term v τ.d (D.sym v) x y := by
  have hα : nrd (telt (Z.loc v τ.r) (qloc v x)) ≠ 0 := by
    rw [← τ.loc_telt]; exact nrd_loc_ne (by rwa [τ.nrd_elt]) v
  have hg : (Z.toLoc v (τ.elt hy)).val = telt (Z.loc v τ.r) (qloc v y) := τ.loc_telt v y
  rw [sh, D.lsh_of hv, D.sym_of hv, τ.loc_telt, term]
  split_ifs with hs
  · rw [(D.dat hv).split _ _ _ _ _ (τ.re_loc v) (rootAt_ne τ.d_ne hs)
      (by rw [rootAt_spec hs]; exact τ.sq_loc v) hα hg]
    simp only [evAt, qconj, qloc, map_neg, neg_mul, ← sub_eq_add_neg]
  · exact (D.dat hv).inert _ _ _ _ _ (τ.of_notMem_bad hb).1
      ((vunit_iff v _).2 (τ.of_notMem_bad hb).2) hs (τ.sq_loc v) hα hg

/-- The bad places for the product formula with sink `s`. -/
def bad' (D : Dec P) (s : Option (Place Z.k)) : Finset (Place Z.k) :=
  D.B ∪ Z.S.filter fun v => s ≠ some v

theorem counted_iff {s : Option (Place Z.k)} {v : Place Z.k} :
    Counted (D.bad' s) s v ↔ D.Ok v ∧ s ≠ some v := by
  simp only [Counted, bad', Ok, Finset.mem_union, Finset.mem_filter]; tauto

variable {s : Option (Place Z.k)} {x y : Z.k × Z.k}

theorem term_eq_sh (hbad : ∀ v, D.Ok v → v ∉ τ.bad)
    (hs0 : ∀ v, s = some v → D.Ok v → SymZero (D.sym v)) (hx : qnrd τ.d x ≠ 0)
    (hy : qnrd τ.d y = 1) (v : Place Z.k) :
    (if Counted (D.bad' s) s v then term v τ.d (D.sym v) x y else 0) =
      D.sh v (telt τ.r x) (τ.elt hy) := by
  by_cases hv : D.Ok v
  · rw [sh_eq_term τ hv (hbad v hv) hx hy]
    split_ifs with hc
    · rfl
    · have hsv : s = some v := by_contra fun h => hc (counted_iff.2 ⟨hv, h⟩)
      rw [term]; split_ifs with hq
      · exact (hs0 v hsv hv _ _ (div_ne_zero (evAt_ne hq hx).1 (evAt_ne hq hx).2)
          (evAt_ne hq (hy ▸ one_ne_zero)).1).symm
      · rfl
  · rw [ite_eq_right fun h => hv (counted_iff.1 h).1, sh, lsh, dite_eq_right hv]

theorem sh_eq_zero_of_qunit (hbad : ∀ v, D.Ok v → v ∉ τ.bad)
    (hs0 : ∀ v, s = some v → D.Ok v → SymZero (D.sym v)) (hx : qnrd τ.d x ≠ 0)
    (hy : qnrd τ.d y = 1) {v : Place Z.k}
    (h : Counted (D.bad' s) s v → QUnit v τ.d x ∧ QUnit v τ.d y) :
    D.sh v (telt τ.r x) (τ.elt hy) = 0 := by
  by_cases hc : Counted (D.bad' s) s v
  · have hv := (counted_iff.1 hc).1
    rw [sh, D.lsh_of hv]
    exact (D.dat hv).shift_unit _ _ (τ.mem_of_qunit (hbad v hv) (h hc).1)
      (by rw [nrd_loc, τ.nrd_elt, vunit_iff]; exact (h hc).1.2.2)
      (inK_zero.2 (τ.mem_of_qunit (hbad v hv) (h hc).2))
  · rw [← term_eq_sh τ hbad hs0 hx hy, ite_eq_right hc]

/-- The product formula on the torus. -/
theorem exists_sum_tor (hS : SemiAb Z) : ∃ N : ℕ, ∀ (x y : Z.k × Z.k), qnrd τ.d x ≠ 0 →
    ∀ hy : qnrd τ.d y = 1, (∀ v ∈ D.B, QNear v N x ∧ QNear v N y) →
    ∀ T : Finset (Place Z.k), (∀ v ∉ T, D.sh v (telt τ.r x) (τ.elt hy) = 0) →
      ∑ v ∈ T, D.sh v (telt τ.r x) (τ.elt hy) = 0 := by
  obtain ⟨n, hn⟩ := exists_sum_sh (D := D) hS
  obtain ⟨N, hN⟩ := exists_depth D.B (fun v N => ∀ x, QNear v N x →
    Dp v (n + 1) (Z.loc v (telt τ.r x) - 1)) fun v _ => τ.exists_near v (n + 1)
  refine ⟨N, fun x y hx hy hxy => hn (telt τ.r x) (by rwa [τ.nrd_elt])
    (fun v hv => unit_of_dp (dp_mono (Nat.le_add_left 1 n) (hN v hv N le_rfl x (hxy v hv).1)))
    (τ.elt hy) (fun v hv => inK_iff.2 (dp_mono (Nat.le_succ n) (hN v hv N le_rfl y (hxy v hv).2)))
    (telt_comm τ.r y x)⟩

/-- **Reciprocity on a torus.** If `r` is a unit of the local orders outside `B` and the
symbol at the sink vanishes, then every symbol at a place split in `k(r)` vanishes. -/
theorem symZero_of_tor (hS : SemiAb Z) (hR : TorusRecip Z.k) (hbad : ∀ v, D.Ok v → v ∉ τ.bad)
    (hs : Sink q τ.d D.B s) (hs0 : ∀ v, s = some v → D.Ok v → SymZero (D.sym v))
    {v₁ : Place Z.k} (h₁ : D.Ok v₁) (h₁s : s ≠ some v₁) (h₁q : LocSq v₁ τ.d) :
    SymZero (D.sym v₁) := by
  have hs' : Sink q τ.d (D.bad' s) s := by
    cases s with
    | none => exact hs
    | some v => exact ⟨by simp [bad', hs.1], hs.2⟩
  obtain ⟨N, hN⟩ := exists_sum_tor (D := D) τ hS
  refine hR q P.prime τ.d τ.not_sq (D.bad' s) N s D.sym hs' (fun v hv => ?_)
    (fun x y hx hy hxy T hT => ?_) v₁ (counted_iff.2 ⟨h₁, h₁s⟩) h₁q
  · have hv' := (counted_iff.1 hv).1
    exact ⟨(D.good v hv'.1 hv'.2).1, (τ.of_notMem_bad (hbad v hv')).2,
      by rw [D.sym_of hv']; exact (D.dat hv').tame⟩
  · rw [Finset.sum_congr rfl fun v _ => term_eq_sh τ hbad hs0 hx hy v]
    exact hN x y hx hy (fun v hv => hxy v (Finset.mem_union_left _ hv)) T
      fun v hv => sh_eq_zero_of_qunit τ hbad hs0 hx hy (hT v hv)

end Dec

end

end Metaplectic
