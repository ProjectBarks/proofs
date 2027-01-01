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

public import TernaryKernel.Cover.Shift

/-!
# The product formula on a quadratic torus
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

open Full Full.Group QInputs QMetaplectic NumberField IsDedekindDomain
open Full.Algebra (qinv sc sc_eq qmap_smul qmap_sc nrd_add nrd_smul trd_smul emb val_emb pi
  norm_pi_lt norm_pi_pos norm_le_pi_pow_iff exists_pi_pow_le nle_one_iff nadd_le_of
  norm_eq_of_sub_lt isMaxOrder_ocomp not_sq_of_not_splits aniso_iff)

namespace HQm

noncomputable section

open Classical

variable {Z : Setup} {X : Completion Z} {q : ℕ}

namespace HDec

variable {P : HQ X q} (D : HDec P)

/-- The same local data with more bad places. -/
def ext (E : Finset (Place Z.k)) : HDec P where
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
  extra v h hv := Finset.mem_union_left _ (D.extra v h hv)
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
def bad' (D : HDec P) (s : Option (Place Z.k)) : Finset (Place Z.k) :=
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

end HDec

end

end HQm
