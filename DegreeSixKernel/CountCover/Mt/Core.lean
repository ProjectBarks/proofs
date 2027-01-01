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
public import DegreeSixKernel.CountCover.Mt.Emb
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # The bound on central quotients of the congruence kernel -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.all false

noncomputable section
namespace CountCover.Mt

open Polynomial DegreeSixKernel KernelCore KernelCore.Ord
open Classical

variable {Z : Setup} {X : Completion Z} {q : ℕ}

/-- The local degrees: `1` at `v`, `d` at `w`, `n` elsewhere. -/
def dgr (n : ℕ) (v w : Place) (d : ℕ) (u : Place) : ℕ :=
  if u = v then 1 else if u = w then d else n

/-- The standing hypotheses. -/
structure Hyp (X : Completion Z) : Prop where
  O : OrderApi Z
  L : LocalApi Z
  A : X.Api
  E : EmbedAt Z
  S : SemiAbOn Z

namespace PQ

variable (P : PQ X q) [NeZero q] (H : Hyp X)
include H

/-- Kill the symbol at `v` using an absorbing place `w`. -/
theorem symZ_of_sink {v : Place} (hv : ¬ P.Bad v) (hqv : q ∣ v.prime - 1) {w : Place}
    (hvw : w ≠ v) (hw : ¬ Z.An w) (hw0 : ∀ c ∈ LK X w, P.χ c = 0) : SymZ (P.sy (mdl (not_ram hv))) := by
  obtain ⟨d, hdn, hlt, hemb⟩ := H.E w hw
  have hd : d ≠ 0 := by rintro rfl; exact n_ne Z (Nat.eq_zero_of_zero_dvd hdn)
  let V := insert v (insert w (ramS H.O))
  obtain ⟨f, hfm, hfd, hfi, hfR, hS⟩ := exists_poly (n := Z.n) (by rw [Z.six]; decide) (n_ne Z) V
    (dgr Z.n v w d) fun u _ => by
      unfold dgr; split_ifs
      exacts [⟨one_ne_zero, one_dvd _⟩, ⟨hd, hdn⟩, ⟨n_ne Z, dvd_rfl⟩]
  have hSv := hS v (Finset.mem_insert_self _ _)
  have hSw := hS w (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  rw [show dgr Z.n v w d v = 1 from if_pos rfl] at hSv
  rw [show dgr Z.n v w d w = d by rw [dgr, if_neg hvw, if_pos rfl]] at hSw
  obtain ⟨x, hx⟩ := hemb f hfm hfd hfi (hSw.fac hd) (fun u hu huw => by
    have huv : u ≠ v := fun e => not_ram hv (e ▸ hu)
    have := hS u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (mem_ramS.2 hu)))
    rw [show dgr Z.n v w d u = f.natDegree by rw [dgr, if_neg huv, if_neg huw, hfd]] at this
    exact this.irr (hfd ▸ n_ne Z)) hfR
  obtain ⟨E, G, ⟨ζ, hζ⟩, hspl, W, hW, hsink⟩ := exists_tor hfm hfd hfi P.prime hd hlt hSw
  have hs := hspl v hSv (exists_mu hqv)
  obtain ⟨R, hR⟩ := P.exists_recip ⟨x, hx⟩ G H.O H.L H.A H.S hv hs hw hw0
  rw [← P.cz_eq (not_ram hv)]
  exact R.kill P.prime hζ hs hR hvw hW hsink

/-- **The core.** No character of prime order survives an absorbing place. -/
theorem false_of_sink {w : Place} (hw : ¬ Z.An w) (hw0 : ∀ c ∈ LK X w, P.χ c = 0) : False := by
  refine P.false_of_symZ H.L H.A H.O H.S fun v hv => ?_
  by_cases hvw : w = v
  · subst hvw; exact P.symZ_of_LK _ hw0
  by_cases hqv : q ∣ v.prime - 1
  · exact P.symZ_of_sink H hv hqv hvw hw hw0
  · exact (P.sym _).symZ_of_not_dvd P.prime (q_zero hv) hqv

/-- Every surviving character has order two. -/
theorem eq_two (P : PQ X q) : q = 2 := by
  by_contra h2
  obtain ⟨w, hw, ht, hd⟩ := exists_aux P.prime h2 (P.badS H.O)
  have hr := not_ram (mt P.mem_badS.2 hw)
  exact P.false_of_sink H (not_an hr) fun c =>
    P.LK_zero (mdl hr) ((P.sym _).symZ_of_not_dvd P.prime ht hd)

end PQ

/-! ### Reduction to prime order -/

/-- If `f²` is central modulo `N`, so is the square of `[e, f]`. -/
theorem sq_cmr_mem {B : Type} [Group B] {N C : Subgroup B} [N.Normal]
    (hc : ∀ c ∈ C, ∀ e : B, e * c * e⁻¹ * c⁻¹ ∈ N) {e f : B} (h1 : cmr e f ∈ C)
    (h2 : f * f ∈ C) : cmr e f ^ 2 ∈ N := by
  let π := QuotientGroup.mk' N
  have key : ∀ c ∈ C, ∀ e : B, π e * π c = π c * π e := fun c hc' e => by
    have := (QuotientGroup.eq_one_iff _).2 (hc c hc' e)
    change π _ = 1 at this
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one] at this
    exact mul_inv_eq_iff_eq_mul.1 this
  refine (QuotientGroup.eq_one_iff _).1 ?_
  change π _ = 1
  have h3 : π (cmr e (f * f)) = 1 := (QuotientGroup.eq_one_iff _).2 (hc _ h2 e)
  rw [show cmr e (f * f) = cmr e f * (f * cmr e f * f⁻¹) by unfold cmr; group, map_mul,
    map_mul π (f * cmr e f), map_mul π f, key _ h1, map_inv, mul_inv_cancel_right] at h3
  rwa [pow_two, map_mul]

/-- `N ∪ g N`. -/
def ext2 {B : Type} [Group B] (N : Subgroup B) [N.Normal] (g : B) (hg : g ^ 2 ∈ N) :
    Subgroup B where
  carrier := {x | x ∈ N ∨ g⁻¹ * x ∈ N}
  one_mem' := .inl (one_mem _)
  mul_mem' {x y} hx hy := by
    have hn := fun {a : B} (h : a ∈ N) (b : B) => ‹N.Normal›.conj_mem a h b
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact .inl (mul_mem hx hy)
    · refine .inr ?_
      have := mul_mem (hn hx g⁻¹) hy
      rwa [show g⁻¹ * x * g⁻¹⁻¹ * (g⁻¹ * y) = g⁻¹ * (x * y) by group] at this
    · exact .inr (by rw [← mul_assoc]; exact mul_mem hx hy)
    · refine .inl ?_
      have := mul_mem (mul_mem hg (hn hx g⁻¹)) hy
      rwa [show g ^ 2 * (g⁻¹ * (g⁻¹ * x) * g⁻¹⁻¹) * (g⁻¹ * y) = x * y by rw [pow_two]; group]
        at this
  inv_mem' {x} hx := by
    rcases hx with hx | hx
    · exact .inl (inv_mem hx)
    · refine .inr ?_
      have := mul_mem (inv_mem hg) (‹N.Normal›.conj_mem _ (inv_mem hx) g)
      rwa [show (g ^ 2)⁻¹ * (g * (g⁻¹ * x)⁻¹ * g⁻¹) = g⁻¹ * x⁻¹ by rw [pow_two]; group] at this

theorem exists_three_mod_four (H : OrderApi Z) :
    ∃ v : Place, ¬ Z.Ram v ∧ v.prime % 4 = 3 := by
  obtain ⟨p, hp, hpp, hpq⟩ := Nat.forall_exists_prime_gt_and_eq_mod (q := 4) (a := -1)
    isUnit_one.neg (modOf (ramS H))
  refine ⟨placeOf p hpp, ?_⟩
  rw [prime_placeOf]
  refine ⟨fun h => ?_, ?_⟩
  · have := Nat.le_of_dvd (Nat.pos_of_ne_zero (modOf_ne (ramS H)))
      (abv_iff_dvd.1 (abv_modOf.2 ((mem_ramS (hO := H)).2 h)))
    rw [prime_placeOf] at this; omega
  · have : ((p : ℕ) : ZMod 4) = ((3 : ℕ) : ZMod 4) := by rw [hpq]; decide
    exact (ZMod.natCast_eq_natCast_iff _ _ _).1 this

/-- An element of the local kernel detecting every character of order two. -/
theorem exists_gen_LK {N : Subgroup X.E} [N.Normal] (hc : X.Central N) {v : Place}
    (M : MatModel Z v) (hv : v.prime % 4 = 3) (P₀ : PQ X 2) :
    ∃ g ∈ LK X v, g ^ 2 ∈ N ∧ ∀ P : PQ X 2, P.χ g = 0 → ∀ c ∈ LK X v, P.χ c = 0 := by
  have ht : ¬ v.prime ∣ 2 := fun h => by have := Nat.le_of_dvd two_pos h; omega
  have := Fact.mk (prime_prime v)
  let a := (P₀.st M).h (P₀.st M).i0 (P₀.st M).i2 (um (RingHom.id _) (pu v))
  let b := (P₀.st M).h (P₀.st M).i0 (P₀.st M).i1 (um (RingHom.id _) (-1))
  have hb := St.dgG_h (Z := P₀.st M) (P₀.st M).n01 (um (RingHom.id _) (-1))
  have hcm : Commute a b := (St.dgF_h (Z := P₀.st M) (φ := RingHom.id _) (P₀.st M).n02 _).comm
    (St.dgF_h (P₀.st M).n01 _)
  have hbb : b * b = 1 := (hb.mul hb).eq (by
    convert (P₀.st M).dgG_one using 1
    funext l
    have hu : um (RingHom.id (Kv v)) (-1) * um (RingHom.id (Kv v)) (-1) = 1 := by
      rw [← map_mul, neg_one_mul, neg_neg, map_one]
    unfold ha
    split_ifs
    exacts [hu, by rw [← mul_inv_rev, hu, inv_one], one_mul _])
  obtain ⟨e, he⟩ := X.surjective_θ (X.incl v a)
  obtain ⟨f, hf⟩ := X.surjective_θ (X.incl v b)
  have hg := cmr_mem_LK he hf hcm
  refine ⟨_, hg, sq_cmr_mem (fun c h e => hc c h e) hg.2 (show X.θ (f * f) = 1 by
    rw [map_mul, hf, ← map_mul, hbb, map_one]), fun P h0 c hc' => P.LK_zero M ?_ hc'⟩
  refine (P.sym M).symZ_of Nat.prime_two ht (a := pu v) (by rw [od_pu]; decide) isU_one.neg
    (fun h => ?_) ((Cov.cm_pull (C := P.cov) (X.incl v) hcm).trans ((P.lc_eq he hf hcm).trans h0))
  obtain ⟨s, hs⟩ := ((rs_one (v := v)).neg.pw_iff ht two_ne_zero).1 h
  refine ZMod.exists_sq_eq_neg_one_iff.1 ⟨s, ?_⟩ hv
  rw [← sq]; simpa using (congrArg Units.val hs).symm

/-- The bound on central quotients. -/
theorem metaBound (H : Hyp X) {N : Subgroup X.E} (hN : X.IsLayer N) (hc : X.Central N) :
    (∃ c ∈ X.C, c ^ 2 ∈ N ∧ ∀ d ∈ X.C, d ∈ N ∨ c⁻¹ * d ∈ N) ∧
    ∀ v, ¬ Z.An v → X.SplitsAt N v → N = X.C := by
  refine ⟨?_, fun v hv hs => by_contra fun hne => ?_⟩
  swap
  · obtain ⟨q, P, hP⟩ := exists_pq H.A hN hc hne
    have := P.nz
    exact P.false_of_sink H hv fun c h => hP c (hs h)
  by_cases hne : N = X.C
  · exact ⟨1, one_mem _, by rw [one_pow]; exact one_mem _, fun d hd => .inl (hne ▸ hd)⟩
  obtain ⟨q, P, hP⟩ := exists_pq H.A hN hc hne
  obtain rfl : q = 2 := have := P.nz; P.eq_two H
  have := hN.2.1
  obtain ⟨v, hr, hv⟩ := exists_three_mod_four H.O
  obtain ⟨g, hg, hg2, hgen⟩ := exists_gen_LK hc (mdl hr) hv P
  refine ⟨g, hg.2, hg2, fun d hd => ?_⟩
  by_contra hcon
  let N' := ext2 N g hg2
  have hle : N' ≤ X.C := by
    rintro x (hx | hx)
    · exact hN.1 hx
    · exact (X.C.mul_mem_cancel_left (X.C.inv_mem hg.2)).1 (hN.1 hx)
  have hcen : X.Central N' := fun c h e => .inl (hc c h e)
  have hnorm : N'.Normal := ⟨fun x hx e => by
    have := N'.mul_mem (hcen x (hle hx) e) hx
    rwa [show commElt e x * x = e * x * e⁻¹ by unfold commElt; group] at this⟩
  have hcl : IsClosed (N' : Set X.E) :=
    hN.2.2.union (hN.2.2.preimage (continuous_const.mul continuous_id))
  obtain ⟨q, P', hP'⟩ := exists_pq H.A ⟨hle, hnorm, hcl⟩ hcen fun e => hcon (show d ∈ N' from e ▸ hd)
  obtain rfl : q = 2 := have := P'.nz; P'.eq_two H
  exact P'.false_of_sink H (not_an hr) (hgen P' (hP' g (.inr (by rw [inv_mul_cancel]; exact one_mem _))))

end CountCover.Mt

end
end
