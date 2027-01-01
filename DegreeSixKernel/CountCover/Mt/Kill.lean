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
public import DegreeSixKernel.CountCover.Mt.Tor
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Killing the local symbols -/

set_option autoImplicit false
set_option linter.all false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
set_option linter.style.haveILetI false
set_option linter.style.openClassical false

noncomputable section

namespace CountCover.Mt

open WithZero IsDedekindDomain NumberField
open DegreeSixKernel KernelCore KernelCore.Ord
open KernelCore.MN (Pl vl Abv Sm Nr Spl)
open Kum (ordv LocPow OrdGe)
open Classical

variable {n q : ℕ} {c : ∀ v : Place, (Kv v)ˣ → (Kv v)ˣ → ZMod q}

theorem sym_zero {F : Type} [Field F] : Sym (fun _ _ : Fˣ => (0 : ZMod q)) :=
  ⟨by simp, by simp, fun _ => rfl, fun _ _ _ => rfl⟩

/-! ### The first element -/

namespace Tor

variable (E : Tor n)

/-- An element of valuation one exactly at the places of `P`, among the places above them. -/
theorem exists_x (B : Finset Place) {m : ℕ} (hm : m ≠ 0) (k : ℕ) (P : Finset (Pl E.M))
    (hP : ∀ W ∈ P, ¬ Abv m (und ℚ W)) (hP' : ∀ W ∈ P, ∀ W' ∈ P, und ℚ W = und ℚ W' → W = W')
    :
    ∃ x : E.Mˣ, Nr m k (x : E.M) ∧
      (∀ W ∈ P, E.Out W → ordv W (E.aa x) = (E.decH W).card) ∧
      (∀ W : Pl E.M, vl W x ≠ 1 → W ∈ P ∨ Spl ℚ E.M (und ℚ W)) := by
  let T := above E.M (P.image (und ℚ))
  have hT : ∀ W ∈ P, ∀ W', und ℚ W' = und ℚ W → W' ∈ T := fun W hW W' e =>
    mem_above.2 (e ▸ Finset.mem_image_of_mem _ hW)
  obtain ⟨x, hx, hx', hsupp, -⟩ := exists_conf B hm k 1 T (fun W hW => by
      obtain ⟨W', hW', e⟩ := Finset.mem_image.1 (mem_above.1 hW)
      rw [abv_und, ← e]; exact hP W' hW') (fun W => if W ∈ P then unif W else 1) none
  refine ⟨x, hx, fun W hW hD => ?_, fun W hW => ?_⟩
  · rw [E.ordv_aa hD fun W' e hne => ?_]
    · have := (hx' W (hT W hW W rfl)).vl_eq one_ne_zero
      rw [if_pos hW] at this
      rw [show ordv W x = ordv W (unif W) from congrArg (fun z => -log z) this, ordv_unif,
        mul_one]
    · have := (hx' W' (hT W hW W' e)).vl_eq one_ne_zero
      rwa [if_neg fun h => hne (hP' W' h W hW e), Units.val_one, map_one] at this
  · rcases hsupp W hW with h | h
    · by_cases hWP : W ∈ P
      · exact .inl hWP
      · have := (hx' W h).vl_eq one_ne_zero
        rw [if_neg hWP, Units.val_one, map_one] at this
        exact absurd this hW
    · exact .inr (spl_of_good h)

end Tor

theorem not_dvd_of_lt {k : ℕ} (hq : q.Prime) (h0 : 0 < k) (h : k < q) :
    ¬ (q : ℤ) ∣ (k : ℤ) := fun hd =>
  (Nat.le_of_dvd h0 (Int.natCast_dvd_natCast.1 hd)).not_gt h

theorem one_mem_decH (E : Tor n) (W : Pl E.M) : 1 ∈ E.decH W :=
  Finset.mem_filter.2 ⟨mem_dec.2 fun _ => rfl, E.mem_H.2 rfl⟩

theorem sink_of_lt {E : Tor n} (hq : q.Prime) {W : Pl E.M} (hW : E.Out W)
    (h : (E.decH W).card < q) : E.Sink q W :=
  ⟨hW, not_dvd_of_lt hq (Finset.card_pos.2 ⟨1, one_mem_decH E W⟩) h⟩

theorem sink_sp {E : Tor n} (hq : q.Prime) {v : Place} (s : Sp E.M v) : E.Sink q (s.w 1) := by
  refine sink_of_lt hq (fun g hg h => ?_) ?_
  · rw [s.free hg] at h
    exact E.σ_ne (E.σ.symm_apply_eq.1 h.symm).symm
  · have : (E.decH (s.w 1)).card ≤ 1 := Finset.card_le_one.2 fun a ha b hb =>
      (s.free (mem_dec.1 (Finset.mem_filter.1 ha).1)).trans
        (s.free (mem_dec.1 (Finset.mem_filter.1 hb).1)).symm
    have := hq.two_le; omega

namespace Recip

variable {E : Tor n} {w : Place} (R : Recip E q c w)

/-- The core of the tame case: the defect at `v` is absorbed at `r`, a place above `w`. -/
theorem kill_core (hq : q.Prime) {ζ : E.M} (hζ : IsPrimitiveRoot ζ q) {v : Place}
    (hv : Spl ℚ E.M v) (hr : v ∉ R.ram) (hvw : w ≠ v) {x : E.Mˣ}
    (hx : Nr (modOf R.ram) R.k (x : E.M))
    (hxs : ∀ W : Pl E.M, vl W x ≠ 1 → und ℚ W = w ∨ Spl ℚ E.M (und ℚ W))
    (ha : ¬ (q : ℤ) ∣ ordv ((sp hv).w 1) (E.aa x))
    {r : Pl E.M} (hrw : und ℚ r = w) (hra : ¬ (q : ℤ) ∣ ordv r (E.aa x)) :
    SymZ (c v) := by
  set m := modOf R.ram with hmdef
  have hm : m ≠ 0 := modOf_ne _
  have ht : ¬ v.prime ∣ q := R.tame v hr hvw.symm
  have hvm : ¬ Abv m v := fun h => hr (abv_modOf.1 h)
  set p := (sp hv).w 1 with hp
  let V : Finset (Pl E.M) := (MN.abvSet E.M m ∪ above E.M {v}).erase p
  have hV : ∀ W, W ∈ V ↔ W ≠ p ∧ (Abv m W ∨ und ℚ W = v) := fun W => by
    simp [V, MN.mem_abvSet hm, mem_above]
  have hpv : und ℚ p = v := (sp hv).und_w 1
  obtain ⟨j, hj⟩ := exists_depth_nr (M := E.M) hm R.k
  obtain ⟨d, hd0, hdV, hdu, hdn, hdo, hdo', hds⟩ := Kum.kummerPair hq hζ (E.aa x).ne_zero p
    (.inl r) V (j + 1) ∅ ha (Finset.notMem_erase _ _) (by
      refine ⟨fun e => hvw (by rw [← hrw, e, hpv]), fun h => ?_, hra⟩
      rcases ((hV r).1 h).2 with h | h
      · rw [abv_und, hrw] at h; exact R.not_mem (abv_modOf.1 h)
      · exact hvw (hrw.symm.trans h))
  let D : E.Mˣ := Units.mk0 d hd0
  have hD : Nr m R.k (D : E.M) := hj d fun W hW =>
    (hdV W ((hV W).2 ⟨fun e => hvm ((sp hv).abv_w 1 |>.1 (show Abv m p from e ▸ hW)), .inl hW⟩)).trans
      (exp_le_exp.2 (by push_cast; omega))
  have hsum : E.term (sp hv) (c v) x D = 0 := by
    refine R.only x D hx hD (fun W hW => hW.elim (hxs W) fun h => .inr ?_) v hv hr ?_
    · exact spl_of_good (B := ∅) (by by_contra h'; exact h (hds W h'))
    · intro u hu e hur
      by_cases hz : SymZ (c u)
      · exact E.term_of_symZ _ hz x D
      have huw : u ≠ w := fun e' => hz (e' ▸ R.sink)
      have hut : ¬ Place.prime u ∣ q := R.tame u hur huw
      refine Finset.sum_eq_zero fun g _ => ?_
      have h1 : (sp hu).w g ≠ p := fun h => e (((sp hu).und_w g).symm.trans (h ▸ hpv))
      have h2 : (Sum.inl r : Pl E.M ⊕ InfinitePlace E.M) ≠ .inl ((sp hu).w g) := fun h =>
        huw (by rw [← (sp hu).und_w g, ← Sum.inl_injective h, hrw])
      have h3 : (sp hu).w g ∉ V := fun h => ((hV _).1 h).2.elim
        (fun h => hur (abv_modOf.1 (((sp hu).abv_w g).1 h)))
        fun h => e (((sp hu).und_w g).symm.trans h)
      have h4 := (sp hu).not_mem g hut
      by_cases h5 : (q : ℤ) ∣ ordv ((sp hu).w g) (E.aa x)
      · rcases hdo _ h1 h2 h3 h4 with h6 | h6
        · rw [(sp hu).ordv_w] at h5
          rw [show ordv ((sp hu).w g) d = od ((sp hu).u g D) from (sp hu).ordv_w g D] at h6
          exact (R.sym u).zero_of_dvd hq hut h5 h6
        · exact (R.sym u).pw_left (((sp hu).pw_w hq.ne_zero g _).1 h6) _
      · exact (R.sym u).pw_right _ (((sp hu).pw_w hq.ne_zero g D).1 (hdo' _ h1 h2 h3 h4 h5).2)
  rw [Tor.term, Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _) fun g _ hg => ?_] at hsum
  · rw [(sp hv).ordv_w] at ha
    refine (R.sym v).symZ_of hq ht ha (u := (sp hv).u 1 D) ?_
      (mt ((sp hv).pw_w hq.ne_zero 1 D).2 hdn) hsum
    rw [IsU, Sp.coe_u, ← Sp.vl_w]; exact hdu
  · have h := hdV ((sp hv).w g) ((hV _).2 ⟨fun h => hg ((sp hv).w_inj h), .inr ((sp hv).und_w g)⟩)
    rw [OrdGe, show ((sp hv).w g).valuation E.M (d - 1) = _ from (sp hv).vl_w g (d - 1),
      map_sub, map_sub, map_one, map_one] at h
    refine (R.sym v).pw_right _ (pw_of_prin ht ?_)
    rw [vdeep_iff]
    exact h.trans (exp_le_exp.2 (by push_cast; omega))

/-- **Killing a tame symbol** by absorbing its defect at a place `W₀` above `w`. -/
theorem kill (hq : q.Prime) {ζ : E.M} (hζ : IsPrimitiveRoot ζ q) {v : Place}
    (hv : Spl ℚ E.M v) (hr : v ∉ R.ram) (hvw : w ≠ v)
    {W₀ : Pl E.M} (hW₀ : und ℚ W₀ = w) (hS : E.Sink q W₀) : SymZ (c v) := by
  have hne : ∀ W ∈ ({(sp hv).w 1, W₀} : Finset (Pl E.M)), W = (sp hv).w 1 ∨ W = W₀ := by simp
  obtain ⟨x, hx, ha, hxs⟩ := E.exists_x ∅ (modOf_ne R.ram) R.k {(sp hv).w 1, W₀}
    (fun W hW => by
      rw [abv_modOf]
      rcases hne W hW with rfl | rfl
      · rwa [(sp hv).und_w]
      · rw [hW₀]; exact R.not_mem)
    (fun W hW W' hW' e => by
      rcases hne W hW with rfl | rfl <;> rcases hne W' hW' with rfl | rfl
      · rfl
      · rw [(sp hv).und_w, hW₀] at e; exact absurd e.symm hvw
      · rw [(sp hv).und_w, hW₀] at e; exact absurd e hvw
      · rfl)
  refine R.kill_core hq hζ hv hr hvw hx (fun W hW => ?_) ?_ hW₀ ?_
  · rcases hxs W hW with h | h
    · rcases hne W h with rfl | rfl
      · rw [(sp hv).und_w]; exact .inr hv
      · exact .inl hW₀
    · exact .inr h
  · rw [ha _ (by simp) (sink_sp hq _).out]
    exact (sink_sp hq _).ndvd
  · rw [ha _ (by simp) hS.out]
    exact hS.ndvd

end Recip

/-- An auxiliary prime `r ≡ -1 mod q` outside `T`. -/
theorem exists_aux (hq : q.Prime) (hq2 : q ≠ 2) (T : Finset Place) :
    ∃ w : Place, w ∉ T ∧ ¬ w.prime ∣ q ∧ ¬ q ∣ w.prime - 1 := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have := Fact.mk hq
  obtain ⟨p, hp, hpp, hpq⟩ := Nat.forall_exists_prime_gt_and_eq_mod (q := q) (a := -1)
    isUnit_one.neg (modOf T + q)
  have h3 : 3 ≤ q := by have := hq.two_le; omega
  refine ⟨placeOf p hpp, ?_⟩
  rw [prime_placeOf]
  refine ⟨fun h => ?_, fun h => by have := Nat.le_of_dvd hq.pos h; omega, fun h => ?_⟩
  · have := Nat.le_of_dvd (Nat.pos_of_ne_zero (modOf_ne T)) (abv_iff_dvd.1 (abv_modOf.2 h))
    rw [prime_placeOf] at this; omega
  · have h1 : ((p - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 h
    rw [Nat.cast_sub hpp.one_le, hpq, Nat.cast_one] at h1
    have h2 : ((2 : ℕ) : ZMod q) = 0 := by push_cast; linear_combination -h1
    have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff _ _).1 h2)
    omega

/-- `M` contains a primitive `q`-th root of unity. -/
def HasZeta (q : ℕ) (E : Tor n) : Prop := ∃ ζ : E.M, IsPrimitiveRoot ζ q

end CountCover.Mt

end
end
