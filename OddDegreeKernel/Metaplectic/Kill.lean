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

public import OddDegreeKernel.Metaplectic.Tor
import all OddDegreeKernel.Metaplectic.Tor

/-! # Killing the local symbols -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

noncomputable section

namespace CoverPart

open WithZero IsDedekindDomain NumberField
open OddDegreeKernel Inputs LayerPart.Ord
open Inputs.MN (Pl vl Abv Sm Nr Spl)
open Kum (ordv LocPow OrdGe)
open Classical

variable {n q : ℕ} {c : ∀ v : Place, (Kv v)ˣ → (Kv v)ˣ → ZMod q}

theorem sym_zero {F : Type} [Field F] : Sym (fun _ _ : Fˣ => (0 : ZMod q)) :=
  ⟨by simp, by simp, fun _ => rfl, fun _ _ _ => rfl⟩

/-! ### Approximation in a power class -/

section Approx

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M] {v : Place}

/-- A rational target whose neighbourhood lies in the power class of `t`. -/
theorem exists_target (hq : q ≠ 0) (t : (Kv v)ˣ) : ∃ (r : ℚˣ) (j : ℕ),
    ∀ x : (Kv v)ˣ, VDeep v j ((x : Kv v) / (r : ℚ) - 1) → Pw q (x / t) := by
  obtain ⟨k, hk⟩ := exists_pw_depth v hq
  obtain ⟨r, hr⟩ := exists_rat_near (t : Kv v) (od t + (k + 1 : ℕ))
  have key : ∀ y : Kv v, VDeep v (od t + (k + 1 : ℕ)) (y - t) → VDeep v (k + 1 : ℕ) (y / t - 1) :=
    fun y hy => by
      rwa [← vdeep_mul_of_eq (valued_od t), mul_sub, mul_one, mul_div_cancel₀ _ t.ne_zero]
  have hr' : VDeep v (k + 1 : ℕ) ((r : Kv v) / t - 1) := key r (vdeep_swap.1 hr)
  have hr0 : r ≠ 0 := by
    rintro rfl
    have : VDeep v 1 (-1 : Kv v) := by
      simpa using vd_mono hr' (show (1 : ℤ) ≤ (k + 1 : ℕ) by omega)
    rw [vdeep_iff, Valuation.map_neg, map_one, ← exp_zero, exp_le_exp] at this
    omega
  refine ⟨Units.mk0 r hr0, k + 1, fun x hx => ?_⟩
  let R : (Kv v)ˣ := Units.map (Rat.castHom (Kv v) : ℚ →* Kv v) (Units.mk0 r hr0)
  have h1 : Pw q (x / R) := hk _ (by
    rw [Units.val_div_eq_div_val]; exact vd_mono hx (by omega))
  have h2 : Pw q (R / t) := hk _ (by
    rw [Units.val_div_eq_div_val]; exact vd_mono hr' (by omega))
  simpa using h1.mul h2

/-- Approximation at the components of a split place. -/
theorem exists_approx_sp (s : Sp M v) (B : Finset Place) {m : ℕ} (hm : m ≠ 0) (hvm : ¬ Abv m v)
    (k : ℕ) (hq : q ≠ 0) (t : (M ≃ₐ[ℚ] M) → (Kv v)ˣ) :
    ∃ x : Mˣ, Nr m k (x : M) ∧ (∀ g, Pw q (s.u g x / t g)) ∧
      ∀ W : Pl M, vl W x ≠ 1 → Spl ℚ M (und ℚ W) := by
  choose r j hj using fun g => exists_target hq (t g)
  let α : Pl M → Mˣ := Function.extend s.w
    (fun g => Units.map (Rat.castHom M : ℚ →* M) (r g)) fun _ => 1
  obtain ⟨x, hx, hx', hsupp, -⟩ := exists_conf B hm k (Finset.univ.sup j)
    (Finset.univ.image s.w) (fun W hW => by
      obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hW
      rwa [s.abv_w]) α none
  refine ⟨x, hx, fun g => hj g _ ?_, fun W hW => ?_⟩
  · have := (hx' (s.w g) (Finset.mem_image_of_mem _ (Finset.mem_univ _))).mono
      (Finset.le_sup (f := j) (Finset.mem_univ g))
    rw [Near, s.vl_w] at this
    simp only [α, s.w_inj.extend_apply] at this
    change Valued.v (s.φ (g ((x : M) / ((r g : ℚ) : M) - 1))) ≤ _ at this
    simpa [VDeep] using this
  · rcases hsupp W hW with h | h
    · obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 h
      rw [s.und_w]; exact ⟨s.φ⟩
    · exact spl_of_good h

end Approx

/-! ### Real places -/

section Real

variable {M : Type} [Field M] [NumberField M]

/-- The real place `x ↦ w (g x)`. -/
def rconj (w : InfinitePlace M) (g : M ≃ₐ[ℚ] M) : InfinitePlace M :=
  InfinitePlace.mk (w.embedding.comp (g : M →+* M))

theorem isReal_comp {w : InfinitePlace M} (hw : w.IsReal) (g : M ≃ₐ[ℚ] M) :
    ComplexEmbedding.IsReal (w.embedding.comp (g : M →+* M)) :=
  ComplexEmbedding.isReal_iff.2 (RingHom.ext fun x =>
    RingHom.congr_fun (ComplexEmbedding.isReal_iff.1 (InfinitePlace.isReal_iff.1 hw)) (g x))

theorem isReal_rconj {w : InfinitePlace M} (hw : w.IsReal) (g : M ≃ₐ[ℚ] M) :
    (rconj w g).IsReal := InfinitePlace.isReal_mk_iff.2 (isReal_comp hw g)

theorem emb_rconj {w : InfinitePlace M} (hw : w.IsReal) (g : M ≃ₐ[ℚ] M) (x : M) :
    InfinitePlace.embedding_of_isReal (isReal_rconj hw g) x =
      InfinitePlace.embedding_of_isReal hw (g x) := by
  apply Complex.ofReal_injective
  rw [InfinitePlace.embedding_of_isReal_apply, InfinitePlace.embedding_of_isReal_apply]
  exact RingHom.congr_fun (InfinitePlace.embedding_mk_eq_of_isReal (isReal_comp hw g)) x

theorem eq_one_of_rconj {w : InfinitePlace M} (hw : w.IsReal) {g : M ≃ₐ[ℚ] M}
    (h : rconj w g = w) : g = 1 := AlgEquiv.ext fun x => by
  apply w.embedding.injective
  have := (InfinitePlace.embedding_mk_eq_of_isReal (isReal_comp hw g))
  change (rconj w g).embedding = _ at this
  rw [h] at this
  exact (RingHom.congr_fun this x).symm

end Real

/-! ### The first element -/

namespace Tor

variable (E : Tor n)

/-- An element of valuation one exactly at the places of `P`, among the places above them. -/
theorem exists_x (B : Finset Place) {m : ℕ} (hm : m ≠ 0) (k : ℕ) (P : Finset (Pl E.M))
    (hP : ∀ W ∈ P, ¬ Abv m (und ℚ W)) (hP' : ∀ W ∈ P, ∀ W' ∈ P, und ℚ W = und ℚ W' → W = W')
    (neg : Option (InfinitePlace E.M)) :
    ∃ x : E.Mˣ, Nr m k (x : E.M) ∧
      (∀ W ∈ P, (∀ g, InDec W g → E.Core g) → ordv W (E.aa x) = (dec W).card) ∧
      (∀ W : Pl E.M, vl W x ≠ 1 → W ∈ P ∨ Spl ℚ E.M (und ℚ W)) ∧
      ∀ (w : InfinitePlace E.M), neg = some w → w.IsReal → (w.embedding (E.aa x)).re < 0 := by
  let T := above E.M (P.image (und ℚ))
  have hT : ∀ W ∈ P, ∀ W', und ℚ W' = und ℚ W → W' ∈ T := fun W hW W' e =>
    mem_above.2 (e ▸ Finset.mem_image_of_mem _ hW)
  obtain ⟨x, hx, hx', hsupp, hs⟩ := exists_conf B hm k 1 T (fun W hW => by
      obtain ⟨W', hW', e⟩ := Finset.mem_image.1 (mem_above.1 hW)
      rw [abv_und, ← e]; exact hP W' hW') (fun W => if W ∈ P then unif W else 1) neg
  refine ⟨x, hx, fun W hW hD => ?_, fun W hW => ?_, fun w hneg hw => ?_⟩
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
  · let ℓ : E.Mˣ →* ℤˣ := (Pi.evalMonoidHom (fun _ => ℤˣ) ⟨w, hw⟩).comp
      TauCeti.GlobalNumberFields.signHom
    have hneg' : ∀ y : E.Mˣ, ℓ y = -1 ↔ InfinitePlace.embedding_of_isReal hw y < 0 := fun y =>
      TauCeti.GlobalNumberFields.signHom_apply_eq_neg_one_iff y ⟨w, hw⟩
    have := E.map_aa_one ℓ x (-1) ((hneg' x).2 ((hs w hw).1 hneg)) fun g hg => by
      refine (TauCeti.GlobalNumberFields.signHom_apply_eq_one_iff (gu g x) ⟨w, hw⟩).2 ?_
      change 0 < InfinitePlace.embedding_of_isReal hw (g x)
      rw [← emb_rconj hw g]
      exact (hs _ _).2 fun e => hg (eq_one_of_rconj hw (Option.some_injective _ (e.symm.trans hneg)))
    rw [← InfinitePlace.embedding_of_isReal_apply hw]
    exact (hneg' _).1 this

end Tor

theorem not_dvd_card {M : Type} [Field M] [NumberField M] (hq : q.Prime) {W : Pl M}
    (h : (dec W).card < q) : ¬ (q : ℤ) ∣ ((dec W).card : ℤ) := fun hd =>
  (Nat.le_of_dvd (Finset.card_pos.2 (dec_nonempty W)) (Int.natCast_dvd_natCast.1 hd)).not_gt h

namespace Recip

variable {E : Tor n} (R : Recip E q c)

/-- Killing the last symbol. -/
theorem kill_last (hq : q ≠ 0) {v : Place} (hv : Spl ℚ E.M v) (hr : v ∉ R.ram)
    (h0 : ∀ w, w ≠ v → SymZ (c w)) : SymZ (c v) := fun s t => by
  let T := (R.ram ∪ R.bad).erase v
  have hvm : ¬ Abv (modOf T) v := fun h => Finset.notMem_erase _ _ (abv_modOf.1 h)
  let a : (E.M ≃ₐ[ℚ] E.M) → (Kv v)ˣ := fun g => if g = 1 then s else 1
  let b : (E.M ≃ₐ[ℚ] E.M) → (Kv v)ˣ := fun g => if g = 1 then t else 1
  obtain ⟨x, hx, hx', hxs⟩ := exists_approx_sp (sp hv) ∅ (modOf_ne T) hvm R.k hq a
  obtain ⟨d, hd, hd', hds⟩ := exists_approx_sp (sp hv) ∅ (modOf_ne T) hvm R.k hq b
  have : E.term (sp hv) (c v) x d = 0 := by
    refine R.only _ (modOf_ne T) (fun w hw => abv_modOf.2 (Finset.mem_erase.2
      ⟨fun e => hr (e ▸ hw), Finset.mem_union_left _ hw⟩)) x d hx hd
      ?_ v hv hvm ?_
    · intro w hw
      rcases hw with hw | ⟨W, rfl, hW⟩
      · by_cases e : w = v
        · exact .inr (.inl (e ▸ hv))
        · exact .inl (abv_modOf.2 (Finset.mem_erase.2 ⟨e, Finset.mem_union_right _ hw⟩))
      · exact .inr (.inl (hW.elim (hxs W) (hds W)))
    · exact fun w hw e _ => E.term_of_symZ _ (h0 w e) x d
  let Q := (Kv v)ˣ ⧸ (powMonoidHom q : (Kv v)ˣ →* (Kv v)ˣ).range
  let π : (Kv v)ˣ →* Q := QuotientGroup.mk' _
  have hπ : ∀ y z : (Kv v)ˣ, π y = π z ↔ Pw q (y / z) := fun y z => QuotientGroup.eq_iff_div_mem
  have ha : Pw q ((sp hv).u 1 (E.aa x) / s) := (hπ _ _).1
    (E.map_aa_one (π.comp ((sp hv).u 1)) x (π s) ((hπ _ _).2 (by simpa [a] using hx' 1))
      fun g hg => by
        have := (hπ _ _).2 (hx' g)
        simp only [a, hg, ↓reduceIte, map_one] at this
        exact this)
  rw [Tor.term, Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _) fun g _ hg =>
    (R.sym v).pw_right _ (by simpa [b, hg] using hd' g), (R.sym v).cong_left ha,
    (R.sym v).cong_right _ (show Pw q ((sp hv).u 1 d / t) by simpa [b] using hd' 1)] at this
  exact this

/-- The modulus used to kill the tame symbol at `v`, keeping `w` free. -/
def modT (hq : q ≠ 0) (v w : Place) : ℕ :=
  modOf (((R.ram ∪ R.bad ∪ (finite_dvd hq).toFinset).erase v).erase w)

theorem modT_ne (hq : q ≠ 0) (v w : Place) : R.modT hq v w ≠ 0 := modOf_ne _

theorem abv_modT (hq : q ≠ 0) {v w u : Place} : Abv (R.modT hq v w) u ↔
    u ≠ v ∧ u ≠ w ∧ (u ∈ R.ram ∨ u ∈ R.bad ∨ Place.prime u ∣ q) := by
  simp [modT, abv_modOf, and_left_comm, or_assoc]

theorem not_abv_left (hq : q ≠ 0) (v w : Place) : ¬ Abv (R.modT hq v w) v := fun h =>
  ((R.abv_modT hq).1 h).1 rfl

theorem not_abv_right (hq : q ≠ 0) (v w : Place) : ¬ Abv (R.modT hq v w) w := fun h =>
  ((R.abv_modT hq).1 h).2.1 rfl

/-- The core of the tame case. -/
theorem kill_core (hq : q.Prime) {ζ : E.M} (hζ : IsPrimitiveRoot ζ q) {v w : Place}
    (hv : Spl ℚ E.M v) (hr : v ∉ R.ram) (hwr : w ∉ R.ram) (ht : ¬ v.prime ∣ q)
    (hwt : ¬ w.prime ∣ q) (hw : Spl ℚ E.M w ∨ (E.Half w ∧ SymZ (c w))) {x : E.Mˣ}
    (hx : Nr (R.modT hq.ne_zero v w) R.k (x : E.M))
    (hxs : ∀ W : Pl E.M, vl W x ≠ 1 → Spl ℚ E.M (und ℚ W) ∨ und ℚ W = w)
    (ha : ¬ (q : ℤ) ∣ ordv ((sp hv).w 1) (E.aa x))
    (r : Pl E.M ⊕ InfinitePlace E.M)
    (hr2 : ∀ r', r = .inl r' → und ℚ r' = w ∧ w ≠ v ∧ ¬ (q : ℤ) ∣ ordv r' (E.aa x) ∧ SymZ (c w))
    (hr3 : ∀ r', r = .inr r' → q = 2 ∧ r'.IsReal ∧ (r'.embedding (E.aa x)).re < 0) :
    SymZ (c v) := by
  set m := R.modT hq.ne_zero v w with hmdef
  have hm : m ≠ 0 := R.modT_ne _ v w
  have hvm : ¬ Abv m v := R.not_abv_left hq.ne_zero v w
  set p := (sp hv).w 1 with hp
  let V : Finset (Pl E.M) := (MN.abvSet E.M m ∪ above E.M {v}).erase p
  have hV : ∀ W, W ∈ V ↔ W ≠ p ∧ (Abv m W ∨ und ℚ W = v) := fun W => by
    simp [V, MN.mem_abvSet hm, mem_above]
  have hpv : und ℚ p = v := (sp hv).und_w 1
  obtain ⟨j, hj⟩ := exists_depth_nr (M := E.M) hm R.k
  obtain ⟨d, hd0, hdV, hdu, hdn, hdo, hdo', hds⟩ := Kum.kummerPair hq hζ (E.aa x).ne_zero p r V
    (j + 1) ∅ ha (Finset.notMem_erase _ _) (by
      rcases r with r | r
      · obtain ⟨h1, h2, h3, -⟩ := hr2 r rfl
        refine ⟨fun e => h2 (by rw [← h1, e, hpv]), fun h => ?_, h3⟩
        rcases ((hV r).1 h).2 with h | h
        · rw [abv_und, h1] at h; exact R.not_abv_right _ v w h
        · exact h2 (h1.symm.trans h)
      · exact hr3 r rfl)
  let D : E.Mˣ := Units.mk0 d hd0
  have hD : Nr m R.k (D : E.M) := hj d fun W hW =>
    (hdV W ((hV W).2 ⟨fun e => hvm ((sp hv).abv_w 1 |>.1 (show Abv m p from e ▸ hW)), .inl hW⟩)).trans
      (exp_le_exp.2 (by push_cast; omega))
  have hsum : E.term (sp hv) (c v) x D = 0 := by
    refine R.only m hm (fun u hu => (R.abv_modT _).2
      ⟨fun e => hr (e ▸ hu), fun e => hwr (e ▸ hu), .inl hu⟩)
      x D hx hD
      ?_ v hv hvm ?_
    · intro u hu
      by_cases e : u = v
      · exact .inr (.inl (e ▸ hv))
      by_cases e' : u = w
      · exact .inr (e' ▸ hw)
      rcases hu with hu | ⟨W, rfl, hW⟩
      · exact .inl ((R.abv_modT _).2 ⟨e, e', .inr (.inl hu)⟩)
      · refine .inr (.inl (hW.elim (fun h => (hxs W h).resolve_right e') fun h => ?_))
        exact spl_of_good (B := ∅) (by by_contra h'; exact h (hds W h'))
    · intro u hu e hum
      by_cases hz : SymZ (c u)
      · exact E.term_of_symZ _ hz x D
      have hut : ¬ Place.prime u ∣ q := fun h => by
        by_cases e' : u = w
        · exact hwt (e' ▸ h)
        exact hum ((R.abv_modT _).2 ⟨e, e', .inr (.inr h)⟩)
      refine Finset.sum_eq_zero fun g _ => ?_
      have h1 : (sp hu).w g ≠ p := fun h => e (((sp hu).und_w g).symm.trans (h ▸ hpv))
      have h2 : r ≠ .inl ((sp hu).w g) := by
        intro h
        exact hz (by rw [← (sp hu).und_w g, (hr2 _ h).1]; exact (hr2 _ h).2.2.2)
      have h3 : (sp hu).w g ∉ V := fun h => ((hV _).1 h).2.elim
        (fun h => hum (((sp hu).abv_w g).1 h)) fun h => e (((sp hu).und_w g).symm.trans h)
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

theorem card_dec_sp {v : Place} (s : Sp E.M v) : (dec (s.w 1)).card = 1 :=
  Finset.card_eq_one.2 ⟨1, Finset.eq_singleton_iff_unique_mem.2
    ⟨mem_dec.2 fun _ => rfl, fun _ hg => s.free (mem_dec.1 hg)⟩⟩

theorem core_sp {v : Place} (s : Sp E.M v) : ∀ g, InDec (s.w 1) g → E.Core g := fun g hg => by
  rw [s.free hg]; exact fun _ => rfl

/-- Killing a tame symbol with `q = 2`. -/
theorem kill_two (hq : q.Prime) (hq2 : q = 2) {ζ : E.M} (hζ : IsPrimitiveRoot ζ q)
    {w : InfinitePlace E.M} (hw : w.IsReal) {v : Place} (hv : Spl ℚ E.M v) (hr : v ∉ R.ram)
    (ht : ¬ v.prime ∣ q) : SymZ (c v) := by
  obtain ⟨x, hx, ha, hxs, hneg⟩ := E.exists_x ∅ (R.modT_ne hq.ne_zero v v) R.k {(sp hv).w 1}
    (fun W hW => by
      rw [Finset.mem_singleton.1 hW, (sp hv).und_w]; exact R.not_abv_left _ v v)
    (fun W hW W' hW' _ => (Finset.mem_singleton.1 hW).trans (Finset.mem_singleton.1 hW').symm)
    (some w)
  refine R.kill_core hq hζ hv hr hr ht ht (.inl hv) hx
    (fun W hW => .inl ((hxs W hW).elim (fun h => ?_) id)) ?_ (.inr w) (by simp)
    fun r' e => ?_
  · rw [Finset.mem_singleton.1 h, (sp hv).und_w]; exact hv
  · rw [ha _ (Finset.mem_singleton_self _) (core_sp _)]
    exact not_dvd_card hq (by rw [card_dec_sp]; exact hq.one_lt)
  · cases e; exact ⟨hq2, hw, hneg w rfl hw⟩

/-- Killing a tame symbol with an auxiliary place. -/
theorem kill_aux (hq : q.Prime) {ζ : E.M} (hζ : IsPrimitiveRoot ζ q) {v w : Place}
    (hv : Spl ℚ E.M v) (hr : v ∉ R.ram) (ht : ¬ v.prime ∣ q) (hd : q ∣ v.prime - 1)
    (hwr : w ∉ R.ram) (hwt : ¬ w.prime ∣ q) (hwd : ¬ q ∣ w.prime - 1) (hw : E.Half w)
    {W₀ : Pl E.M} (hW₀ : und ℚ W₀ = w) (hc : (dec W₀).card < q) : SymZ (c v) := by
  have hvw : w ≠ v := fun e => hwd (e ▸ hd)
  have hz : SymZ (c w) := (R.sym w).symZ_of_not_dvd hq hwt hwd
  have hne : ∀ W ∈ ({(sp hv).w 1, W₀} : Finset (Pl E.M)), W = (sp hv).w 1 ∨ W = W₀ := by simp
  obtain ⟨x, hx, ha, hxs, -⟩ := E.exists_x ∅ (R.modT_ne hq.ne_zero v w) R.k {(sp hv).w 1, W₀}
    (fun W hW => by
      rcases hne W hW with rfl | rfl
      · rw [(sp hv).und_w]; exact R.not_abv_left _ v w
      · rw [hW₀]; exact R.not_abv_right _ v w)
    (fun W hW W' hW' e => by
      rcases hne W hW with rfl | rfl <;> rcases hne W' hW' with rfl | rfl
      · rfl
      · rw [(sp hv).und_w, hW₀] at e; exact absurd e.symm hvw
      · rw [(sp hv).und_w, hW₀] at e; exact absurd e hvw
      · rfl) none
  refine R.kill_core hq hζ hv hr hwr ht hwt (.inr ⟨hw, hz⟩) hx (fun W hW => ?_) ?_ (.inl W₀)
    (fun r' e => ?_) (by simp)
  · rcases hxs W hW with h | h
    · rcases hne W h with rfl | rfl
      · rw [(sp hv).und_w]; exact .inl hv
      · exact .inr hW₀
    · exact .inl h
  · rw [ha _ (by simp) (core_sp _)]
    exact not_dvd_card hq (by rw [card_dec_sp]; exact hq.one_lt)
  · cases e
    refine ⟨hW₀, hvw, ?_, hz⟩
    rw [ha _ (by simp) (hw W₀ hW₀)]
    exact not_dvd_card hq hc

end Recip

/-! ### All symbols -/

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

/-- A torus split at `v` with the product formula. -/
def HasTor (n : ℕ) (ram : Finset Place) (q : ℕ) (c : ∀ v : Place, (Kv v)ˣ → (Kv v)ˣ → ZMod q)
    (v : Place) (P : Tor n → Prop) : Prop :=
  ∃ E : Tor n, Spl ℚ E.M v ∧ P E ∧ ∃ R : Recip E q c, R.ram = ram

/-- `M` contains a primitive `q`-th root of unity. -/
def HasZeta (q : ℕ) (E : Tor n) : Prop := ∃ ζ : E.M, IsPrimitiveRoot ζ q

/-- If the product formula holds on tori split at any prescribed place outside `ram`,
every symbol vanishes. -/
theorem kill_all (hq : q.Prime) (S : ∀ v, Sym (c v)) (ram : Finset Place)
    (hram : ∀ v ∈ ram, SymZ (c v))
    (H2 : q = 2 → ∀ v, v ∉ ram → q ∣ v.prime - 1 → HasTor n ram q c v fun E =>
      HasZeta q E ∧ ∃ w : InfinitePlace E.M, w.IsReal)
    (Hodd : q ≠ 2 → ∀ v w, v ∉ ram → w ∉ ram → q ∣ v.prime - 1 → HasTor n ram q c v fun E =>
      HasZeta q E ∧ E.Half w ∧ ∃ W : Pl E.M, und ℚ W = w ∧ (dec W).card < q)
    (Hlast : ∀ v, v ∉ ram → HasTor n ram q c v fun _ => True) (v : Place) :
    SymZ (c v) := by
  have tame : ∀ v : Place, ¬ v.prime ∣ q → SymZ (c v) := fun v ht => by
    by_cases hr : v ∈ ram
    · exact hram v hr
    by_cases hd : q ∣ v.prime - 1
    swap
    · exact (S v).symZ_of_not_dvd hq ht hd
    by_cases hq2 : q = 2
    · obtain ⟨E, hv, ⟨⟨ζ, hζ⟩, w, hw⟩, R, rfl⟩ := H2 hq2 v hr hd
      exact R.kill_two hq hq2 hζ hw hv hr ht
    obtain ⟨w, hw, hwt, hwd⟩ := exists_aux hq hq2 ram
    obtain ⟨E, hv, ⟨⟨ζ, hζ⟩, hH, W, hW, hc⟩, R, rfl⟩ := Hodd hq2 v w hr hw hd
    exact R.kill_aux hq hζ hv hr ht hd hw hwt hwd hH hW hc
  by_cases ht : v.prime ∣ q
  swap
  · exact tame v ht
  by_cases hr : v ∈ ram
  · exact hram v hr
  obtain ⟨E, hv, -, R, rfl⟩ := Hlast v hr
  refine R.kill_last hq.ne_zero hv hr fun w hw => tame w fun h => hw ?_
  exact prime_injective (((Nat.prime_dvd_prime_iff_eq (prime_prime w) hq).1 h).trans
    ((Nat.prime_dvd_prime_iff_eq (prime_prime v) hq).1 ht).symm)

end CoverPart

end
