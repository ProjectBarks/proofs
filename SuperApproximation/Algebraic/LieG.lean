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

public import SuperApproximation.Algebraic.Derived
public import SuperApproximation.Algebraic.Series

/-!
# The Lie algebra of a subgroup of `GL_d(ℚ̄)`
-/

@[expose] public section

set_option linter.all false

open MvPolynomial Module ProductTheory SuperApproximation Shared
open scoped commutatorElement

namespace ModelSetup

noncomputable section

variable {d : ℕ}

/-- The matrices of the elements of `H`. -/
def ms (H : Subgroup (GB d)) : Set (MB d) := (fun g : GB d => (g : MB d)) '' H

theorem mem_ms {H : Subgroup (GB d)} {g : GB d} (hg : g ∈ H) : (g : MB d) ∈ ms H := ⟨g, hg, rfl⟩

theorem ms_mono {H K : Subgroup (GB d)} (h : H ≤ K) : ms H ≤ ms K := Set.image_mono h

theorem mvan_ms {H : Subgroup (GB d)} {P : Poly d} :
    MVan (ms H) P ↔ ∀ g ∈ H, evalAt g P = 0 :=
  ⟨fun h g hg => h _ (mem_ms hg), by rintro h _ ⟨g, hg, rfl⟩; exact h g hg⟩

theorem val_mul_inv (g : GB d) : (g : MB d) * ((g⁻¹ : GB d) : MB d) = 1 := Units.mul_inv g
theorem val_inv_mul (g : GB d) : ((g⁻¹ : GB d) : MB d) * (g : MB d) = 1 := Units.inv_mul g

theorem mgrp (H : Subgroup (GB d)) : MGrp (ms H) where
  one := mem_ms H.one_mem
  mul := by rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact mem_ms (H.mul_mem ha hb)
  inv := by rintro _ ⟨a, ha, rfl⟩; exact ⟨_, mem_ms (H.inv_mem ha), val_mul_inv a⟩

theorem mirr {H : Subgroup (GB d)} (hi : ZariskiIrreducible (H : Set (GB d))) : MIrr (ms H) := by
  refine ⟨⟨co 1, mem_ms H.one_mem⟩, fun P Q h => ?_⟩
  have := hi.2 P Q fun g hg => by rw [evalAt_mul]; exact h (co (g : MB d)) (mem_ms hg)
  exact this.imp (fun h => mvan_iff.2 (mvan_ms.2 h)) fun h => mvan_iff.2 (mvan_ms.2 h)

/-- The Lie algebra of `H`. -/
def lieG (H : Subgroup (GB d)) : Submodule Qbar (MB d) := lie (ms H)

theorem lieG_mono {H K : Subgroup (GB d)} (h : H ≤ K) : lieG H ≤ lieG K := lie_mono (ms_mono h)

theorem lieG_zclG (H : Subgroup (GB d)) : lieG (zclG H) = lieG H :=
  tan_congr (fun P => by
    rw [mvan_ms, mvan_ms]
    exact ⟨fun h g hg => h g (le_zclG H hg), fun h g hg => hg P h⟩) 1

theorem evS_exp {H : Subgroup (GB d)} {y : MB d} (hy : y ∈ lieG H) {P : Poly d}
    (hP : MVan (ms H) P) : evS (expS 1 y) P = 0 := evS_expS_eq_zero (mgrp H) (mgrp H).one hy hP

/-! ### Conjugation -/

/-- `g x g⁻¹`. -/
def Ad (g : GB d) (x : MB d) : MB d := (g : MB d) * x * ((g⁻¹ : GB d) : MB d)

theorem Ad_mul (g h : GB d) (x : MB d) : Ad (g * h) x = Ad g (Ad h x) := by
  simp [Ad, Matrix.mul_assoc]

theorem Ad_one (x : MB d) : Ad (1 : GB d) x = x := by simp [Ad]

theorem Ad_inv_Ad (g : GB d) (x : MB d) : Ad g⁻¹ (Ad g x) = x := by rw [← Ad_mul]; simp [Ad_one]
theorem Ad_Ad_inv (g : GB d) (x : MB d) : Ad g (Ad g⁻¹ x) = x := by rw [← Ad_mul]; simp [Ad_one]

theorem Ad_sub (g : GB d) (x y : MB d) : Ad g (x - y) = Ad g x - Ad g y := by
  simp [Ad, Matrix.mul_sub, Matrix.sub_mul]

theorem Ad_eq_self_iff (g : GB d) (x : MB d) : Ad g x = x ↔ (g : MB d) * x = x * g := by
  constructor
  · rintro h
    conv_rhs => rw [← h]
    rw [Ad, Matrix.mul_assoc, val_inv_mul, Matrix.mul_one]
  · intro h; rw [Ad, h, Matrix.mul_assoc, val_mul_inv, Matrix.mul_one]

theorem Ad_bracket (g : GB d) (x y : MB d) :
    Ad g (x * y - y * x) = Ad g x * Ad g y - Ad g y * Ad g x := by
  have : ∀ a b : MB d, Ad g a * Ad g b = Ad g (a * b) := fun a b => by
    simp only [Ad, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((g⁻¹ : GB d) : MB d), val_inv_mul, Matrix.one_mul]
  rw [this, this, Ad_sub]

theorem Ad_mem {H K : Subgroup (GB d)} {g : GB d} (h : ∀ k ∈ K, g * k * g⁻¹ ∈ H) {x : MB d}
    (hx : x ∈ lieG K) : Ad g x ∈ lieG H :=
  lie_conj (val_mul_inv g) (by rintro _ ⟨k, hk, rfl⟩; exact sub_mcl _ (mem_ms (h k hk))) hx

theorem Ad_mem_self {H : Subgroup (GB d)} {g : GB d} (hg : g ∈ H) {x : MB d}
    (hx : x ∈ lieG H) : Ad g x ∈ lieG H :=
  Ad_mem (fun k hk => H.mul_mem (H.mul_mem hg hk) (H.inv_mem hg)) hx

/-- If `Ad g x ≡ x` modulo `W` for `g ∈ H`, then `[y, x] ∈ W` for `y ∈ Lie H`. -/
theorem br_mem_of_Ad {H : Subgroup (GB d)} {W : Submodule Qbar (MB d)} {x y : MB d}
    (h : ∀ g ∈ H, Ad g x - x ∈ W) (hy : y ∈ lieG H) : y * x - x * y ∈ W :=
  bracket_mem (mgrp H) (by
    rintro _ ⟨g, hg, rfl⟩ g' e
    rw [inv_unique e (val_mul_inv g)]; exact h g hg) hy

theorem br_mem {H : Subgroup (GB d)} {x y : MB d} (hy : y ∈ lieG H) (hx : x ∈ lieG H) :
    y * x - x * y ∈ lieG H :=
  br_mem_of_Ad (fun g hg => sub_mem (Ad_mem_self hg hx) hx) hy

/-! ### Dimension -/

/-- A closed subgroup of a connected group with the same Lie algebra is everything. -/
theorem le_of_lieG_le {H K : Subgroup (GB d)} (hK : ZClosed (K : Set (GB d)))
    (hi : ZariskiIrreducible (H : Set (GB d))) (hle : K ≤ H) (h : lieG H ≤ lieG K) : H ≤ K := by
  intro g hg
  refine hK fun P hP => ?_
  have h1 : MDim (ms H) (finrank Qbar (lieG K) + 1) := mdim_of_lie (mgrp H) (Submodule.finrank_mono h)
  have h2 : ¬ MDim (ms K) (finrank Qbar (lieG K)) := not_mdim_of_lie (mgrp K) _ le_rfl le_rfl
  exact mvan_ms.1 (msame_zero (ms_mono hle) (mirr hi) h1 h2 (mvan_ms.2 hP)) g hg

/-- A polynomial vanishing on `G` off its identity component but not at `1`. -/
theorem exists_sep_comp0 {G : Subgroup (GB d)} (hG : ZClosed (G : Set (GB d))) :
    ∃ f : Poly d, evalAt 1 f ≠ 0 ∧ ∀ g ∈ G, g ∉ comp0 G hG → evalAt g f = 0 := by
  obtain ⟨T, hT, -, hrep⟩ := exists_reps (finiteIndex_comp0 hG)
  let B : Set (GB d) := ⋃ t ∈ T \ comp0 G hG, (t * ·) '' (comp0 G hG : Set (GB d))
  have hB : ZClosed B := zclosed_biUnion hT.diff fun t _ => zclosed_mul_left t (zclosed_comp0 hG)
  have h1 : (1 : GB d) ∉ B := by
    intro h
    obtain ⟨t, ht, u, hu, e⟩ := Set.mem_iUnion₂.1 h
    exact ht.2 (by rw [eq_inv_of_mul_eq_one_left e]; exact inv_mem hu)
  obtain ⟨f, hf, hf1⟩ := exists_sep hB h1
  refine ⟨f, hf1, fun g hg hn => hf g ?_⟩
  obtain ⟨t, ht, hd⟩ := hrep g hg
  refine Set.mem_iUnion₂.2 ⟨t, ⟨ht, fun h => hn ?_⟩, _, hd, by simp⟩
  simpa using mul_mem h hd

theorem lieG_comp0 {G : Subgroup (GB d)} (hG : ZClosed (G : Set (GB d))) :
    lieG (comp0 G hG) = lieG G := by
  refine le_antisymm (lieG_mono (comp0_le hG)) fun y hy P hP => ?_
  obtain ⟨f, hf1, hf⟩ := exists_sep_comp0 hG
  have hP' := mvan_ms.1 hP
  have h := hy (f * P) (mvan_ms.2 fun g hg => by
    rw [evalAt_mul]
    by_cases hc : g ∈ comp0 G hG
    · rw [hP' g hc, mul_zero]
    · rw [hf g hg hc, zero_mul])
  have h0 : ev (1 : MB d) P = 0 := hP' 1 (one_mem _)
  change dd (ev 1) (co y) (f * P) = 0 at h
  rw [dd_mul, h0, zero_mul, zero_add] at h
  exact (mul_eq_zero.1 h).resolve_left hf1

theorem lieG_bot : lieG (⊥ : Subgroup (GB d)) = ⊥ := by
  refine eq_bot_iff.2 (tan_le ⊥ 1 ?_)
  rintro _ ⟨g, hg, rfl⟩
  rw [Subgroup.mem_bot.1 hg]; simp

theorem ne_bot_of_lieG {H : Subgroup (GB d)} (h : lieG H ≠ ⊥) : H ≠ ⊥ := by
  rintro rfl; exact h lieG_bot

/-! ### Subgroups cut out by equations -/

theorem mem_lieG_of_cut {H K : Subgroup (GB d)} (hH : ZClosed (H : Set (GB d)))
    (S : Set (Poly d)) (hK : ∀ g ∈ H, (∀ P ∈ S, evalAt g P = 0) → g ∈ K) {y : MB d}
    (hy : y ∈ lieG H) (hS : ∀ P ∈ S, evS (expS 1 y) P = 0) : y ∈ lieG K := by
  have := mem_lie_of_cut (T := ms K) S (fun A hA hd hS => ?_) (cf_zero_expS 1 y)
    (fun P hP => evS_exp hy hP) hS
  · rwa [cf_one_expS, Matrix.one_mul] at this
  · obtain ⟨g, rfl⟩ := (Matrix.isUnit_iff_isUnit_det A).2 (Ne.isUnit hd)
    exact mem_ms (hK g (hH fun P hP => hA P (mvan_ms.2 hP)) hS)

/-! ### Transporters -/

/-- The elements `g` of `H` with `Ad g w ≡ w` modulo `W'` for all `w ∈ W`. -/
def transp (H : Subgroup (GB d)) (W W' : Submodule Qbar (MB d)) (hle : W' ≤ W) :
    Subgroup (GB d) where
  carrier := {g | g ∈ H ∧ ∀ w ∈ W, Ad g w - w ∈ W'}
  one_mem' := ⟨H.one_mem, fun w _ => by rw [Ad_one, sub_self]; exact zero_mem _⟩
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨mul_mem ha hb, fun w hw => ?_⟩
    have h1 : Ad b w ∈ W := by simpa using add_mem (hle (hb' w hw)) hw
    rw [Ad_mul]
    simpa using add_mem (ha' _ h1) (hb' w hw)
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨inv_mem ha, fun w hw => ?_⟩
    let f : W →ₗ[Qbar] W := (conjL (a : MB d) ((a⁻¹ : GB d) : MB d)).restrict fun v hv => by
      change Ad a v ∈ W
      simpa using add_mem (hle (ha' v hv)) hv
    have hinj : Function.Injective f := fun u v e => Subtype.ext (by
      have := congrArg (fun z : W => Ad a⁻¹ z) e
      exact (Ad_inv_Ad a u).symm.trans (this.trans (Ad_inv_Ad a v)))
    obtain ⟨⟨v, hv⟩, e⟩ := LinearMap.injective_iff_surjective.1 hinj ⟨w, hw⟩
    have e' : Ad a v = w := congrArg Subtype.val e
    subst e'
    rw [Ad_inv_Ad, ← neg_sub]
    exact neg_mem (ha' v hv)

variable {H : Subgroup (GB d)} {W W' : Submodule Qbar (MB d)} {hle : W' ≤ W}

theorem transp_le : transp H W W' hle ≤ H := fun _ h => h.1

theorem mem_transp {g : GB d} : g ∈ transp H W W' hle ↔ g ∈ H ∧ ∀ w ∈ W, Ad g w - w ∈ W' :=
  Iff.rfl

/-- Equations cutting out the transporter. -/
def transpEqs (W W' : Submodule Qbar (MB d)) : Set (Poly d) :=
  {P | ∃ w ∈ W, ∃ l : MB d →ₗ[Qbar] Qbar, (∀ v ∈ W', l v = 0) ∧ P = adP w l}

theorem mem_transp_of_eqs {g : GB d} (hg : g ∈ H) (h : ∀ P ∈ transpEqs W W', evalAt g P = 0) :
    g ∈ transp H W W' hle := ⟨hg, fun w hw => mem_of_dual fun l hl => by
  have := (ev_adP w l (val_mul_inv g)).symm.trans (h _ ⟨w, hw, l, hl, rfl⟩)
  exact (mul_eq_zero.1 this).resolve_left (det_ne_zero g)⟩

theorem zclosed_transp (hH : ZClosed (H : Set (GB d))) :
    ZClosed (transp H W W' hle : Set (GB d)) := by
  have : (transp H W W' hle : Set (GB d)) = (H : Set (GB d)) ∩ zeros (transpEqs W W') := by
    ext g
    refine ⟨fun hg => ⟨hg.1, ?_⟩, fun hg => mem_transp_of_eqs (hle := hle) hg.1 hg.2⟩
    rintro _ ⟨w, hw, l, hl, rfl⟩
    refine (ev_adP w l (val_mul_inv g)).trans ?_
    rw [show (g : MB d) * w * ((g⁻¹ : GB d) : MB d) = Ad g w from rfl, hl _ (hg.2 w hw), mul_zero]
  rw [this]; exact hH.inter (zclosed_zeros _)

theorem mem_lieG_transp (hH : ZClosed (H : Set (GB d))) {y : MB d} :
    y ∈ lieG (transp H W W' hle) ↔ y ∈ lieG H ∧ ∀ w ∈ W, y * w - w * y ∈ W' := by
  refine ⟨fun hy => ⟨lieG_mono transp_le hy, fun w hw => br_mem_of_Ad (H := transp H W W' hle) (fun g hg => hg.2 w hw) hy⟩,
    fun ⟨hy, h⟩ => mem_lieG_of_cut hH (transpEqs W W') (fun g hg => mem_transp_of_eqs hg) hy ?_⟩
  rintro _ ⟨w, hw, l, hl, rfl⟩
  exact evS_adP_eq_zero hle hw h hl

/-- The centralizer in `H` of a space of matrices. -/
abbrev cent (H : Subgroup (GB d)) (W : Submodule Qbar (MB d)) : Subgroup (GB d) :=
  transp H W ⊥ bot_le

theorem mem_cent {g : GB d} : g ∈ cent H W ↔ g ∈ H ∧ ∀ w ∈ W, Ad g w = w := by
  simp only [mem_transp, Submodule.mem_bot, sub_eq_zero]

theorem mem_lieG_cent (hH : ZClosed (H : Set (GB d))) {y : MB d} :
    y ∈ lieG (cent H W) ↔ y ∈ lieG H ∧ ∀ w ∈ W, y * w = w * y := by
  rw [mem_lieG_transp hH]; simp only [Submodule.mem_bot, sub_eq_zero]

/-- An ideal of the Lie algebra of a connected group is stable under conjugation. -/
theorem Ad_mem_of_ideal (hH : ZClosed (H : Set (GB d)))
    (hi : ZariskiIrreducible (H : Set (GB d)))
    (hW : ∀ y ∈ lieG H, ∀ w ∈ W, y * w - w * y ∈ W) {g : GB d} (hg : g ∈ H) {w : MB d}
    (hw : w ∈ W) : Ad g w ∈ W := by
  have : H ≤ transp H W W le_rfl := le_of_lieG_le (zclosed_transp hH) hi transp_le
    fun y hy => (mem_lieG_transp hH).2 ⟨hy, hW y hy⟩
  simpa using add_mem ((this hg).2 w hw) hw

/-- An element centralizing the Lie algebra of a connected group centralizes the group. -/
theorem comm_of_Ad_eq {K : Subgroup (GB d)} (hK : ZClosed (K : Set (GB d)))
    (hi : ZariskiIrreducible (K : Set (GB d))) {g k : GB d}
    (h : ∀ y ∈ lieG K, Ad g y = y) (hk : k ∈ K) : g * k = k * g := by
  have : K ≤ cent K (Submodule.span Qbar {(g : MB d)}) :=
    le_of_lieG_le (zclosed_transp hK) hi transp_le fun y hy => (mem_lieG_cent hK).2 ⟨hy,
      fun w hw => by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
        rw [Matrix.mul_smul, Matrix.smul_mul, (Ad_eq_self_iff g y).1 (h y hy)]⟩
  exact Units.ext ((Ad_eq_self_iff k _).1 ((mem_cent.1 (this hk)).2 _
    (Submodule.mem_span_singleton_self _))).symm

/-! ### The derived group -/

theorem sub_Ad_mem_der {g : GB d} (hg : g ∈ H) {x : MB d} (hx : x ∈ lieG H) :
    x - Ad g x ∈ lieG (der H) := by
  let g' : MB d := ((g⁻¹ : GB d) : MB d)
  let N : Mat (Fin d) (PowerSeries Qbar) := adS x g * cS g'
  have h0 : cf 0 N = 1 := by rw [cf_mul_cS, cf_zero_adS, val_mul_inv]
  have h1 : cf 1 N = x - Ad g x := by
    rw [cf_mul_cS, cf_one_adS, Matrix.sub_mul, Matrix.mul_assoc, val_mul_inv, Matrix.mul_one]
    rfl
  have : cf 1 N ∈ tan (ms (der H)) (cf 0 N) := mem_tan_of_evS fun P hP =>
    evS_clear (gen (Fin d) Qbar).det (adM (g : MB d) * cst g') (fun A hA => by
      obtain ⟨a, ha, rfl⟩ := hA
      rw [ev_det, ev_gen]
      refine ⟨det_ne_zero a, _, mem_ms (comm_mem_der ha hg), ?_⟩
      rw [Matrix.map_mul, ev_adM _ (val_mul_inv a), ev_cst, Matrix.smul_mul]; rfl)
      (fun Q hQ => evS_exp hx hQ) (by rw [evS_det, evS_gen]; exact det_expS_ne x)
      (by rw [Matrix.map_mul, evS_adM, evS_cst', Matrix.smul_mul, evS_det, evS_gen]) hP
  rwa [h0, h1] at this

theorem br_mem_der {x y : MB d} (hx : x ∈ lieG H) (hy : y ∈ lieG H) :
    x * y - y * x ∈ lieG (der H) :=
  br_mem_of_Ad (fun g hg => by simpa using neg_mem (sub_Ad_mem_der hg hy)) hx

end

end ModelSetup
