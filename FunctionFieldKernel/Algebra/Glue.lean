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

public import FunctionFieldKernel.Algebra.Comp

/-!
# Gluing local lattices; maximality of orders is a local property
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option linter.unusedSectionVars false

noncomputable section

namespace KernelCore.Algebra

open IsDedekindDomain HeightOneSpectrum NumberField Submodule

variable {Fc : Type} [Field Fc] [FFld Fc] {a b : Fc}

theorem le_of_comp_le {L M : GMod a b} (hM : IsLat M) (h : ∀ v, comp v L ≤ comp v M) : L ≤ M :=
  fun _ hx => mem_of_forall_locz fun v => (qemb_mem_comp hM).1 (h v (mem_comp hx))

theorem eq_of_comp_eq {L M : GMod a b} (hL : IsLat L) (hM : IsLat M)
    (h : ∀ v, comp v L = comp v M) : L = M :=
  le_antisymm (le_of_comp_le hM fun v => (h v).le) (le_of_comp_le hL fun v => (h v).ge)

theorem comp_inf {L M : GMod a b} (hL : IsLat L) (hM : IsLat M) (v : FP Fc) :
    comp v (L ⊓ M) = comp v L ⊓ comp v M := by
  refine le_antisymm (le_inf (comp_mono v inf_le_left) (comp_mono v inf_le_right)) ?_
  rintro y ⟨hy, hy'⟩
  obtain ⟨x, hx, hd⟩ := exists_approx_mod ((hL.inf hM).isLat_comp v) hy
  have hx' : qemb v x ∈ comp v M := by
    have := add_mem (comp_mono v inf_le_right hd) hy'
    rwa [sub_add_cancel] at this
  obtain ⟨s, hs, hsx⟩ := (qemb_mem_comp hM).1 hx'
  have : x ∈ locz v (L ⊓ M) := ⟨s, hs, L.smul_mem s hx, hsx⟩
  have := sub_mem ((qemb_mem_comp (hL.inf hM)).2 this) hd
  rwa [sub_sub_cancel] at this

/-- The preimage of a family of local submodules. -/
def glue (M : ∀ v : FP Fc, LMod a b v) : GMod a b where
  carrier := {x | ∀ v, qemb v x ∈ M v}
  add_mem' hx hy v := by rw [map_add]; exact add_mem (hx v) (hy v)
  zero_mem' v := by rw [map_zero]; exact zero_mem _
  smul_mem' r x hx v := by rw [qemb_smul]; exact lsmul (norm_int_le v r) (hx v)

theorem mem_glue {M : ∀ v : FP Fc, LMod a b v} {x : Q Fc a b} :
    x ∈ glue M ↔ ∀ v, qemb v x ∈ M v := Iff.rfl

theorem glue_comp {L : GMod a b} (hL : IsLat L) : glue (fun v => comp v L) = L :=
  le_antisymm (fun _ hx => mem_of_forall_locz fun v => (qemb_mem_comp hL).1 (hx v))
    fun _ hx _ => mem_comp hx

theorem emb_mul (v : FP Fc) (s t : OInt Fc) : emb v ((s * t : OInt Fc) : Fc) = emb v s * emb v t := by
  simp only [map_mul]
theorem emb_sub (v : FP Fc) (s t : OInt Fc) : emb v ((s - t : OInt Fc) : Fc) = emb v s - emb v t := by
  simp only [map_sub]

/-- Chinese remainder theorem in norm form. -/
theorem exists_crt (T : Finset (FP Fc)) (n : ℕ) (f : FP Fc → (OInt Fc)) :
    ∃ y : OInt Fc, ∀ w ∈ T, ‖emb w (y : Fc) - emb w (f w : Fc)‖ ≤ ‖pi w‖ ^ n := by
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := T) (fun w => w.asIdeal)
    (fun _ => n) (fun w _ => w.prime) (fun _ _ _ _ h e => h (HeightOneSpectrum.ext e))
    fun w => f w
  refine ⟨y, fun w hw => ?_⟩
  have := norm_int_le_pi_pow_iff.2 (hy w hw)
  rwa [emb_sub] at this

/-- An integer close to a prescribed local integer at `v` and small at the other places of `T`. -/
theorem exists_int_approx {T : Finset (FP Fc)} {v : FP Fc} (hv : v ∈ T) {z : Kv v} (hz : ‖z‖ ≤ 1)
    {c : OInt Fc} (hc : c ≠ 0) :
    ∃ y : OInt Fc, ‖emb v (y : Fc) - z‖ ≤ ‖emb v (c : Fc)‖ ∧
      ∀ w ∈ T, w ≠ v → ‖emb w (y : Fc)‖ ≤ ‖emb w (c : Fc)‖ := by
  classical
  choose n hn using fun w : FP Fc => exists_pi_pow_le (v := w)
    (norm_pos_iff.2 (emb_int_ne_zero w hc))
  set N := T.sup n
  have hN : ∀ w ∈ T, ‖pi w‖ ^ N ≤ ‖emb w (c : Fc)‖ := fun w hw => by
    refine (pow_le_pow_of_le_one (norm_nonneg _) (norm_pi_lt w).le (Finset.le_sup hw)).trans ?_
    rw [← norm_pow]; exact hn w
  obtain ⟨z', hz'⟩ := exists_int_near hz (norm_pos_iff.2 (emb_int_ne_zero v hc))
  obtain ⟨y, hy⟩ := exists_crt T N fun w => if w = v then z' else 0
  refine ⟨y, ?_, fun w hw hne => ?_⟩
  · have := (hy v hv).trans (hN v hv)
    rw [ite_eq_left rfl] at this
    rw [← sub_add_sub_cancel _ (emb v (z' : Fc))]; exact nadd_le_of this hz'
  · have := (hy w hw).trans (hN w hw)
    simpa [hne] using this

/-- A common denominator for a family of local lattices that is standard almost everywhere. -/
theorem exists_common_sandwich (M : ∀ v : FP Fc, LMod a b v) (hM : ∀ v, IsLat (M v))
    (hfin : {v : FP Fc | M v ≠ std (Ov v) (emb v a) (emb v b)}.Finite) :
    ∃ r : OInt Fc, r ≠ 0 ∧ ∀ v, (∀ y, Bd ‖emb v (r : Fc)‖ y → y ∈ M v) ∧
      ∀ y ∈ M v, Bd 1 (emb v (r : Fc) • y) := by
  classical
  -- for each `v` a global integer small enough at `v`
  have loc : ∀ v : FP Fc, ∃ r : OInt Fc, r ≠ 0 ∧ (∀ y, Bd ‖emb v (r : Fc)‖ y → y ∈ M v) ∧
      ∀ y ∈ M v, Bd 1 (emb v (r : Fc) • y) := fun v => by
    obtain ⟨c, hc, -, h1, h2⟩ := (hM v).balls
    obtain ⟨n, hn⟩ := exists_pi_pow_le (v := v) (norm_pos_iff.2 hc)
    have hu : unif v ≠ 0 := fun e => pi_ne_zero v (by simp [pi, e])
    have e : emb v ((unif v ^ n : OInt Fc) : Fc) = pi v ^ n := by simp
    refine ⟨unif v ^ n, pow_ne_zero _ hu, ?_⟩
    rw [e]
    refine ⟨fun y hy => h1 y (hy.mono hn), fun y hy => ((h2 y hy).smul _).mono ?_⟩
    rw [← div_eq_mul_inv]; exact (div_le_one (norm_pos_iff.2 hc)).2 hn
  choose r hr h1 h2 using loc
  refine ⟨∏ v ∈ hfin.toFinset, r v, Finset.prod_ne_zero_iff.2 fun v _ => hr v, fun v => ?_⟩
  by_cases hv : v ∈ hfin.toFinset
  · obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem r hv
    have hle : ‖emb v ((∏ v ∈ hfin.toFinset, r v : OInt Fc) : Fc)‖ ≤ ‖emb v (r v : Fc)‖ := by
      rw [ht, emb_mul, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (norm_int_le v t)
    refine ⟨fun y hy => h1 v y (hy.mono hle), fun y hy i => ?_⟩
    have := h2 v y hy i
    rw [coord_smul, norm_mul] at this ⊢
    exact (mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans this
  · have e : M v = std (Ov v) (emb v a) (emb v b) := by simpa using hv
    rw [e]
    exact ⟨fun y hy => mem_std_ov.2 (hy.mono (norm_int_le v _)),
      fun y hy => mem_std_ov.1 (lsmul (norm_int_le v _) hy)⟩

section Glue

variable {M : ∀ v : FP Fc, LMod a b v} {r : OInt Fc} (hr : r ≠ 0)
  (h : ∀ v, (∀ y, Bd ‖emb v (r : Fc)‖ y → y ∈ M v) ∧ ∀ y ∈ M v, Bd 1 (emb v (r : Fc) • y))
include hr h

theorem scale_le_glue : scale (r : Fc) (std (OInt Fc) a b) ≤ glue M :=
  scale_le fun x hx v => (h v).1 _ (by
    rw [qmap_smul, ← mem_scale_std (emb_int_ne_zero v hr), ← comp_std]
    exact smul_mem_scale _ (mem_comp hx))

theorem glue_le_scale : scale (r : Fc) (glue M) ≤ std (OInt Fc) a b :=
  scale_le fun x hx i => inR_iff.2 fun v => by
    have := (h v).2 _ (hx v) i
    rwa [← qmap_smul, coord_qmap] at this

theorem isLat_glue : IsLat (glue M) :=
  IsLat.of_sandwich (int_ne_zero hr) (scale_le_glue hr h) (glue_le_scale hr h)

theorem comp_glue (v : FP Fc) : comp v (glue M) = M v := by
  classical
  refine le_antisymm (comp_le fun x hx => hx v) fun y hy => ?_
  have hr' : (r : Fc) ≠ 0 := int_ne_zero hr
  have h0 := emb_int_ne_zero v hr
  set T := insert v (finite_mem hr).toFinset
  have hc : r * r ≠ 0 := mul_ne_zero hr hr
  choose f hf1 hf2 using fun i => exists_int_approx (T := T) (Finset.mem_insert_self v _)
    ((h v).2 y hy i) hc
  set x : Q Fc a b := (r : Fc)⁻¹ • ofCoord fun i => (f i : Fc)
  have hcc : ∀ w : FP Fc, ‖emb w ((r * r : OInt Fc) : Fc)‖ = ‖emb w (r : Fc)‖ * ‖emb w (r : Fc)‖ :=
    fun w => by rw [emb_mul, norm_mul]
  have hxi : ∀ (w : FP Fc) i, emb w (r : Fc) * coord (qemb w x) i = emb w (f i : Fc) := fun w i => by
    rw [← coord_smul, ← qmap_smul, smul_inv_smul₀ hr', coord_qmap, coord_ofCoord]
  have hdiff : Bd ‖emb v (r : Fc)‖ (qemb v x - y) := by
    rw [← bd_smul_iff h0]
    intro i
    have := hf1 i
    rwa [coord_smul, coord_sub, mul_sub, hxi, ← hcc, ← coord_smul]
  have hx : x ∈ glue M := fun w => by
    by_cases hw : w = v
    · subst hw
      have := add_mem ((h w).1 _ hdiff) hy
      rwa [sub_add_cancel] at this
    by_cases hwT : w ∈ T
    · refine (h w).1 _ ((bd_smul_iff (emb_int_ne_zero w hr)).1 fun i => ?_)
      rw [coord_smul, hxi, ← hcc]; exact hf2 i w hwT hw
    · have hrw : r ∉ w.asIdeal := fun e => hwT (Finset.mem_insert_of_mem (by simpa using e))
      refine (h w).1 _ fun i => ?_
      have := norm_int_le w (f i)
      rw [← hxi, norm_mul, norm_int_eq_one hrw, one_mul] at this
      rwa [norm_int_eq_one hrw]
  have := sub_mem (mem_comp (v := v) hx) ((comp_sandwich (scale_le_glue hr h) (glue_le_scale hr h) v).1 ((mem_scale_std h0).2 hdiff))
  rwa [sub_sub_cancel] at this

end Glue

/-- Every family of local lattices, standard almost everywhere, comes from a global lattice. -/
theorem exists_glue (M : ∀ v : FP Fc, LMod a b v) (hM : ∀ v, IsLat (M v))
    (hfin : {v : FP Fc | M v ≠ std (Ov v) (emb v a) (emb v b)}.Finite) :
    IsLat (glue M) ∧ ∀ v, comp v (glue M) = M v :=
  let ⟨_, hr, h⟩ := exists_common_sandwich M hM hfin
  ⟨isLat_glue hr h, comp_glue hr h⟩

theorem isOrder_glue {M : ∀ v : FP Fc, LMod a b v} (hM : ∀ v, IsOrder (M v)) (hL : IsLat (glue M)) :
    IsOrder (glue M) :=
  ⟨hL, fun v => by rw [map_one]; exact (hM v).one_mem,
    fun _ _ hx hy v => by rw [map_mul]; exact (hM v).mul_mem (hx v) (hy v)⟩

/-- Replace the completion of `L` at `v` by `N`. -/
theorem exists_replace {L : GMod a b} (hL : IsLat L) (v : FP Fc) {N : LMod a b v} (hN : IsLat N) :
    ∃ L' : GMod a b, IsLat L' ∧ comp v L' = N ∧ (∀ w, w ≠ v → comp w L' = comp w L) ∧
      ∀ x, x ∈ L' ↔ qemb v x ∈ N ∧ ∀ w, w ≠ v → qemb w x ∈ comp w L := by
  classical
  let M : ∀ w : FP Fc, LMod a b w := Function.update (fun w => comp w L) v N
  have Mv : M v = N := Function.update_self ..
  have Mw : ∀ w, w ≠ v → M w = comp w L := fun w hw => Function.update_of_ne hw ..
  obtain ⟨h1, h2⟩ := exists_glue M (fun w => by
      by_cases hw : w = v
      · subst hw; rwa [Mv]
      · rw [Mw w hw]; exact hL.isLat_comp w)
    ((hL.finite_comp_ne.insert v).subset fun w hw => by
      by_cases e : w = v
      · exact Or.inl e
      · right; rwa [Set.mem_ofPred_eq, ← Mw w e])
  refine ⟨glue M, h1, (h2 v).trans Mv, fun w hw => (h2 w).trans (Mw w hw), fun x =>
    ⟨fun hx => ⟨Mv ▸ hx v, fun w hw => Mw w hw ▸ hx w⟩, fun ⟨hx, hx'⟩ w => ?_⟩⟩
  by_cases hw : w = v
  · subst hw; rwa [Mv]
  · rw [Mw w hw]; exact hx' w hw

/-- An order is maximal iff all its completions are. -/
theorem isMaxOrder_iff_comp {O : GMod a b} (hO : IsOrder O) :
    IsMaxOrder O ↔ ∀ v, IsMaxOrder (comp v O) := by
  constructor
  · intro hmax v
    refine ⟨hO.isOrder_comp v, fun N hN hle => ?_⟩
    obtain ⟨L, hL, hv, hw, hmem⟩ := exists_replace hO.toIsLat v hN.toIsLat
    have hLo : IsOrder L := ⟨hL, (hmem 1).2 ⟨by rw [map_one]; exact hN.one_mem,
        fun w _ => by rw [map_one]; exact (hO.isOrder_comp w).one_mem⟩,
      fun x y hx hy => (hmem _).2 ⟨by rw [map_mul]; exact hN.mul_mem ((hmem x).1 hx).1 ((hmem y).1 hy).1,
        fun w hw => by
          rw [map_mul]; exact (hO.isOrder_comp w).mul_mem (((hmem x).1 hx).2 w hw) (((hmem y).1 hy).2 w hw)⟩⟩
    have := hmax.2 hLo fun x hx => (hmem x).2 ⟨hle (mem_comp hx), fun w _ => mem_comp hx⟩
    rw [← hv]; exact comp_mono v this
  · intro h
    exact ⟨hO, fun P hP hle => le_of_comp_le hO.toIsLat fun v =>
      (h v).2 (hP.isOrder_comp v) (comp_mono v hle)⟩

theorem isMaxOrder_glue {M : ∀ v : FP Fc, LMod a b v} (hM : ∀ v, IsMaxOrder (M v))
    (hfin : {v : FP Fc | M v ≠ std (Ov v) (emb v a) (emb v b)}.Finite) : IsMaxOrder (glue M) :=
  let ⟨h1, h2⟩ := exists_glue M (fun v => (hM v).1.toIsLat) hfin
  (isMaxOrder_iff_comp (isOrder_glue (fun v => (hM v).1) h1)).2 fun v => h2 v ▸ hM v

end KernelCore.Algebra

end
