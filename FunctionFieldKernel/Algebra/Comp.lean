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

public import FunctionFieldKernel.Algebra.Global

/-!
# Completion of lattices and the local-global correspondence
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option linter.unusedSectionVars false

noncomputable section

namespace KernelCore.Algebra

open IsDedekindDomain HeightOneSpectrum NumberField Submodule

variable {Fc : Type} [Field Fc] [FFld Fc] {a b : Fc}

/-- The completion `L ⊗ O_v`. -/
def comp (v : FP Fc) (L : GMod a b) : LMod a b v := span (Ov v) (qemb v '' (L : Set (Q Fc a b)))

theorem mem_comp {v : FP Fc} {L : GMod a b} {x : Q Fc a b} (hx : x ∈ L) : qemb v x ∈ comp v L :=
  subset_span ⟨x, hx, rfl⟩

theorem comp_le {v : FP Fc} {L : GMod a b} {M : LMod a b v} (h : ∀ x ∈ L, qemb v x ∈ M) :
    comp v L ≤ M := span_le.2 (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)

theorem comp_mono (v : FP Fc) {L M : GMod a b} (h : L ≤ M) : comp v L ≤ comp v M :=
  span_mono (Set.image_mono h)

theorem comp_induction {v : FP Fc} {L : GMod a b} {P : Dv a b v → Prop} {y : Dv a b v}
    (hy : y ∈ comp v L) (mem : ∀ x ∈ L, P (qemb v x)) (zero : P 0)
    (add : ∀ x y, P x → P y → P (x + y)) (smul : ∀ c : Kv v, ‖c‖ ≤ 1 → ∀ x, P x → P (c • x)) :
    P y := by
  induction hy using span_induction with
  | mem _ h => obtain ⟨x, hx, rfl⟩ := h; exact mem x hx
  | zero => exact zero
  | add x y _ _ hx hy => exact add x y hx hy
  | smul r x _ hx => rw [rsmul r]; exact smul _ (mem_Ov.1 r.2) x hx

theorem comp_scale (v : FP Fc) (c : Fc) (L : GMod a b) :
    comp v (scale c L) = scale (emb v c) (comp v L) := by
  refine le_antisymm (comp_le ?_) (scale_le fun y hy => ?_)
  · rintro _ ⟨x, hx, rfl⟩
    rw [smulLin_apply, qmap_smul]; exact smul_mem_scale _ (mem_comp hx)
  · exact comp_induction (P := fun y => emb v c • y ∈ comp v (scale c L)) hy
      (fun x hx => by rw [← qmap_smul]; exact mem_comp (smul_mem_scale c hx))
      (by rw [smul_zero]; exact zero_mem _) (fun x y hx hy => by rw [smul_add]; exact add_mem hx hy)
      fun d hd x hx => by rw [smul_comm]; exact lsmul hd hx

theorem comp_std (v : FP Fc) : comp v (std (OInt Fc) a b) = std (Ov v) (emb v a) (emb v b) := by
  refine le_antisymm (comp_le fun x hx i => ?_) fun y hy => ?_
  · rw [coord_qmap]; exact inR_ov.2 (inR_iff.1 (hx i) v)
  · have := smul_mem_of_std (L := comp v (std (OInt Fc) a b)) (c := 1)
      (fun i => by rw [one_smul, ← qmap_bas (emb v)]; exact mem_comp (bas_mem_std i)) hy
    rwa [one_smul] at this

theorem emb_int_ne_zero (v : FP Fc) {r : OInt Fc} (hr : r ≠ 0) : emb v (r : Fc) ≠ 0 :=
  emb_ne_zero v (int_ne_zero hr)

theorem IsLat.sandwich' {L : GMod a b} (hL : IsLat L) :
    ∃ r : OInt Fc, r ≠ 0 ∧ scale (r : Fc) (std (OInt Fc) a b) ≤ L ∧ scale (r : Fc) L ≤ std (OInt Fc) a b :=
  let ⟨r, hr, h⟩ := hL.sandwich; ⟨r, ne_zero_of_map hr, h⟩

theorem comp_sandwich {L : GMod a b} {c : Fc} (h1 : scale c (std (OInt Fc) a b) ≤ L)
    (h2 : scale c L ≤ std (OInt Fc) a b) (v : FP Fc) :
    scale (emb v c) (std (Ov v) _ _) ≤ comp v L ∧ scale (emb v c) (comp v L) ≤ std (Ov v) _ _ := by
  rw [← comp_std, ← comp_scale, ← comp_scale]; exact ⟨comp_mono v h1, comp_mono v h2⟩

theorem IsLat.isLat_comp {L : GMod a b} (hL : IsLat L) (v : FP Fc) : IsLat (comp v L) :=
  let ⟨_, hr, h1, h2⟩ := hL.sandwich'
  IsLat.of_sandwich (emb_int_ne_zero v hr) (comp_sandwich h1 h2 v).1 (comp_sandwich h1 h2 v).2

theorem ne_zero_of_notMem {v : FP Fc} {r : OInt Fc} (hv : r ∉ v.asIdeal) : emb v (r : Fc) ≠ 0 :=
  norm_ne_zero_iff.1 (by rw [norm_int_eq_one hv]; exact one_ne_zero)

theorem comp_eq_std {L : GMod a b} {r : OInt Fc} (h1 : scale (r : Fc) (std (OInt Fc) a b) ≤ L)
    (h2 : scale (r : Fc) L ≤ std (OInt Fc) a b) {v : FP Fc} (hv : r ∉ v.asIdeal) :
    comp v L = std (Ov v) (emb v a) (emb v b) := by
  obtain ⟨k1, k2⟩ := comp_sandwich h1 h2 v
  have e : ∀ M : LMod a b v, scale (emb v (r : Fc)) M = M := fun M => by
    rw [scale_congr_norm (d := 1) (ne_zero_of_notMem hv)
      (by rw [norm_int_eq_one hv, norm_one]), scale_one]
  rw [e] at k1 k2; exact le_antisymm k2 k1

/-- Almost all completions of a lattice are standard. -/
theorem IsLat.finite_comp_ne {L : GMod a b} (hL : IsLat L) :
    {v : FP Fc | comp v L ≠ std (Ov v) (emb v a) (emb v b)}.Finite :=
  let ⟨_, hr, h1, h2⟩ := hL.sandwich'
  (finite_mem hr).subset fun _ hv => by_contra fun h => hv (comp_eq_std h1 h2 h)

theorem IsOrder.isOrder_comp {O : GMod a b} (hO : IsOrder O) (v : FP Fc) : IsOrder (comp v O) := by
  refine ⟨hO.toIsLat.isLat_comp v, by rw [← map_one (qemb v)]; exact mem_comp hO.one_mem,
    fun x y hx hy => ?_⟩
  have key : ∀ z ∈ O, qemb v z * y ∈ comp v O := fun z hz =>
    comp_induction (P := fun y => qemb v z * y ∈ comp v O) hy
      (fun w hw => by rw [← map_mul]; exact mem_comp (hO.mul_mem hz hw))
      (by rw [mul_zero]; exact zero_mem _) (fun _ _ h h' => by rw [mul_add]; exact add_mem h h')
      fun c hc _ h => by rw [mul_smul_comm]; exact lsmul hc h
  exact comp_induction (P := fun x => x * y ∈ comp v O) hx key
    (by rw [zero_mul]; exact zero_mem _) (fun _ _ h h' => by rw [add_mul]; exact add_mem h h')
    fun c hc _ h => by rw [smul_mul_assoc]; exact lsmul hc h

/-! ### Density -/

/-- Elements of the completion are approximated by elements of the lattice. -/
theorem exists_approx {v : FP Fc} {L : GMod a b} {y : Dv a b v} (hy : y ∈ comp v L) {ε : ℝ}
    (hε : 0 < ε) : ∃ x ∈ L, Bd ε (qemb v x - y) := by
  refine comp_induction (P := fun y => ∃ x ∈ L, Bd ε (qemb v x - y)) hy
    (fun x hx => ⟨x, hx, by rw [sub_self]; exact bd_zero hε.le⟩)
    ⟨0, zero_mem _, by rw [map_zero, sub_self]; exact bd_zero hε.le⟩ ?_ ?_
  · rintro _ _ ⟨x, hx, h⟩ ⟨x', hx', h'⟩
    refine ⟨x + x', add_mem hx hx', ?_⟩
    rw [map_add, add_sub_add_comm]; exact h.add h'
  · rintro c hc y ⟨x, hx, h⟩
    obtain ⟨C, hC, hb⟩ := exists_bd (qemb v x)
    obtain ⟨r, hr⟩ := exists_int_near hc (div_pos hε (by linarith : 0 < C + 1))
    refine ⟨r • x, L.smul_mem r hx, ?_⟩
    rw [qemb_smul, show emb v r • qemb v x - c • y = (emb v r - c) • qemb v x + c • (qemb v x - y) by
      rw [sub_smul, smul_sub]; abel]
    refine ((hb.smul _).mono ?_).add ((h.smul c).mono (mul_le_of_le_one_left hε.le hc))
    rw [le_div_iff₀ (by linarith)] at hr
    nlinarith [norm_nonneg (emb v (r : Fc) - c)]

theorem exists_approx_mod {v : FP Fc} {L : GMod a b} {M : LMod a b v} (hM : IsLat M)
    {y : Dv a b v} (hy : y ∈ comp v L) : ∃ x ∈ L, qemb v x - y ∈ M :=
  let ⟨_, hC, h⟩ := hM.nbhd; let ⟨x, hx, hx'⟩ := exists_approx hy hC; ⟨x, hx, h _ hx'⟩

/-- Every element of `D_v` is approximated by an element of `D`. -/
theorem exists_qemb_near (v : FP Fc) (y : Dv a b v) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : Q Fc a b, Bd ε (qemb v x - y) := by
  choose f hf using fun i => exists_near v (coord y i) hε
  exact ⟨ofCoord f, fun i => by rw [coord_sub, coord_qmap, coord_ofCoord]; exact (hf i).le⟩

theorem exists_den_of_le_one {v : FP Fc} {c : Fc} (h : ‖emb v c‖ ≤ 1) :
    ∃ s : OInt Fc, s ∉ v.asIdeal ∧ InR (OInt Fc) ((s : Fc) * c) := by
  obtain ⟨n, d, e⟩ := v.exists_primeCompl_mul_eq_of_integer c ((norm_emb_le_iff v c).1 h)
  exact ⟨d, d.2, n, by rw [mul_comm]; exact e.symm⟩

theorem mem_locz_std {v : FP Fc} {x : Q Fc a b} (h : Bd 1 (qemb v x)) :
    x ∈ locz v (std (OInt Fc) a b) := by
  choose s hs hin using fun i => exists_den_of_le_one (v := v) (c := coord x i)
    (by simpa using h i)
  refine ⟨∏ i, s i, prod_mem (S := v.asIdeal.primeCompl) fun i _ => hs i, fun i => ?_⟩
  obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem s (Finset.mem_univ i)
  rw [gsmul, coord_smul, ht, mul_comm (s i), OInt.coe_eq_algebraMap, map_mul,
    mul_assoc]
  exact (inR_map t).mul (hin i)

theorem mem_locz_scale {v : FP Fc} {c : Fc} (hc : c ≠ 0) {L : GMod a b} {x : Q Fc a b} :
    x ∈ locz v (scale c L) ↔ c⁻¹ • x ∈ locz v L :=
  exists_congr fun s => and_congr_right fun _ => by rw [mem_scale_iff hc, gsmul, gsmul, smul_comm]

/-- The preimage of the completion is the localization. -/
theorem qemb_mem_comp {v : FP Fc} {L : GMod a b} (hL : IsLat L) {x : Q Fc a b} :
    qemb v x ∈ comp v L ↔ x ∈ locz v L := by
  constructor
  · intro hx
    obtain ⟨r, hr, h1, -⟩ := hL.sandwich'
    have hr' : (r : Fc) ≠ 0 := int_ne_zero hr
    obtain ⟨z, hz, hd⟩ := exists_approx_mod ((isLat_std.scaled hr').isLat_comp v) hx
    rw [comp_scale, comp_std, mem_scale_iff (emb_int_ne_zero v hr), ← map_sub, ← map_inv₀,
      ← qmap_smul, mem_std_ov] at hd
    have := (mem_locz_scale hr').2 (mem_locz_std hd)
    have := sub_mem (le_locz v L hz) (locz_mono v h1 this)
    rwa [sub_sub_cancel] at this
  · rintro ⟨s, hs, hsx⟩
    have := mem_comp (v := v) hsx
    rw [qemb_smul] at this
    have hs0 := ne_zero_of_notMem hs
    have := lsmul (c := (emb v (s : Fc))⁻¹) (by rw [norm_inv, norm_int_eq_one hs, inv_one]) this
    rwa [inv_smul_smul₀ hs0] at this

end KernelCore.Algebra

end
