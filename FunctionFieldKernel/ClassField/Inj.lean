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

public import FunctionFieldKernel.ClassField.KumBi

/-! Local reciprocity injects into global reciprocity for Kummer extensions. -/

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

section
variable {F K L : Type} [Field F] [Field K] [Field L] [Algebra F K] [Algebra F L] [Algebra K L]
  [IsScalarTower F K L] [FiniteDimensional K L] [FF F K] [FF F L] [Finite F] [IsGalois K L]
  [IsCyclic Gal(L/K)]
attribute [local instance] algC

theorem lnrm_of_root {l : ℕ} (hll : l = Module.finrank K L) (hl : 0 < l) (hl0 : (l : K) ≠ 0)
    {v : Pl F K} {a : Kˣ} (ha : v.ord a = 0) {r : K} (hr : Deep v 0 r)
    (h : Deep v 1 (r ^ l - a)) : toC v a ∈ lnrm L v := by
  obtain ⟨s, hs, -⟩ := exists_root_C v hl hl0 a ha hr h
  subst hll
  exact hs ▸ pow_mem_lnrm v s

theorem cC_le_lnrm_kum {l : ℕ} (hll : l = Module.finrank K L) (hl : 0 < l) (hl0 : (l : K) ≠ 0)
    (v : Pl F K) : cC v 1 ≤ lnrm L v := fun x hx => by
  obtain ⟨e, he⟩ := exists_cC_le_lnrm L v
  obtain ⟨a, ha⟩ := exists_near_mul v x e
  have h0 : x / toC v a ∈ cC v 1 :=
    mem_cC.2 ((mem_cC.1 ha).mono (by exact_mod_cast le_max_right e 1))
  have h1 : toC v a ∈ cC v 1 := by simpa using div_mem hx h0
  have h2 : Deep v 1 ((a : K) - 1) := by simpa using cong_one.1 (toC_mem_cC.1 h1)
  have h3 : toC v a ∈ lnrm L v := lnrm_of_root hll hl hl0 (ord_eq_zero_of_deep h2 le_rfl)
    (deep_one' v) (by rw [one_pow]; exact h2.symm')
  simpa using mul_mem (he ha) h3

/-- Modify `a` by a norm so that it is deep at the other ramified places and keeps its order
at `v`. -/
theorem exists_triv' (v : Pl F K) (a : Kˣ) (h : ∀ w, w ≠ v → toC w a ∈ lnrm L w) :
    ∃ y : Lˣ, v.ord (nrm K L y) = 0 ∧ ∀ w, w ≠ v → Triv L (fun _ => 1) w (a / nrm K L y) := by
  classical
  choose! y hy using fun w hw => exists_nrm_near (h w hw) 1
  obtain ⟨x, hx⟩ := exists_approx (up L (insert v (rams K L))) (max 1 1 * Module.finrank K L)
    fun w => if dn K w = v then 1 else y (dn K w)
  have key : ∀ w ∈ insert v (rams K L),
      nrm K L (x / if w = v then 1 else y w) ∈ cong {w} 1 := fun w hw =>
    nrm_mem_cong fun u hu => by
      have e : dn K u = w := Finset.mem_singleton.1 (mem_up.1 hu)
      have := hx u (mem_up.2 (e ▸ hw))
      simp only [e] at this
      exact this u (Finset.mem_singleton_self u)
  refine ⟨x, ?_, fun w hw => ⟨fun hr => ?_, fun _ => ?_⟩⟩
  · have := key v (Finset.mem_insert_self _ _)
    rw [if_pos rfl, div_one] at this
    exact ord_of_mem_cong this (Finset.mem_singleton_self _)
  · have h1 := key w (Finset.mem_insert_of_mem hr)
    rw [if_neg hw] at h1
    have h2 := hy w hw
    rw [← map_div, toC_mem_cC] at h2
    have := div_mem h2 h1
    rwa [map_div, div_div_div_cancel_right] at this
  · rw [ord_divU]
    have := fv_dvd_lnrm (h w hw)
    rw [ord_toC] at this
    exact dvd_sub this (fv_dvd_nrm w x)

variable (hl : (Module.finrank K L).Prime) {ζ : Kˣ}
  (hζ : IsPrimitiveRoot (ζ : K) (Module.finrank K L)) {g0 : Gal(L/K)} (hg0 : g0 ≠ 1)
  {θ : Lˣ} (hθ : gal g0 θ / θ = inc K L ζ)

include hl hg0 in
theorem inr_of_ram {w : Pl F L} (he : ram K w ≠ 1) : Inr w g0 := by
  obtain ⟨g, h1, hg⟩ := exists_inertia (K := K) w he
  obtain ⟨i, hi⟩ : ∃ i : ℕ, g ^ i = g0 := mem_powers_iff_mem_zpowers.2 (gen_of_ne hl h1 g0)
  exact hi ▸ Inr.pow hg i

include hl hζ hg0 hθ in
theorem not_dvd_ord {w : Pl F L} (he : ram K w ≠ 1) :
    ¬ (Module.finrank K L : ℤ) ∣ w.ord θ := by
  rintro ⟨k, hk⟩
  obtain ⟨e, he'⟩ := exists_ord_C (dn K w) k
  set u := θ / inc K L e with hu
  have h1 : ram K w = Module.finrank K L := ((Nat.dvd_prime hl).1 (ram_dvd w)).resolve_left he
  have huo : w.ord u = 0 := by rw [hu, ord_divU, ord_inc, he', h1, hk, sub_self]
  have hud : Deep w 0 u := deep_of_le_ord huo.ge
  have hζ' : IsPrimitiveRoot (algebraMap K L ζ) (Module.finrank K L) :=
    hζ.map_of_injective (algebraMap K L).injective
  have hgu : gal g0 u / u = inc K L ζ := by
    rw [hu, map_div, gal_inc, div_div_div_cancel_right, hθ]
  have hgu' : g0 u = algebraMap K L ζ * u := congrArg Units.val (div_eq_iff_eq_mul.1 hgu)
  have h2 := (inr_of_ram hl hg0 he).2 u hud
  rw [hgu', ← sub_one_mul] at h2
  have h3 : Deep w 1 (algebraMap K L ζ - 1) := by
    have := deep_div_one (x := algebraMap K L ζ * u) u.ne_zero huo (by rwa [sub_one_mul] at h2)
    rwa [mul_div_cancel_right₀ _ u.ne_zero] at this
  exact hζ'.ne_one hl.one_lt (eq_of_cst (cst_of_pow hl.pos hζ'.pow_eq_one) (one_mem _) h3)

section Comp
variable {M : Type} [Field M] [Algebra F M] [Algebra K M] [Algebra L M] [IsScalarTower F K M]
  [IsScalarTower F L M] [IsScalarTower K L M] [FiniteDimensional K M] [FiniteDimensional L M]
  [FF F M] [IsGalois K M] [IsGalois L M]

include hl hζ hg0 hθ in
theorem ram_comp (H : ByCst F K L M) (a : Kˣ) (v : Pl F K) (hv : v ∈ rams K L)
    (ha0 : v.ord a = 0) (ha : ∀ w, w ≠ v → Triv L (fun _ => 1) w a)
    (hNM : ∀ w : Pl F K, (w ∈ rams K L ∨ w.ord a ≠ 0) →
      Module.finrank K L * w.degree ∣ ncst F M) : toC v a ∈ lnrm L v := by
  have hram : ∀ W : Pl F M, dn K W ∈ rams K L ↔ ram K W ≠ 1 := fun W => by
    rw [H.ram_eq, ← dn_dn (L := L) W, mem_rams]
  obtain ⟨W₀, rfl⟩ : ∃ W : Pl F M, dn K W = v := ⟨_, dn_abv v⟩
  have hne₀ := (hram W₀).1 hv
  obtain ⟨g, h1, -, hg⟩ := exists_inertia (K := K) W₀ hne₀
  obtain ⟨B, hσ, hτ, hBl, hm, hact, hσc⟩ := exists_bi H hl hg0 ⟨g, h1, acts_of_inertia hg⟩
  obtain ⟨he₀, hσ₀⟩ := (B.ram_cases W₀).resolve_left hne₀
  obtain ⟨r, hr, hra⟩ := Bi.one_place_ram hσc (fun j => dvd_of_acts B.r_pos hm hact)
    (ζ := ζ) (hBl ▸ hζ) (θ := inc L M θ) (by
      rw [← inc_inc (L := L) ζ, ← hθ, map_div, ← hσ]
      congr 1
      exact Units.ext (rs_apply _ _).symm) a W₀ he₀ hσ₀ ha0
    (by
      rw [ord_inc, H.ram_eq_one, Nat.cast_one, one_mul, hBl]
      exact not_dvd_ord hl hζ hg0 hθ (H.ram_eq W₀ ▸ hne₀))
    (fun W hW => by
      refine Nat.dvd_of_mul_dvd_mul_left B.r_pos ?_
      rw [← hm, mul_left_comm B.r, ← B.deg_eq, hBl]
      exact hNM _ (hW.imp (hram W).2 id))
    (fun W hW hne => by simpa using cong_one.1 ((ha _ hne).1 ((hram W).2 hW)))
    (fun W he γ hγ => (frob_dvd H hl hg0 B hσ hτ hBl he hγ _).2
      ((ha _ fun h => (hram W).1 (by rw [h]; exact hv) he).2 fun h => (hram W).1 h he))
  exact lnrm_of_root hBl B.l_pos (hBl ▸ natCast_ne_zero_of_root hl.pos hζ) ha0 hr hra

end Comp

include hl hζ in
/-- An element that is a local norm at all places but one is a local norm there. -/
theorem lnrm_of_forall_ne (v : Pl F K) (a : Kˣ) (h : ∀ w, w ≠ v → toC w a ∈ lnrm L w) :
    toC v a ∈ lnrm L v := by
  classical
  have hl0 := natCast_ne_zero_of_root hl.pos hζ
  by_cases hv : v ∈ rams K L
  swap
  · exact (mem_lnrm_iff hv (cC_le_lnrm_kum rfl hl.pos hl0 v) _).2
      (by rw [ord_toC]; exact dvd_of_lnrm hl hv a h)
  obtain ⟨g0, hg0⟩ := exists_ne_one hl
  have hζl : ζ ^ Module.finrank K L = 1 :=
    Units.ext (by rw [Units.val_pow_eq_pow_val, hζ.pow_eq_one]; rfl)
  obtain ⟨θ, hθ⟩ : ∃ θ : Lˣ, gal g0 θ / θ = inc K L ζ :=
    exists_kummer g0.toRingEquiv hl.pos ((orderOf_toRingEquiv _).trans (orderOf_of_ne hl hg0)) _
      (gal_inc _ _) (by rw [← map_pow, hζl, map_one])
  obtain ⟨w, rfl⟩ : ∃ w : Pl F L, dn K w = v := ⟨_, dn_abv v⟩
  have he := (mem_rams w).1 hv
  have hπ : (dn K w).ord (nrm K L θ) = w.ord θ := by
    have h1 : ram K w = Module.finrank K L := ((Nat.dvd_prime hl).1 (ram_dvd w)).resolve_left he
    have h2 := ord_cn_inv w (gal g0) (fun x => ord_dec (inr_of_ram hl hg0 he).1 x)
      (Module.finrank K L) θ
    rw [← inc_nrm_cn (gen_of_ne hl hg0), ord_inc, h1] at h2
    exact mul_left_cancel₀ (by exact_mod_cast hl.ne_zero) h2
  obtain ⟨j, k, hk⟩ := exists_mult hl (hπ ▸ not_dvd_ord hl hζ hg0 hθ he) ((dn K w).ord a)
  obtain ⟨e, he'⟩ := exists_ord_C (dn K w) k
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : Lˣ, (dn K w).ord ((a / nrm K L y₀ : Kˣ) : K) = 0 :=
    ⟨θ ^ j * inc K L e, by
      rw [ord_divU, map_mul, map_pow, nrm_inc, ord_mulU, ord_powUA, ord_powUA, he']; linarith⟩
  obtain ⟨y, hy, htr⟩ := exists_triv' (dn K w) (a / nrm K L y₀) fun u hu => by
    rw [map_div]; exact div_mem (h u hu) (nrm_mem_lnrm u y₀)
  have hb0 : (dn K w).ord ((a / nrm K L y₀ / nrm K L y : Kˣ) : K) = 0 := by
    rw [ord_divU, hy₀, hy, sub_zero]
  generalize hb : a / nrm K L y₀ / nrm K L y = b at htr hb0
  set S := rams K L ∪ (pdiv F b).support
  have hN : 0 < Module.finrank K L * ∏ w ∈ S, w.degree :=
    Nat.mul_pos hl.pos (Finset.prod_pos fun w _ => deg_pos w)
  have hres : toC (dn K w) b ∈ lnrm L (dn K w) := by
    refine exists_comp F K L hN ?_
    intro M _ _ _ _ _ _ _ _ _ _ _ _ H hNM
    refine ram_comp hl hζ hg0 hθ H b _ hv hb0 htr
      fun w hw => dvd_trans ?_ hNM
    refine mul_dvd_mul_left _ (Finset.dvd_prod_of_mem (fun w : Pl F K => w.degree) ?_)
    exact Finset.mem_union.2 (hw.imp id fun h => Finsupp.mem_support_iff.2 (by rwa [pdiv_apply]))
  rw [← hb, map_div, map_div] at hres
  simpa using mul_mem (mul_mem hres (nrm_mem_lnrm _ y)) (nrm_mem_lnrm _ y₀)

include hl hζ in
theorem Idl.inj {J : Type} [CommGroup J] (I : Idl F K J) {v : Pl F K} {x : J}
    (hx : ∀ w, w ≠ v → I.ev w x = 1) (h : x ∈ I.grp L) : I.ev v x ∈ lnrm L v := by
  obtain ⟨a, ha, ha'⟩ := I.exists_of_single hx h
  simpa using mul_mem ha (lnrm_of_forall_ne hl hζ v a ha')

end

end

end ClassField
