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

public import FunctionFieldKernel.ClassField.Cyc
public import FunctionFieldKernel.ClassField.Dens

/-! The norm index and Hasse's norm theorem for cyclic extensions, in terms of S-ideles. -/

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

variable {F K L : Type} [Field F] [Field K] [Field L] [Algebra F K] [Algebra F L] [Algebra K L]
  [IsScalarTower F K L] [FiniteDimensional K L]

/-- Descent of a subgroup along a surjection. -/
theorem exists_hom_of_surj {G D : Type} [CommGroup G] [AddCommGroup D] (f : G →* Multiplicative D)
    (hf : Function.Surjective f) (N : Subgroup G) (hN : (N ⊔ f.ker).index ≠ 0) :
    ∃ (Q : Type) (_ : CommGroup Q) (_ : Finite Q) (φ : D →+ Additive Q),
      Function.Surjective φ ∧ Nat.card Q = (N ⊔ f.ker).index ∧
      ∀ x, φ (Multiplicative.toAdd (f x)) = 0 ↔ x ∈ N ⊔ f.ker := by
  let R := N.map f
  have hR : R.index = (N ⊔ f.ker).index := by
    rw [Subgroup.index_map, MonoidHom.range_eq_top.2 hf, Subgroup.index_top, mul_one]
  have : Finite (Multiplicative D ⧸ R) := Nat.finite_of_card_ne_zero (show R.index ≠ 0 from hR ▸ hN)
  refine ⟨Multiplicative D ⧸ R, inferInstance, inferInstance,
    MonoidHom.toAdditiveRight (QuotientGroup.mk' R), fun q => ⟨Multiplicative.toAdd q.out, q.out_eq⟩, hR, fun x => ?_⟩
  change (QuotientGroup.mk (f x) : Multiplicative D ⧸ R) = 1 ↔ _
  rw [QuotientGroup.eq_one_iff, ← Subgroup.mem_comap, Subgroup.comap_map_eq]

theorem index_eq_relIndex_comap {G M : Type} [CommGroup G] [CommGroup M] (ι : G →* M)
    (H A D : Subgroup M) (hA : A ≤ H) (hD : ∀ z, ι z ∈ D) (hsurj : ∀ x ∈ D, ∃ z, x / ι z ∈ A) :
    (H.comap ι).index = H.relIndex D := by
  rw [Subgroup.index_comap, ← Subgroup.relIndex_sup_left ι.range H,
    ← Subgroup.relIndex_sup_left D H]
  have h1 : ι.range ≤ D := by rintro _ ⟨z, rfl⟩; exact hD z
  congr 1
  refine le_antisymm (sup_le_sup_left h1 _) (sup_le le_sup_left fun x hx => ?_)
  obtain ⟨z, hz⟩ := hsurj x hx
  rw [← div_mul_cancel x (ι z)]
  exact Subgroup.mul_mem_sup (hA hz) ⟨z, rfl⟩

theorem comap_map_sup {G M : Type} [CommGroup G] [CommGroup M] (ι : G →* M) (N : Subgroup G)
    (A : Subgroup M) : (N.map ι ⊔ A).comap ι = N ⊔ A.comap ι := by
  refine le_antisymm (fun z hz => ?_) (sup_le (fun x hx => Subgroup.mem_sup_left ⟨x, hx, rfl⟩)
    (Subgroup.comap_mono le_sup_right))
  obtain ⟨_, ⟨x, hx, rfl⟩, a, ha, e⟩ := Subgroup.mem_sup.1 hz
  rw [← mul_div_cancel x z]
  refine Subgroup.mul_mem_sup hx ?_
  rw [Subgroup.mem_comap, map_div, ← e, mul_div_cancel_left]; exact ha

theorem comap_core {G M : Type} [CommGroup G] [CommGroup M] (ι : G →* M) (Nm : M →* G)
    (s : M →* M) (n : ℕ) (A U : Subgroup M) (hA : A ≤ A.comap s) (hU : ∀ x ∈ U, s x ∈ U)
    (hUA : U ⊓ A = ⊥) (hfix : ∀ z, s (ι z) = ι z) (hN : ∀ x, ι (Nm x) = normMap s n x)
    (hdesc : ∀ x, s x = x → x ∈ ι.range) :
    ((normMap s n).range ⊔ A ⊔ U).comap ι = (Nm.range ⊔ A.comap ι) ⊔ U.comap ι ∧
      ((normMap s n).range ⊔ A).comap ι = Nm.range ⊔ A.comap ι := by
  have hN' : (normMap s n).range = Nm.range.map ι := by
    rw [← MonoidHom.range_comp]; congr 1; exact MonoidHom.ext fun x => (hN x).symm
  rw [hN', comap_map_sup, sup_assoc, comap_map_sup, sup_assoc]
  refine ⟨?_, rfl⟩
  congr 1
  refine le_antisymm (fun z hz => ?_) (sup_le (Subgroup.comap_mono le_sup_left)
    (Subgroup.comap_mono le_sup_right))
  obtain ⟨a, ha, u, hu, e⟩ := Subgroup.mem_sup.1 hz
  have h1 : s u / u ∈ U ⊓ A := by
    refine Subgroup.mem_inf.2 ⟨div_mem (hU u hu) hu, ?_⟩
    have h2 := hfix z
    rw [← e, map_mul] at h2
    have : s u / u = a / s a := by
      rw [div_eq_div_iff_mul_eq_mul, mul_comm, h2]
    rw [this]; exact div_mem ha (hA ha)
  rw [hUA, Subgroup.mem_bot, div_eq_one] at h1
  obtain ⟨t, rfl⟩ := hdesc u h1
  rw [← div_mul_cancel z t]
  refine Subgroup.mul_mem_sup ?_ hu
  rw [Subgroup.mem_comap, map_div, ← e, mul_div_cancel_right]; exact ha

theorem cong_of_forall {T : Finset (Pl F K)} {e : ℕ} {x : Kˣ}
    (h : ∀ v ∈ T, x ∈ cong {v} e) : x ∈ cong T e := fun v hv => h v hv v (Finset.mem_singleton_self v)

theorem cong_single {T : Finset (Pl F K)} {e : ℕ} {x : Kˣ} {v : Pl F K} (hx : x ∈ cong T e)
    (hv : v ∈ T) : x ∈ cong {v} e := cong_anti (Finset.singleton_subset_iff.2 hv) le_rfl hx

theorem inc_mem_cong {S : Finset (Pl F K)} {e : ℕ} {x : Kˣ} (hx : x ∈ cong S e) :
    inc K L x ∈ cong (up L S) e := fun w hw => by
  rw [coe_inc, ← map_one (algebraMap K L), ← map_sub]
  exact deep_alg_of_le (hx _ (mem_up.1 hw))
    (le_mul_of_one_le_left (Int.natCast_nonneg _) (by exact_mod_cast ram_pos w))

variable [FF F K] [FF F L]

theorem ram_le (w : Pl F L) : ram K w ≤ Module.finrank K L := by
  rw [← sum_fib (L := L) (dn K w)]
  exact (Nat.le_mul_of_pos_right _ (ine_pos w)).trans
    (Finset.single_le_sum (f := fun w : Pl F L => ram K w * ine K w) (fun _ _ => Nat.zero_le _)
      (self_mem_fib w))

theorem mem_cong_of_inc {S : Finset (Pl F K)} {d : ℕ} {x : Kˣ}
    (hx : inc K L x ∈ cong (up L S) (max d 1 * Module.finrank K L)) : x ∈ cong S d := fun v hv => by
  have h := hx (abv L v) (mem_up.2 (by rwa [dn_abv]))
  rw [coe_inc, ← map_one (algebraMap K L), ← map_sub] at h
  have h3 : ram K (abv L v) * max d 1 ≤ max (max d 1 * Module.finrank K L) 1 :=
    le_max_of_le_left (by rw [mul_comm]; exact Nat.mul_le_mul_left _ (ram_le _))
  have h2 := deep_alg.1 (h.mono (b := ram K (abv L v) * (max d 1 : ℕ)) (by exact_mod_cast h3))
  rwa [dn_abv] at h2

variable [Finite F] [IsGalois K L] [IsCyclic Gal(L/K)]

theorem nrm_mem_cong {S : Finset (Pl F K)} {d : ℕ} {x : Lˣ}
    (hx : x ∈ cong (up L S) (max d 1 * Module.finrank K L)) : nrm K L x ∈ cong S d := by
  refine mem_cong_of_inc (L := L) ?_
  rw [inc_nrm]
  exact prod_mem fun σ _ w hw => by
    rw [coe_gal, ← map_one σ, ← map_sub, deep_gal]
    exact hx _ ((smul_mem_up _).2 hw)

theorem mem_range_inc {σ : Gal(L/K)} (hσ : ∀ τ : Gal(L/K), τ ∈ Subgroup.zpowers σ) (x : Lˣ)
    (hx : gal σ x = x) : x ∈ (inc K L).range := by
  obtain ⟨z, hz⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) (x : L)).2 fun τ => by
    obtain ⟨i, rfl⟩ := exists_pow hσ τ
    rw [← coe_gal, ← gal_iter, Function.iterate_fixed hx]
  exact ⟨Units.mk0 z (by rintro rfl; exact x.ne_zero (by rw [← hz, map_zero])), Units.ext hz⟩

/-- The data produced by the two inequalities for a cyclic extension. -/
structure CycData (F K L : Type) [Field F] [Field K] [Field L] [Algebra F K] [Algebra F L]
    [Algebra K L] [IsScalarTower F K L] [FiniteDimensional K L] [FF F K] [FF F L]
    [Algebra.IsSeparable K L] (S₀ : Finset (Pl F K)) (d : ℕ) where
  S : Finset (Pl F K)
  sub : S₀ ⊆ S
  ram_sub : rams K L ⊆ S
  nonempty : S.Nonempty
  surj : Function.Surjective (outT F S)
  surjL : Function.Surjective (outT F (up L S))
  /-- Depth at which congruences are absorbed. -/
  e : ℕ
  N : Subgroup Kˣ
  nrm_le : (nrm K L).range ≤ N
  cong_le : cong S e ≤ N
  le : N ≤ (nrm K L).range ⊔ cong S d
  index : (N ⊔ (outT F S).ker).index = Module.finrank K L
  hasse : N ⊓ (outT F S).ker ≤ (nrm K L).range

theorem exists_cycData (S₀ : Finset (Pl F K)) (d : ℕ) : Nonempty (CycData F K L S₀ d) := by
  classical
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := Gal(L/K))
  obtain ⟨T₁, hT₁⟩ := exists_outT_surj (F := F) (K := K)
  obtain ⟨T₂, hT₂⟩ := exists_outT_surj (F := F) (K := L)
  obtain ⟨v₀⟩ := TauCeti.Place.nonempty (ff (F := F) (K := K))
  set S : Finset (Pl F K) := insert v₀ (S₀ ∪ rams K L ∪ T₁ ∪ T₂.image (dn K)) with hSdef
  have hS : S.Nonempty := ⟨v₀, Finset.mem_insert_self _ _⟩
  have h0 : S₀ ⊆ S := fun v hv => by simp [hSdef, hv]
  have hr : rams K L ⊆ S := fun v hv => by simp [hSdef, hv]
  have hK := hT₁ S fun v hv => by simp [hSdef, hv]
  have hL := hT₂ (up L S) fun w hw => mem_up.2 (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw)))
  obtain ⟨A, e, hA, hAd, heA, hdesc⟩ := exists_nbGroup σ hσ hS (max d 1)
  set U := (outT F (up L S)).ker with hUdef
  have hU := gal_mem_ker σ S
  have hAv : A ≤ (valT (up L S)).ker := by rw [ker_valT]; exact hAd.trans cong_le_unitsAt
  have hUA : U ⊓ A = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxU, hxA⟩
    have hw : abv L v₀ ∈ up L S := mem_up.2 (by rw [dn_abv]; exact Finset.mem_insert_self _ _)
    refine eq_one_of_const (fun w => ?_) ((hAd hxA _ hw).mono (by exact_mod_cast le_max_right _ 1))
    by_cases h : w ∈ up L S
    · exact ord_of_mem_cong (hAd hxA) h
    · exact mem_ker_outT.1 hxU w h
  have hτ : permT σ S ^ Module.finrank K L = 1 := by
    ext w
    have : ∀ i (w : up L S), ((permT σ S ^ i) w).1 = (σ ^ i)⁻¹ • w.1 := by
      intro i
      induction i with
      | zero => simp
      | succ i ih => intro w; rw [pow_succ, Equiv.Perm.mul_apply, ih, pow_succ', mul_inv_rev, mul_smul]; rfl
    rw [this, ← IsGalois.card_aut_eq_finrank, pow_card_eq_one']; simp
  have hw : HasPeriod (latAct σ S) (Module.finrank K L) := ⟨Module.finrank_pos, fun l => by
    have : ∀ i (w : up L S), (latAct σ S)^[i] l w = l ((permT σ S ^ i) w) := by
      intro i
      induction i with
      | zero => simp
      | succ i ih => intro w; rw [Function.iterate_succ_apply', pow_succ, Equiv.Perm.mul_apply, ← ih]; rfl
    funext w; rw [this, hτ]; rfl⟩
  have hw1 := (cardH_permutation (permT σ S) _ Module.finrank_pos hτ (latAct σ S) fun _ _ => rfl).1
  let c : Lat (up L S) := fun _ => Multiplicative.ofAdd 1
  have hc : 0 < Divisor.degree (latDiv c) := by
    rw [deg_latDiv]
    refine Finset.sum_pos (fun w _ => ?_) ⟨⟨abv L v₀, mem_up.2 (by rw [dn_abv]; exact Finset.mem_insert_self _ _)⟩, Finset.mem_univ _⟩
    have := w.1.one_le_degree_of_isFunctionField ff
    simp [c]; omega
  have hval : ∀ x, valT (up L S) (gal σ x) = latAct σ S (valT (up L S) x) := fun x =>
    funext fun w => congrArg Multiplicative.ofAdd (ord_gal σ w.1 x)
  obtain ⟨hfin, hmain⟩ := herbrand_core _ (gal σ) (hasPeriod_gal σ) A U hA hU hUA (latAct σ S) hw hw1
    (valT (up L S)) hval hAv (by rw [MonoidHom.range_eq_top.2 (valT_surj _)]; simp)
    (by rw [ker_valT]; exact fun h => relIndex_cong_ne_zero _ e (Subgroup.relIndex_eq_zero_of_le_left heA h))
    (unitLat c) (finite_ker_unitLat hc) (index_unitLat_ne_zero hc)
    (fun p => by
      change valT (up L S) (gal σ p.1) * c ^ Multiplicative.toAdd p.2 =
        latAct σ S (valT (up L S) p.1 * c ^ Multiplicative.toAdd p.2)
      rw [map_mul, map_zpow, hval]; rfl) (cardH1_sUnits hσ hr hK)
  obtain ⟨hc1, hc2⟩ := comap_core (inc K L) (nrm K L) (gal σ) _ A U hA hU hUA (gal_inc σ)
    (inc_nrm_eq hσ) (mem_range_inc hσ)
  have hker : U.comap (inc K L) = (outT F S).ker := Subgroup.ext fun _ => inc_mem_ker
  rw [hker] at hc1
  rw [← index_eq_relIndex_comap (inc K L) _ A _ (le_sup_right.trans le_sup_left)
    (fun z => by rw [Subgroup.mem_comap, diffMap_apply, gal_inc, div_self']; exact one_mem _)
    hdesc, hc1] at hfin hmain
  set N := (nrm K L).range ⊔ A.comap (inc K L) with hNdef
  have hNe : cong S e ≤ N := fun x hx => Subgroup.mem_sup_right (heA (inc_mem_cong hx))
  obtain ⟨Q, _, _, φ, hφ, hcard, hφk⟩ := exists_hom_of_surj (outT F S) hK N hfin
  have hle : Nat.card Q ≤ Module.finrank K L := by
    refine card_le_of_kills_deg1 (L := L) (e := e) hS φ hφ (fun x hx => (hφk x).2 (Subgroup.mem_sup_left (hNe hx)))
      fun w hw hf => ?_
    obtain ⟨y, hy⟩ := hL (Multiplicative.ofAdd (drop (up L S) (Finsupp.single w 1)))
    have hy' := drop_eq_iff.1 (congrArg Multiplicative.toAdd hy)
    have : drop S (Finsupp.single (dn K w) 1) = drop S (pdiv F (nrm K L y)) := by
      rw [drop_eq_iff, ← dnorm_pdiv]
      intro v hv
      have : dnorm K L (pdiv F y) v = dnorm K L (Finsupp.single w (1 : ℤ)) v := by
        rw [dnorm_apply, dnorm_apply]
        refine Finset.sum_congr rfl fun w' hw' => ?_
        rw [hy' w' (by rwa [mem_up, mem_fib.1 hw'])]
      rw [this, dnorm_single, hf]; simp
    rw [ext, this]
    exact (hφk _).2 (Subgroup.mem_sup_left (Subgroup.mem_sup_left ⟨y, rfl⟩))
  obtain ⟨hidx, hhas⟩ := hmain (hcard ▸ hle)
  refine ⟨⟨S, h0, hr, hS, hK, hL, e, N, le_sup_left, hNe,
    sup_le_sup_left (fun x hx => mem_cong_of_inc (hAd hx)) _, hidx, ?_⟩⟩
  rintro z ⟨hz, hzU⟩
  rw [← hc2] at hz
  obtain ⟨y, hy⟩ := hhas _ (inc_mem_ker.2 hzU) hz
  exact ⟨y, inc_inj (L := L) ((inc_nrm_eq hσ y).trans hy)⟩

/-- An element that is approximately a norm at each place of `S` lies in `N`. -/
theorem CycData.mem_of_approx {S₀ : Finset (Pl F K)} {d : ℕ} (C : CycData F K L S₀ d) (a : Kˣ)
    (h : ∀ v ∈ C.S, ∃ y : Lˣ, a / nrm K L y ∈ cong {v} C.e) : a ∈ C.N := by
  classical
  choose! y hy using h
  set E := max C.e 1 * Module.finrank K L
  obtain ⟨x, hx⟩ := exists_approx (up L C.S) E fun w => y (dn K w)
  have : a / nrm K L x ∈ cong C.S C.e := cong_of_forall fun v hv => by
    have h1 : nrm K L (x / y v) ∈ cong {v} C.e := nrm_mem_cong fun w hw => by
      have e : dn K w = v := Finset.mem_singleton.1 (mem_up.1 hw)
      have := hx w (mem_up.2 (e ▸ hv))
      simp only [e] at this
      exact this w (Finset.mem_singleton_self w)
    have := div_mem (hy v hv) h1
    rwa [map_div, div_div_div_cancel_right] at this
  rw [← mul_div_cancel (nrm K L x) a]
  exact mul_mem (C.nrm_le ⟨x, rfl⟩) (C.cong_le this)

/-- Hasse's norm theorem in approximate form. -/
theorem hasse_approx (a : Kˣ)
    (h : ∀ (v : Pl F K) (e : ℕ), ∃ y : Lˣ, a / nrm K L y ∈ cong {v} e) : a ∈ (nrm K L).range :=
  (exists_cycData (L := L) (pdiv F a).support 0).elim fun C =>
    C.hasse ⟨C.mem_of_approx a fun v _ => h v _, mem_ker_outT.2 fun v hv => by
      rw [← pdiv_apply]; exact Finsupp.notMem_support_iff.1 fun h => hv (C.sub h)⟩

end

end ClassField
