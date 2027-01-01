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

public import FunctionFieldKernel.ClassField.Loc
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Inertia
public import Mathlib.FieldTheory.Finite.GaloisField

/-! Embeddings in completions and local norms at unramified places. -/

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
attribute [local instance] algC

/-! ### Embeddings in the completion -/

/-- The place induced by an embedding into the completion. -/
def embPl {v : Pl F K} (ρ : L →ₐ[K] v.Completion) : Pl F L where
  valuation := (cp v).valuation.comap ρ.toRingHom
  valuation_surjective γ := by
    obtain ⟨x, hx⟩ := v.valuation_surjective γ
    refine ⟨algebraMap K L x, ?_⟩
    change Valued.v (ρ (algebraMap K L x)) = γ
    rw [ρ.commutes, algC_apply, v.valuation_completionEmbedding, hx]
  isTrivialOn := ⟨fun c hc => by
    change (cp v).valuation (ρ (algebraMap F L c)) = 1
    rw [IsScalarTower.algebraMap_apply F K L, ρ.commutes, algC_apply, AlgHom.commutes]
    exact (cp v).isTrivialOn.eq_one c hc⟩

theorem deep_embPl {v : Pl F K} (ρ : L →ₐ[K] v.Completion) {a : ℤ} {x : L} :
    Deep (embPl ρ) a x ↔ Deep (cp v) a (ρ x) := Iff.rfl

theorem dn_embPl {v : Pl F K} (ρ : L →ₐ[K] v.Completion) : dn K (embPl ρ) = v :=
  (TauCeti.Place.restrict_eq_iff_integers_le F K _ _).2 fun x hx => by
    rw [← deep_int, deep_embPl, ρ.commutes, deep_C, deep_int]; exact hx

theorem embPl_inj {v : Pl F K} :
    Function.Injective (embPl (F := F) (L := L) (v := v)) := by
  intro ρ σ h
  ext y
  by_contra hne
  set b := (cp v).ord (ρ y - σ y) + 1
  obtain ⟨a, ha⟩ := exists_near v (ρ y) b
  have h1 : Deep (embPl ρ) b (y - algebraMap K L a) := by
    rw [deep_embPl, map_sub, ρ.commutes]; exact ha
  rw [h, deep_embPl, map_sub, σ.commutes] at h1
  exact not_deep_succ (sub_ne_zero.2 hne) (by simpa using ha.sub h1)

/-- A place of local degree one gives an embedding into the completion. -/
theorem exists_emb {v : Pl F K} {w : Pl F L} (hw : dn K w = v) (he : ram K w = 1)
    (hf : ine K w = 1) : ∃ ρ : L →ₐ[K] v.Completion, embPl ρ = w := by
  subst hw
  unfold ram at he; unfold ine at hf
  let := (dn K w).completionExtensionAlgebra w rfl
  have hb : Function.Bijective ((dn K w).completionExtension w rfl) := by
    have := Algebra.finrank_eq_one_iff_bijective_algebraMap.1
      (((dn K w).finrank_completion w rfl).trans (by rw [he, hf]))
    rwa [(dn K w).algebraMap_completionExtensionAlgebra w rfl] at this
  let E := RingEquiv.ofBijective _ hb
  have hE : ∀ x, E x = (dn K w).completionExtension w rfl x := fun _ => rfl
  let ρ : L →ₐ[K] (dn K w).Completion :=
    { E.symm.toRingHom.comp w.completionEmbedding.toRingHom with
      commutes' := fun x => E.symm_apply_eq.2
        ((dn K w).completionExtension_completionEmbedding w rfl x).symm }
  refine ⟨ρ, TauCeti.Place.ext (Valuation.ext fun x => ?_)⟩
  change Valued.v (E.symm (w.completionEmbedding x)) = w.valuation x
  have := (dn K w).valuation_completionExtension w rfl (E.symm (w.completionEmbedding x))
  rw [← hE, E.apply_symm_apply, w.valuation_completionEmbedding, he, pow_one] at this
  exact this.symm

theorem exists_emb_iff [Algebra.IsSeparable K L] (v : Pl F K) :
    Nat.card (L →ₐ[K] v.Completion) = Module.finrank K L ↔ Split L v := by
  classical
  rw [split_iff_card]
  constructor
  · intro h
    refine le_antisymm (card_fib_le v) ?_
    rw [← h, ← Nat.card_eq_finsetCard]
    exact Nat.card_le_card_of_injective (fun ρ => ⟨embPl ρ, mem_fib.2 (dn_embPl ρ)⟩)
      fun ρ σ e => embPl_inj (congrArg Subtype.val e)
  · intro h
    have hs : Split L v := split_iff_card.2 h
    rw [← h, ← Nat.card_eq_finsetCard]
    refine Nat.card_congr (Equiv.ofBijective (fun ρ => ⟨embPl ρ, mem_fib.2 (dn_embPl ρ)⟩)
      ⟨fun ρ σ e => embPl_inj (congrArg Subtype.val e), fun w => ?_⟩)
    have hw := mem_fib.1 w.2
    obtain ⟨ρ, hρ⟩ := exists_emb hw (ram_of_split hs hw) (ine_of_split hs hw)
    exact ⟨ρ, Subtype.ext hρ⟩

/-! ### Residues -/

open Classical in
/-- The residue of `x` at `v`. -/
def res (v : Pl F K) (x : K) : v.ResidueField :=
  if h : x ∈ v.integers then IsLocalRing.residue _ ⟨x, h⟩ else 0

theorem res_coe {v : Pl F K} (x : v.integers) : res v x = IsLocalRing.residue _ x := dif_pos x.2

theorem res_eq {v : Pl F K} {x : K} (hx : Deep v 0 x) :
    res v x = IsLocalRing.residue v.integers ⟨x, deep_int.1 hx⟩ := dif_pos _

theorem res_eq_iff {v : Pl F K} {x y : K} (hx : Deep v 0 x) (hy : Deep v 0 y) :
    res v x = res v y ↔ Deep v 1 (x - y) := by
  rw [res_eq hx, res_eq hy]
  exact v.residue_eq_iff_sub_mem_filtration_one.trans deep_iff_mem.symm

theorem res_mul {v : Pl F K} {x y : K} (hx : Deep v 0 x) (hy : Deep v 0 y) :
    res v (x * y) = res v x * res v y :=
by rw [res_eq hx, res_eq hy, ← map_mul, ← res_coe]; rfl

theorem res_one (v : Pl F K) : res v 1 = 1 := (res_coe (1 : v.integers)).trans (map_one _)

theorem deep_one' (v : Pl F K) : Deep v 0 1 := deep_zero_iff.2 (by simp)

theorem res_prod {v : Pl F K} {ι : Type} (s : Finset ι) (f : ι → K)
    (h : ∀ i ∈ s, Deep v 0 (f i)) :
    Deep v 0 (∏ i ∈ s, f i) ∧ res v (∏ i ∈ s, f i) = ∏ i ∈ s, res v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [res_one] using deep_one' v
  | insert i s hi ih =>
    obtain ⟨h1, h2⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    have h3 := h i (Finset.mem_insert_self _ _)
    rw [Finset.prod_insert hi, Finset.prod_insert hi, res_mul h3 h1, h2]
    exact ⟨by simpa using h3.mul h1, rfl⟩

theorem exists_res (v : Pl F K) (c : v.ResidueField) : ∃ x : K, Deep v 0 x ∧ res v x = c := by
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective c
  exact ⟨x, deep_int.2 x.2, res_coe x⟩

theorem res_ne_zero {v : Pl F K} {x : K} (hx : Deep v 0 x) : res v x ≠ 0 ↔ ¬ Deep v 1 x := by
  rw [res_eq hx, Ne, v.residue_eq_zero_iff_valuation_lt_one, deep_one_iff]

theorem ord_zero_of_res {v : Pl F K} {x : K} (hx : Deep v 0 x) (h : res v x ≠ 0) :
    x ≠ 0 ∧ v.ord x = 0 := by
  rw [res_ne_zero hx] at h
  have h0 : x ≠ 0 := by rintro rfl; exact h deep_zero
  rw [deep_iff h0] at h hx
  exact ⟨h0, by omega⟩

theorem res_alg (w : Pl F L) {x : K} (hx : Deep (dn K w) 0 x) :
    res w (algebraMap K L x) = algebraMap (dn K w).ResidueField w.ResidueField (res (dn K w) x) := by
  rw [res_eq hx, IsLocalRing.ResidueField.algebraMap_residue, ← res_coe]; rfl

theorem finite_not_int [FF F K] {ι : Type} [Finite ι] (f : ι → K) :
    {v : Pl F K | ¬ ∀ i, Deep v 0 (f i)}.Finite :=
  (Set.finite_iUnion fun i => TauCeti.Place.finite_setOf_ord_neg ff (f i)).subset fun v hv => by
    simp only [Set.mem_setOf_eq, not_forall, Set.mem_iUnion] at hv ⊢
    obtain ⟨i, hi⟩ := hv
    exact ⟨i, not_le.1 fun h => hi (deep_of_le_ord h)⟩

variable (K L) in
/-- Outside a finite set the units congruent to `1` are local norms. -/
theorem finite_not_cC_le [FF F K] [Algebra.IsSeparable K L] :
    {v : Pl F K | ¬ cC v 1 ≤ lnrm L v}.Finite := by
  obtain ⟨θ, hθ⟩ := exists_trace_one K L
  refine (finite_not_int fun p : Fin _ × Fin _ =>
    Algebra.leftMulMatrix (bas K L) θ p.1 p.2).subset fun v hv h => hv ?_
  exact cC_le_lnrm (npoly_int fun i j => h (i, j)) (d := 0) (by rw [hθ]; exact one_ne_zero)
    (by rw [hθ]; simp)

variable [FF F K] [FF F L] [IsGalois K L]

theorem ine_dvd_nrm (w : Pl F L) (y : Lˣ) : (ine K w : ℤ) ∣ (dn K w).ord (nrm K L y) := by
  rw [ord_nrm]
  exact Finset.dvd_sum fun w' hw' => by rw [ine_eq (mem_fib.1 hw')]; exact dvd_mul_right _ _

theorem ine_dvd_lnrm (w : Pl F L) {x : (dn K w).Completionˣ} (hx : x ∈ lnrm L (dn K w)) :
    (ine K w : ℤ) ∣ (cp (dn K w)).ord x := by
  obtain ⟨y, hy⟩ := exists_nrm_near hx 1
  have := ord_of_mem_cong hy (Finset.mem_singleton_self _)
  rw [Units.val_div_eq_div_val, (cp _).ord_div x.ne_zero (Units.ne_zero _), ord_toC,
    sub_eq_zero] at this
  rw [this]; exact ine_dvd_nrm w y

variable (K) in
/-- The decomposition group. -/
abbrev dec (w : Pl F L) : Subgroup Gal(L/K) := w.integers.decompositionSubgroup K

theorem mem_dec {w : Pl F L} {σ : Gal(L/K)} : σ ∈ dec K w ↔ σ • w = w := by
  rw [dec, ← TauCeti.Place.stabilizer_eq_decompositionSubgroup, MulAction.mem_stabilizer_iff]

theorem deep_dec {w : Pl F L} (g : dec K w) {a : ℤ} {x : L} :
    Deep w a ((g : Gal(L/K)) x) ↔ Deep w a x := by
  rw [deep_gal, inv_smul_eq_iff.2 (mem_dec.1 g.2).symm]

theorem res_dec {w : Pl F L} (g : dec K w) {x : L} (hx : Deep w 0 x) :
    res w ((g : Gal(L/K)) x) = TauCeti.Place.residueAut K w g (res w x) := by
  rw [res_eq hx, TauCeti.Place.residueAut_residue, ← res_coe]; rfl

variable [Finite F]

theorem finite_res (v : Pl F K) : Finite v.ResidueField :=
  have := v.finiteDimensional_residueField ff
  Module.finite_of_finite F

/-- At an unramified place every unit is a norm modulo the maximal ideal. -/
theorem exists_nrm_mod (w : Pl F L) (he : ram K w = 1) (a : Kˣ) (ha : (dn K w).ord a = 0) :
    ∃ y : Lˣ, a / nrm K L y ∈ cong {dn K w} 1 := by
  classical
  unfold ram at he
  have := finite_res w
  have := finite_res (dn K w)
  have hbij : Function.Bijective (TauCeti.Place.residueAut K w) := by
    refine (Nat.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
    · rw [← MonoidHom.ker_eq_bot_iff, TauCeti.Place.ker_residueAut, ← Subgroup.card_eq_one,
        TauCeti.Place.card_inertiaSubgroup, he]
    · rw [TauCeti.Place.card_decompositionSubgroup, TauCeti.Place.card_residueFieldAut, he,
        one_mul]
  have ha0 : Deep (dn K w) 0 a := deep_of_le_ord ha.ge
  have ha1 : res (dn K w) a ≠ 0 := (res_ne_zero ha0).2 (by rw [deep_iff a.ne_zero]; omega)
  obtain ⟨c, hc⟩ := FiniteField.norm_surjective (dn K w).ResidueField w.ResidueField
    (res (dn K w) a)
  have hc0 : c ≠ 0 := by rintro rfl; exact ha1 (by simpa using hc.symm)
  obtain ⟨z, hz, rfl⟩ := exists_res w c
  obtain ⟨hz0, hzo⟩ := ord_zero_of_res hz hc0
  obtain ⟨y, hy⟩ := exists_approx (fib L (dn K w)) 1 fun w' =>
    if w' = w then Units.mk0 z hz0 else 1
  have hyw : ∀ w' ∈ fib L (dn K w), Deep w' 1 ((y : L) - if w' = w then z else 1) := fun w' hw' => by
    have h1 := hy w' hw' w' (Finset.mem_singleton_self _)
    by_cases h : w' = w
    · subst h
      simp only [if_true, Units.val_div_eq_div_val, Units.val_mk0] at h1 ⊢
      have := h1.mul hz
      rw [sub_mul, div_mul_cancel₀ _ hz0, one_mul] at this
      simpa using this
    · simpa [h] using h1
  have hy0 : ∀ w' ∈ fib L (dn K w), Deep w' 0 y := fun w' hw' => by
    have h1 : Deep w' 0 (if w' = w then z else 1) := by
      split_ifs with h
      · exact h ▸ hz
      · exact deep_one' w'
    simpa using ((hyw w' hw').mono zero_le_one).add h1
  have hmem : ∀ σ : Gal(L/K), σ⁻¹ • w ∈ fib L (dn K w) := fun σ => mem_fib.2 (dn_smul _ _)
  have hint : ∀ σ : Gal(L/K), Deep w 0 (σ y) := fun σ => deep_gal.2 (hy0 _ (hmem σ))
  obtain ⟨hN0, hN⟩ := res_prod Finset.univ (fun σ : Gal(L/K) => σ y) fun σ _ => hint σ
  rw [← Algebra.norm_eq_prod_automorphisms K] at hN0 hN
  have hprod : ∏ σ : Gal(L/K), res w (σ y) = res w (algebraMap K L a) := by
    rw [res_alg w ha0, ← hc, Algebra.norm_eq_prod_automorphisms,
      ← (Equiv.ofBijective _ hbij).prod_comp,
      ← Finset.prod_subset (Finset.subset_univ ((dec K w : Set Gal(L/K)).toFinset)),
      Finset.prod_subtype (p := (· ∈ dec K w)) _ (fun σ => Set.mem_toFinset)]
    · refine Finset.prod_congr rfl fun g _ => ?_
      rw [res_dec g (hy0 w (self_mem_fib w)), (res_eq_iff (hy0 w (self_mem_fib w)) hz).2
        (by simpa using hyw w (self_mem_fib w))]
      rfl
    · intro σ _ hσ
      have hne : σ⁻¹ • w ≠ w := fun h => hσ (Set.mem_toFinset.2 (mem_dec.2 (inv_smul_eq_iff.1 h).symm))
      rw [← res_one w, res_eq_iff (hint σ) (deep_one' w), ← map_one σ, ← map_sub, deep_gal]
      simpa [hne] using hyw _ (hmem σ)
  have hdeep := (res_eq_iff (deep_alg0.2 ha0) hN0).1 (hN.trans hprod).symm
  rw [← map_sub] at hdeep
  have hd : Deep (dn K w) 1 ((a : K) - Algebra.norm K (y : L)) :=
    deep_alg.1 (by rwa [ram, he, Nat.cast_one, one_mul])
  obtain ⟨-, ho⟩ := ord_eq_of_deep_sub (x := Algebra.norm K (y : L)) a.ne_zero
    (by rw [ha]; simpa using hd.neg)
  refine ⟨y, div_mem_cong fun v hv => ?_⟩
  rw [Finset.mem_singleton.1 hv, coe_nrm, ho, ha]
  simpa using hd

/-- At a good unramified place the local norms are the elements of order divisible by `f`. -/
theorem mem_lnrm_of_dvd (w : Pl F L) (he : ram K w = 1) (hc : cC (dn K w) 1 ≤ lnrm L (dn K w))
    {x : (dn K w).Completionˣ} (hx : (ine K w : ℤ) ∣ (cp (dn K w)).ord x) :
    x ∈ lnrm L (dn K w) := by
  classical
  obtain ⟨m, hm⟩ := hx
  obtain ⟨y, hy⟩ := exists_ord_eq (fib L (dn K w)) fun w' => if w' = w then m else 0
  have hoy : (dn K w).ord (nrm K L y) = (cp (dn K w)).ord x := by
    rw [ord_nrm, hm, Finset.sum_eq_single_of_mem w (self_mem_fib w)]
    · simp [hy w (self_mem_fib w)]
    · intro w' hw' hne; simp [hy w' hw', hne]
  set x' := x / toC (dn K w) (nrm K L y) with hx'
  obtain ⟨a, ha⟩ := exists_near_mul (dn K w) x' 1
  have hoa : (dn K w).ord a = 0 := by
    have := ord_of_mem_cong ha (Finset.mem_singleton_self _)
    rw [Units.val_div_eq_div_val, (cp _).ord_div x'.ne_zero (Units.ne_zero _), ord_toC, hx',
      Units.val_div_eq_div_val, (cp _).ord_div x.ne_zero (Units.ne_zero _), ord_toC, hoy] at this
    omega
  obtain ⟨z, hz⟩ := exists_nrm_mod w he a hoa
  have h1 := mul_mem ha (toC_mem_cC.2 hz)
  rw [map_div, div_mul_div_cancel] at h1
  have h2 := mul_mem (mul_mem (hc h1) (nrm_mem_lnrm _ z)) (nrm_mem_lnrm _ y)
  rwa [div_mul_cancel, hx', div_mul_cancel] at h2

variable (L) in
/-- The residue degree at `v`. -/
def fv (v : Pl F K) : ℕ := ine K (abv L v)

theorem fv_dn (w : Pl F L) : fv L (dn K w) = ine K w := ine_eq (dn_abv _)

theorem fv_dvd_nrm (v : Pl F K) (y : Lˣ) : (fv L v : ℤ) ∣ v.ord (nrm K L y) := by
  have := ine_dvd_nrm (K := K) (abv L v) y
  rwa [dn_abv] at this

theorem fv_dvd_lnrm {v : Pl F K} {x : v.Completionˣ} (hx : x ∈ lnrm L v) :
    (fv L v : ℤ) ∣ (cp v).ord x := by
  obtain ⟨y, hy⟩ := exists_nrm_near hx 1
  have := ord_of_mem_cong hy (Finset.mem_singleton_self _)
  rw [Units.val_div_eq_div_val, (cp _).ord_div x.ne_zero (Units.ne_zero _), ord_toC,
    sub_eq_zero] at this
  rw [this]; exact fv_dvd_nrm v y

theorem mem_lnrm_iff {v : Pl F K} (hr : v ∉ rams K L) (hc : cC v 1 ≤ lnrm L v)
    (x : v.Completionˣ) : x ∈ lnrm L v ↔ (fv L v : ℤ) ∣ (cp v).ord x := by
  refine ⟨fv_dvd_lnrm, ?_⟩
  have key : ∀ w : Pl F L, dn K w = v → (ine K w : ℤ) ∣ (cp v).ord x → x ∈ lnrm L v := by
    rintro w rfl
    exact mem_lnrm_of_dvd w (ram_eq_one hr) hc
  exact key _ (dn_abv v)

end

end ClassField
