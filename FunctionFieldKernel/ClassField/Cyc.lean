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

public import FunctionFieldKernel.ClassField.NBG
public import FunctionFieldKernel.ClassField.SUnit
public import FunctionFieldKernel.ClassField.Core
public import FunctionFieldKernel.ClassField.HerbPerm

/-! Hilbert 90 for S-units in a cyclic extension. -/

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
variable [FF F K] [FF F L] [Finite F] [IsGalois K L] [IsCyclic Gal(L/K)]
variable {σ : Gal(L/K)} (hσ : ∀ τ : Gal(L/K), τ ∈ Subgroup.zpowers σ)

theorem gal_iter (σ : Gal(L/K)) (i : ℕ) (x : Lˣ) : (gal σ)^[i] x = gal (σ ^ i) x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ']; rfl

theorem hasPeriod_gal (σ : Gal(L/K)) : HasPeriod (gal σ) (Module.finrank K L) :=
  ⟨Module.finrank_pos, fun x => by
    rw [gal_iter, ← IsGalois.card_aut_eq_finrank, pow_card_eq_one']; rfl⟩

include hσ in
theorem inc_nrm_eq (x : Lˣ) : inc K L (nrm K L x) = normMap (gal σ) (Module.finrank K L) x := by
  classical
  rw [inc_nrm, normMap_apply, ← IsGalois.card_aut_eq_finrank, ← IsCyclic.image_range_card hσ,
    Finset.prod_image]
  · simp only [gal_iter]
  · rw [← orderOf_eq_card_of_forall_mem_zpowers hσ, Finset.coe_range]
    exact pow_injOn_Iio_orderOf

include hσ in
theorem exists_pow (τ : Gal(L/K)) : ∃ i : ℕ, σ ^ i = τ := mem_powers_iff_mem_zpowers.2 (hσ τ)

/-- The permutation of the places above `S`. -/
def permT (σ : Gal(L/K)) (S : Finset (Pl F K)) : Equiv.Perm (up L S) where
  toFun w := ⟨σ⁻¹ • w.1, (smul_mem_up _).2 w.2⟩
  invFun w := ⟨σ • w.1, (smul_mem_up _).2 w.2⟩
  left_inv w := Subtype.ext (smul_inv_smul _ _)
  right_inv w := Subtype.ext (inv_smul_smul _ _)

def latAct (σ : Gal(L/K)) (S : Finset (Pl F K)) : Lat (up L S) →* Lat (up L S) :=
  MonoidHom.mk' (fun l w => l (permT σ S w)) fun _ _ => rfl

theorem gal_mem_ker (σ : Gal(L/K)) (S : Finset (Pl F K)) :
    ∀ x ∈ (outT F (up L S)).ker, gal σ x ∈ (outT F (up L S)).ker := fun x hx =>
  mem_ker_outT.2 fun w hw => by
    rw [coe_gal, ord_gal]; exact mem_ker_outT.1 hx _ (by rwa [smul_mem_up])

theorem inc_mem_ker {S : Finset (Pl F K)} {x : Kˣ} :
    inc K L x ∈ (outT F (up L S)).ker ↔ x ∈ (outT F S).ker := by
  rw [mem_ker_outT, mem_ker_outT]
  refine ⟨fun h v hv => ?_, fun h w hw => ord_inc_eq_zero.2 (h _ (by rwa [mem_up] at hw))⟩
  have := ord_inc_eq_zero.1 (h (abv L v) (by rwa [mem_up, dn_abv]))
  rwa [dn_abv] at this

variable {S : Finset (Pl F K)}

include hσ in
/-- Hilbert 90 for `S`-units. -/
theorem cardH1_sUnits (hr : rams K L ⊆ S) (hK : Function.Surjective (outT F S)) :
    cardH1 (restrictStable (gal σ) _ (gal_mem_ker σ S)) (Module.finrank K L) = 1 := by
  classical
  refine Subgroup.relIndex_eq_one.2 fun u hu => ?_
  have hn : inc K L (nrm K L u) = 1 := by
    rw [inc_nrm_eq hσ]
    exact (DFunLike.congr_fun (comp_normMap (f := (outT F (up L S)).ker.subtype)
      (a := restrictStable (gal σ) _ (gal_mem_ker σ S)) (b := gal σ) (fun _ => rfl) _) u).symm.trans
      (congrArg Subtype.val (MonoidHom.mem_ker.1 hu))
  have hn' : Algebra.norm K ((u : Lˣ) : L) = 1 := congrArg Units.val (inc_inj (L := L) (hn.trans (map_one _).symm))
  obtain ⟨y, hy⟩ := groupCohomology.exists_div_of_norm_eq_one hσ hn'
  have hy' : y / gal σ y = u := Units.ext (by rw [Units.val_div_eq_div_val]; exact hy)
  have hinv : ∀ w : Pl F L, w ∉ up L S → ∀ i : ℕ, ((σ ^ i)⁻¹ • w).ord y = w.ord y := by
    intro w hw i
    induction i with
    | zero => simp
    | succ i ih =>
      have h1 := mem_ker_outT.1 u.2 ((σ ^ i)⁻¹ • w) (by rwa [smul_mem_up])
      rw [← hy', Units.val_div_eq_div_val, TauCeti.Place.ord_div _ y.ne_zero (gal σ y).ne_zero,
        coe_gal, ord_gal, ih] at h1
      rw [pow_succ, mul_inv_rev, mul_smul]; omega
  let D : Dv F K := Finsupp.comapDomain (abv L) (pdiv F y)
    (Function.LeftInverse.injective (dn_abv (L := L))).injOn
  obtain ⟨a, ha⟩ := hK (Multiplicative.ofAdd (drop S D))
  have ha' := drop_eq_iff.1 (congrArg Multiplicative.toAdd ha)
  have hz : inc K L a / y ∈ (outT F (up L S)).ker := mem_ker_outT.2 fun w hw => by
    have hw' : dn K w ∉ S := by rwa [mem_up] at hw
    rw [Units.val_div_eq_div_val, w.ord_div (inc K L a).ne_zero y.ne_zero, ord_inc,
      ram_eq_one fun h => hw' (hr h), ← pdiv_apply, ha' _ hw']
    obtain ⟨τ, hτ⟩ := exists_smul (K := K) (dn_abv (L := L) (dn K w)).symm
    obtain ⟨i, hi⟩ := exists_pow hσ τ⁻¹
    have : D (dn K w) = (abv L (dn K w)).ord y := by
      change pdiv F y (abv L (dn K w)) = _; rw [pdiv_apply]
    rw [this, ← hτ, ← inv_inv τ, ← hi, hinv w hw]; simp
  refine ⟨⟨_, hz⟩, Subtype.ext ?_⟩
  change gal σ (inc K L a / y) / (inc K L a / y) = u
  rw [← hy', map_div, gal_inc, div_div_div_cancel_left]

end

end ClassField
