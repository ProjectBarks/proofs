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

public import FunctionFieldKernel.ClassField.BiLoc

/-! Cyclic extensions of prime degree. -/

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

theorem gpow_apply (g : Gal(L/K)) (i : ℕ) (x : L) : (g.toRingEquiv ^ i) x = (g ^ i) x := by
  induction i with
  | zero => rfl
  | succ i ih => rw [re_pow_succ, ih, pow_succ']; rfl

theorem res_sum {v : Pl F K} {ι : Type} (s : Finset ι) (f : ι → K)
    (h : ∀ i ∈ s, Deep v 0 (f i)) :
    Deep v 0 (∑ i ∈ s, f i) ∧ res v (∑ i ∈ s, f i) = ∑ i ∈ s, res v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simpa using deep_zero, ?_⟩
    rw [Finset.sum_empty, Finset.sum_empty]
    exact not_not.1 fun h => (res_ne_zero deep_zero).1 h deep_zero
  | insert i s hi ih =>
    obtain ⟨h1, h2⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    have h3 := h i (Finset.mem_insert_self _ _)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← h2, res_eq (h3.add h1), res_eq h3,
      res_eq h1, ← map_add]
    exact ⟨h3.add h1, rfl⟩

theorem deep_sub_one_alg {w : Pl F L} {a : ℤ} {x : K} :
    Deep w (ram K w * a) (algebraMap K L x - 1) ↔ Deep (dn K w) a (x - 1) := by
  rw [← map_one (algebraMap K L), ← map_sub, deep_alg]

theorem cong_one {v : Pl F K} {e : ℕ} {x : Kˣ} :
    x ∈ cong {v} e ↔ Deep v (max e 1 : ℕ) ((x : K) - 1) := by simp [mem_cong]

variable [FF F K] [FF F L]

theorem cong_of_inc {w : Pl F L} {e : ℕ} {x : Kˣ}
    (h : inc K L x ∈ cong {w} (max e 1 * Module.finrank K L)) : x ∈ cong {dn K w} e := by
  rw [cong_one, coe_inc] at h
  rw [cong_one, ← deep_sub_one_alg (w := w)]
  refine h.mono ?_
  exact_mod_cast le_max_of_le_left (by rw [mul_comm]; exact Nat.mul_le_mul_left _ (ram_le w))

theorem inc_congA {w : Pl F L} {e : ℕ} {x : Kˣ} (h : x ∈ cong {dn K w} e) :
    inc K L x ∈ cong {w} e :=
  cong_one.2 ((deep_sub_one_alg.2 (cong_one.1 h)).mono
    (le_mul_of_one_le_left (Int.natCast_nonneg _) (by exact_mod_cast ram_pos w)))

variable [Finite F] [IsGalois K L]

theorem residueAut_inj {w : Pl F L} (he : ram K w = 1) :
    Function.Injective (TauCeti.Place.residueAut K w) := by
  have := finite_res w
  rw [← MonoidHom.ker_eq_bot_iff, TauCeti.Place.ker_residueAut, ← Subgroup.card_eq_one,
    TauCeti.Place.card_inertiaSubgroup]
  exact he

/-- At an unramified place some integral element has unit trace. -/
theorem exists_unit_tr {w : Pl F L} (he : ram K w = 1) {g : Gal(L/K)} (hg : g • w = w) :
    ∃ θ, Deep w 0 θ ∧ tr g.toRingEquiv (orderOf g) θ ≠ 0 ∧
      w.ord (tr g.toRingEquiv (orderOf g) θ) = 0 := by
  let g' : dec K w := ⟨g, mem_dec.2 hg⟩
  let r := (TauCeti.Place.residueAut K w g').toRingEquiv
  have hr : orderOf r = orderOf g := by
    rw [orderOf_toRingEquiv, orderOf_injective _ (residueAut_inj he), ← Subgroup.orderOf_coe]
  obtain ⟨c, hc⟩ := exists_tr_ne (orderOf_pos g) hr
  obtain ⟨θ, hθ, rfl⟩ := exists_res w c
  have key : ∀ i : ℕ, Deep w 0 ((g.toRingEquiv ^ i) θ) ∧
      res w ((g.toRingEquiv ^ i) θ) = (r ^ i) (res w θ) := fun i => by
    induction i with
    | zero => exact ⟨hθ, rfl⟩
    | succ i ih =>
      rw [re_pow_succ, re_pow_succ]
      exact ⟨(deep_dec g').2 ih.1, (res_dec g' ih.1).trans (congrArg r ih.2)⟩
  obtain ⟨h1, h2⟩ := res_sum (Finset.range (orderOf g)) _ fun i _ => (key i).1
  simp only [fun i => (key i).2] at h2
  exact ⟨θ, hθ, ord_zero_of_res h1 (h2 ▸ hc)⟩

theorem ram_dvd (w : Pl F L) : ram K w ∣ Module.finrank K L :=
  card_fib_mul (K := K) w ▸ (dvd_mul_right _ _).mul_left _

theorem ine_dvd (w : Pl F L) : ine K w ∣ Module.finrank K L :=
  card_fib_mul (K := K) w ▸ (dvd_mul_left _ _).mul_left _

variable [IsCyclic Gal(L/K)] {σ : Gal(L/K)} (hσ : ∀ τ : Gal(L/K), τ ∈ Subgroup.zpowers σ)
include hσ

theorem orderOf_gen : orderOf σ = Module.finrank K L :=
  (orderOf_eq_card_of_forall_mem_zpowers hσ).trans (IsGalois.card_aut_eq_finrank K L)

theorem inc_nrm_cn (x : Lˣ) : inc K L (nrm K L x) = cn (gal σ) (Module.finrank K L) x :=
  inc_nrm_eq hσ x

theorem fix_of_ne {w : Pl F L} {g : Gal(L/K)} (hl : (Module.finrank K L).Prime) (hg : g • w = w)
    (h1 : g ≠ 1) : σ • w = w := by
  obtain ⟨i, hi⟩ : ∃ i : ℕ, g ^ i = σ := mem_powers_iff_mem_zpowers.2
    (mem_zpowers_of_prime_card (IsGalois.card_aut_eq_finrank K L) (hp := ⟨hl⟩) h1)
  exact hi ▸ smul_pow_fix hg i

theorem fix_of_ram {w : Pl F L} (hl : (Module.finrank K L).Prime) (he : ram K w ≠ 1) :
    σ • w = w := by
  obtain ⟨g, h1, hg, -⟩ := exists_inertia w he
  exact fix_of_ne hσ hl hg h1

theorem mem_lnrm_split (hl : (Module.finrank K L).Prime) {w : Pl F L} (he : ram K w = 1)
    (hw : σ • w ≠ w) (x : (dn K w).Completionˣ) : x ∈ lnrm L (dn K w) := by
  obtain ⟨g, hg⟩ := exists_isFrob (K := K) w
  have hg1 : g = 1 := by_contra fun h => hw (fix_of_ne hσ hl hg.1 h)
  have hf : ine K w = 1 := Nat.dvd_one.1 ((hg.pow_eq_one_iff he 1).1 (by rw [pow_one, hg1]))
  obtain ⟨ρ, -⟩ := exists_emb rfl he hf
  rw [lnrm_eq_top ρ]; trivial

/-- At an unramified place units are approximate norms. -/
theorem exists_pre_unit (hl : (Module.finrank K L).Prime) {w : Pl F L} (he : ram K w = 1)
    (a : Kˣ) (ha : (dn K w).ord a = 0) (e : ℕ) :
    ∃ y : Lˣ, inc K L a / cn (gal σ) (Module.finrank K L) y ∈ cong {w} e := by
  by_cases hw : σ • w = w
  · obtain ⟨y, hy⟩ := exists_nrm_mod w he a ha
    obtain ⟨θ, h1, h2, h3⟩ := exists_unit_tr he hw
    rw [orderOf_gen hσ] at h2 h3
    have h4 : Deep w (2 * (0 : ℕ) + 1) ((inc K L (a / nrm K L y) : L) - 1) := by
      simpa using cong_one.1 (inc_congA (w := w) hy)
    obtain ⟨c, hc, -⟩ := exists_deep_pre hw (orderOf_gen hσ ▸ pow_orderOf_eq_one σ) h1 h2 h3 _
      (gal_inc _ _) h4
    obtain ⟨z, hz⟩ := exists_approx_pre hw _ hc e
    refine ⟨y * z, ?_⟩
    rwa [map_mul, ← inc_nrm_cn hσ, ← div_div, ← map_div]
  · obtain ⟨y, hy⟩ := exists_nrm_near (mem_lnrm_split hσ hl he hw (toC _ a)) e
    rw [← map_div, toC_mem_cC] at hy
    exact ⟨y, by rw [← inc_nrm_cn hσ, ← map_div]; exact inc_congA hy⟩

/-- Hasse's norm theorem for prime degree, with hypotheses upstairs. -/
theorem hasse_up (hl : (Module.finrank K L).Prime) (a : Kˣ)
    (h : ∀ (w : Pl F L) (e : ℕ), σ • w = w → (ram K w ≠ 1 ∨ (dn K w).ord a ≠ 0) →
      ∃ y : Lˣ, inc K L a / cn (gal σ) (Module.finrank K L) y ∈ cong {w} e) :
    ∃ x : Lˣ, cn (gal σ) (Module.finrank K L) x = inc K L a := by
  obtain ⟨x, hx⟩ := hasse_approx (F := F) (L := L) a fun v e => by
    obtain ⟨w, rfl⟩ : ∃ w : Pl F L, dn K w = v := ⟨_, dn_abv v⟩
    set E := max e 1 * Module.finrank K L
    obtain ⟨y, hy⟩ : ∃ y : Lˣ, inc K L a / cn (gal σ) (Module.finrank K L) y ∈ cong {w} E := by
      by_cases h0 : ram K w = 1 ∧ (dn K w).ord a = 0
      · exact exists_pre_unit hσ hl h0.1 a h0.2 E
      by_cases hw : σ • w = w
      · exact h w E hw (not_and_or.1 h0)
      have he : ram K w = 1 := by_contra fun he => hw (fix_of_ram hσ hl he)
      obtain ⟨y, hy⟩ := exists_nrm_near (mem_lnrm_split hσ hl he hw (toC _ a)) E
      rw [← map_div, toC_mem_cC] at hy
      exact ⟨y, by rw [← inc_nrm_cn hσ, ← map_div]; exact inc_congA hy⟩
    refine ⟨y, cong_of_inc (w := w) ?_⟩
    rwa [map_div, inc_nrm_cn hσ]
  exact ⟨x, by rw [← inc_nrm_cn hσ, hx]⟩

end

end ClassField
