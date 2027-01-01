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

public import FunctionFieldKernel.Quadratic.KPr
public import FunctionFieldKernel.Quadratic.PairDef
public import Mathlib.NumberTheory.Cyclotomic.Gal

/-! Descent of the Kummer pair along a cyclotomic extension. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.haveILetI false

namespace Inputs.Quadratic

open ClassField
open KernelCore.Embed (IsNorm Rep nrms mem_nrms isNorm_sq isNorm_of_isSquare isNorm_neg_self)

noncomputable section

variable {F K L : Type} [Field F] [Field K] [Field L] [_root_.Algebra F K] [_root_.Algebra F L]
  [_root_.Algebra K L] [IsScalarTower F K L] [FiniteDimensional K L]

theorem cong_gal {σ : Gal(L/K)} {w : Pl F L} {e : ℕ} {x : Lˣ} :
    gal σ x ∈ cong {w} e ↔ x ∈ cong {σ⁻¹ • w} e := by
  rw [mem_cong1, mem_cong1, coe_gal, ← deep_gal (σ := σ), map_sub, map_one]

theorem lpow_gal {σ : Gal(L/K)} {w : Pl F L} {q : ℕ} {x : Lˣ} (h : x ∈ lpow q (σ⁻¹ • w)) :
    gal σ x ∈ lpow q w := by
  obtain ⟨r, hr⟩ := mem_lpow.1 h
  exact mem_lpow.2 ⟨gal σ r, by rwa [← map_pow, ← map_div, cong_gal]⟩

theorem odv_gal {σ : Gal(L/K)} {w : Pl F L} {q : ℕ} {x : Lˣ} :
    gal σ x ∈ odv q w ↔ x ∈ odv q (σ⁻¹ • w) := by rw [mem_odv, mem_odv, coe_gal, ord_gal]

theorem orth_gal {σ : Gal(L/K)} {w : Pl F L} {q : ℕ} {x y : Lˣ}
    (h : Orth q (σ⁻¹ • w) x y) : Orth q w (gal σ x) (gal σ y) := by
  rcases h with h | h | ⟨h1, h2⟩
  · exact .inl (lpow_gal h)
  · exact .inr (.inl (lpow_gal h))
  · exact .inr (.inr ⟨odv_gal.2 h1, odv_gal.2 h2⟩)

theorem Orth.of_not_odv {q : ℕ} {v : Pl F K} {x y : Kˣ} (h : Orth q v x y) (hx : x ∉ odv q v) :
    y ∈ lpow q v := by
  rcases h with h | h | ⟨h, -⟩
  · exact absurd (lpow_le_odv h) hx
  · exact h
  · exact absurd h hx

variable [FF F K] [FF F L] [Finite F]

theorem odv_of_inc {q : ℕ} {w : Pl F L} (he : ram K w = 1) {x : Kˣ}
    (h : inc K L x ∈ odv q w) : x ∈ odv q (dn K w) := by
  rwa [mem_odv, ord_inc, he, Nat.cast_one, one_mul] at h

theorem orth_of_inc {q : ℕ} (hq : 0 < q) {w : Pl F L} (he : ram K w = 1) (hf : ine K w = 1)
    {x y : Kˣ} (h : Orth q w (inc K L x) (inc K L y)) : Orth q (dn K w) x y := by
  rcases h with h | h | ⟨h1, h2⟩
  · exact .inl (lpow_of_inc hq he hf h)
  · exact .inr (.inl (lpow_of_inc hq he hf h))
  · exact .inr (.inr ⟨odv_of_inc he h1, odv_of_inc he h2⟩)

/-- A prime dividing `|res| - 1` is nonzero in the field. -/
theorem cast_ne_of_dvd {q : ℕ} (hq : q.Prime) {v : Pl F K}
    (h : q ∣ Nat.card v.ResidueField - 1) : (q : K) ≠ 0 := fun h0 => by
  have hF : (q : F) = 0 := (map_eq_zero (algebraMap F K)).1 (by rwa [map_natCast])
  have := Fact.mk hq
  have : CharP F q := (CharP.charP_iff_prime_eq_zero hq).2 hF
  have := Fintype.ofFinite F
  obtain ⟨n, -, hn⟩ := FiniteField.card F q
  have h1 : q ∣ Nat.card v.ResidueField := by
    rw [card_res, Nat.card_eq_fintype_card, hn]
    exact dvd_pow (dvd_pow_self q n.ne_zero) (deg_pos v).ne'
  have h2 : 1 ≤ Nat.card v.ResidueField := by
    have := finite_res v; exact Nat.card_pos
  exact not_dvd_one hq (by
    have := (Nat.dvd_sub h1 h)
    rw [Nat.sub_sub_self h2] at this
    exact_mod_cast this)

variable [IsGalois K L]

/-- Data of a cyclotomic extension of prime conductor. -/
structure Cy (q : ℕ) (ζ : Lˣ) : Prop where
  prime : q.Prime
  root : IsPrimitiveRoot (ζ : L) q
  gen : ∀ g : Gal(L/K), g ζ = ζ → g = 1
  lt : Module.finrank K L < q

namespace Cy
variable {q : ℕ} {ζ : Lˣ} (D : Cy (K := K) q ζ)
include D

theorem ram_one (w : Pl F L) : ram K w = 1 := by
  by_contra he
  obtain ⟨g, hg, -, hI⟩ := exists_inertia (K := K) w he
  have hc : (ζ : L) ∈ cst F := cst_of_pow D.prime.pos D.root.pow_eq_one
  exact hg (D.gen g (eq_of_cst (cst_gal g hc) hc (hI _ (deep_cst w hc))))

theorem not_odv {w : Pl F L} {a : Kˣ} (h : a ∉ odv q (dn K w)) : inc K L a ∉ odv q w :=
  fun h' => h (odv_of_inc (D.ram_one w) h')

theorem split {v : Pl F K} (h : q ∣ Nat.card v.ResidueField - 1) : Split L v := by
  obtain ⟨w, rfl⟩ : ∃ w : Pl F L, dn K w = v := ⟨_, dn_abv v⟩
  obtain ⟨g, hg⟩ := exists_isFrob (K := K) w
  have h1 : g = 1 := D.gen g (by
    rw [hg.cst (cst_of_pow D.prime.pos D.root.pow_eq_one), ← card_res]
    obtain ⟨m, hm⟩ := h
    have h2 : 1 ≤ Nat.card (dn K w).ResidueField := by
      have := finite_res (dn K w); exact Nat.card_pos
    rw [← Nat.sub_add_cancel h2, hm, pow_succ, pow_mul, D.root.pow_eq_one, one_pow, one_mul])
  have h3 := (hg.pow_eq_one_iff (D.ram_one w) 1).1 (by rw [pow_one, h1])
  exact (split_dn_iff w).2 ⟨D.ram_one w, Nat.dvd_one.1 h3⟩

/-- The pair descended along `L/K`. -/
theorem pair {a : Kˣ} {p r : Pl F K} {V : Finset (Pl F K)} (e : ℕ) (hpr : p ≠ r)
    (hp : a ∉ odv q p) (hr : a ∉ odv q r) (hpV : p ∉ V) (hrV : r ∉ V)
    (hd : q ∣ Nat.card p.ResidueField - 1) :
    ∃ b : Kˣ, b ∈ cong V e ∧ p.ord b = 0 ∧ b ∉ lpow q p ∧
      ∀ w : Pl F K, w ≠ p → w ≠ r → w ∉ V → q ∣ Nat.card w.ResidueField - 1 → Orth q w a b := by
  classical
  obtain ⟨P, rfl⟩ : ∃ w : Pl F L, dn K w = p := ⟨_, dn_abv p⟩
  obtain ⟨R, rfl⟩ : ∃ w : Pl F L, dn K w = r := ⟨_, dn_abv r⟩
  have hPR : P ≠ R := fun h => hpr (congrArg _ h)
  obtain ⟨b, hbV, hb0, hb, hbw⟩ := kummer_pair' D.prime D.root (inc K L a) hPR (D.not_odv hp)
    (D.not_odv hr) (up L V) (mt mem_up.1 hpV) (mt mem_up.1 hrV) (max e 1 * Module.finrank K L)
  have hsp := D.split hd
  have key : ∀ (W : Pl F L) (g : Gal(L/K)), g⁻¹ • W ≠ P → dn K W ≠ dn K R → dn K W ∉ V →
      Orth q W (inc K L a) (gal g b) := fun W g h1 h2 h3 => by
    have := orth_gal (σ := g) (hbw (g⁻¹ • W) h1 (fun h => h2 (by rw [← h, dn_smul]))
      (fun h => h3 (by rwa [mem_up, dn_smul] at h))).1
    rwa [gal_inc] at this
  have hrest : ∏ g ∈ Finset.univ.erase (1 : Gal(L/K)), gal g b ∈ lpow q P :=
    prod_mem fun g hg => (key P g (fun h => Finset.ne_of_mem_erase hg
      (inv_eq_one.1 (eq_one_of_split hsp h))) hpr hpV).of_not_odv (D.not_odv hp)
  have hN : inc K L (nrm K L b) = b * ∏ g ∈ Finset.univ.erase (1 : Gal(L/K)), gal g b := by
    rw [inc_nrm, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (1 : Gal(L/K)))]; rfl
  refine ⟨nrm K L b, mem_cong_of_inc (L := L) ?_, ?_, fun h => hb ?_, fun w h1 h2 h3 h4 => ?_⟩
  · rw [inc_nrm]
    exact prod_mem fun σ _ w hw => by
      rw [coe_gal, ← map_one σ, ← map_sub, deep_gal]
      exact hbV _ ((smul_mem_up _).2 hw)
  · rw [ord_nrm]
    refine Finset.sum_eq_zero fun W hW => ?_
    rw [mem_fib] at hW
    by_cases hWP : W = P
    · rw [hWP, hb0, mul_zero]
    · have hW' : a ∉ odv q (dn K W) := hW ▸ hp
      rw [(hbw W hWP (fun h => hpr (by rw [← hW, h]))
        (fun h => hpV (hW ▸ mem_up.1 h))).2 (D.not_odv hW'), mul_zero]
  · have := inc_lpow (w := P) h
    rw [hN] at this
    exact (Subgroup.mul_mem_cancel_right _ hrest).1 this
  · have hs := D.split h4
    obtain ⟨W, rfl⟩ : ∃ W : Pl F L, dn K W = w := ⟨_, dn_abv w⟩
    refine orth_of_inc D.prime.pos (ram_of_split hs rfl) (ine_of_split hs rfl) ?_
    rw [inc_nrm]
    exact orth_prod _ _ fun g _ => key W g (fun h => h1 (by rw [← dn_smul g⁻¹ W, h])) h2 h3

end Cy

theorem pair_aux {q : ℕ} (hq : q.Prime) (hq0 : (q : K) ≠ 0) (M : Type) [Field M]
    [_root_.Algebra K M] [IsCyclotomicExtension {q} K M] {a : Kˣ} {p r : Pl F K}
    {V : Finset (Pl F K)} (e : ℕ) (hpr : p ≠ r)
    (hp : a ∉ odv q p) (hr : a ∉ odv q r) (hpV : p ∉ V) (hrV : r ∉ V)
    (hd : q ∣ Nat.card p.ResidueField - 1) :
    ∃ b : Kˣ, b ∈ cong V e ∧ p.ord b = 0 ∧ b ∉ lpow q p ∧
      ∀ w : Pl F K, w ≠ p → w ≠ r → w ∉ V → q ∣ Nat.card w.ResidueField - 1 → Orth q w a b := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have := Fact.mk hq
  have : FiniteDimensional K M := IsCyclotomicExtension.finiteDimensional {q} K M
  have : IsGalois K M := IsCyclotomicExtension.isGalois {q} K M
  let _ : _root_.Algebra F M := ((algebraMap K M).comp (algebraMap F K)).toAlgebra
  have : IsScalarTower F K M := IsScalarTower.of_algebraMap_eq' rfl
  have := ff_ext F K M
  have hζ := IsCyclotomicExtension.zeta_spec q K M
  have D : Cy (K := K) q (Units.mk0 _ (hζ.ne_zero hq.ne_zero)) := ⟨hq, hζ,
    fun g hg => AlgEquiv.coe_toAlgHom_injective ((hζ.powerBasis K).algHom_ext hg), by
      have := Nat.card_le_card_of_injective _ (hζ.autToPow_injective K)
      rw [IsGalois.card_aut_eq_finrank, Nat.card_units, Nat.card_zmod] at this
      have := hq.pos; omega⟩
  exact D.pair e hpr hp hr hpV hrV hd

/-- **The Kummer pair** over any global function field. -/
theorem pairAll : PairAll := fun F K _ _ _ _ _ q hq a p r V e hpr hp hr hpV hrV hd => by
  have hq0 := cast_ne_of_dvd hq hd
  have : NeZero (q : K) := ⟨hq0⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  exact pair_aux hq hq0 (CyclotomicField q K) e hpr hp hr hpV hrV hd

end

end Inputs.Quadratic
