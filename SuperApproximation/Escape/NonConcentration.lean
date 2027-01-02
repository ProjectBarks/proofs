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

public import SuperApproximation.Expansion.Tower
public import SuperApproximation.Escape.Height

/-!
# Non-concentration modulo `m`

`nonConc`: non-concentration modulo `m`. For short walks the orbit points on which a faithful
form vanishes modulo `m` lie in a proper subspace.
-/

@[expose] public section

set_option linter.all false

namespace Expansion

open SuperApproximation Finset Module Matrix
open Shared (act actSub DvdS Primitive formAt)
open Real (exp log)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

/-- Choice of the length of the short walk and of the constants. -/
theorem exists_short {L C c : ℝ} (hL : 0 < L) (hC : 0 < C) (hc : 0 < c) :
    ∃ C' c' : ℝ, 1 ≤ C' ∧ 0 < c' ∧ ∀ m : ℕ, 0 < m → ∀ n : ℕ, C' * log (2 * m) ≤ n →
      1 ≤ C' * (m : ℝ) ^ (-c') ∨
        ∃ n₀ ≤ n, exp (L * (n₀ + 1)) < m ∧ C * exp (-c * n₀) ≤ C' * (m : ℝ) ^ (-c') := by
  set c' := c / (2 * L) with hc'
  have hc'0 : 0 < c' := by positivity
  set C' := max (max 1 (C * exp c)) (max (1 / L) (exp (c' * (4 * L)))) with hC'
  have h1 : 1 ≤ C' := le_max_of_le_left (le_max_left _ _)
  have h2 : C * exp c ≤ C' := le_max_of_le_left (le_max_right _ _)
  have h3 : 1 / L ≤ C' := le_max_of_le_right (le_max_left _ _)
  have h4 : exp (c' * (4 * L)) ≤ C' := le_max_of_le_right (le_max_right _ _)
  refine ⟨C', c', h1, hc'0, fun m hm n hn => ?_⟩
  rw [rpow_eq_exp hm]
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  set ℓ := log m with hℓ
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg hm1
  by_cases hsmall : ℓ ≤ 4 * L
  · left
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le)
    rw [← Real.exp_add, Real.one_le_exp_iff]
    nlinarith
  right
  push Not at hsmall
  set x := ℓ / (2 * L) with hx
  have hx2 : 2 < x := by rw [hx, lt_div_iff₀ (by positivity)]; linarith
  have hxL : L * x = ℓ / 2 := by rw [hx]; field_simp
  set n₀ := ⌊x⌋₊ with hn₀
  have f1 : (n₀ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have f2 : x < n₀ + 1 := Nat.lt_floor_add_one x
  refine ⟨n₀, ?_, ?_, ?_⟩
  · have hlog : ℓ ≤ log (2 * m) := by
      rw [Real.log_mul (by norm_num) (by positivity)]
      linarith [Real.log_nonneg (one_le_two (α := ℝ))]
    have : x ≤ C' * log (2 * m) := by
      calc x ≤ 1 / L * ℓ := by rw [hx, one_div_mul_eq_div]; gcongr; linarith
        _ ≤ _ := mul_le_mul h3 hlog hℓ0 (by linarith)
    exact_mod_cast f1.trans (this.trans hn)
  · rw [← Real.exp_log (show (0 : ℝ) < m by linarith), Real.exp_lt_exp, ← hℓ]
    nlinarith
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC.le
    have : -c' * ℓ = -c * x := by rw [hc', hx]; ring
    rw [this]; nlinarith

section
variable {q₀ r m : ℕ} {Γ : Type*} [Group Γ] (ρ : Γ →* GL (Fin r) ℚ)
  (hρ : ∀ g, InGL q₀ (ρ g)) {v : Fin r → ℚ} (hv : ∀ i, InSInt q₀ (v i))

/-- The matrix `ρ g` over `ℤ[1/q₀]`. -/
def smat (g : Γ) : Matrix (Fin r) (Fin r) (sint q₀) :=
  liftMat (ρ g : Matrix (Fin r) (Fin r) ℚ) fun i j => (hρ g i j).1

/-- The orbit point `ρ g v` over `ℤ[1/q₀]`. -/
def sorb (g : Γ) : Fin r → sint q₀ := smat ρ hρ g *ᵥ fun i => ⟨v i, hv i⟩

theorem sorb_coe (g : Γ) (i : Fin r) : (sorb ρ hρ hv g i : ℚ) = act (ρ g) v i :=
  RingHom.map_mulVec (sint q₀).subtype _ _ i

/-- The orbit point modulo `m`. -/
def morb (hm : m.Coprime q₀) (g : Γ) : Fin r → ZMod m := fun i => sintMod hm (sorb ρ hρ hv g i)

theorem morb_mul (hm : m.Coprime q₀) (g h : Γ) :
    morb ρ hρ hv hm (g * h) = (sintMod hm).mapMatrix (smat ρ hρ g) *ᵥ morb ρ hρ hv hm h := by
  have e : smat ρ hρ (g * h) = smat ρ hρ g * smat ρ hρ h := by
    refine Matrix.map_injective (f := (sint q₀).subtype) Subtype.val_injective ?_
    change _ = (sint q₀).subtype.mapMatrix (_ * _)
    rw [map_mul]
    change ((ρ (g * h) : GL (Fin r) ℚ) : Matrix (Fin r) (Fin r) ℚ) = _
    rw [map_mul]; rfl
  funext i
  rw [morb, sorb, e, ← mulVec_mulVec, RingHom.map_mulVec]
  rfl

theorem faithful_mul (hm : m.Coprime q₀) {lam : Fin r → ZMod m} (hlam : Faithful lam) (g : Γ) :
    Faithful (lam ᵥ* (sintMod hm).mapMatrix (smat ρ hρ g)) := by
  refine hlam.vecMul (R' := (sintMod hm).mapMatrix (smat ρ hρ g⁻¹)) ?_
  rw [← map_mul, ← map_one (sintMod hm).mapMatrix]
  congr 1
  refine Matrix.map_injective (f := (sint q₀).subtype) Subtype.val_injective ?_
  change (sint q₀).subtype.mapMatrix (_ * _) = (sint q₀).subtype.mapMatrix 1
  rw [map_mul, map_one]
  change ((ρ g : GL (Fin r) ℚ) : Matrix (Fin r) (Fin r) ℚ) * (ρ g⁻¹ : GL (Fin r) ℚ) = 1
  rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]

end

/-- A set of vectors in which any `r` are dependent lies in a proper subspace. -/
theorem span_ne_top_of_det {r : ℕ} {S : Set (Fin r → ℚ)}
    (h : ∀ f : Fin r → Fin r → ℚ, (∀ i, f i ∈ S) → (Matrix.of f).det = 0) :
    Submodule.span ℚ S ≠ ⊤ := by
  intro htop
  obtain ⟨f, hf, -, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ S
  have hr : finrank ℚ (Submodule.span ℚ S) = r := by rw [htop]; simp
  let f' : Fin r → Fin r → ℚ := f ∘ Fin.cast hr.symm
  have hli' : LinearIndependent ℚ (Matrix.of f').row := hli.comp _ (Fin.cast_injective _)
  exact ((Matrix.isUnit_iff_isUnit_det _).1
    (Matrix.linearIndependent_row_iff_isUnit.1 hli')).ne_zero (h f' fun i => hf _)

/-- Non-concentration modulo `m`. -/
theorem nonConc (H : Shared.EscapeC) : Shared.NonConcC := by
  intro q₀ d r Ω ρ v ⟨⟨hq₀, _, hs⟩, hconn, hρ, hv, hspan⟩
  obtain ⟨c, hc, hesc⟩ := H d r Ω ρ hs hconn
  rcases Ω.eq_empty_or_nonempty with rfl | hne
  · refine ⟨2, 1, one_le_two, one_pos, fun m hm l _ n hn => ?_⟩
    have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm.1
    have hlog : (0.5 : ℝ) < log (2 * m) :=
      lt_of_lt_of_le (by linarith [Real.log_two_gt_d9]) (Real.log_le_log two_pos (by linarith))
    have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 fun e => by
      rw [e] at hn; push_cast at hn; linarith
    rw [walk_eq_pr, show Shared.gens (∅ : Finset (GL (Fin d) ℚ)) = ∅ by
      simp [Shared.gens], pr, wex_empty hn1]
    positivity
  have hne' : (Shared.gens Ω).Nonempty := hne.attach.image _
  obtain ⟨C, c', hC, hc', hdec⟩ := decays_subspace ρ v hne' (inv_mem_gens hs) hc
    (fun n hn W hW x => (walk_eq_pr _ _ _).symm.le.trans ((hesc n hn).2 W hW x)) r
  obtain ⟨K, B, hB, hht⟩ := exists_height hq₀ (Shared.gens Ω) ρ hρ v hv
  set L := (r : ℝ) * log B + log r.factorial + 1 with hL
  have hlogB : 0 ≤ log B := Real.log_nonneg hB
  have hlogF : 0 ≤ log r.factorial := Real.log_natCast_nonneg _
  have hL0 : 0 < L := by positivity
  obtain ⟨C', c'', hC', hc'', hshort⟩ := exists_short hL0 (show 0 < C by linarith) hc'
  refine ⟨C', c'', hC', hc'', fun m ⟨hm0, hm⟩ l hl n hn => ?_⟩
  rw [walk_eq_pr]
  rcases hshort m hm0 n hn with h | ⟨n₀, hn₀, hlt, hbd⟩
  · exact (pr_le_one _).trans h
  refine le_trans ?_ hbd
  let lam : Fin r → ZMod m := fun i => l i
  have hlam : Faithful lam := faithful_of_primitive hm0 hl
  have hshort' : ∀ mu : Fin r → ZMod m, Faithful mu →
      pr (Shared.gens Ω) n₀ (fun g => mu ⬝ᵥ morb ρ hρ hv hm g = 0) ≤ C * exp (-c' * n₀) := by
    intro mu hmu
    let S : Set (Fin r → ℚ) :=
      (fun g => act (ρ g) v) '' {g | g ∈ walkSupp (Shared.gens Ω) n₀ ∧
        mu ⬝ᵥ morb ρ hρ hv hm g = 0}
    have hS : Submodule.span ℚ S ≠ ⊤ := by
      refine span_ne_top_of_det fun f hf => ?_
      choose g hg hgf using hf
      have hD : 0 < (q₀ ^ K) ^ (n₀ + 1) := by positivity
      have hbound : (r.factorial : ℝ) * (B ^ (n₀ + 1)) ^ r < m := by
        refine lt_of_le_of_lt ?_ hlt
        rw [← Real.exp_log (show (0 : ℝ) < r.factorial by positivity),
          ← Real.exp_log (show (0 : ℝ) < B by linarith), ← Real.exp_nat_mul, ← Real.exp_nat_mul,
          ← Real.exp_add, Real.exp_le_exp, hL]
        push_cast
        have : (0 : ℝ) ≤ n₀ := Nat.cast_nonneg _
        nlinarith
      have := det_eq_zero_of_small hm hD hbound hmu (fun i => sorb ρ hρ hv (g i))
        (fun i j => by rw [sorb_coe]; exact hht n₀ _ (hg i).1 j) fun i => (hg i).2
      convert this using 2
      ext i j
      simp [sorb_coe, ← hgf i]
    obtain ⟨x, hx⟩ : ∃ x, act (ρ x) v ∉ Submodule.span ℚ S := by
      by_contra hcon
      push Not at hcon
      exact hS (top_le_iff.1 (hspan ▸ Submodule.span_le.2 (Set.range_subset_iff.2 hcon)))
    refine le_trans (pr_mono fun g hg h0 => ?_)
      (hdec n₀ _ ((Submodule.finrank_le _).trans (by simp)) ⟨x, hx⟩)
    exact Submodule.subset_span ⟨g, ⟨hg, h0⟩, rfl⟩
  have hconv : ∀ g, DvdS q₀ m (formAt ρ v l g) ↔ lam ⬝ᵥ morb ρ hρ hv hm g = 0 := fun g => by
    have e1 : formAt ρ v l g = ((fun i => (l i : sint q₀)) ⬝ᵥ sorb ρ hρ hv g : sint q₀) := by
      rw [formAt, dotProduct, dotProduct, AddSubmonoidClass.coe_finsetSum]
      exact sum_congr rfl fun i _ => by simp [sorb_coe]
    rw [e1, dvdS_iff hm hm0, RingHom.map_dotProduct]
    simp only [lam, Function.comp_def, map_intCast]; rfl
  rw [pr_congr hconv]
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hn₀
  rw [pr_add]
  refine wex_le_const hne' fun x _ => le_trans (le_of_eq (pr_congr fun y => ?_))
    (hshort' _ (faithful_mul ρ hρ hm hlam x))
  rw [morb_mul, dotProduct_mulVec]

end

end Expansion
