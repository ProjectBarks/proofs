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

public import CubicKernel.Base
public import CubicKernel.Encoding.Cond

@[expose] public section

/-! # The density bound -/

set_option linter.all false

namespace CubicKernel.Arith.En

open Matrix Finset CubicKernel.Core CubicKernel.Core.BB CubicKernel.Forms

attribute [local instance] Classical.propDecidable

noncomputable section

/-- The number of isometries modulo `N rad(N)`. -/
theorem iso_le {N : ℕ} [NeZero (N * rad N)] {B : M3 ℤ} (hB : Unimod B) :
    (iso (N * rad N) B).card * N ^ 5 * rad N ^ 2 * ∏ p ∈ N.primeFactors, so p ≤
      2 ^ 32 * (univ : Finset (Gq (N * rad N))).card := by
  have hN : N ≠ 0 := left_ne_zero_of_mul (NeZero.ne (N * rad N))
  have hfull : Full (N * rad N) (rad N) := fun r hr h => by
    rcases hr.dvd_mul.1 h with h | h
    · exact dvd_rad (Nat.mem_primeFactors.2 ⟨hr, h, hN⟩)
    · exact h
  have h1 := ind (q := N * rad N) hB N (rad N) hfull (by rw [mul_comm])
  rw [mul_comm (rad N) N, nc_self, nc_self] at h1
  have h1 := h1.trans (Nat.mul_le_mul_right _ (bud_le _ _))
  have h2 := base (q := N * rad N) hB N.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
    (dvd_mul_left _ _)
  have h2 := h2.trans (Nat.mul_le_mul_right _ (prod_sl2_le _))
  have hpos : 0 < nc (rad N) (univ : Finset (Gq (N * rad N))) := nc_pos univ_nonempty
  unfold rad at *
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  generalize (iso (N * ∏ p ∈ N.primeFactors, p) B).card = a1 at *
  generalize (univ : Finset (Gq (N * ∏ p ∈ N.primeFactors, p))).card = g1 at *
  generalize nc (∏ p ∈ N.primeFactors, p) (iso (N * ∏ p ∈ N.primeFactors, p) B) = a0 at *
  generalize nc (∏ p ∈ N.primeFactors, p) (univ : Finset (Gq (N * ∏ p ∈ N.primeFactors, p))) = g0 at *
  generalize ∏ p ∈ N.primeFactors, p = m at *
  generalize ∏ p ∈ N.primeFactors, so p = s at *
  calc g0 * (a1 * N ^ 5 * m ^ 2 * s) = (a1 * g0 * N ^ 5) * (m ^ 2 * s) := by ring
    _ ≤ (4096 * (a0 * g1)) * (m ^ 2 * s) := by gcongr
    _ = (4096 * g1) * (a0 * m ^ 2 * s) := by ring
    _ ≤ (4096 * g1) * (2 ^ 20 * g0) := by gcongr
    _ = _ := by ring

section
variable {R : Req} (F : Fam R) [NeZero (qq F)]

/-- The admissible residues. -/
def admF (A B : M3 ℤ) : Finset (Gq (qq F)) :=
  univ.filter fun x => Cond F (cm _ A) (pb (mt x) (cm _ B))

theorem adm_le {A B : M3 ℤ} (hA : Unimod A) (hB : Unimod B) :
    2 ^ R.Qv.card * (admF F A B).card * F.N ^ 5 * rad F.N ^ 2 ≤
      2 ^ 32 * (univ : Finset (Gq (qq F))).card := by
  set T := admF F A B
  let f : Gq (qq F) → M3 (ZMod (qq F)) := fun x => pb (mt x) (cm _ B)
  have hT : ∀ x ∈ T, ∃ M : M3 ℤ, f x = cm _ A + cm _ ((F.N : ℤ) • M) ∧ Good F A M := fun x hx => by
    obtain ⟨M, e, hM⟩ := (mem_filter.1 hx).2
    exact ⟨M, e, Good.congr F hM (cm_lf _) rfl⟩
  choose! M eM hM using hT
  have h1 : T.card ≤ (iso (qq F) B).card * (T.image f).card := by
    refine card_le_mul_card_image T _ fun c hc => ?_
    obtain ⟨x, -, rfl⟩ := mem_image.1 hc
    exact card_le_card_of_injOn (· * x⁻¹) (fun y hy => mul_inv_mem_iso (mem_filter.1 hy).2.symm)
      fun y _ z _ e => mul_right_cancel e
  have h2 : (T.image f).card ≤ (T.image fun x => cm (rad F.N) (M x)).card := by
    refine (card_le_card (t := (T.image fun x => cm (rad F.N) (M x)).image
      fun X => cm _ A + cm (qq F) ((F.N : ℤ) • lf X)) fun c hc => ?_).trans card_image_le
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hc
    refine mem_image.2 ⟨_, mem_image_of_mem (fun x => cm (rad F.N) (M x)) hx, ?_⟩
    rw [eM x hx, (cm_smul_inj F.fits.1).2 (cm_lf _)]
  have h3 := count_good F T M hA hM
  have h4 := iso_le (N := F.N) hB
  generalize (admF F A B).card = a at *
  generalize (T.image f).card = b at *
  generalize (T.image fun x => cm (rad F.N) (M x)).card = b' at *
  generalize (iso (qq F) B).card = i at *
  generalize (univ : Finset (Gq (qq F))).card = g at *
  generalize 2 ^ R.Qv.card = w at *
  generalize ∏ p ∈ F.N.primeFactors, so p = s at *
  generalize F.N ^ 5 = n5 at *
  generalize rad F.N ^ 2 = m2 at *
  calc w * a * n5 * m2 ≤ w * (i * b') * n5 * m2 := by
        gcongr; exact h1.trans (Nat.mul_le_mul_left _ h2)
    _ = i * n5 * m2 * (w * b') := by ring
    _ ≤ i * n5 * m2 * s := by gcongr
    _ ≤ _ := h4

end

theorem real_arith {a g n m k : ℕ} (hg : 0 < g) (hn : 0 < n) (hm : 0 < m)
    (h : 2 ^ k * a * n ^ 5 * m ^ 2 ≤ 2 ^ 32 * g) :
    (a : ℝ) / g ≤ 2 ^ 32 * (1 / 2) ^ k * (1 / ((n : ℝ) ^ 5 * (m : ℝ) ^ 2)) := by
  have h' : (2 : ℝ) ^ k * a * n ^ 5 * m ^ 2 ≤ 2 ^ 32 * g := by exact_mod_cast h
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [div_le_iff₀ hg', _root_.one_div_pow]
  field_simp
  linarith

theorem dens_le {R : Req} (F : Fam R) {A B : M3 ℤ} (hA : Unimod A) (hB : Unimod B) :
    dens (adm (Cond F) A B) ≤ 2 ^ 32 * (1 / 2) ^ R.Qv.card * F.vol := by
  have : NeZero (qq F) := ⟨qq_ne F⟩
  have e : Nat.card (adm (Cond F) A B) = (admF F A B).card := by
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x => by
      simp only [admF, mem_filter, mem_univ, true_and]; rfl)
  unfold BB.dens; rw [e, Nat.card_eq_fintype_card, ← card_univ]
  exact real_arith (card_pos.2 univ_nonempty) (Nat.pos_of_ne_zero F.fits.1)
    (Nat.pos_of_ne_zero (rad_ne _)) (adm_le F hA hB)

end

end CubicKernel.Arith.En
