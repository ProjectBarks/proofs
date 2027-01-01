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

public import OddDegreeKernel.Density.Base
import all OddDegreeKernel.Density.Base

/-! # The density bound -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace DirectPart.D

open Matrix Finset Inputs LayerPart.Lift LayerPart.Density
open LayerPart.Pencil (card_goodSplit_le card_goodIrr_le)

attribute [local instance] Classical.propDecidable

noncomputable section

variable {r : ℕ}

/-- The exponent of `N`. -/
abbrev ex (r : ℕ) : ℕ := pairs (2 * r + 1) + (2 * r + 1) - 1

/-- The slack in the induction. -/
abbrev c4 (r : ℕ) : ℕ := 4 ^ ((2 * r + 1) * (2 * r + 1))

/-- The modulus. -/
abbrev qq {d : ℕ} {R : Req d} (F : Fam R) : ℕ := F.N * rad F.N

/-- The constant in the density bound. -/
def cst (r : ℕ) : ℕ := c4 r * sl2 r 2

/-- The number of isometries modulo `N rad(N)`. -/
theorem iso_le {N : ℕ} [NeZero (N * rad N)] {B : Mat (2 * r + 1) ℤ} (hB : Unimod B) :
    (iso (2 * r + 1) (N * rad N) B).card * N ^ ex r * rad N ^ (2 * r) * ∏ p ∈ N.primeFactors, so' r p ≤
      cst r * (univ : Finset (Gq (2 * r + 1) (N * rad N))).card := by
  have hN : N ≠ 0 := left_ne_zero_of_mul (NeZero.ne (N * rad N))
  have hfull : Full (N * rad N) (rad N) := fun t ht h => by
    rcases ht.dvd_mul.1 h with h | h
    · exact dvd_rad (Nat.mem_primeFactors.2 ⟨ht, h, hN⟩)
    · exact h
  have h1 := ind (q := N * rad N) (0 : Fin (2 * r + 1)) hB N (rad N) hfull (by rw [mul_comm])
  rw [mul_comm (rad N) N, nc_self, nc_self] at h1
  have h1 := h1.trans (Nat.mul_le_mul_right _ (bud_le (d := 2 * r + 1) _ _))
  have h2 := base (q := N * rad N) hB N.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
    (dvd_mul_left _ _)
  have h2 := h2.trans (Nat.mul_le_mul_right _ (prod_sl2_le r _))
  have hpos : 0 < nc (rad N) (univ : Finset (Gq (2 * r + 1) (N * rad N))) := nc_pos univ_nonempty
  unfold rad at *
  unfold cst
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  generalize (iso (2 * r + 1) (N * ∏ p ∈ N.primeFactors, p) B).card = a1 at *
  generalize (univ : Finset (Gq (2 * r + 1) (N * ∏ p ∈ N.primeFactors, p))).card = g1 at *
  generalize nc (∏ p ∈ N.primeFactors, p) (iso (2 * r + 1) (N * ∏ p ∈ N.primeFactors, p) B) = a0 at *
  generalize nc (∏ p ∈ N.primeFactors, p) (univ : Finset (Gq (2 * r + 1) (N * ∏ p ∈ N.primeFactors, p))) = g0 at *
  generalize ∏ p ∈ N.primeFactors, p = m at *
  generalize ∏ p ∈ N.primeFactors, so' r p = s at *
  calc g0 * (a1 * N ^ ex r * m ^ (2 * r) * s) = (a1 * g0 * N ^ ex r) * (m ^ (2 * r) * s) := by ring
    _ ≤ (c4 r * (a0 * g1)) * (m ^ (2 * r) * s) := by gcongr
    _ = (c4 r * g1) * (a0 * m ^ (2 * r) * s) := by ring
    _ ≤ (c4 r * g1) * (sl2 r 2 * g0) := by gcongr
    _ = _ := by ring

section
variable {R : Req (2 * r + 1)} (F : Fam R)

theorem loc_le (hr : 2 ≤ r) {A : Mat (2 * r + 1) ℤ} (hA : Unimod A) {p : ℕ}
    (hp : p ∈ F.N.primeFactors) :
    wt R p * (cnt p fun c => Loc F A p (sm c)) ≤ so' r p := by
  have := Fact.mk (Nat.prime_of_mem_primeFactors hp)
  unfold so'
  by_cases h2 : p = 2
  · subst h2
    have hQ : 2 ∉ R.Qv := fun h => by have := (R.adm 2 h).2.1; omega
    simp only [wt, hQ, ite_false, one_mul, ite_true]
    refine (cnt_le _ _).trans (Nat.pow_le_pow_right two_pos ?_)
    simpa using Fintype.card_subtype_le (fun ij : Fin (2 * r + 1) × Fin (2 * r + 1) => ij.1 ≤ ij.2)
  rw [ite_eq_right h2]
  have hA' := unimod_castM (ZMod p) hA
  have h1 : (castM (ZMod p) A).adjugate * castM (ZMod p) A = 1 := by
    rw [adjugate_mul, hA'.2, one_smul]
  have h1' : castM (ZMod p) A * (castM (ZMod p) A).adjugate = 1 := mul_eq_one_comm.1 h1
  obtain ⟨S, hS, hSQ⟩ := exists_image (p := p) (Loc F A p)
    (fun X => Good F p (castM (ZMod p) A) ((castM (ZMod p) A).adjugate * X))
    (fun c hc => by rwa [Loc, castM_mul, ← adj_castM] at hc)
    (fun X => (castM (ZMod p) A).adjugate * X) (fun X => castM (ZMod p) A * X)
    (fun X => by simp only [← mul_assoc, h1', one_mul])
  rw [← hS]
  by_cases hQ : p ∈ R.Qv
  · obtain ⟨ρ, hρ⟩ := F.split p hQ
    rw [wt, ite_eq_left hQ]
    refine card_goodSplit_le h2 (by omega) (ρ := ρ) hρ hA'.1 hA'.2 S fun U hU => ?_
    obtain ⟨X, hX, rfl⟩ := hSQ U hU
    rwa [Good, ite_eq_left hQ] at hX
  · rw [wt, ite_eq_right hQ, one_mul]
    have hG : ∀ U ∈ S, (castP (ZMod p) (F.res p)).Monic ∧
        (castP (ZMod p) (F.res p)).natDegree = 2 * r + 1 ∧
        LayerPart.Pencil.GoodIrr (castP (ZMod p) (F.res p)) (castM (ZMod p) A) U := fun U hU => by
      obtain ⟨X, hX, rfl⟩ := hSQ U hU
      rwa [Good, ite_eq_right hQ] at hX
    rcases S.eq_empty_or_nonempty with rfl | ⟨U, hU⟩
    · simp
    · exact card_goodIrr_le h2 (hG U hU).1 (hG U hU).2.1 (F.inert p hp hQ) hA'.1 hA'.2 S
        fun U hU => (hG U hU).2.2

end

/-- The residues `x` modulo `q` for which `xᵀ B x` lies in `Φ`. -/
def Ev {d q : ℕ} (Φ : Finset (Mat d (ZMod q))) (B : Mat d ℤ) : Set (Gq d q) :=
  {x | pb (mt x) (cm q B) ∈ Φ}

theorem ev_arith {w a b b' i g n5 m2 s c : ℕ} (h1 : a ≤ i * b) (h2 : b ≤ b')
    (h3 : w * b' ≤ s) (h4 : i * n5 * m2 * s ≤ c * g) : w * a * (n5 * m2) ≤ c * g :=
  calc w * a * (n5 * m2) ≤ w * (i * b') * (n5 * m2) := by
        gcongr; exact h1.trans (Nat.mul_le_mul_left _ h2)
    _ = i * n5 * m2 * (w * b') := by ring
    _ ≤ i * n5 * m2 * s := by gcongr
    _ ≤ _ := h4

theorem card_ev_le {d q : ℕ} [NeZero q] (Φ : Finset (Mat d (ZMod q))) (B : Mat d ℤ) :
    Nat.card (Ev Φ B) ≤ (iso d q B).card * Φ.card := by
  have e : Nat.card (Ev Φ B) = (univ.filter fun x : Gq d q => pb (mt x) (cm q B) ∈ Φ).card := by
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x => by
      simp only [mem_filter, mem_univ, true_and]; rfl)
  rw [e]
  refine card_le_mul_card_image_of_maps_to (f := fun x : Gq d q => pb (mt x) (cm q B))
    (fun x hx => (mem_filter.1 hx).2) _ fun c _ => ?_
  set T := (univ.filter fun x : Gq d q => pb (mt x) (cm q B) ∈ Φ).filter
    fun x => pb (mt x) (cm q B) = c
  rcases T.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · rw [h]; simp
  exact card_le_card_of_injOn (· * x⁻¹)
    (fun y hy => mul_inv_mem_iso ((mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm))
    fun y _ z _ e => mul_right_cancel e

/-- The density bound in `SLₙ(ℤ/q)`. -/
theorem dens_ev_le (hr : 2 ≤ r) {R : Req (2 * r + 1)} (F : Fam R) {A B : Mat (2 * r + 1) ℤ}
    (hA : Unimod A) (hB : Unimod B) :
    (Nat.card (Ev (Phi F A) B) : ℝ) / Nat.card (Gq (2 * r + 1) (qq F)) ≤
      cst r * (1 / 2 : ℝ) ^ R.Qv.card * F.vol := by
  have : NeZero (qq F) := ⟨(q_pos F).ne'⟩
  have h3 := prod_le_prod fun p hp => loc_le F hr hA hp
  simp only [prod_mul_distrib, prod_wt] at h3
  have h := real_arith (x' := Nat.card (Ev (Phi F A) B)) (by positivity) (pow_pos (N_pos F) _)
    (pow_pos (rad_pos _) _) (card_pos.2 univ_nonempty) le_rfl
    (ev_arith (card_ev_le (Phi F A) B) (card_image_le.trans (cnt_Sel_le F A)) h3 (iso_le hB))
  rw [Nat.card_eq_fintype_card (α := Gq (2 * r + 1) (qq F)), ← card_univ, Fam.vol,
    Nat.add_sub_cancel, div_pow, one_pow]
  push_cast at h
  exact h

end

end DirectPart.D
