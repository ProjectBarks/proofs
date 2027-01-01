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

public import FunctionFieldKernel.Approx.Ctx

/-!
# Weak approximation for `SL₁(D)`

For `g` with `nrd (1 + g) ≠ 0` one has `g = x² / nrd x` with `x = 1 + g`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace KernelCore.Approx

open IsDedekindDomain
open KernelCore.Algebra (Q sc coord ofCoord coord_sub coord_ofCoord Bd bd_zero exists_bd nadd_le_of
  nsub_le_of nmul_le emb pi norm_pi_pos qinv mul_star_self sc_mul mul_sc sc_smul nrd_add
  trd_mul_comm norm_eq_of_sub_lt)

section Field

variable {F : Type} [Field F] {a b : F}

/-- `x² / nrd x`. -/
def sqn (x : Q F a b) : Q F a b := (nrd x)⁻¹ • (x * x)

theorem nrd_sqn {x : Q F a b} (h : nrd x ≠ 0) : nrd (sqn x) = 1 := by
  rw [sqn, KernelCore.Algebra.nrd_smul, nrd_mul]; field_simp

theorem nrd_one_add (g : SL1 a b) : nrd (1 + g.val) = 2 + trd g.val := by
  rw [nrd_add, nrd_one, g.norm_eq, one_mul, KernelCore.Algebra.trd_star]; ring

theorem sqn_one_add (g : SL1 a b) (h : nrd (1 + g.val) ≠ 0) : sqn (1 + g.val) = g.val := by
  rw [sqn, inv_smul_eq_iff₀ h, nrd_one_add, KernelCore.Algebra.sq_eq (1 + g.val), nrd_one_add]
  have : trd (1 + g.val) = 2 + trd g.val := by simp
  rw [this, smul_add, show (2 + trd g.val) • (1 : Q F a b) = sc (2 + trd g.val) by
    rw [← sc_mul, mul_one]]; abel

/-- The polynomial controlling `nrd (1 + sqn (t + e) g)`. -/
def poly (e g : Q F a b) : Polynomial F :=
  Polynomial.C (2 + trd g) * Polynomial.X ^ 2 + Polynomial.C (2 * trd (e * g)) * Polynomial.X +
    Polynomial.C (bil e e * (trd g - 2))

theorem eval_poly {e : Q F a b} (he : e.re = 0) (g : Q F a b) (t : F) :
    (poly e g).eval t = trd ((sc t + e) * (sc t + e) * g) + 2 * nrd (sc t + e) := by
  simp [poly, trd, nrd, bil, he]; ring

theorem poly_ne_zero [NeZero (2 : F)] {e : Q F a b} (hδ : bil e e ≠ 0) (g : Q F a b) :
    poly e g ≠ 0 := fun h => by
  have h0 : bil e e * (trd g - 2) = 0 := by simpa [poly] using congrArg (Polynomial.eval 0) h
  have h1 : (2 + trd g) + 2 * trd (e * g) + bil e e * (trd g - 2) = 0 := by
    simpa [poly] using congrArg (Polynomial.eval 1) h
  have h2 : (2 + trd g) - 2 * trd (e * g) + bil e e * (trd g - 2) = 0 := by
    have := congrArg (Polynomial.eval (-1)) h
    simp [poly] at this; linear_combination this
  have h3 := (mul_eq_zero.1 h0).resolve_left hδ
  have : (4 : F) * 2 = 0 := by linear_combination h1 + h2 - 2 * h0 - 2 * h3
  exact mul_ne_zero four_ne_zero' two_ne' this

end Field

section Local

variable {F : Type} [NormedField F] [IsUltrametricDist F] {a b : F}

/-- Continuity of `sqn` at `1 + g`. -/
theorem exists_sqn_near (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (g : SL1 a b)
    (h : nrd (1 + g.val) ≠ 0) {t : ℝ} (ht : 0 < t) :
    ∃ s > 0, ∀ y : Q F a b, Bd s (y - (1 + g.val)) →
      nrd y ≠ 0 ∧ Bd t (star g.val * sqn y - 1) := by
  set x := 1 + g.val with hx
  obtain ⟨C₀, -, hC₀⟩ := exists_bd x
  obtain ⟨C₁, -, hC₁⟩ := exists_bd (star g.val)
  set C := max 1 (max C₀ C₁)
  have hC1 : 1 ≤ C := le_max_left _ _
  have hC : 0 < C := one_pos.trans_le hC1
  have hxC : Bd C x := hC₀.mono (le_max_of_le_right (le_max_left _ _))
  have hgC : Bd C (star g.val) := hC₁.mono (le_max_of_le_right (le_max_right _ _))
  have hN : 0 < ‖nrd x‖ := norm_pos_iff.2 h
  set s := min 1 (min (‖nrd x‖ / (2 * C)) (t * ‖nrd x‖ / (C * C)))
  have hs : 0 < s := by positivity
  refine ⟨s, hs, fun y hy => ?_⟩
  have hs1 : s ≤ 1 := min_le_left _ _
  have hs2 : C * s < ‖nrd x‖ := by
    have : s ≤ ‖nrd x‖ / (2 * C) := min_le_of_right_le (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at this; nlinarith
  have hs3 : C * (s * C) ≤ ‖nrd x‖ * t := by
    have : s ≤ t * ‖nrd x‖ / (C * C) := min_le_of_right_le (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this; nlinarith
  have hyC : Bd C y := by simpa using (hy.mono (hs1.trans hC1)).add hxC
  have hn : ‖nrd y - nrd x‖ ≤ s * C := by
    have e : nrd y - nrd x = nrd (y - x) + trd (x * star (y - x)) := by
      have := nrd_add x (y - x)
      rw [add_sub_cancel] at this
      rw [this]; ring
    rw [e]
    refine nadd_le_of ((bd_nrd ha hb hy).trans ?_) ?_
    · exact mul_le_mul_of_nonneg_left (hs1.trans hC1) hs.le
    · rw [mul_comm s]; exact (bd_mul ha hb hxC (bd_star hy)).trd
  have hny : ‖nrd y‖ = ‖nrd x‖ := norm_eq_of_sub_lt (by rw [mul_comm] at hn; linarith)
  have hny0 : nrd y ≠ 0 := norm_pos_iff.1 (hny ▸ hN)
  refine ⟨hny0, ?_⟩
  have h0 : star g.val * (x * x) = sc (nrd x) := by
    have : x * x = nrd x • g.val := by
      rw [← sqn_one_add g h, sqn, smul_inv_smul₀ h]
    rw [this, mul_smul_comm, star_mul_self, g.norm_eq, map_one, ← sc_mul, mul_one]
  have e : star g.val * sqn y - 1 =
      (nrd y)⁻¹ • (star g.val * ((y - x) * y + x * (y - x)) - sc (nrd y - nrd x)) := by
    rw [show (y - x) * y + x * (y - x) = y * y - x * x by noncomm_ring, mul_sub, h0, sqn,
      mul_smul_comm, smul_sub, smul_sub, KernelCore.Algebra.sc_sub, smul_sub, sc_smul, sc_smul,
      inv_mul_cancel₀ hny0, KernelCore.Algebra.sc_one]
    abel
  rw [e]
  have hd : Bd (s * C) ((y - x) * y + x * (y - x)) :=
    (bd_mul ha hb hy hyC).add (mul_comm C s ▸ bd_mul ha hb hxC hy)
  have := ((bd_mul ha hb hgC hd).sub
    (bd_sc (hn.trans (le_mul_of_one_le_left (by positivity) hC1)))).smul (nrd y)⁻¹
  refine this.mono ?_
  rw [norm_inv, hny, inv_mul_le_iff₀ hN]; exact hs3

end Local

variable {k : Type} [Field k] [FFld k]

/-- A common positive lower bound. -/
theorem exists_pos_le {ι : Type} (V : Finset ι) (f : ι → ℝ) (h : ∀ v ∈ V, 0 < f v) :
    ∃ s > 0, ∀ v ∈ V, s ≤ f v := by
  rcases V.eq_empty_or_nonempty with rfl | hV
  · exact ⟨1, one_pos, by simp⟩
  obtain ⟨w, hw, hmin⟩ := V.exists_min_image f hV
  exact ⟨f w, h w hw, hmin⟩

namespace Ctx

variable {X : Ctx k}

theorem loc_sqn (v : Place k) (x : X.D) : X.loc v (sqn x) = sqn (X.loc v x) := by
  rw [sqn, sqn, loc_smul, map_inv₀, nrd_loc, map_mul]

theorem weak_D (V : Finset (Place k)) (x : ∀ v, X.Dv v) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : X.D, ∀ v ∈ V, Bd ε (X.loc v y - x v) := by
  choose y hy using fun i : Fin 4 => weak_k V (fun v => coord (x v) i) hε
  exact ⟨ofCoord y, fun v hv i => by
    rw [coord_sub, coord_loc, coord_ofCoord]; exact hy i v hv⟩

theorem weak_aux (V : Finset (Place k)) (g : ∀ v, X.Gv v) (n : ℕ)
    (hg : ∀ v ∈ V, nrd (1 + (g v).val) ≠ 0) :
    ∃ r : X.G, ∀ v ∈ V, (g v)⁻¹ * X.toLoc v r ∈ X.K v n := by
  have : ∀ v : V, ∃ s > 0, ∀ y : X.Dv v, Bd s (y - (1 + (g v).val)) →
      nrd y ≠ 0 ∧ Bd (‖pi v.1‖ ^ n) (star (g v).val * sqn y - 1) := fun v =>
    exists_sqn_near (X.ia v) (X.ib v) (g v) (hg v v.2) (pow_pos (norm_pi_pos _) _)
  choose s hs hsv using this
  obtain ⟨ε, hε, hεv⟩ := exists_pos_le Finset.univ s fun v _ => hs v
  rcases V.eq_empty_or_nonempty with rfl | ⟨w, hw⟩
  · exact ⟨1, by simp⟩
  obtain ⟨y, hy⟩ := weak_D V (fun v => 1 + (g v).val) hε
  have key := fun v (hv : v ∈ V) => hsv ⟨v, hv⟩ _ ((hy v hv).mono (hεv _ (Finset.mem_univ _)))
  have hy0 : nrd y ≠ 0 := fun h0 => (key w hw).1 (by rw [nrd_loc, h0, map_zero])
  refine ⟨⟨sqn y, nrd_sqn hy0⟩, fun v hv => mem_cong_of_le (pow_pi_le_one v n) ?_⟩
  change Bd _ (star (g v).val * X.loc v (sqn y) - 1)
  rw [loc_sqn]; exact (key v hv).2

/-- A global element making every local target good. -/
theorem exists_good (V : Finset (Place k)) (g : ∀ v, X.Gv v) :
    ∃ h : X.G, ∀ v ∈ V, nrd (1 + (X.toLoc v h * g v).val) ≠ 0 := by
  let e : X.D := ⟨0, 1, 0, 0⟩
  have hδ : bil e e ≠ 0 := bil_self_ne X.div rfl fun h => one_ne_zero (congrArg (·.imI) h)
  have hfin : ∀ v ∈ V, {t : k | (poly (X.loc v e) (g v).val).eval (emb v t) = 0}.Finite :=
    fun v _ => (Polynomial.finite_setOfPred_isRoot (poly_ne_zero (e := X.loc v e)
      (by rw [show bil (X.loc v e) (X.loc v e) = emb v (bil e e) by
            simp only [bil, map_add, map_sub, map_mul]; rfl]
          exact (map_ne_zero _).2 hδ) _)).preimage (emb v).injective.injOn
  have : Infinite k := .of_injective _ (OInt.coe_injective (k := k))
  obtain ⟨t, ht⟩ := (V.finite_toSet.biUnion hfin).exists_notMem
  have he : e.re = 0 := rfl
  have hy0 : nrd (sc (t : k) + e) ≠ 0 := X.div _ fun h =>
    one_ne_zero (show (1 : k) = 0 by simpa [e] using congrArg (·.imI) h)
  refine ⟨⟨sqn (sc (t : k) + e), nrd_sqn hy0⟩, fun v hv h0 => ht (Set.mem_iUnion₂.2 ⟨v, hv, ?_⟩)⟩
  have hle : (X.loc v e).re = 0 := map_zero _
  have hl : X.loc v (sc (t : k) + e) = sc (emb v t) + X.loc v e := by
    rw [map_add, loc_sc]
  have hn : nrd (sc (emb v t) + X.loc v e) ≠ 0 := by
    rw [← hl, nrd_loc]; exact (map_ne_zero _).2 hy0
  change (poly (X.loc v e) (g v).val).eval (emb v t) = 0
  rw [eval_poly hle]
  rw [nrd_one_add, SL1.val_mul, val_toLoc] at h0
  change 2 + trd (X.loc v (sqn _) * _) = 0 at h0
  rw [loc_sqn, hl, sqn, smul_mul_assoc, KernelCore.Algebra.trd_smul] at h0
  linear_combination nrd (sc (emb v t) + X.loc v e) * h0 -
    trd ((sc (emb v t) + X.loc v e) * (sc (emb v t) + X.loc v e) * (g v).val) *
      mul_inv_cancel₀ hn

/-- **Weak approximation** for `SL₁(D)` at finitely many finite places. -/
theorem weak (V : Finset (Place k)) (g : ∀ v, X.Gv v) (n : ℕ) :
    ∃ r : X.G, ∀ v ∈ V, (g v)⁻¹ * X.toLoc v r ∈ X.K v n := by
  obtain ⟨h, hh⟩ := exists_good V g
  obtain ⟨r, hr⟩ := weak_aux V (fun v => X.toLoc v h * g v) n hh
  exact ⟨h⁻¹ * r, fun v hv => by simpa [mul_assoc] using hr v hv⟩

end Ctx

end KernelCore.Approx

end
