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

public import DegreeSixKernel.Imports
public import DegreeSixKernel.LayerExclusion.L.Quad
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-!
# The linear algebra of Lemma 23

A family of independent subspaces `Z x`, `x ∈ G`, permuted by operators `t`, `s`, `c` through multiplication by `a`, by `b` and through `σ`.
-/

namespace LayerExclusion.L

open Finset Module

set_option linter.unusedSectionVars false

variable {G : Type*} [CommGroup G] [Finite G] {k V : Type*} [Field k] [AddCommGroup V]
  [Module k V]

/-- The sum of `t^j w` over one period. -/
def orbitSum (t : Module.End k V) (r : ℕ) (w : V) : V := ∑ j ∈ range r, (t ^ j) w

theorem orbitSum_fixed {t : Module.End k V} {r : ℕ} {w : V} (h : (t ^ r) w = w) :
    t (orbitSum t r w) = orbitSum t r w := by
  have h1 := sum_range_succ' (fun j => (t ^ j) w) r
  rw [sum_range_succ, h] at h1
  simp only [pow_zero, one_apply_eq_self] at h1
  rw [orbitSum, map_sum]
  simp only [pow_succ', mul_apply_eq_comp] at h1
  exact (add_right_cancel h1).symm

theorem pow_apply_mem {Z : G → Submodule k V} {t : Module.End k V} {a : G}
    (ht : ∀ x, ∀ w ∈ Z x, t w ∈ Z (a * x)) (j : ℕ) {x : G} {w : V} (hw : w ∈ Z x) :
    (t ^ j) w ∈ Z (a ^ j * x) := by
  induction j with
  | zero => simpa using hw
  | succ j ih =>
    rw [pow_succ' t, mul_apply_eq_comp, pow_succ' a, mul_assoc]; exact ht _ _ ih

/-- **Lemma 23**, abstract form. If `t` permutes the independent nonzero subspaces `Z x`
along the cycles of `a`, `t^(orderOf a)` fixes them, `s` and `c` permute them through `b`
and `σ`, and `S` is a quadruple family, then `(c - 1)(s - 1)` has rank at least `|S|` on the
fixed space of `t`. -/
theorem le_rank_quad [FiniteDimensional k V] {Z : G → Submodule k V} (hZ : iSupIndep Z)
    (hne : ∀ x, Z x ≠ ⊥) {t s c : Module.End k V} {a b : G} {σ : G → G} {S : Finset G}
    (hS : IsQuadFamily a b σ S) (hσ : ∀ x y, cyc a x = cyc a y → cyc a (σ x) = cyc a (σ y))
    (ht : ∀ x, ∀ w ∈ Z x, t w ∈ Z (a * x)) (hs : ∀ x, ∀ w ∈ Z x, s w ∈ Z (b * x))
    (hc : ∀ x, ∀ w ∈ Z x, c w ∈ Z (σ x))
    (hfix : ∀ x, ∀ w ∈ Z x, (t ^ orderOf a) w = w) :
    S.card ≤ finrank k (LinearMap.range
      (((c - 1) * (s - 1) : Module.End k V) ∘ₗ (LinearMap.ker (t - 1)).subtype)) := by
  classical
  choose w hw hw0 using fun x => (Submodule.ne_bot_iff (Z x)).1 (hne x)
  set r := orderOf a with hr
  obtain ⟨m, hm⟩ : ∃ m, r = m + 1 := ⟨r - 1, by have : 0 < r := orderOf_pos a; omega⟩
  let u : S → V := fun x => orbitSum t r (w x)
  have hu : ∀ x, u x ∈ LinearMap.ker (t - 1) := fun x => by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero]
    exact orbitSum_fixed (hfix _ _ (hw _))
  let f : S → V := fun x => ((c - 1) * (s - 1) : Module.End k V) (u x)
  -- the sum of the components away from `S`
  let R : Submodule k V := ⨆ y ∈ {y : G | y ∉ S}, Z y
  have hR : ∀ y, y ∉ S → ∀ z ∈ Z y, z ∈ R := fun y hy z hz =>
    (le_iSup₂ (f := fun y (_ : y ∈ {y : G | y ∉ S}) => Z y) y hy) hz
  have hnot : ∀ x ∈ S, ∀ (p : Bool × Bool) (y : G), p ≠ (false, false) →
      cyc a y = cyc a (quad b σ x p) → y ∉ S := fun x hx p y hp h hy =>
    hp (hS.cyc_eq hx hy (q := (false, false)) h.symm).2
  have hfu : ∀ x : S, f x - w x ∈ R := by
    rintro ⟨x, hx⟩
    have h1 : u ⟨x, hx⟩ - w x ∈ R := by
      simp only [u, orbitSum, hm, sum_range_succ', pow_zero, one_apply_eq_self,
        add_sub_cancel_right]
      refine R.sum_mem fun j hj => hR _ (fun hy => ?_) _ (pow_apply_mem ht (j + 1) (hw x))
      have := (hS.cyc_eq hy hx (p := (false, false)) (q := (false, false))
        (cyc_pow_mul a x (j + 1))).1
      rw [mul_eq_right] at this
      have := orderOf_le_of_pow_eq_one (Nat.succ_pos j) this
      rw [mem_range] at hj; omega
    have hsum : ∀ (T : Module.End k V) (τ : G → G) (p : Bool × Bool), p ≠ (false, false) →
        (∀ y, ∀ z ∈ Z y, T z ∈ Z (τ y)) →
        (∀ j, cyc a (τ (a ^ j * x)) = cyc a (quad b σ x p)) → T (u ⟨x, hx⟩) ∈ R := by
      intro T τ p hp hT hτ
      simp only [u, orbitSum, map_sum]
      exact R.sum_mem fun j _ => hR _ (hnot x hx p _ hp (hτ j)) _
        (hT _ _ (pow_apply_mem ht j (hw x)))
    have h2 := hsum s (b * ·) (false, true) (by simp) hs
      fun j => cyc_mul_congr b (cyc_pow_mul a x j)
    have h3 := hsum c σ (true, false) (by simp) hc fun j => hσ _ _ (cyc_pow_mul a x j)
    have h4 := hsum (c * s) (fun y => σ (b * y)) (true, true) (by simp)
      (fun y z hz => hc _ _ (hs y z hz))
      fun j => hσ _ _ (cyc_mul_congr b (cyc_pow_mul a x j))
    have : f ⟨x, hx⟩ - w x = (c * s) (u ⟨x, hx⟩) - c (u ⟨x, hx⟩) - s (u ⟨x, hx⟩) +
        (u ⟨x, hx⟩ - w x) := by
      simp only [f, mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self, map_sub]
      abel
    rw [this]
    exact R.add_mem (R.sub_mem (R.sub_mem h4 h3) h2) h1
  have hli : LinearIndependent k f := by
    rw [Fintype.linearIndependent_iff]
    intro l hl x
    by_contra hx
    have hrest : ∑ y ∈ univ.erase x, l y • w y ∈ ⨆ y ∈ {y : G | y ≠ x}, Z y :=
      Submodule.sum_mem _ fun y hy =>
        (le_iSup₂ (f := fun y (_ : y ∈ {y : G | y ≠ x}) => Z y) y
          fun e => (mem_erase.1 hy).1 (Subtype.ext e)) ((Z _).smul_mem _ (hw y))
    have hdiff : ∑ y, l y • (f y - w y) ∈ ⨆ y ∈ {y : G | y ≠ x}, Z y :=
      (biSup_mono fun y hy e => hy (e ▸ x.2) :
        R ≤ ⨆ y ∈ {y : G | y ≠ x}, Z y) (R.sum_mem fun y _ => R.smul_mem _ (hfu y))
    have hmem : l x • w x ∈ ⨆ y ∈ {y : G | y ≠ x}, Z y := by
      have : l x • w x = ∑ y, l y • f y - ∑ y, l y • (f y - w y) -
          ∑ y ∈ univ.erase x, l y • w y := by
        rw [← sum_sub_distrib, ← add_sum_erase _ _ (mem_univ x)]
        simp [smul_sub]
      rw [this, hl]
      exact sub_mem (sub_mem (zero_mem _) hdiff) hrest
    have := (Submodule.disjoint_def.1 (hZ.disjoint_biSup (x := (x : G))
      (y := {y : G | y ≠ x}) (by simp))) _ ((Z _).smul_mem _ (hw x)) hmem
    exact (smul_eq_zero.1 this).elim hx (hw0 x)
  calc S.card = Fintype.card S := (Fintype.card_coe S).symm
    _ = finrank k (Submodule.span k (Set.range f)) := (finrank_span_eq_card hli).symm
    _ ≤ _ := Submodule.finrank_mono (Submodule.span_le.2 (by
      rintro _ ⟨x, rfl⟩; exact ⟨⟨u x, hu x⟩, rfl⟩))

end LayerExclusion.L
end
