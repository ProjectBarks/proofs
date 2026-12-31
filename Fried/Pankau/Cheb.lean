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

public import Mathlib

@[expose] public section

set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option linter.all false

namespace Fried.Pankau

open Polynomial

/-- Consecutive pairs of the sequence `c₀ = 2, c₁ = x, cₖ₊₂ = x cₖ₊₁ - cₖ`. -/
def chebP {R : Type*} [Ring R] (x : R) : ℕ → R × R
  | 0 => (2, x)
  | k + 1 => ((chebP x k).2, x * (chebP x k).2 - (chebP x k).1)

def cheb {R : Type*} [Ring R] (x : R) (k : ℕ) : R := (chebP x k).1

lemma cheb_zero {R : Type*} [Ring R] (x : R) : cheb x 0 = 2 := rfl
lemma cheb_one {R : Type*} [Ring R] (x : R) : cheb x 1 = x := rfl
lemma cheb_succ_succ {R : Type*} [Ring R] (x : R) (k : ℕ) :
    cheb x (k + 2) = x * cheb x (k + 1) - cheb x k := rfl

lemma cheb_ind {motive : ℕ → Prop} (h0 : motive 0) (h1 : motive 1)
    (hs : ∀ k, motive k → motive (k + 1) → motive (k + 2)) (k : ℕ) : motive k := by
  suffices motive k ∧ motive (k + 1) from this.1
  induction k with
  | zero => exact ⟨h0, h1⟩
  | succ k ih => exact ⟨ih.2, hs k ih.1 ih.2⟩

lemma map_cheb {R S F : Type*} [Ring R] [Ring S] [FunLike F R S] [RingHomClass F R S] (f : F)
    (x : R) (k : ℕ) : f (cheb x k) = cheb (f x) k := by
  induction k using cheb_ind with
  | h0 => rw [cheb_zero, cheb_zero, map_ofNat]
  | h1 => rfl
  | hs k a b => rw [cheb_succ_succ, cheb_succ_succ, map_sub, map_mul, a, b]

lemma cheb_add_inv {K : Type*} [Field K] {z : K} (hz : z ≠ 0) (k : ℕ) :
    cheb (z + z⁻¹) k = z ^ k + z⁻¹ ^ k := by
  induction k using cheb_ind with
  | h0 => rw [cheb_zero]; ring
  | h1 => rw [cheb_one]; ring
  | hs k a b =>
    rw [cheb_succ_succ, a, b]
    have := mul_inv_cancel₀ hz
    linear_combination (z ^ k + z⁻¹ ^ k) * this

lemma cheb_at_zero_bound (k : ℕ) : |((cheb (0 : ℤ) k : ℤ) : ℝ)| ≤ 2 := by
  have : chebP (0 : ℤ) (k % 4) = chebP (0 : ℤ) k := by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 4
      · rw [Nat.mod_eq_of_lt hk]
      · obtain ⟨j, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
        rw [Nat.add_mod_right, ih j (by omega)]
        simp [chebP]
  rw [cheb, ← this]
  have : k % 4 < 4 := Nat.mod_lt _ (by norm_num)
  generalize k % 4 = r at *
  interval_cases r <;> norm_num [chebP]

/-- Along an arithmetic progression, `cheb x k - cheb 0 k` is divisible by `D` in `ℤ[x]`. -/
lemma cheb_periodic {f : ℤ[X]} (hf : f.Monic) (D : ℕ) (hD : 0 < D) :
    ∃ k0 : ℕ, 0 < k0 ∧ ∀ m : ℕ, ∃ g : ℤ[X],
      f ∣ cheb (X : ℤ[X]) (k0 * m) - C (cheb (0 : ℤ) (k0 * m)) - C (D : ℤ) * g := by
  have : NeZero D := ⟨hD.ne'⟩
  let π := Int.castRingHom (ZMod D)
  let fb := f.map π
  have hfb : fb.Monic := hf.map π
  have := hfb.finite_adjoinRoot
  have : Finite (AdjoinRoot fb) := Module.finite_of_finite (ZMod D)
  let x := AdjoinRoot.root fb
  let step : (AdjoinRoot fb × AdjoinRoot fb) × (ZMod D × ZMod D) →
      (AdjoinRoot fb × AdjoinRoot fb) × (ZMod D × ZMod D) :=
    fun s => ((s.1.2, x * s.1.2 - s.1.1), (s.2.2, 0 * s.2.2 - s.2.1))
  have hinj : Function.Injective step := by
    rintro ⟨⟨a, b⟩, c, d⟩ ⟨⟨a', b'⟩, c', d'⟩ h
    simp only [step, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, h1⟩, rfl, h2⟩ := h
    simp_all
  have hit : ∀ k, step^[k] ((2, x), (2, 0)) = (chebP x k, chebP (0 : ZMod D) k) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl
  obtain ⟨k0, hk0, hper⟩ := hinj.mem_periodicPts ((2, x), (2, 0))
  refine ⟨k0, hk0, fun m => ?_⟩
  have h := (hper.mul_const m).eq
  rw [hit] at h
  simp only [Prod.mk.injEq] at h
  set p : ℤ[X] := cheb (X : ℤ[X]) (k0 * m) - C (cheb (0 : ℤ) (k0 * m)) with hp
  have h1 : AdjoinRoot.mk fb (p.map π) = 0 := by
    have a1 : AdjoinRoot.mk fb ((cheb (X : ℤ[X]) (k0 * m)).map π) = 2 := by
      rw [← coe_mapRingHom, map_cheb, map_cheb, coe_mapRingHom, map_X]; exact congrArg Prod.fst h.1
    have a2 : ((cheb (0 : ℤ) (k0 * m) : ℤ) : ZMod D) = 2 := by
      have := map_cheb π (0 : ℤ) (k0 * m)
      rw [map_zero] at this
      exact this.trans (congrArg Prod.fst h.2)
    rw [hp, Polynomial.map_sub, map_sub, a1, map_C, AdjoinRoot.mk_C]
    change 2 - AdjoinRoot.of fb ((cheb (0 : ℤ) (k0 * m) : ℤ) : ZMod D) = 0
    rw [a2, map_ofNat, sub_self]
  have h2 : (p %ₘ f).map π = 0 := by
    rw [map_modByMonic π hf]
    exact (modByMonic_eq_zero_iff_dvd hfb).2 (AdjoinRoot.mk_eq_zero.1 h1)
  obtain ⟨g, hg⟩ : C (D : ℤ) ∣ p %ₘ f := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    have := congrArg (fun q => q.coeff i) h2
    simp only [coeff_map, coeff_zero] at this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this
  refine ⟨g, p /ₘ f, ?_⟩
  rw [← hg]
  linear_combination -(modByMonic_add_div p f)

end Fried.Pankau
