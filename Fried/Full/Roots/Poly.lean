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

public import Fried.Core.Conjugates

/-! The polynomial `χ` of Lemma 7.3 and the integral span of the powers of its roots. -/

@[expose] public section


namespace Fried.Full.Roots

open Finset Polynomial Fried.Core

noncomputable section

/-- `χ` is monic of degree `|S|` with unit constant term and vanishes on `S`. -/
structure IsChi (χ : ℤ[X]) (S : Finset ℂ) : Prop where
  monic : χ.Monic
  unit : IsUnit (χ.coeff 0)
  deg : χ.natDegree = S.card
  root : ∀ z ∈ S, aeval z χ = 0

theorem natDegree_minpoly_int {x : ℝ} (hx : IsIntegral ℤ x) :
    (minpoly ℤ x).natDegree = degree x := by
  rw [degree, minpoly_rat_eq hx, (minpoly.monic hx).natDegree_map]

theorem aeval_minpoly_int {x : ℝ} (hx : IsIntegral ℤ x) {z : ℂ} (hz : z ∈ conjs x) :
    aeval z (minpoly ℤ x) = 0 :=
  isConj_aeval_eq_zero_int ((mem_conjs hx.tower_top).1 hz) (minpoly.aeval ℤ x)

theorem exists_chi {x : ℝ} (hx : IsIntegral ℤ x) (hi : IsIntegral ℤ x⁻¹) (hx0 : x ≠ 0) :
    ∃ χ, IsChi χ (conjs x ∪ conjs x⁻¹) := by
  classical
  have hq : IsIntegral ℚ x := hx.tower_top
  have hqi : IsIntegral ℚ x⁻¹ := hi.tower_top
  by_cases hr : IsConj x ((x⁻¹ : ℝ) : ℂ)
  · have : conjs x⁻¹ = conjs x := by
      ext z; rw [mem_conjs hqi, mem_conjs hq, isConj_trans hq hr]
    rw [this, union_self]
    exact ⟨_, minpoly.monic hx, isUnit_coeff_zero_minpoly hx hi hx0,
      by rw [natDegree_minpoly_int hx, card_conjs hq], fun z => aeval_minpoly_int hx⟩
  · have hd : Disjoint (conjs x) (conjs x⁻¹) := by
      rw [Finset.disjoint_left]
      intro z h1 h2
      rw [mem_conjs hq] at h1; rw [mem_conjs hqi] at h2
      apply hr
      rw [isConj_ofReal_iff, (isConj_iff_minpoly_eq hq).1 h1,
        ← (isConj_iff_minpoly_eq hqi).1 h2, minpoly.aeval]
    refine ⟨_, (minpoly.monic hx).mul (minpoly.monic hi), ?_, ?_, fun z hz => ?_⟩
    · rw [mul_coeff_zero]
      exact (isUnit_coeff_zero_minpoly hx hi hx0).mul
        (isUnit_coeff_zero_minpoly hi (by rwa [inv_inv]) (inv_ne_zero hx0))
    · rw [natDegree_mul (minpoly.ne_zero hx) (minpoly.ne_zero hi), card_union_of_disjoint hd,
        natDegree_minpoly_int hx, natDegree_minpoly_int hi, card_conjs hq, card_conjs hqi]
    · rw [map_mul]
      rcases mem_union.1 hz with h | h
      · rw [aeval_minpoly_int hx h, zero_mul]
      · rw [aeval_minpoly_int hi h, mul_zero]

/-- The integral span of the powers `0, …, d - 1`. -/
def powSpan {Θ : Type} (b : Θ → ℂ) (d : ℕ) : Submodule ℤ (Θ → ℂ) :=
  Submodule.span ℤ (Set.range fun l : Fin d => fun θ => b θ ^ (l : ℕ))

theorem mem_powSpan {Θ : Type} {b : Θ → ℂ} {d : ℕ} {f : Θ → ℂ} :
    f ∈ powSpan b d ↔ ∃ c : ℕ → ℤ, ∀ θ, f θ = ∑ l ∈ range d, (c l : ℂ) * b θ ^ l := by
  rw [powSpan, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨fun l => if h : l < d then c ⟨l, h⟩ else 0, fun θ => ?_⟩
    rw [← Fin.sum_univ_eq_sum_range (fun l => ((if h : l < d then c ⟨l, h⟩ else 0 : ℤ) : ℂ) * b θ ^ l)]
    simp
  · rintro ⟨c, hc⟩
    refine ⟨fun l => c l, funext fun θ => ?_⟩
    rw [hc, ← Fin.sum_univ_eq_sum_range (fun l => (c l : ℂ) * b θ ^ l)]
    simp

theorem pow_mem_powSpan {Θ : Type} (b : Θ → ℂ) {d l : ℕ} (hl : l < d) :
    (fun θ => b θ ^ l) ∈ powSpan b d := Submodule.subset_span ⟨⟨l, hl⟩, rfl⟩

theorem mul_mem_powSpan {Θ : Type} {b : Θ → ℂ} {d : ℕ} {g f : Θ → ℂ}
    (hg : ∀ l < d, g * (fun θ => b θ ^ l) ∈ powSpan b d) (hf : f ∈ powSpan b d) :
    g * f ∈ powSpan b d := by
  induction hf using Submodule.span_induction with
  | mem x hx => obtain ⟨l, rfl⟩ := hx; exact hg l l.2
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul a x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ a hx

/-- Every integral power of the roots of a monic polynomial with unit constant term is an
integral combination of the powers below its degree. -/
theorem zpow_mem_powSpan {Θ : Type} (b : Θ → ℂ) (hb : ∀ θ, b θ ≠ 0) {χ : ℤ[X]} (hm : χ.Monic)
    (hu : IsUnit (χ.coeff 0)) (hr : ∀ θ, aeval (b θ) χ = 0) (k : ℤ) :
    (fun θ => b θ ^ k) ∈ powSpan b χ.natDegree := by
  set d := χ.natDegree with hd
  let w : ℤ → Θ → ℂ := fun k θ => b θ ^ k
  have wadd : ∀ k l, w (k + l) = w k * w l := fun k l => by ext θ; simp [w, zpow_add₀ (hb θ)]
  have wnat : ∀ l : ℕ, w l = fun θ => b θ ^ l := fun l => by ext θ; simp [w]
  have rel : ∀ θ, ∑ l ∈ range d, (χ.coeff l : ℂ) * b θ ^ l + b θ ^ d = 0 := fun θ => by
    have := hr θ
    rw [aeval_eq_sum_range, sum_range_succ, ← hd, hm.coeff_natDegree] at this
    simpa using this
  have top : (fun θ => b θ ^ d) ∈ powSpan b d :=
    mem_powSpan.2 ⟨fun l => -χ.coeff l, fun θ => by
      simp only [Int.cast_neg, neg_mul, sum_neg_distrib]
      linear_combination rel θ⟩
  obtain ⟨u, hu⟩ := hu
  have bot : w (-1) ∈ powSpan b d :=
    mem_powSpan.2 ⟨fun l => -((u⁻¹ : ℤˣ) : ℤ) * χ.coeff (l + 1), fun θ => by
      have h := hr θ
      rw [aeval_eq_sum_range, sum_range_succ'] at h
      have hui : (((u⁻¹ : ℤˣ) : ℤ) : ℂ) * (χ.coeff 0 : ℂ) = 1 := by
        rw [← hu]; exact_mod_cast u.inv_mul
      have hs : ∑ l ∈ range d, ((-(((u⁻¹ : ℤˣ) : ℤ)) * χ.coeff (l + 1) : ℤ) : ℂ) * b θ ^ l =
          -(((u⁻¹ : ℤˣ) : ℤ) : ℂ) * ∑ l ∈ range d, (χ.coeff (l + 1) : ℂ) * b θ ^ l := by
        rw [mul_sum]; exact sum_congr rfl fun l _ => by push_cast; ring
      have h' : b θ * ∑ l ∈ range d, (χ.coeff (l + 1) : ℂ) * b θ ^ l + χ.coeff 0 = 0 := by
        rw [← h, mul_sum]; simp only [zsmul_eq_mul, pow_zero, mul_one]
        congr 1; exact sum_congr rfl fun l _ => by ring
      have := hb θ
      change b θ ^ (-1 : ℤ) = _
      rw [hs, zpow_neg_one]
      apply inv_eq_of_mul_eq_one_right
      linear_combination (-(((u⁻¹ : ℤˣ) : ℤ) : ℂ)) * h' + hui⟩
  have up : ∀ f ∈ powSpan b d, w 1 * f ∈ powSpan b d := fun f => mul_mem_powSpan fun l hl => by
    rw [← wnat, ← wadd, show (1 + l : ℤ) = ((l + 1 : ℕ) : ℤ) by push_cast; ring, wnat]
    rcases (Nat.succ_le_of_lt hl).lt_or_eq with h | h
    · exact pow_mem_powSpan b h
    · rw [show l + 1 = d from h]; exact top
  have down : ∀ f ∈ powSpan b d, w (-1) * f ∈ powSpan b d := fun f =>
    mul_mem_powSpan fun l hl => by
      rcases l with _ | l
      · convert bot using 1; ext θ; simp
      · rw [← wnat, ← wadd, show (-1 + ((l + 1 : ℕ) : ℤ)) = (l : ℤ) by push_cast; ring, wnat]
        exact pow_mem_powSpan b (by omega)
  have zero : w 0 ∈ powSpan b d := by
    rcases isEmpty_or_nonempty Θ with h | ⟨⟨θ⟩⟩
    · convert (powSpan b d).zero_mem
    · have : 0 < d := Nat.pos_of_ne_zero fun h0 => by
        have := rel θ
        rw [h0] at this; simp at this
      simpa [w] using pow_mem_powSpan b this
  change w k ∈ _
  induction k using Int.induction_on with
  | zero => exact zero
  | succ k ih => rw [add_comm, wadd]; exact up _ ih
  | pred k ih => rw [sub_eq_neg_add, wadd]; exact down _ ih

end

end Fried.Full.Roots
