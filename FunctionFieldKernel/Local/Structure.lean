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

public import FunctionFieldKernel.Local.Basic

/-!
# Subgroup structure of `SL₂(F)`

Perfectness, normal subgroups, absence of proper finite-index subgroups, and maximality of
`SL₂(O)`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option linter.unusedSectionVars false

noncomputable section

namespace LocalGroup

open Matrix Subgroup

variable {F : Type} [Field F] [LField F]

theorem transvection_eq_un (h : (0 : Fin 2) ≠ 1) (x : F) :
    SpecialLinearGroup.transvection h x = un x := by
  apply ext2 <;> simp [SpecialLinearGroup.transvection_coe]

theorem transvection_eq_lo (h : (1 : Fin 2) ≠ 0) (x : F) :
    SpecialLinearGroup.transvection h x = lo x := by
  apply ext2 <;> simp [SpecialLinearGroup.transvection_coe]

/-- The upper and lower unipotent groups generate `SL₂(F)`. -/
theorem eq_top_of_un_lo {H : Subgroup (G F)} (hu : ∀ x, un x ∈ H) (hl : ∀ x, lo x ∈ H) :
    H = ⊤ := by
  refine eq_top_iff.2 fun g _ => SL2.transvection_induction (· ∈ H) ?_ (fun _ _ => mul_mem) g
  intro i j hij c
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact (transvection_eq_un hij c).symm ▸ hu c
  · exact (transvection_eq_lo hij c).symm ▸ hl c
  · exact absurd rfl hij

theorem π_sq_ne_one : π F ^ 2 ≠ 1 := fun h => by
  have := ord_pow (π F) 2
  rw [h, ord_one, ord_π] at this
  omega

theorem commutator_eq_top : commutator (G F) = ⊤ :=
  SL2.commutator_eq_top π_ne_zero π_sq_ne_one

theorem eq_or_eq_of_mem_center {g : G F} (hg : g ∈ center (G F)) : g = 1 ∨ g = -1 := by
  obtain ⟨r, hr, e⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 hg
  rw [Fintype.card_fin, sq_eq_one_iff] at hr
  rcases hr with rfl | rfl
  · left; apply Subtype.ext; rw [← e]; simp
  · right; apply Subtype.ext; rw [← e]
    change _ = -(1 : M2 F)
    ext i j; fin_cases i <;> fin_cases j <;> simp

/-- A normal subgroup of `SL₂(F)` is everything or lies in `{±1}`. -/
theorem normal_eq_top_or (N : Subgroup (G F)) [hN : N.Normal] :
    N = ⊤ ∨ ∀ g ∈ N, g = 1 ∨ g = -1 := by
  have := ProjectiveSpecialLinearGroup.rank_two_simple' (F := F) ⟨π F, π_ne_zero, π_sq_ne_one⟩
  let π := QuotientGroup.mk' (center (G F))
  have : (N.map π).Normal := hN.map π (QuotientGroup.mk'_surjective _)
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (N.map π) with h | h
  · right
    intro g hg
    rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at h
    exact eq_or_eq_of_mem_center (h hg)
  · left
    have hsup : N ⊔ center (G F) = ⊤ := by
      rw [← QuotientGroup.ker_mk' (center (G F)), ← comap_map_eq, h, comap_top]
    rw [eq_top_iff, ← commutator_eq_top, _root_.commutator_def]
    calc ⁅(⊤ : Subgroup (G F)), ⊤⁆ = ⁅N ⊔ center (G F), ⊤⁆ := by rw [hsup]
      _ = ⁅N, ⊤⁆ ⊔ ⁅center (G F), ⊤⁆ := commutator_sup_right _ _ _
      _ ≤ N := by rw [commutator_center_left, sup_bot_eq]; exact commutator_le_left _ _

theorem un_one_ne : un (1 : F) ≠ 1 ∧ un (1 : F) ≠ -1 := by
  constructor <;> intro h <;> have := congrArg (fun g : G F => g 0 1) h
  · simp at this
  · change (1 : F) = -(0 : F) at this; simp at this

/-- `SL₂(F)` has no proper subgroup of finite index. -/
theorem eq_top_of_finiteIndex (H : Subgroup (G F)) [H.FiniteIndex] : H = ⊤ := by
  rcases normal_eq_top_or H.normalCore with h | h
  · exact eq_top_iff.2 (h ▸ H.normalCore_le)
  · exfalso
    have : Finite (G F ⧸ H.normalCore) := finite_quotient_of_finiteIndex
    have hinj : Function.Injective fun n : ℕ => ((un (π F ^ n) : G F) : G F ⧸ H.normalCore) := by
      intro i j hij
      have hm := h _ (QuotientGroup.eq.1 hij)
      have e : (un (π F ^ i))⁻¹ * un (π F ^ j) = un (π F ^ j - π F ^ i) := by
        rw [← un_neg, ← un_add, neg_add_eq_sub]
      rw [e] at hm
      have h0 : π F ^ j - π F ^ i = 0 := by
        rcases hm with e | e <;> have := congrArg (fun g : G F => g 0 1) e
        · exact this
        · change _ = -(0 : F) at this; simpa using this
      have := congrArg ord (sub_eq_zero.1 h0)
      simp only [ord_pow, ord_π, mul_one] at this
      exact_mod_cast this.symm
    exact not_injective_infinite_finite _ hinj

/-- The upper unipotent group normally generates `SL₂(F)`. -/
theorem eq_top_of_normal_of_un (N : Subgroup (G F)) [N.Normal] (h : un 1 ∈ N) : N = ⊤ :=
  (normal_eq_top_or N).resolve_right fun h' => (h' _ h).elim un_one_ne.1 un_one_ne.2

/-! ### Maximality of `K` -/

theorem exists_inv_pow_mul_sm {a : F} (ha : 1 < vl a) (x : F) (c : ℤ) :
    ∃ n : ℕ, Sm c ((a ^ n)⁻¹ ^ 2 * x) := by
  rw [one_lt_vl_iff] at ha
  have ha0 := ne_zero_of_not_sm ha
  rw [sm_iff ha0] at ha
  refine ⟨(c - ord x).toNat, ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  have hne : (a ^ (c - ord x).toNat)⁻¹ ^ 2 ≠ 0 := pow_ne_zero _ (inv_ne_zero (pow_ne_zero _ ha0))
  rw [sm_iff (mul_ne_zero hne hx), ord_mul hne hx, ord_pow, ord_inv, ord_pow]
  have h1 : c - ord x ≤ ((c - ord x).toNat : ℤ) := Int.self_le_toNat _
  have h2 : ((c - ord x).toNat : ℤ) * ord a ≤ ((c - ord x).toNat : ℤ) * (-1) :=
    mul_le_mul_of_nonneg_left (by omega) (by omega)
  push_cast
  linarith

/-- A subgroup containing `K` and some `diag(a, a⁻¹)` with `vl (a) > 1` is everything. -/
theorem eq_top_of_dg_mem {H : Subgroup (G F)} (hK : K F ≤ H) {a : Fˣ}
    (ha : 1 < vl ((a : F))) (hd : dg a ∈ H) : H = ⊤ := by
  have hpow : ∀ n : ℕ, dg (a ^ n) ∈ H := fun n => by rw [map_pow]; exact pow_mem hd n
  refine eq_top_of_un_lo (fun x => ?_) (fun x => ?_)
  · obtain ⟨n, hn⟩ := exists_inv_pow_mul_sm ha x 0
    have h1 : un (((a ^ n : Fˣ) : F)⁻¹ ^ 2 * x) ∈ H :=
      hK (un_mem_cong.2 (by simpa using hn))
    have h2 := mul_mem (mul_mem (hpow n) h1) (inv_mem (hpow n))
    rwa [dg_mul_un_mul_inv, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (a ^ n).ne_zero, one_pow,
      one_mul] at h2
  · obtain ⟨n, hn⟩ := exists_inv_pow_mul_sm ha x 0
    have h1 : lo (((a ^ n : Fˣ) : F)⁻¹ ^ 2 * x) ∈ H :=
      hK (lo_mem_cong.2 (by simpa using hn))
    have h2 := mul_mem (mul_mem (inv_mem (hpow n)) h1) (hpow n)
    have e := dg_mul_lo_mul_inv (a ^ n)⁻¹ (((a ^ n : Fˣ) : F)⁻¹ ^ 2 * x)
    rw [map_inv, inv_inv, Units.val_inv_eq_inv_val, inv_inv, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ (a ^ n).ne_zero, one_pow, one_mul] at e
    rwa [e] at h2

/-- The case where the top left entry is the largest. -/
theorem eq_top_of_max00 {H : Subgroup (G F)} (hK : K F ≤ H) {g : G F} (hg : g ∈ H)
    (ha : 1 < vl (g 0 0)) (h1 : vl (g 0 1) ≤ vl (g 0 0)) (h2 : vl (g 1 0) ≤ vl (g 0 0)) : H = ⊤ := by
  have hne : g 0 0 ≠ 0 := ne_zero_of_not_sm (one_lt_vl_iff.1 ha)
  let a : Fˣ := Units.mk0 _ hne
  have hl : lo (g 1 0 / g 0 0) ∈ H := hK (lo_mem_cong.2 (sm_div_of_vl_le h2))
  have hu : un (g 0 1 / g 0 0) ∈ H := hK (un_mem_cong.2 (sm_div_of_vl_le h1))
  have e : lo (g 1 0 / g 0 0) * dg a * un (g 0 1 / g 0 0) = g := by
    have hd := det_eq g
    apply ext2 <;> simp [a] <;> field_simp
    linear_combination -hd
  refine eq_top_of_dg_mem hK (a := a) ha ?_
  have : dg a = (lo (g 1 0 / g 0 0))⁻¹ * g * (un (g 0 1 / g 0 0))⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, eq_inv_mul_iff_mul_eq, ← mul_assoc, e]
  rw [this]
  exact mul_mem (mul_mem (inv_mem hl) hg) (inv_mem hu)

theorem eq_top_of_max0 {H : Subgroup (G F)} (hK : K F ≤ H) {g : G F} (hg : g ∈ H) (j : Fin 2)
    (ha : 1 < vl (g 0 j)) (hmax : ∀ i k, vl (g i k) ≤ vl (g 0 j)) : H = ⊤ := by
  fin_cases j
  · exact eq_top_of_max00 hK hg ha (hmax 0 1) (hmax 1 0)
  · refine eq_top_of_max00 hK (mul_mem hg (hK wl_mem_K)) ?_ ?_ ?_ <;> simp
    · exact ha
    · exact hmax 0 0
    · exact hmax 1 1

/-- `SL₂(O)` is a maximal subgroup of `SL₂(F)`. -/
theorem maximal_K (H : Subgroup (G F)) (hK : K F ≤ H) : H = K F ∨ H = ⊤ := by
  by_cases h : H ≤ K F
  · exact Or.inl (le_antisymm h hK)
  right
  obtain ⟨g, hg, hgK⟩ := Set.not_subset.1 h
  obtain ⟨⟨i, j⟩, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 2 × Fin 2))
    (fun ij => vl (g ij.1 ij.2)) Finset.univ_nonempty
  have hmax' : ∀ k l, vl (g k l) ≤ vl (g i j) := fun k l => hmax (k, l) (Finset.mem_univ _)
  have ha : 1 < vl (g i j) := by
    by_contra hc
    exact hgK (mem_K.2 fun k l => Sm.of_le_one ((hmax' k l).trans (not_lt.1 hc)))
  fin_cases i
  · exact eq_top_of_max0 hK hg j ha hmax'
  · refine eq_top_of_max0 hK (mul_mem (hK wl_mem_K) hg) j (by simpa using ha) fun k l => ?_
    fin_cases k
    · simpa using hmax' 1 l
    · simpa using hmax' 0 l

end LocalGroup

end
