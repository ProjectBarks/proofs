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

public import QuaternionKernel.Lattice.Arch

/-!
# Reduction theory for a quaternion division algebra

`Ord a b` packages the few properties of an `S`-order `R` that reduction needs. The main
result `Ord.reduce` says that short vectors of admissible lattices lie in finitely many
orbits of the norm-one group of `R`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace QuaternionKernel.Lattice

open NumberField Module QuaternionKernel.Algebra

noncomputable section

variable {K : Type} [Field K] [NumberField K] {a b : K}

/-! ### Denominators -/

theorem exists_nat_integral (x : K) : ∃ m : ℕ, m ≠ 0 ∧ IsIntegral ℤ ((m : K) * x) := by
  obtain ⟨y, hy, h⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ K).2 (_root_.Algebra.IsAlgebraic.isAlgebraic x)).exists_integral_multiple
  refine ⟨y.natAbs, Int.natAbs_ne_zero.2 hy, ?_⟩
  rw [zsmul_eq_mul] at h
  rcases Int.natAbs_eq y with e | e
  · rwa [e, Int.cast_natCast] at h
  · rw [e, Int.cast_neg, Int.cast_natCast, neg_mul] at h
    simpa using h.neg

/-- A common denominator for a finite family. -/
theorem exists_common_den {α : Type} (s : Finset α) (P : α → ℕ → Prop)
    (hmul : ∀ x m n, P x m → P x (m * n)) (h : ∀ x ∈ s, ∃ m ≠ 0, P x m) :
    ∃ m ≠ 0, ∀ x ∈ s, P x m := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | insert x s _ ih =>
    obtain ⟨m, hm, hx⟩ := h x (Finset.mem_insert_self _ _)
    obtain ⟨n, hn, hs⟩ := ih fun y hy => h y (Finset.mem_insert_of_mem hy)
    refine ⟨m * n, mul_ne_zero hm hn, fun y hy => ?_⟩
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact hmul _ _ _ hx
    · rw [mul_comm]; exact hmul _ _ _ (hs y hy)

theorem nat_smul_mem {R : Subring (Q K a b)} {x : Q K a b} (hx : x ∈ R) (n : ℕ) :
    (n : K) • x ∈ R := by
  rw [Nat.cast_smul_eq_nsmul]; exact nsmul_mem hx n

theorem nat_mul_integral {x : K} {m : ℕ} (h : IsIntegral ℤ ((m : K) * x)) (n : ℕ) :
    IsIntegral ℤ (((m * n : ℕ) : K) * x) := by
  have : ((m * n : ℕ) : K) * x = n * (m * x) := by push_cast; ring
  rw [this]; exact (isIntegral_natCast n).mul h

/-! ### The `S`-order -/

/-- What reduction needs from an `S`-order `R` of a quaternion division algebra. -/
structure Ord (a b : K) where
  div : ∀ x : Q K a b, x ≠ 0 → nrd x ≠ 0
  R : Subring (Q K a b)
  star_mem : ∀ x ∈ R, star x ∈ R
  den : ∀ x : Q K a b, ∃ m : ℕ, m ≠ 0 ∧ (m : K) • x ∈ R
  fin : ∀ M : ℕ, M ≠ 0 → ∃ (n : ℕ) (col : Q K a b → Fin n),
    ∀ x ∈ R, ∀ y ∈ R, col x = col y → ∃ w ∈ R, x - y = (M : K) • w

/-- The norm-one group of `D ⊗ ℝ`. -/
abbrev Ginf (a b : K) : Type := SL1 (mixedEmbedding K a) (mixedEmbedding K b)

/-- The inclusion `SL₁(D) → SL₁(D ⊗ ℝ)`. -/
abbrev toInf (a b : K) : SL1 a b →* Ginf a b := SL1.map (mixedEmbedding K)

namespace Ord

variable (O : Ord a b)

theorem a_ne (O : Ord a b) : a ≠ 0 := fun h => O.div ⟨0, 1, 0, 0⟩ (fun e => one_ne_zero (congrArg (·.imI) e))
  (by simp [nrd, h])

theorem b_ne (O : Ord a b) : b ≠ 0 := fun h => O.div ⟨0, 0, 1, 0⟩ (fun e => one_ne_zero (congrArg (·.imJ) e))
  (by simp [nrd, h])

/-- The group of norm-one elements of `R`. -/
def Γ : Subgroup (SL1 a b) where
  carrier := {g | g.val ∈ O.R}
  mul_mem' hx hy := mul_mem hx hy
  one_mem' := one_mem O.R
  inv_mem' hx := O.star_mem _ hx

theorem mem_Γ {g : SL1 a b} : g ∈ O.Γ ↔ g.val ∈ O.R := Iff.rfl

/-- Some fixed multiple of every integral scalar lies in `R`. -/
theorem exists_int_den : ∃ m : ℕ, m ≠ 0 ∧ ∀ t : K, IsIntegral ℤ t →
    (sc ((m : K) * t) : Q K a b) ∈ O.R := by
  classical
  obtain ⟨m, hm, h⟩ := exists_common_den Finset.univ
    (fun j m => (m : K) • (sc (integralBasis K j) : Q K a b) ∈ O.R)
    (fun j m n h => by
      rw [Nat.cast_mul, mul_comm, mul_smul]; exact nat_smul_mem h n) fun j _ => O.den _
  refine ⟨m, hm, fun t ht => ?_⟩
  let u : 𝓞 K := ⟨t, ht⟩
  change (sc ((m : K) * algebraMap (𝓞 K) K u) : Q K a b) ∈ O.R
  rw [← (RingOfIntegers.basis K).sum_repr u, map_sum, Finset.mul_sum]
  simp only [sc_eq, map_sum]
  refine sum_mem fun j _ => ?_
  rw [map_zsmul, mul_smul_comm, map_zsmul]
  refine zsmul_mem ?_ _
  have := h j (Finset.mem_univ _)
  rwa [sc_smul, integralBasis_apply] at this

/-! ### Short vectors -/

/-- **Uniformly short vectors.** In every lattice `e β(I)` of covolume at most `v`, moved by
any `g`, there is a nonzero vector of size at most `C`. -/
theorem exists_short (O : Ord a b) (v : ℝ) : ∃ C : ℝ, ∀ (g : Ginf a b) (e : Q K a b)
    (I : AddSubgroup (Idx K → ℤ)), nrd e ≠ 0 → I.index ≠ 0 →
    I.index * vol (mixedEmbedding K (nrd e)) ≤ v →
    ∃ z ∈ I, z ≠ 0 ∧ sz (star g.val * ι a b (e * β a b z)) ≤ C := by
  obtain ⟨r, hr, hv⟩ := exists_radius (ι := Idx K) v
  refine ⟨2 * r, fun g e I he hI hle => ?_⟩
  let _ := I.fintypeOfIndexNeZero hI
  have hdet : |LinearMap.det (lmul (star g.val * ι a b e))| = vol (mixedEmbedding K (nrd e)) := by
    rw [abs_det_lmul (Ord.a_ne O) (Ord.b_ne O), nrd_mul, nrd_star, g.norm_eq, one_mul, QuaternionKernel.nrd_qmap]
  have hcard : (Fintype.card ((Idx K → ℤ) ⧸ I) : ℝ) = I.index := by
    rw [AddSubgroup.index, Nat.card_eq_fintype_card]
  obtain ⟨z, w, hzw, hc, hn⟩ := exists_short_pair (QuotientAddGroup.mk' I)
    (lmul (star g.val * ι a b e)) (abs_pos.1 (hdet ▸ vol_pos he)) hr
    (by rw [hdet, hcard]; exact hle.trans_lt hv)
  refine ⟨z - w, ?_, sub_ne_zero.2 hzw, ?_⟩
  · rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, sub_eq_zero]; exact hc
  · rwa [← E_β (a := a) (b := b), lmul_apply, mul_assoc, ← map_mul] at hn

/-! ### Reduction -/

/-- **Reduction.** Nonzero `y ∈ R` whose norm has bounded denominator and which are short
after moving by some `g ∈ SL₁(D ⊗ ℝ)` fall into finitely many orbits `Γ r`. -/
theorem reduce {c : ℕ} (hc : c ≠ 0) (C : ℝ) :
    ∃ F : Finset (Q K a b), (∀ r ∈ F, r ∈ O.R ∧ r ≠ 0) ∧
      ∀ y ∈ O.R, y ≠ 0 → IsIntegral ℤ ((c : K) * nrd y) → ∀ g : Ginf a b,
        sz (star g.val * ι a b y) ≤ C → ∃ r ∈ F, ∃ γ : O.Γ, y = γ.1.val * r := by
  classical
  obtain ⟨C', hC'⟩ := exists_nrd_le (a := a) (b := b) C
  have hcK : (c : K) ≠ 0 := Nat.cast_ne_zero.2 hc
  let N : Set K := (fun t => t / c) ''
    {t : K | IsIntegral ℤ t ∧ sz (sc (mixedEmbedding K t) : V a b) ≤ c * C'}
  have hN : N.Finite := (finite_integral_le _).image _
  have hmemN : ∀ y ∈ O.R, IsIntegral ℤ ((c : K) * nrd y) → ∀ g : Ginf a b,
      sz (star g.val * ι a b y) ≤ C → nrd y ∈ N := by
    intro y _ hi g hg
    refine ⟨_, ⟨hi, ?_⟩, mul_div_cancel_left₀ _ hcK⟩
    have h := hC' _ hg
    rw [nrd_mul, nrd_star, g.norm_eq, one_mul, QuaternionKernel.nrd_qmap] at h
    have e : (sc (mixedEmbedding K ((c : K) * nrd y)) : V a b) =
        (c : ℝ) • sc (mixedEmbedding K (nrd y)) := by
      rw [map_mul, ← sc_smul, map_natCast, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
    rw [e, sz, map_smul, norm_smul, Real.norm_natCast]
    exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
  obtain ⟨m₀, hm₀, hint⟩ := O.exists_int_den
  obtain ⟨M, hM, hMN⟩ := exists_common_den hN.toFinset
    (fun ν M => (sc ((M : K) * ν⁻¹) : Q K a b) ∈ O.R)
    (fun ν m n h => by
      have := nat_smul_mem h n
      rwa [sc_smul, ← mul_assoc, ← Nat.cast_mul, mul_comm n] at this)
    (fun ν _ => by
      obtain ⟨m, hm, h⟩ := exists_nat_integral ν⁻¹
      exact ⟨m₀ * m, mul_ne_zero hm₀ hm, by rw [Nat.cast_mul, mul_assoc]; exact hint _ h⟩)
  obtain ⟨n, col, hcol⟩ := O.fin M hM
  let P : Q K a b → Prop := fun y => y ∈ O.R ∧ y ≠ 0 ∧ nrd y ∈ N
  let key : Q K a b → K × Fin n := fun y => (nrd y, col y)
  let rep : K × Fin n → Q K a b := fun k => if h : ∃ y, P y ∧ key y = k then h.choose else 1
  have hrep : ∀ k, (∃ y, P y ∧ key y = k) → P (rep k) ∧ key (rep k) = k := fun k h => by
    simp only [rep, dite_eq_left h]; exact h.choose_spec
  have hK : {k | ∃ y, P y ∧ key y = k}.Finite :=
    (hN.prod (Set.finite_univ (α := Fin n))).subset fun k ⟨y, hy, e⟩ => e ▸ ⟨hy.2.2, trivial⟩
  refine ⟨(hK.image rep).toFinset, fun r hr => ?_, fun y hy hy0 hi g hg => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := (Set.Finite.mem_toFinset _).1 hr
    exact ⟨(hrep k hk).1.1, (hrep k hk).1.2.1⟩
  have hPy : P y := ⟨hy, hy0, hmemN y hy hi g hg⟩
  have hk : ∃ y', P y' ∧ key y' = key y := ⟨y, hPy, rfl⟩
  obtain ⟨⟨hr, hr0, -⟩, hkr⟩ := hrep _ hk
  refine ⟨rep (key y), (Set.Finite.mem_toFinset _).2 ⟨_, hk, rfl⟩, ?_⟩
  generalize rep (key y) = r at hr hr0 hkr
  obtain ⟨hn, hcl⟩ := Prod.mk.inj hkr
  have hn0 := O.div r hr0
  obtain ⟨w, hw, hyw⟩ := hcol y hy r hr hcl.symm
  have hmem : y * qinv r ∈ O.R := by
    have e : y * qinv r = 1 + w * (sc ((M : K) * (nrd r)⁻¹) * star r) := by
      rw [← mul_qinv hn0, sc_mul, mul_smul_comm, mul_comm (M : K), mul_smul, ← smul_mul_assoc,
        ← hyw, sub_mul, qinv, mul_smul_comm, mul_smul_comm, smul_sub, add_sub_cancel]
    rw [e]
    refine add_mem (one_mem _) (mul_mem hw (mul_mem ?_ (O.star_mem r hr)))
    exact hMN _ (hN.mem_toFinset.2 (hn ▸ hPy.2.2))
  refine ⟨⟨⟨y * qinv r, by rw [nrd_mul, nrd_qinv, hn, mul_inv_cancel₀ (O.div y hy0)]⟩, hmem⟩, ?_⟩
  change y = y * qinv r * r
  rw [mul_assoc, qinv_mul hn0, mul_one]

end Ord

/-- **Discreteness.** Finitely many elements of bounded size have a given denominator. -/
theorem finite_of_den {m : K} (hm : m ≠ 0) (C : ℝ) :
    {x : Q K a b | m • x ∈ (β a b).range ∧ sz (ι a b x) ≤ C}.Finite := by
  obtain ⟨C', hC'⟩ := exists_sz_mul_le (a := a) (b := b) (sz (sc (mixedEmbedding K m))) C
  refine Set.Finite.of_finite_image ((finite_sz_le (a := a) (b := b) C').subset ?_)
    (smul_right_injective _ hm).injOn
  rintro _ ⟨x, ⟨hx, hxC⟩, rfl⟩
  refine ⟨hx, ?_⟩
  rw [qmap_smul, ← sc_mul]; exact hC' _ _ le_rfl hxC

end

end QuaternionKernel.Lattice
