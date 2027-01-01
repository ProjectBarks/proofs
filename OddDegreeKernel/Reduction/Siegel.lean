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

public import OddDegreeKernel.Reduction.Reduce
public import OddDegreeKernel.Reduction.Witt
import all OddDegreeKernel.Reduction.Reduce
import all OddDegreeKernel.Reduction.Witt

/-! A Siegel covering for the orthogonal group of a unimodular form. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace Inputs.BB

open Matrix Finset

noncomputable section

variable {n : ℕ}

/-- `d M` is integral. -/
def Den (d : ℕ) (M : Mat n ℚ) : Prop := ∃ Z : Mat n ℤ, castM ℚ Z = (d : ℚ) • M

lemma exists_den (M : Mat n ℚ) : ∃ d : ℕ, d ≠ 0 ∧ Den d M := by
  refine ⟨∏ i, ∏ j, (M i j).den, by simp [prod_eq_zero_iff, Rat.den_nz], ?_⟩
  have : ∀ i j, ∃ z : ℤ, (z : ℚ) = ((∏ i, ∏ j, (M i j).den : ℕ) : ℚ) * M i j := fun i j => by
    obtain ⟨t, ht⟩ : (M i j).den ∣ ∏ i, ∏ j, (M i j).den :=
      (dvd_prod_of_mem (fun j => (M i j).den) (mem_univ j)).trans
        (dvd_prod_of_mem (fun i => ∏ j, (M i j).den) (mem_univ i))
    refine ⟨t * (M i j).num, ?_⟩
    rw [ht]; push_cast
    rw [mul_comm ((M i j).den : ℚ), mul_assoc, Rat.den_mul_eq_num]
  choose Z hZ using this
  exact ⟨Matrix.of Z, by ext i j; simp [hZ]⟩

lemma Den.mul {d e : ℕ} {M N : Mat n ℚ} (h : Den d M) (h' : Den e N) : Den (d * e) (M * N) := by
  obtain ⟨Z, hZ⟩ := h; obtain ⟨W, hW⟩ := h'
  exact ⟨Z * W, by rw [castM_mul, hZ, hW, smul_mul_smul_comm]; push_cast; rfl⟩

lemma den_castM (Z : Mat n ℤ) : Den 1 (castM ℚ Z) := ⟨Z, by simp⟩

lemma Den.tr {d : ℕ} {M : Mat n ℚ} (h : Den d M) : Den d Mᵀ := by
  obtain ⟨Z, hZ⟩ := h; exact ⟨Zᵀ, by rw [castM_tr', hZ]; rfl⟩

lemma Den.mul_left {d : ℕ} {M : Mat n ℚ} (h : Den d M) (Z : Mat n ℤ) : Den d (castM ℚ Z * M) := by
  simpa using (den_castM Z).mul h

lemma Den.mul_right {d : ℕ} {M : Mat n ℚ} (h : Den d M) (Z : Mat n ℤ) : Den d (M * castM ℚ Z) := by
  simpa using h.mul (den_castM Z)

lemma Den.of_dvd {d e : ℕ} {M : Mat n ℚ} (h : Den d M) (hde : d ∣ e) : Den e M := by
  obtain ⟨Z, hZ⟩ := h; obtain ⟨t, rfl⟩ := hde
  refine ⟨(t : ℤ) • Z, ?_⟩
  rw [castM_smul, hZ, smul_smul]; push_cast; rw [mul_comm]

/-- An integral isometry of determinant one. -/
def Iso (A γ : Mat n ℤ) : Prop := γ.det = 1 ∧ pb γ A = A

lemma Iso.mul {A γ δ : Mat n ℤ} (h : Iso A γ) (h' : Iso A δ) : Iso A (γ * δ) :=
  ⟨by rw [det_mul, h.1, h'.1, one_mul], by rw [← pb_pb, h.2, h'.2]⟩

lemma iso_one (A : Mat n ℤ) : Iso A 1 := ⟨det_one, pb_one _⟩

lemma iso_of_cast {A γ : Mat n ℤ} (h1 : (castM ℚ γ).det = 1)
    (h2 : pb (castM ℚ γ) (castM ℚ A) = castM ℚ A) : Iso A γ :=
  ⟨by rw [castM_det] at h1; exact_mod_cast h1,
    castM_injective ℚ (by rw [castM_pb, h2])⟩

lemma anu_mul_self {K : Type} [Field K] [CharZero K] (ν : ℕ) : anu n ν K * anu n ν K = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hi : Outer ν i
  · simp only [anu_outer hi, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
    rw [anu_outer (outer_rev.2 hi), Fin.rev_rev, Matrix.one_apply]
    simp [eq_comm]
  · simp only [anu_mid hi, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true, anu_mid hi,
      Matrix.one_apply]
    split_ifs <;> simp [← mul_pow]

lemma det_sq_of_pb {K : Type} [Field K] {P A B : Mat n K} (hA : A.det = 1) (hB : B.det = 1)
    (h : pb P A = B) : P.det = 1 ∨ P.det = -1 := by
  have := congrArg det h
  rw [det_pb, hA, hB, mul_one] at this
  exact sq_eq_one_iff.1 this

/-- `β` carries `A` to `A_ν`, has determinant one and denominator dividing `d`. -/
def Basis' (A : Mat n ℤ) (ν d : ℕ) (β : Mat n ℚ) : Prop :=
  pb β (castM ℚ A) = anu n ν ℚ ∧ β.det = 1 ∧ Den d β

/-- The inverse of a basis. -/
def binv (A : Mat n ℤ) (ν : ℕ) (β : Mat n ℚ) : Mat n ℚ := anu n ν ℚ * βᵀ * castM ℚ A

lemma Basis'.inv {A : Mat n ℤ} {ν d : ℕ} {β : Mat n ℚ} (h : Basis' A ν d β) :
    β * binv A ν β = 1 := by
  unfold binv
  rw [← mul_eq_one_comm, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc βᵀ]
  change anu n ν ℚ * pb β (castM ℚ A) = 1
  rw [h.1, anu_mul_self]

lemma Basis'.inv' {A : Mat n ℤ} {ν d : ℕ} {β : Mat n ℚ} (h : Basis' A ν d β) :
    binv A ν β * β = 1 := mul_eq_one_comm.1 h.inv

lemma Basis'.pb_inv {A : Mat n ℤ} {ν d : ℕ} {β : Mat n ℚ} (h : Basis' A ν d β) :
    pb (binv A ν β) (anu n ν ℚ) = castM ℚ A := by
  rw [← h.1, pb_pb, h.inv, pb_one]

lemma Basis'.det_inv {A : Mat n ℤ} {ν d : ℕ} {β : Mat n ℚ} (h : Basis' A ν d β) :
    (binv A ν β).det = 1 := by
  have := congrArg det h.inv
  rwa [det_mul, h.2.1, one_mul, det_one] at this

lemma Basis'.den_inv {A : Mat n ℤ} {ν d : ℕ} {β : Mat n ℚ} (h : Basis' A ν d β) :
    Den d (binv A ν β) := (h.2.2.tr.mul_left (Anu n ν)).mul_right A

/-- Finitely many classes of bases modulo integral isometries. -/
lemma exists_reps (A : Mat n ℤ) (ν : ℕ) {d : ℕ} (hd : d ≠ 0) :
    ∃ Ξ : Finset (Mat n ℚ), (∀ ξ ∈ Ξ, Basis' A ν d ξ) ∧
      ∀ β, Basis' A ν d β → ∃ ξ ∈ Ξ, ∃ γ, Iso A γ ∧ β = castM ℚ γ * ξ := by
  classical
  have : NeZero (d ^ 2) := ⟨pow_ne_zero _ hd⟩
  let cls : Mat n (ZMod (d ^ 2)) → Mat n ℚ → Prop := fun c β =>
    Basis' A ν d β ∧ ∃ Z, castM ℚ Z = (d : ℚ) • β ∧ castM (ZMod (d ^ 2)) Z = c
  let rep : Mat n (ZMod (d ^ 2)) → Mat n ℚ := fun c => Classical.epsilon (cls c)
  refine ⟨(univ.filter fun c => ∃ β, cls c β).image rep, fun ξ hξ => ?_, fun β hβ => ?_⟩
  · obtain ⟨c, hc, rfl⟩ := mem_image.1 hξ
    exact (Classical.epsilon_spec (mem_filter.1 hc).2).1
  · obtain ⟨Z, hZ⟩ := hβ.2.2
    have hex : ∃ β, cls (castM (ZMod (d ^ 2)) Z) β := ⟨β, hβ, Z, hZ, rfl⟩
    obtain ⟨hξ, Z₀, hZ₀, hc⟩ := Classical.epsilon_spec hex
    refine ⟨rep _, mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, hex⟩), ?_⟩
    change Basis' A ν d (rep _) at hξ
    change castM ℚ Z₀ = (d : ℚ) • rep _ at hZ₀
    generalize rep _ = ξ at *
    have hdiv : ∀ i j, ((d ^ 2 : ℕ) : ℤ) ∣ Z i j - Z₀ i j := fun i j => by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
      exact (congrFun (congrFun hc i) j).symm
    choose W hW using hdiv
    obtain ⟨V, hV⟩ := hξ.den_inv
    have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd
    have hdiff : β - ξ = (d : ℚ) • castM ℚ (Matrix.of W) := by
      ext i j
      have h1 : ((Z i j - Z₀ i j : ℤ) : ℚ) = _ := congrArg (Int.cast : ℤ → ℚ) (hW i j)
      have h2 : (Z i j : ℚ) = d * β i j := congrFun (congrFun hZ i) j
      have h3 : (Z₀ i j : ℚ) = d * ξ i j := congrFun (congrFun hZ₀ i) j
      push_cast at h1
      rw [h2, h3] at h1
      apply mul_left_cancel₀ hdq
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, castM_apply, of_apply]
      linear_combination h1
    have hγ : castM ℚ (1 + Matrix.of W * V) = β * binv A ν ξ := by
      rw [castM_add, castM_mul, castM_one, hV, ← hξ.inv, mul_smul_comm, ← smul_mul_assoc, ← hdiff,
        ← Matrix.add_mul, add_sub_cancel]
    refine ⟨1 + Matrix.of W * V, iso_of_cast ?_ ?_, ?_⟩
    · rw [hγ, det_mul, hβ.2.1, hξ.det_inv, one_mul]
    · rw [hγ, ← pb_pb, hβ.1, hξ.pb_inv]
    · rw [hγ, Matrix.mul_assoc, hξ.inv', Matrix.mul_one]

/-! ### Dyadic scales -/

/-- The parameters `al i = 2 ^ k i`. -/
def alOf (k : ℕ → ℕ) (i : ℕ) : ℝ := 2 ^ k i

/-- Admissible dyadic parameters. -/
def GoodK (ν : ℕ) (k : ℕ → ℕ) : Prop := (∀ i j, i ≤ j → k j ≤ k i) ∧ ∀ i, ν ≤ i → k i = 0

/-- The scale of coordinate `i`. -/
def sc (ν : ℕ) (k : ℕ → ℕ) (i : Fin n) : ℝ := cuspScale n ν (alOf k) i

lemma alOf_pos (k : ℕ → ℕ) (i : ℕ) : 0 < alOf k i := by unfold alOf; positivity

lemma one_le_alOf (k : ℕ → ℕ) (i : ℕ) : 1 ≤ alOf k i := one_le_pow₀ one_le_two

lemma sc_pos (ν : ℕ) (k : ℕ → ℕ) (i : Fin n) : 0 < sc ν k i := by
  unfold sc cuspScale; split_ifs
  · exact one_div_pos.2 (alOf_pos _ _)
  · exact alOf_pos _ _
  · exact one_pos

lemma sc_lo {ν : ℕ} (k : ℕ → ℕ) {i : Fin n} (h : i.1 < ν) : sc ν k i = 1 / alOf k i := by
  simp [sc, cuspScale, h]

lemma sc_hi {ν : ℕ} (hν : 2 * ν ≤ n) (k : ℕ → ℕ) {i : Fin n} (h : n ≤ i.1 + ν) :
    sc ν k i = alOf k i.rev := by
  have : ¬ i.1 < ν := by omega
  simp only [sc, cuspScale, this, h, if_true, if_false, Fin.val_rev]
  congr 1; omega

lemma sc_mid {ν : ℕ} (k : ℕ → ℕ) {i : Fin n} (h : ¬ Outer ν i) : sc ν k i = 1 := by
  unfold Outer at h; push Not at h
  simp [sc, cuspScale, not_lt.2 h.1, not_le.2 h.2]

lemma sc_rev {ν : ℕ} (hν : 2 * ν ≤ n) (k : ℕ → ℕ) (i : Fin n) : sc ν k i.rev = 1 / sc ν k i := by
  by_cases h1 : i.1 < ν
  · rw [sc_lo k h1, sc_hi hν k (by rw [Fin.val_rev]; omega), Fin.rev_rev, one_div_one_div]
  by_cases h2 : n ≤ i.1 + ν
  · rw [sc_hi hν k h2, sc_lo k (by rw [Fin.val_rev]; have := i.2; omega)]
  have h3 : ¬ Outer ν i := by unfold Outer; omega
  rw [sc_mid k h3, sc_mid k (by rwa [outer_rev]), div_one]

lemma GoodK.anti {ν : ℕ} {k : ℕ → ℕ} (h : GoodK ν k) {i j : ℕ} (hij : i ≤ j) :
    alOf k j ≤ alOf k i := pow_le_pow_right₀ one_le_two (h.1 i j hij)

lemma sc_mono {ν : ℕ} (hν : 2 * ν ≤ n) {k : ℕ → ℕ} (hk : GoodK ν k) {i j : Fin n} (hij : i ≤ j) :
    sc ν k i ≤ sc ν k j := by
  have hij' : i.1 ≤ j.1 := hij
  have := j.2
  by_cases h1 : i.1 < ν
  · rw [sc_lo k h1]
    by_cases h2 : j.1 < ν
    · rw [sc_lo k h2]; exact one_div_le_one_div_of_le (alOf_pos _ _) (hk.anti hij')
    refine ((div_le_one (alOf_pos _ _)).2 (one_le_alOf k i)).trans ?_
    by_cases h3 : n ≤ j.1 + ν
    · rw [sc_hi hν k h3]; exact one_le_alOf _ _
    · rw [sc_mid k (by unfold Outer; omega)]
  by_cases h2 : n ≤ i.1 + ν
  · rw [sc_hi hν k h2, sc_hi hν k (by omega)]
    exact hk.anti (Fin.rev_le_rev.2 hij)
  rw [sc_mid k (by unfold Outer; omega)]
  by_cases h3 : n ≤ j.1 + ν
  · rw [sc_hi hν k h3]; exact one_le_alOf _ _
  · rw [sc_mid k (by unfold Outer; omega)]

/-- The dyadic exponent of `1/μ`. -/
def kOf (μ : ℝ) : ℕ := Nat.log 2 ⌊1 / μ⌋₊

lemma kOf_spec {μ : ℝ} (h0 : 0 < μ) (h1 : μ ≤ 1) : μ ≤ 1 / 2 ^ kOf μ ∧ 1 / μ ≤ 2 * 2 ^ kOf μ := by
  have h2 : 1 ≤ 1 / μ := (one_le_div h0).2 h1
  have h3 : ⌊1 / μ⌋₊ ≠ 0 := (Nat.floor_pos.2 h2).ne'
  have a : ((2 ^ kOf μ : ℕ) : ℝ) ≤ 1 / μ :=
    (Nat.cast_le.2 (Nat.pow_log_le_self 2 h3)).trans (Nat.floor_le (by linarith))
  have b : 1 / μ < ((2 ^ (kOf μ + 1) : ℕ) : ℝ) :=
    Nat.lt_of_floor_lt (Nat.lt_pow_succ_log_self one_lt_two _)
  push_cast at a b
  refine ⟨?_, by rw [pow_succ] at b; linarith⟩
  rw [le_div_iff₀ (by positivity)]
  rwa [le_div_iff₀ h0, mul_comm] at a

lemma kOf_anti {μ μ' : ℝ} (h0 : 0 < μ) (h : μ ≤ μ') : kOf μ' ≤ kOf μ :=
  Nat.log_mono_right (Nat.floor_mono (one_div_le_one_div_of_le h0 h))

end
end Inputs.BB
