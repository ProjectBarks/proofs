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

public import OddDegreeKernel.Reduction.Siegel
import all OddDegreeKernel.Reduction.Siegel

/-! Existence of a reduced rational basis adapted to a given norm. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace Inputs.BB

open Matrix Finset

noncomputable section

variable {n : ℕ}

/-- Column `j` of `M`. -/
def colv {R : Type} (M : Mat n R) (j : Fin n) : Fin n → R := fun i => M i j

lemma colv_mul {R : Type} [CommRing R] (M N : Mat n R) (j : Fin n) :
    colv (M * N) j = ∑ i, N i j • colv M i := by
  ext k; simp [colv, Matrix.mul_apply, Finset.sum_apply, mul_comm]

lemma len_colv_mul (Ψ M N : Mat n ℝ) (j : Fin n) :
    len Ψ (colv (M * N) j) ≤ ∑ i, |N i j| * len Ψ (colv M i) := by
  rw [colv_mul]; exact (len_sum _ _ _).trans (le_of_eq (sum_congr rfl fun i _ => len_smul _ _ _))

lemma cv_sub (x y : Fin n → ℤ) : cv ℝ (x - y) = cv ℝ x - cv ℝ y := by ext; simp [cv]

lemma cv_smul (k : ℤ) (x : Fin n → ℤ) : cv ℝ (k • x) = (k : ℝ) • cv ℝ x := by
  ext i; simp only [cv, Pi.smul_apply, smul_eq_mul, Int.cast_mul]

/-- `Ψ` dominates the form `A`. -/
def Dom (A : Mat n ℤ) (Ψ : Mat n ℝ) : Prop :=
  |Ψ.det| = 1 ∧ ∀ x y, |bf (castM ℝ A) x y| ≤ n * (len Ψ x * len Ψ y)

lemma Dom.maj {A : Mat n ℤ} {Ψ : Mat n ℝ} (hA : Aᵀ = A) (hn : 1 ≤ n) (h : Dom A Ψ) :
    Maj A n (fun x => len Ψ (cv ℝ x)) where
  symm := hA
  one_le := by exact_mod_cast hn
  nonneg _ := len_nonneg _ _
  sub x y := by rw [cv_sub]; exact len_sub _ _ _
  smul k x := by rw [cv_smul, len_smul]; rfl
  dom x y := by rw [mul_assoc, ia, ← bf_cv]; exact h.2 _ _

/-- Dyadic parameters attached to a peeled family. -/
lemma Peeled.scales {A : Mat n ℤ} {ℓ : (Fin n → ℤ) → ℝ} {D : ℝ} {s ν : ℕ}
    {y : Fin n → Fin n → ℤ} {μ : Fin n → ℝ} (p : Peeled A ℓ D s y μ) (hD : 1 ≤ D)
    (hsν : s ≤ ν) (hν : 2 * ν ≤ n) :
    ∃ k, GoodK ν k ∧ ∀ i, ℓ (y i) ≤ 2 * D * sc ν k i ∧ (¬ Outer s i → sc ν k i = 1) := by
  let k : ℕ → ℕ := fun i => if h : i < s then kOf (μ ⟨i, by have := p.le; omega⟩) else 0
  have k1 : ∀ i : Fin n, i.1 < s → k i = kOf (μ i) := fun i hi => dif_pos hi
  have k2 : ∀ i, s ≤ i → k i = 0 := fun i hi => dif_neg (not_lt.2 hi)
  refine ⟨k, ⟨fun i j hij => ?_, fun i hi => k2 i (hsν.trans hi)⟩, fun i => ?_⟩
  · by_cases hj : j < s
    · have hi : i < s := lt_of_le_of_lt hij hj
      simp only [k, dif_pos hi, dif_pos hj]
      exact kOf_anti (p.pair _ hi).1 (p.mono _ _ hij hj)
    · rw [k2 j (not_lt.1 hj)]; exact Nat.zero_le _
  have := p.le

  by_cases h1 : i.1 < s
  · obtain ⟨a, b, -⟩ := p.pair i h1
    rw [sc_lo k (by omega), alOf, k1 i h1]
    refine ⟨(p.len i).trans ((kOf_spec a b).1.trans ?_), fun h => absurd (Or.inl h1) h⟩
    exact le_mul_of_one_le_left (by positivity) (by linarith)
  by_cases h2 : n ≤ i.1 + s
  · have h3 : i.rev.1 < s := by rw [Fin.val_rev]; have := i.2; omega
    obtain ⟨a, b, c⟩ := p.pair _ h3
    rw [Fin.rev_rev] at c
    rw [sc_hi hν k (by omega), alOf, k1 _ h3]
    refine ⟨(p.len i).trans ?_, fun h => absurd (Or.inr h2) h⟩
    calc μ i ≤ D * (1 / μ i.rev) := by rw [mul_one_div, le_div_iff₀ a, mul_comm]; exact c
      _ ≤ D * (2 * 2 ^ kOf (μ i.rev)) := by gcongr; exact (kOf_spec a b).2
      _ = _ := by ring
  have h3 : ¬ Outer s i := by unfold Outer; omega
  have h4 : sc ν k i = 1 := by
    by_cases h5 : i.1 < ν
    · rw [sc_lo k h5, alOf, k2 i (by omega)]; simp
    by_cases h6 : n ≤ i.1 + ν
    · rw [sc_hi hν k h6, alOf, k2 _ (by rw [Fin.val_rev]; have := i.2; omega)]; simp
    · exact sc_mid k (by unfold Outer; omega)
  rw [h4]
  exact ⟨by linarith [p.len i, p.mid i h3], fun _ => rfl⟩

lemma gram_castM (A : Mat n ℤ) (y : Fin n → Fin n → ℤ) :
    castM ℚ (gram A y) = gram (castM ℚ A) fun i => cv ℚ (y i) := by
  ext i j; simp [gram, bf_cv]

lemma pb_neg_smul (t : ℚ) (ht : t * t = 1) (P A : Mat n ℚ) : pb (t • P) A = pb P A := by
  simp only [pb, transpose_smul, smul_mul_assoc, mul_smul_comm, smul_smul, ht, one_smul]

/-- Normalize the determinant to one. -/
lemma exists_basis' (hodd : Odd n) {A : Mat n ℤ} {ν d : ℕ} {β : Mat n ℚ}
    (hA : A.det = 1) (hN : (anu n ν ℚ).det = 1) (h : pb β (castM ℚ A) = anu n ν ℚ)
    (hd : Den d β) : ∃ t : ℚ, (t = 1 ∨ t = -1) ∧ Basis' A ν d (t • β) := by
  rcases det_sq_of_pb (by rw [castM_det, hA]; simp) hN h with h1 | h1
  · exact ⟨1, Or.inl rfl, by rw [one_smul]; exact ⟨h, h1, hd⟩⟩
  · obtain ⟨Z, hZ⟩ := hd
    refine ⟨-1, Or.inr rfl, by rw [pb_neg_smul _ (by norm_num), h], ?_, (-1 : ℤ) • Z, ?_⟩
    · rw [det_smul, Fintype.card_fin, hodd.neg_one_pow, h1]; norm_num
    · rw [castM_smul, hZ, smul_comm]; simp

lemma len_colv_blocky {s : ℕ} {Q : Mat n ℚ} (hQ : Blocky s Q) {q E : ℝ} (hq : Bd q (qr Q))
    (Ψ M : Mat n ℝ) (σ : Fin n → ℝ) (hM : ∀ i, len Ψ (colv M i) ≤ E * σ i)
    (hσ : ∀ i, 0 ≤ σ i) (hmid : ∀ i, ¬ Outer s i → σ i = 1) (hE : 0 ≤ E) (j : Fin n) :
    len Ψ (colv (M * qr Q) j) ≤ n * (q * E) * σ j := by
  refine (len_colv_mul _ _ _ _).trans ?_
  calc ∑ i, |qr Q i j| * len Ψ (colv M i) ≤ ∑ _i : Fin n, q * (E * σ j) := by
        refine sum_le_sum fun i _ => ?_
        have hq0 : 0 ≤ q := (abs_nonneg _).trans (hq i j)
        have := hσ j
        by_cases h : i = j ∨ (¬ Outer s i ∧ ¬ Outer s j)
        · have : σ i = σ j := by
            rcases h with rfl | h
            · rfl
            · rw [hmid i h.1, hmid j h.2]
          exact mul_le_mul (hq i j) (this ▸ hM i) (len_nonneg _ _) hq0
        · rw [not_or, not_and_or, not_not, not_not] at h
          rw [qr_apply, hQ i j h.1 h.2]; simp; positivity
    _ = _ := by simp; ring

/-- A finite set containing all integral matrices with entries bounded by `D`. -/
lemma finite_intMat (n : ℕ) (D : ℝ) : {G : Mat n ℤ | ∀ i j, ia (G i j) ≤ D}.Finite := by
  refine (Set.Finite.pi (t := fun _ : Fin n => Set.univ.pi fun _ : Fin n =>
    Set.Icc (-⌈D⌉) ⌈D⌉) fun _ => Set.Finite.pi fun _ => Set.finite_Icc _ _).subset ?_
  intro G hG i _ j _
  have := abs_le.1 ((hG i j).trans (Int.le_ceil D))
  exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩

/-- Uniform choice over a finite set. -/
lemma exists_uniform {ι : Type} (T : Finset ι) (P : ι → ℕ → ℝ → Prop)
    (hmono : ∀ t d e c c', d ∣ e → c ≤ c' → P t d c → P t e c')
    (h : ∀ t ∈ T, ∃ d c, d ≠ 0 ∧ P t d c) : ∃ d c, d ≠ 0 ∧ 0 ≤ c ∧ ∀ t ∈ T, P t d c := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, 0, one_ne_zero, le_rfl, by simp⟩
  | insert t T ht ih =>
    obtain ⟨d, c, hd, hc, hT⟩ := ih fun t ht => h t (mem_insert_of_mem ht)
    obtain ⟨e, c', he, hp⟩ := h t (mem_insert_self _ _)
    refine ⟨d * e, max c c', mul_ne_zero hd he, le_max_of_le_left hc, fun u hu => ?_⟩
    rcases mem_insert.1 hu with rfl | hu
    · exact hmono _ _ _ _ _ (dvd_mul_left _ _) (le_max_right _ _) hp
    · exact hmono _ _ _ _ _ (dvd_mul_right _ _) (le_max_left _ _) (hT u hu)

/-- The Siegel covering: every norm dominating `A` has a reduced basis in one of finitely many
classes. -/
theorem exists_cover (hodd : Odd n) {A : Mat n ℤ} (hA : Unimod A) {ν : ℕ} (hν : 2 * ν ≤ n)
    {H : Mat n ℚ} (hH1 : H.det = 1) (hH : pb H (castM ℚ A) = anu n ν ℚ) :
    ∃ (d : ℕ) (C : ℝ) (Ξ : Finset (Mat n ℚ)), d ≠ 0 ∧ 0 ≤ C ∧ (∀ ξ ∈ Ξ, Basis' A ν d ξ) ∧
      ∀ Ψ, Dom A Ψ → ∃ ξ ∈ Ξ, ∃ γ k, Iso A γ ∧ GoodK ν k ∧
        ∀ j, len Ψ (colv (qr (castM ℚ γ * ξ)) j) ≤ C * sc ν k j := by
  classical
  have hn : 1 ≤ n := hodd.pos
  have hN : (anu n ν ℚ).det = 1 := by rw [← hH, det_pb, hH1, castM_det, hA.2]; simp
  obtain ⟨D, hD⟩ := exists_peeled n n (by exact_mod_cast hn)
  set D' := max D 1
  have hD' : 1 ≤ D' := le_max_right _ _
  let T : Finset (ℕ × Mat n ℤ) := range (ν + 1) ×ˢ (finite_intMat n D').toFinset
  let Adm : ℕ × Mat n ℤ → Prop := fun t => t.1 ≤ ν ∧ ∃ Q, Blocky t.1 Q ∧
    pb Q (castM ℚ t.2) = anu n ν ℚ
  obtain ⟨d, q, hd, hq, hT⟩ := exists_uniform T (fun t d c => Adm t → ∃ Q, Blocky t.1 Q ∧
    pb Q (castM ℚ t.2) = anu n ν ℚ ∧ Den d Q ∧ Bd c (qr Q))
    (fun t d e c c' hde hcc h hadm => by
      obtain ⟨Q, a, b, f, g⟩ := h hadm; exact ⟨Q, a, b, f.of_dvd hde, g.mono hcc⟩)
    (fun t _ => by
      by_cases hadm : Adm t
      · obtain ⟨Q, a, b⟩ := hadm.2
        obtain ⟨d, hd, f⟩ := exists_den Q
        obtain ⟨c, -, g⟩ := exists_bd (qr Q)
        exact ⟨d, c, hd, fun _ => ⟨Q, a, b, f, g⟩⟩
      · exact ⟨1, 0, one_ne_zero, fun h => absurd h hadm⟩)
  obtain ⟨Ξ, hΞ, hrep⟩ := exists_reps A ν hd
  refine ⟨d, n * (q * (2 * D')), Ξ, hd, by positivity, hΞ, fun Ψ hΨ => ?_⟩
  obtain ⟨a, ha, hprod⟩ := exists_short hΨ.1
  have hG : (gram A a).det ≠ 0 := by
    rw [gram_eq, det_pb, hA.2, mul_one]; exact pow_ne_zero _ ha
  obtain ⟨s, y, μ, p⟩ := hD A _ a (hΨ.maj hA.1 hn) hG hprod
  replace p := p.weaken (le_max_left D 1)
  have hinv : pb (binv A ν H) (anu n ν ℚ) = castM ℚ A := by
    have : H * binv A ν H = 1 := by
      unfold binv
      rw [← mul_eq_one_comm, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Hᵀ]
      change anu n ν ℚ * pb H (castM ℚ A) = 1
      rw [hH, anu_mul_self]
    rw [← hH, pb_pb, this, pb_one]
  obtain ⟨hsν, hQ⟩ := exists_blocky hν p.le (P := binv A ν H * castM ℚ (cols y))
    (G := castM ℚ (gram A y)) (by rw [← pb_pb, hinv, gram_eq, castM_pb])
    (fun i j hi hj => by rw [bf_eb, gram_castM]; simp [gram, bf_cv, p.split i j hi hj])
    (by rw [castM_det]; exact_mod_cast p.det)
  obtain ⟨Q, b1, b2, b3, b4⟩ := hT (s, gram A y) (by
    simp only [T, mem_product, mem_range, Set.Finite.mem_toFinset]
    exact ⟨by omega, p.gram_le⟩) ⟨hsν, hQ⟩
  obtain ⟨t, ht, hβ⟩ := exists_basis' hodd hA.2 hN
    (by rw [← pb_pb, ← castM_pb, ← gram_eq]; exact b2) (b3.mul_left (cols y))
  obtain ⟨ξ, hξ, γ, hγ, hβγ⟩ := hrep _ hβ
  obtain ⟨k, hk, hsc⟩ := p.scales hD' hsν hν
  refine ⟨ξ, hξ, γ, k, hγ, hk, fun j => ?_⟩
  rw [← hβγ]
  have : len Ψ (colv (qr (t • (castM ℚ (cols y) * Q))) j) =
      len Ψ (colv (qr (castM ℚ (cols y) * Q)) j) := by
    have e : colv (qr (t • (castM ℚ (cols y) * Q))) j =
        (t : ℝ) • colv (qr (castM ℚ (cols y) * Q)) j := by ext; simp [colv]
    rw [e, len_smul]; rcases ht with rfl | rfl <;> simp
  rw [this, qr_mul, qr_castM]
  exact len_colv_blocky b1 b4 Ψ _ _ (fun i => (hsc i).1) (fun i => (sc_pos _ _ _).le)
    (fun i => (hsc i).2) (by positivity) j

end
end Inputs.BB
