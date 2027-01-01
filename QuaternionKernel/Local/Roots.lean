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

public import QuaternionKernel.Local.Cong

/-!
# Roots in deep congruence subgroups

For `n` with `ord n ≤ a` and `m > a`, every element of `K(m + a)` is the `n`-th power
of an element of `K(m)`. This replaces the use of the exponential map in Section 10.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace QuaternionKernel.Local

open Matrix

variable {F : Type} [Field F] [LField F]

/-- Congruence of integral matrices modulo `ϖ ^ k` is compatible with products. -/
theorem msm_mul_congr {k : ℤ} {A A' B B' : M2 F} (hA : MSm 0 A) (hB' : MSm 0 B')
    (h1 : MSm k (A - A')) (h2 : MSm k (B - B')) : MSm k (A * B - A' * B') := by
  have : A * B - A' * B' = A * (B - B') + (A - A') * B' := by noncomm_ring
  rw [this]
  exact (hA.mul' h2 (by omega)).add (h1.mul' hB' (by omega))

theorem msm_trans {k : ℤ} {A B C : M2 F} (h1 : MSm k (A - B)) (h2 : MSm k (B - C)) :
    MSm k (A - C) := by
  simpa using h1.add h2

theorem msm_of_sub_one {k : ℤ} (hk : 0 ≤ k) {A : M2 F} (hA : MSm k (A - 1)) : MSm 0 A := by
  simpa using (hA.mono hk).add MSm.one

/-- `(A B) ^ n ≡ A ^ n B ^ n` modulo `ϖ ^ (k + l)`. -/
theorem msm_mul_pow_approx {k l : ℤ} (hk : 0 ≤ k) (hl : 0 ≤ l) {A B : M2 F}
    (hA : MSm k (A - 1)) (hB : MSm l (B - 1)) (n : ℕ) :
    MSm (k + l) ((A * B) ^ n - A ^ n * B ^ n) := by
  have A0 := msm_of_sub_one hk hA
  have B0 := msm_of_sub_one hl hB
  induction n with
  | zero => simpa using MSm.zero (F := F) (k + l)
  | succ n ih =>
    have hBn := msm_pow_sub_one hl hB n
    have An0 := (A0.pow n)
    have s1 : MSm (k + l) ((A * B) ^ (n + 1) - A ^ n * B ^ n * (A * B)) := by
      rw [pow_succ, ← sub_mul]
      exact ih.mul' (A0.mul' B0 le_rfl) (by omega)
    have s2 : MSm (k + l) (B ^ n * A - A * B ^ n) := by
      have : B ^ n * A - A * B ^ n = (B ^ n - 1) * (A - 1) - (A - 1) * (B ^ n - 1) := by
        noncomm_ring
      rw [this]
      exact (hBn.mul' hA (by omega)).sub (hA.mul hBn)
    have s3 : MSm (k + l) (A ^ n * B ^ n * (A * B) - A ^ (n + 1) * B ^ (n + 1)) := by
      have : A ^ n * B ^ n * (A * B) - A ^ (n + 1) * B ^ (n + 1) =
          A ^ n * (B ^ n * A - A * B ^ n) * B := by
        rw [pow_succ A, pow_succ' B, (Commute.self_pow B n).eq]; simp only [mul_sub, sub_mul, mul_assoc]
      rw [this]
      exact (An0.mul' s2 (m := k + l) (by omega)).mul' B0 (by omega)
    exact msm_trans s1 s3

/-- Lifting an approximately traceless small matrix to `SL₂`. -/
theorem exists_lift {k : ℤ} (hk : 1 ≤ k) {Z : M2 F} (hZ : MSm k Z)
    (htr : Sm (k + k) (Z 0 0 + Z 1 1)) :
    ∃ c : G F, MSm k (mat c - 1) ∧ MSm (k + k) (mat c - 1 - Z) := by
  have hu : vl (1 + Z 0 0) = 1 := unit_of_sm_sub_one (by simpa using (hZ 0 0).mono hk)
  have hne : 1 + Z 0 0 ≠ 0 := ne_zero_of_unit hu
  let d := (1 + Z 0 1 * Z 1 0) * (1 + Z 0 0)⁻¹
  have hd : (1 + Z 0 0) * d - Z 0 1 * Z 1 0 = 1 := by
    simp only [d]; field_simp; ring
  have hdd : Sm (k + k) (d - 1 - Z 1 1) := by
    rw [← sm_unit_mul_iff hu]
    have : (d - 1 - Z 1 1) * (1 + Z 0 0) = Z 0 1 * Z 1 0 - (Z 0 0 + Z 1 1) - Z 0 0 * Z 1 1 := by
      linear_combination hd
    rw [this]
    exact (((hZ 0 1).mul (hZ 1 0)).sub htr).sub ((hZ 0 0).mul (hZ 1 1))
  refine ⟨mk2 (1 + Z 0 0) (Z 0 1) (Z 1 0) d hd, msm_sub_one_iff.2 ⟨?_, hZ 0 1, hZ 1 0, ?_⟩, ?_⟩
  · simpa using hZ 0 0
  · simpa using (hdd.mono (by omega)).add (hZ 1 1)
  · have e : mat (mk2 (1 + Z 0 0) (Z 0 1) (Z 1 0) d hd) - 1 - Z = !![0, 0; 0, d - 1 - Z 1 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [mat, mk2]
    rw [e]
    exact forall2 (Sm.zero _) (Sm.zero _) (Sm.zero _) hdd

theorem sm_trace {k : ℤ} {g : G F} (hg : MSm k (mat g - 1)) :
    Sm (k + k) (g 0 0 - 1 + (g 1 1 - 1)) := by
  obtain ⟨h0, h1, h2, h3⟩ := msm_sub_one_iff.1 hg
  have : g 0 0 - 1 + (g 1 1 - 1) = g 0 1 * g 1 0 - (g 0 0 - 1) * (g 1 1 - 1) := by
    linear_combination det_eq g
  rw [this]
  exact (h1.mul h2).sub (h0.mul h3)

/-- One step of successive approximation. -/
theorem root_step {n a m k : ℕ} (hn : ¬ Sm ((a : ℤ) + 1) (n : F)) (hm : a < m) (hk : m ≤ k) {g h : G F}
    (hh : h ∈ cong F m) (hr : (h ^ n)⁻¹ * g ∈ cong F (k + a)) :
    ∃ h' ∈ cong F m, h⁻¹ * h' ∈ cong F k ∧ (h' ^ n)⁻¹ * g ∈ cong F (k + 1 + a) := by
  have hn' := hn
  have hn0 : (n : F) ≠ 0 := ne_zero_of_not_sm hn'
  have hinv : Sm (-(a : ℤ)) (n : F)⁻¹ := (sm_inv_of_not hn').mono (by omega)
  set r := (h ^ n)⁻¹ * g with hrdef
  have hR : MSm ((k : ℤ) + a) (mat r - 1) := by exact_mod_cast mem_cong.1 hr
  let Z : M2 F := (n : F)⁻¹ • (mat r - 1)
  have hZ : MSm k Z := (MSm.smul hinv hR).mono (by omega)
  have htr : Sm ((k : ℤ) + k) (Z 0 0 + Z 1 1) := by
    have := (hinv.mul (sm_trace hR)).mono (k := (k : ℤ) + k) (by omega)
    convert this using 1
    change (n : F)⁻¹ * (r 0 0 - 1) + (n : F)⁻¹ * (r 1 1 - 1) = _
    ring
  obtain ⟨c, hc, hcZ⟩ := exists_lift (by omega) hZ htr
  have hcm : c ∈ cong F m := hc.mono (by exact_mod_cast hk)
  refine ⟨h * c, mul_mem hh hcm, by rw [inv_mul_cancel_left]; exact hc, ?_⟩
  have hH : MSm m (mat h - 1) := hh
  have e1 : MSm ((k : ℤ) + 1 + a) ((mat h * mat c) ^ n - mat h ^ n * mat c ^ n) :=
    (msm_mul_pow_approx (by omega) (by omega) hH hc n).mono (by omega)
  have e2 : MSm ((k : ℤ) + 1 + a) (mat c ^ n - mat r) := by
    have hnZ : n • Z = mat r - 1 := by
      simp only [Z]; rw [← Nat.cast_smul_eq_nsmul F, smul_smul, mul_inv_cancel₀ hn0, one_smul]
    have : mat c ^ n - mat r = (mat c ^ n - 1 - n • (mat c - 1)) + n • (mat c - 1 - Z) := by
      rw [smul_sub n (mat c - 1) Z, hnZ]; abel
    rw [this]
    exact ((msm_pow_approx (by omega) hc n).add (hcZ.nsmul n)).mono (by omega)
  have e3 : MSm ((k : ℤ) + 1 + a) (mat h ^ n * mat c ^ n - mat g) := by
    have : mat h ^ n * mat c ^ n - mat g = mat h ^ n * (mat c ^ n - mat r) := by
      rw [mul_sub, hrdef, mat_mul, ← mat_pow, ← mul_assoc, mat_mul_inv, one_mul]
    rw [this]
    exact ((msm_of_mem_cong hh).pow n).mul' e2 (by omega)
  have e4 : MSm ((k : ℤ) + 1 + a) (mat ((h * c) ^ n) - mat g) := msm_trans e1 e3
  apply inv_mul_mem_cong_of (cong_le_K _ (pow_mem (mul_mem hh hcm) n))
  have := e4.neg
  rw [neg_sub] at this
  exact_mod_cast this

theorem eq_one_of_forall_mem_cong {g : G F} (h : ∀ k, g ∈ cong F k) : g = 1 := by
  apply Subtype.ext
  change mat g = mat 1
  ext i j
  exact sub_eq_zero.1 (eq_zero_of_forall_sm fun k => mem_cong.1 (h k) i j)

theorem msm_sub_of_inv_mul {k : ℤ} {g h : G F} (hg : g ∈ K F) (hd : MSm k (mat (g⁻¹ * h) - 1)) :
    MSm k (mat h - mat g) := by
  have : mat h - mat g = mat g * (mat (g⁻¹ * h) - 1) := by
    rw [mul_sub, mul_one, ← mat_mul, mul_inv_cancel_left]
  rw [this]
  exact (msm_of_mem_cong hg).mul' hd (by omega)

theorem msm_pow_congr {k : ℤ} {A B : M2 F} (hA : MSm 0 A) (hB : MSm 0 B) (h : MSm k (A - B))
    (n : ℕ) : MSm k (A ^ n - B ^ n) := by
  induction n with
  | zero => simpa using MSm.zero (F := F) k
  | succ n ih => rw [pow_succ, pow_succ]; exact msm_mul_congr (hA.pow n) hB ih h

/-- A Cauchy sequence in `K` converges. -/
theorem exists_limit_G {c : ℕ} (f : ℕ → G F) (hK : ∀ i, f i ∈ K F)
    (hf : ∀ i : ℕ, MSm ((c : ℤ) + i) (mat (f (i + 1)) - mat (f i))) :
    ∃ g : G F, ∀ i : ℕ, MSm ((c : ℤ) + i) (mat g - mat (f i)) := by
  choose A hA using fun i j => exists_limit (c := c) (fun t => mat (f t) i j) fun t => hf t i j
  have key : ∀ t : ℕ, ∀ (i j i' j' : Fin 2),
      Sm ((c : ℤ) + t) (A i j * A i' j' - mat (f t) i j * mat (f t) i' j') := by
    intro t i j i' j'
    have h0 : Sm 0 (A i j) := (sm_congr ((hA i j 0).mono (by omega))).2 (mem_K.1 (hK 0) i j)
    have : A i j * A i' j' - mat (f t) i j * mat (f t) i' j' =
        A i j * (A i' j' - mat (f t) i' j') + (A i j - mat (f t) i j) * mat (f t) i' j' := by ring
    rw [this]
    exact (h0.mul' (hA i' j' t) (by omega)).add ((hA i j t).mul' (mem_K.1 (hK t) i' j') (by omega))
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    rw [← sub_eq_zero]
    refine eq_zero_of_forall_sm fun t => ?_
    have := ((key t 0 0 1 1).sub (key t 0 1 1 0)).mono (k := t) (by omega)
    convert this using 1
    linear_combination det_eq (f t)
  exact ⟨mk2 _ _ _ _ hdet, fun t => forall2 (hA 0 0 t) (hA 0 1 t) (hA 1 0 t) (hA 1 1 t)⟩

/-- Iterating a refinement step. -/
theorem exists_seq {X : Type*} (P : ℕ → X → Prop) (R : ℕ → X → X → Prop) {x₀ : X} (h₀ : P 0 x₀)
    (step : ∀ i x, P i x → ∃ y, P (i + 1) y ∧ R i x y) :
    ∃ f : ℕ → X, (∀ i, P i (f i)) ∧ ∀ i, R i (f i) (f (i + 1)) := by
  let s : (i : ℕ) → {x // P i x} := fun i =>
    Nat.rec ⟨x₀, h₀⟩ (fun i x => ⟨(step i x.1 x.2).choose, (step i x.1 x.2).choose_spec.1⟩) i
  exact ⟨fun i => (s i).1, fun i => (s i).2, fun i => (step i (s i).1 (s i).2).choose_spec.2⟩

/-- Every element of `K(m + a)` is an `n`-th power in `K(m)`, if `ord n ≤ a` and `a < m`. -/
theorem exists_root {n a m : ℕ} (hn : ¬ Sm ((a : ℤ) + 1) (n : F)) (hm : a < m) {g : G F}
    (hg : g ∈ cong F (m + a)) : ∃ h ∈ cong F m, h ^ n = g := by
  obtain ⟨f, hf, hstep⟩ := exists_seq
    (fun i h => h ∈ cong F m ∧ (h ^ n)⁻¹ * g ∈ cong F (m + i + a))
    (fun i h h' => h⁻¹ * h' ∈ cong F (m + i)) (x₀ := 1)
    ⟨(cong F m).one_mem, by simpa using hg⟩ fun i h hh => by
      obtain ⟨h', h1, h2, h3⟩ := root_step (k := m + i) hn hm (Nat.le_add_right m i) hh.1 hh.2
      exact ⟨h', ⟨h1, cong_anti (by omega) h3⟩, h2⟩
  have hK : ∀ i, f i ∈ K F := fun i => cong_le_K _ (hf i).1
  obtain ⟨h, hh⟩ := exists_limit_G (c := m) f hK fun i => by
    have := msm_sub_of_inv_mul (hK i) (mem_cong.1 (hstep i))
    exact_mod_cast this
  have hmem : ∀ i, (f i)⁻¹ * h ∈ cong F (m + i) := fun i =>
    inv_mul_mem_cong_of (hK i) (by exact_mod_cast hh i)
  have hm' : h ∈ cong F m := by
    have := mul_mem (hf 0).1 (cong_anti (Nat.le_add_right m 0) (hmem 0))
    rwa [mul_inv_cancel_left] at this
  refine ⟨h, hm', inv_mul_eq_one.1 (eq_one_of_forall_mem_cong fun i => ?_)⟩
  have h1 : (h ^ n)⁻¹ * f i ^ n ∈ cong F i := by
    refine inv_mul_mem_cong_of (pow_mem (cong_le_K _ hm') n) ?_
    have := (msm_pow_congr (msm_of_mem_cong hm') (msm_of_mem_cong (hK i)) (hh i) n).neg
    rw [neg_sub] at this
    exact this.mono (by omega)
  have h2 := mul_mem h1 (cong_anti (by omega) (hf i).2)
  rwa [mul_assoc, mul_inv_cancel_left] at h2

theorem not_sm_ord_natCast (n : ℕ) (hn : n ≠ 0) :
    ¬ Sm (((ord (n : F)).toNat : ℤ) + 1) (n : F) := by
  have h0 : (n : F) ≠ 0 := Nat.cast_ne_zero.2 hn
  have := (sm_iff h0).1 (Sm.natCast n)
  rw [Int.toNat_of_nonneg this]
  exact not_sm_ord_succ h0

/-- Uniform form: for fixed `n` there are a threshold and a loss. -/
theorem exists_root_uniform {n : ℕ} (hn : n ≠ 0) :
    ∃ m₀ a : ℕ, ∀ m ≥ m₀, ∀ g ∈ cong F (m + a), ∃ h ∈ cong F m, h ^ n = g :=
  ⟨(ord (n : F)).toNat + 1, (ord (n : F)).toNat,
    fun _ hm _ hg => exists_root (not_sm_ord_natCast n hn) hm hg⟩

/-- A subgroup containing all `n`-th powers of elements of `K(m)` contains `K(m + a)`. -/
theorem cong_le_of_pow_mem {n a m : ℕ} (hn : ¬ Sm ((a : ℤ) + 1) (n : F)) (hm : a < m)
    {H : Subgroup (G F)} (hH : ∀ h ∈ cong F m, h ^ n ∈ H) : cong F (m + a) ≤ H := by
  intro g hg
  obtain ⟨h, hh, rfl⟩ := exists_root hn hm hg
  exact hH h hh

end QuaternionKernel.Local

end
