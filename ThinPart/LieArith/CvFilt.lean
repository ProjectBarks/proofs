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

public import ThinPart.LieArith.CvExp
public import ThinPart.LieArith.CvBch

@[expose] public section

set_option linter.all false

set_option autoImplicit false
set_option linter.all false

namespace LieArith.Cv

open Module Finset Matrix ThinPart

noncomputable section

/-! # The BCH theorem for matrices filtered by a degree function -/

variable {F : Type} [Field F] {m : ℕ} {d : Fin m → ℤ}

theorem nlog_eq' (A : Mat m F) : nlog A = ∑ i ∈ range m,
    (((-1 : F) ^ (i + 1 + 1)) / ((i + 1 : ℕ) : F)) • (A - 1) ^ (i + 1) := by
  rw [nlog, sum_range_succ']; simp

theorem Up.nlog_sub {c : ℤ} {A B : Mat m F} (hA : Up d 1 (A - 1)) (hB : Up d 1 (B - 1))
    (h : Up d c (A - B)) : Up d (c + 1) (nlog A - nlog B - (A - B)) := by
  have h' : Up d c (A - 1 - (B - 1)) := by rwa [sub_sub_sub_cancel_right]
  have := hA.psum_sub hB h' (fun i => (((-1 : F) ^ (i + 1 + 1)) / ((i + 1 : ℕ) : F))) (by norm_num)
  rwa [sub_sub_sub_cancel_right, ← nlog_eq', ← nlog_eq'] at this

theorem Up.mul_sub_one {A B : Mat m F} (hA : Up d 1 (A - 1)) (hB : Up d 1 (B - 1)) :
    Up d 1 (A * B - 1) := by
  have : A * B - 1 = (A - 1) * (B - 1) + (A - 1) + (B - 1) := by noncomm_ring
  rw [this]; exact (((hA.mul hB).mono (by omega)).add hA).add hB

variable [CharZero F]

theorem nilExp_neg_mul {A : Mat m F} (h : IsNilpotent A) : nilExp (-A) * nilExp A = 1 := by
  rw [nilExp_eq h, nilExp_eq h.neg, IsNilpotent.exp_neg_mul_exp_self h]

theorem Up.exp_sub' {c : ℤ} {A : Mat m F} (hA : Up d 1 A) (h : Up d c A) :
    Up d (c + 1) (nilExp A - 1 - A) := by
  simpa [nilExp_zero] using hA.exp_sub_exp (Up.zero 1) (by simpa using h)

section BCH
open Bch Bch.Ser

variable (d) in
/-- Series whose `n`-th coefficient raises the degree by at least `n`. -/
def FSer (u : Ser (bnd d) (Mat m F)) : Prop := ∀ n : ℕ, Up d n (cf n u)

/-- Evaluation at `X = 1`. -/
def sev {K : ℕ} (u : Ser K (Mat m F)) : Mat m F := ∑ n ∈ range K, cf n u

theorem sev_add {K : ℕ} (u v : Ser K (Mat m F)) : sev (u + v) = sev u + sev v := by
  simp [sev, sum_add_distrib]
theorem sev_sub {K : ℕ} (u v : Ser K (Mat m F)) : sev (u - v) = sev u - sev v := by
  simp [sev, sum_sub_distrib]
theorem sev_sum {K : ℕ} (s : Finset ℕ) (u : ℕ → Ser K (Mat m F)) :
    sev (∑ i ∈ s, u i) = ∑ i ∈ s, sev (u i) := by
  simp only [sev, cf_sum]; exact sum_comm
theorem sev_smul {K : ℕ} (r : ℚ) (u : Ser K (Mat m F)) : sev (r • u) = r • sev u := by
  simp [sev, smul_sum]
theorem sev_one : sev (1 : Ser (bnd d) (Mat m F)) = 1 := by
  simp [sev, bnd_pos (d := d)]

theorem sev_mul {u v : Ser (bnd d) (Mat m F)} (hu : FSer d u) (hv : FSer d v) :
    sev (u * v) = sev u * sev v := by
  have key : ∀ n ∈ range (bnd d), cf n (u * v) =
      ∑ i ∈ range (bnd d), ∑ j ∈ range (bnd d), if i + j = n then cf i u * cf j v else 0 := by
    intro n hn
    rw [mem_range] at hn
    rw [cf_mul hn]
    have : ∀ i, (∑ j ∈ range (bnd d), if i + j = n then cf i u * cf j v else 0) =
        if i ≤ n then cf i u * cf (n - i) v else 0 := fun i => by
      split_ifs with hi
      · rw [sum_eq_single (n - i)]
        · rw [ite_eq_left (by omega)]
        · intro j _ hj; rw [ite_eq_right (by omega)]
        · intro h; exact absurd (mem_range.2 (by omega)) h
      · exact sum_eq_zero fun j _ => ite_eq_right (by omega)
    simp only [this]
    rw [← sum_filter]
    congr 1; ext i; simp; omega
  rw [sev, sum_congr rfl key, sum_comm, sev, sev, sum_mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [mem_range] at h
    exact (((hu i).mul (hv j)).eq_zero (by omega)).symm

theorem FSer.mul {u v : Ser (bnd d) (Mat m F)} (hu : FSer d u) (hv : FSer d v) :
    FSer d (u * v) := fun n => by
  by_cases hn : n < bnd d
  · rw [cf_mul hn]
    refine Up.sum fun i hi => ?_
    rw [mem_range] at hi
    exact ((hu i).mul (hv (n - i))).mono (by omega)
  · rw [cf_of_le (not_lt.1 hn)]; exact Up.zero _

theorem FSer.one : FSer d (1 : Ser (bnd d) (Mat m F)) := fun n => by
  rw [cf_one]; split_ifs with h
  · rw [h.1]; exact Up.one
  · exact Up.zero _

theorem FSer.sub {u v : Ser (bnd d) (Mat m F)} (hu : FSer d u) (hv : FSer d v) :
    FSer d (u - v) := fun n => by rw [cf_sub]; exact (hu n).sub (hv n)

theorem FSer.pow {u : Ser (bnd d) (Mat m F)} (hu : FSer d u) (k : ℕ) :
    FSer d (u ^ k) ∧ sev (u ^ k) = sev u ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact ⟨FSer.one, sev_one⟩
  | succ k ih => rw [pow_succ, pow_succ]; exact ⟨ih.1.mul hu, by rw [sev_mul ih.1 hu, ih.2]⟩

theorem FSer.psum {u : Ser (bnd d) (Mat m F)} (hu : FSer d u) (s : Finset ℕ) (r : ℕ → ℚ) :
    FSer d (∑ i ∈ s, r i • u ^ i) ∧ sev (∑ i ∈ s, r i • u ^ i) = ∑ i ∈ s, r i • sev u ^ i := by
  refine ⟨fun n => ?_, ?_⟩
  · rw [cf_sum]
    refine Up.sum fun i _ => ?_
    rw [cf_smul, ← Rat.cast_smul_eq_qsmul F]; exact ((hu.pow i).1 n).smul _
  · rw [sev_sum]; exact sum_congr rfl fun i _ => by rw [sev_smul, (hu.pow i).2]

theorem FSer.ex {u : Ser (bnd d) (Mat m F)} (hu : FSer d u) (h : Ord 1 u) :
    FSer d (Ser.ex u) ∧ sev (Ser.ex u) = nilExp (sev u) := by
  have h1 : Up d 1 (sev u) := Up.sum fun n _ => by
    rcases n with _ | n
    · rw [h 0 one_pos]; exact Up.zero _
    · exact (hu _).mono (by omega)
  rw [ex_eq h, nilExp_eq h1.nilp, IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (Nat.le_succ _) h1.pow_bnd)]
  exact hu.psum _ _

theorem FSer.mono1 {A : Mat m F} (h : Up d 1 A) :
    FSer d (Ser.mono 1 A : Ser (bnd d) (Mat m F)) := fun n => by
  rw [cf_mono]
  split_ifs with h1
  · rw [h1.1]; exact h
  · exact Up.zero _

theorem sev_mono1 (A : Mat m F) : sev (Ser.mono 1 A : Ser (bnd d) (Mat m F)) = A := by
  simp [sev, one_lt_bnd (d := d)]

/-- **Baker–Campbell–Hausdorff** for a Lie algebra of degree-raising matrices. -/
theorem bch (L : Submodule F (Mat m F)) (hL : ∀ A ∈ L, Up d 1 A)
    (hc : ∀ A ∈ L, ∀ B ∈ L, A * B - B * A ∈ L) {A B : Mat m F} (hA : A ∈ L) (hB : B ∈ L) :
    nlog (nilExp A * nilExp B) ∈ L := by
  have o : ∀ A : Mat m F, Ord 1 (Ser.mono 1 A : Ser (bnd d) (Mat m F)) := fun A => ord_mono A
  obtain ⟨f1, e1⟩ := (FSer.mono1 (hL A hA)).ex (o A)
  obtain ⟨f2, e2⟩ := (FSer.mono1 (hL B hB)).ex (o B)
  rw [sev_mono1 A] at e1; rw [sev_mono1 B] at e2
  have hI := inL_lg_ex_mul_ex (L := L.restrictScalars ℚ) hc (o A) (o B) (InL.mono' 1 hA)
    (InL.mono' 1 hB)
  have og := ord_mul_sub_one (ord_ex (o A) (o A)) (ord_ex (o B) (o B))
  have f3 := (f1.mul f2).sub FSer.one
  rw [lg_eq og] at hI
  have e3 := (f3.psum (range (bnd d + 1)) fun i => ((-1 : ℚ) ^ (i + 1) / i)).2
  rw [sev_sub, sev_mul f1 f2, e1, e2, sev_one] at e3
  have hup : Up d 1 (nilExp A * nilExp B - 1) := by
    have a1 := (hL A hA).exp_sub zero_le_one
    have a2 := (hL B hB).exp_sub zero_le_one
    have : nilExp A * nilExp B - 1 = (nilExp A - 1) * (nilExp B - 1) + (nilExp A - 1) +
        (nilExp B - 1) := by noncomm_ring
    rw [this]; exact (((a1.mul a2).mono (by omega)).add a1).add a2
  rw [nlog_eq hup.nilp, IsNilpotent.log_eq_sum (pow_eq_zero_of_le (Nat.le_succ _) hup.pow_bnd), ← e3]
  exact L.sum_mem fun n _ => hI n

end BCH

/-- To first order the product of exponentials is the exponential of the sum. -/
theorem nlog_mul_sub {c : ℤ} {A B : Mat m F} (hA : Up d 1 A) (hB : Up d 1 B)
    (h : Up d c (A + B)) : Up d (c + 1) (nlog (nilExp A * nilExp B) - (A + B)) := by
  have h1 := hA.exp_sub_exp hB.neg (c := c) (by rwa [sub_neg_eq_add])
  rw [sub_neg_eq_add] at h1
  have hb := hB.exp_sub zero_le_one
  have h2 : Up d (c + 1) (nilExp A * nilExp B - 1 - (A + B)) := by
    have e : nilExp A * nilExp B - 1 - (A + B) = (nilExp A - nilExp (-B) - (A + B)) +
        (nilExp A - nilExp (-B)) * (nilExp B - 1) := by
      have : nilExp (-B) * nilExp B = 1 := nilExp_neg_mul hB.nilp
      have h0 : nilExp (-B) * nilExp B = 1 := nilExp_neg_mul hB.nilp
      simp only [mul_sub, _root_.sub_mul, h0, mul_one]; abel
    have h3 : Up d c (nilExp A - nilExp (-B)) := by
      simpa using (h1.mono (by omega)).add h
    rw [e]; exact h1.add (h3.mul hb)
  have h4 : Up d c (nilExp A * nilExp B - 1) := by simpa using (h2.mono (by omega)).add h
  have h5 := ((hA.exp_sub zero_le_one).mul_sub_one hb).nlog_sub (B := 1)
    (by rw [sub_self]; exact Up.zero _) h4
  rw [nlog_eq (A := 1) (by simp), IsNilpotent.log_one, sub_zero] at h5
  convert h5.add h2 using 1; abel


end

end LieArith.Cv
