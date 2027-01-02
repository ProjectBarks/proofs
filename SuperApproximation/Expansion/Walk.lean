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

public import SuperApproximation.Definitions

/-!
# Averaging operators on a finite group

For weights `w : G → ℝ` on a finite group, `avg w f x = ∑ s, w s * f (s⁻¹ * x)`. Read as an
operation on two weight functions this is convolution. We record the elementary identities
between the inner product, the Dirichlet energy and convolution.
-/

@[expose] public section

set_option linter.all false

namespace Expansion

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

variable {G : Type*} [Fintype G]

/-- The inner product of real functions on a finite type. -/
def ip (f g : G → ℝ) : ℝ := ∑ x, f x * g x

/-- The squared `ℓ²` norm. -/
def nsq (f : G → ℝ) : ℝ := ∑ x, f x ^ 2

theorem ip_self (f : G → ℝ) : ip f f = nsq f := by simp [ip, nsq, sq]

theorem ip_comm (f g : G → ℝ) : ip f g = ip g f := by simp [ip, mul_comm]

theorem nsq_nonneg (f : G → ℝ) : 0 ≤ nsq f := sum_nonneg fun _ _ => sq_nonneg _

theorem sq_le_nsq (f : G → ℝ) (x : G) : f x ^ 2 ≤ nsq f :=
  single_le_sum (f := fun x => f x ^ 2) (fun _ _ => sq_nonneg _) (mem_univ x)

theorem ip_sq_le (f g : G → ℝ) : ip f g ^ 2 ≤ nsq f * nsq g :=
  sum_mul_sq_le_sq_mul_sq _ _ _

theorem nsq_sub (f g : G → ℝ) : nsq (fun x => f x - g x) = nsq f - 2 * ip f g + nsq g := by
  simp only [nsq, ip, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem nsq_add (f g : G → ℝ) : nsq (fun x => f x + g x) = nsq f + 2 * ip f g + nsq g := by
  simp only [nsq, ip, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem nsq_smul (c : ℝ) (f : G → ℝ) : nsq (fun x => c * f x) = c ^ 2 * nsq f := by
  simp only [nsq, mul_sum, mul_pow]

theorem ip_smul_left (c : ℝ) (f g : G → ℝ) : ip (fun x => c * f x) g = c * ip f g := by
  simp only [ip, mul_sum, mul_assoc]

theorem ip_smul_right (c : ℝ) (f g : G → ℝ) : ip f (fun x => c * g x) = c * ip f g := by
  rw [ip_comm, ip_smul_left, ip_comm]

theorem ip_sub_left (f g k : G → ℝ) : ip (fun x => f x - g x) k = ip f k - ip g k := by
  simp only [ip, sub_mul, sum_sub_distrib]

theorem ip_sub_right (f g k : G → ℝ) : ip f (fun x => g x - k x) = ip f g - ip f k := by
  simp only [ip, mul_sub, sum_sub_distrib]

theorem ip_add_left (f g k : G → ℝ) : ip (fun x => f x + g x) k = ip f k + ip g k := by
  simp only [ip, add_mul, sum_add_distrib]

theorem ip_add_right (f g k : G → ℝ) : ip f (fun x => g x + k x) = ip f g + ip f k := by
  simp only [ip, mul_add, sum_add_distrib]

variable [Group G]

/-- The averaging operator of the weights `w`, which is also the convolution `w * f`. -/
def avg (w f : G → ℝ) (x : G) : ℝ := ∑ s, w s * f (s⁻¹ * x)

/-- The Dirichlet energy `∑ s, w s * ∑ x, (f x - f (s⁻¹ * x))²`. -/
def energy (w f : G → ℝ) : ℝ := ∑ s, w s * ∑ x, (f x - f (s⁻¹ * x)) ^ 2

/-- Symmetry of weights under inversion. -/
def IsSymm (w : G → ℝ) : Prop := ∀ s, w s⁻¹ = w s

/-- A probability measure on `G`. -/
structure IsProb (w : G → ℝ) : Prop where
  nonneg : ∀ s, 0 ≤ w s
  sum_eq : ∑ s, w s = 1

theorem sum_mul_left' (s : G) (f : G → ℝ) : ∑ x, f (s * x) = ∑ x, f x :=
  Fintype.sum_equiv (Equiv.mulLeft s) _ _ fun _ => rfl

theorem sum_mul_right' (s : G) (f : G → ℝ) : ∑ x, f (x * s) = ∑ x, f x :=
  Fintype.sum_equiv (Equiv.mulRight s) _ _ fun _ => rfl

theorem sum_inv' (f : G → ℝ) : ∑ x, f x⁻¹ = ∑ x, f x :=
  Fintype.sum_equiv (Equiv.inv G) _ _ fun _ => rfl

theorem sum_avg (w f : G → ℝ) : ∑ x, avg w f x = (∑ s, w s) * ∑ x, f x := by
  unfold avg
  rw [sum_comm, sum_mul]
  exact sum_congr rfl fun s _ => by rw [← mul_sum, sum_mul_left']

theorem avg_const (w : G → ℝ) (c : ℝ) (x : G) : avg w (fun _ => c) x = (∑ s, w s) * c := by
  simp [avg, sum_mul]

theorem avg_add (w f g : G → ℝ) : avg w (fun x => f x + g x) = fun x => avg w f x + avg w g x := by
  funext x; simp [avg, mul_add, sum_add_distrib]

theorem avg_sub (w f g : G → ℝ) : avg w (fun x => f x - g x) = fun x => avg w f x - avg w g x := by
  funext x; simp [avg, mul_sub, sum_sub_distrib]

theorem avg_smul (w : G → ℝ) (c : ℝ) (f : G → ℝ) :
    avg w (fun x => c * f x) = fun x => c * avg w f x := by
  funext x; simp [avg, mul_sum, mul_left_comm]

theorem avg_add_left (u v f : G → ℝ) :
    avg (fun s => u s + v s) f = fun x => avg u f x + avg v f x := by
  funext x; simp [avg, add_mul, sum_add_distrib]

theorem avg_sub_left (u v f : G → ℝ) :
    avg (fun s => u s - v s) f = fun x => avg u f x - avg v f x := by
  funext x; simp [avg, sub_mul, sum_sub_distrib]

theorem avg_smul_left (c : ℝ) (w f : G → ℝ) :
    avg (fun s => c * w s) f = fun x => c * avg w f x := by
  funext x; simp [avg, mul_sum, mul_assoc]

theorem avg_const_left (c : ℝ) (f : G → ℝ) (x : G) :
    avg (fun _ => c) f x = c * ∑ s, f s := by
  unfold avg
  rw [← mul_sum]
  congr 1
  exact Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulRight x)) _ _ fun _ => rfl

theorem ip_avg (w f g : G → ℝ) : ip (avg w f) g = ∑ s, w s * ∑ x, f (s⁻¹ * x) * g x := by
  simp only [ip, avg, sum_mul, mul_sum, mul_assoc]
  exact sum_comm

theorem energy_eq (w f : G → ℝ) :
    energy w f = 2 * (∑ s, w s) * nsq f - 2 * ip (avg w f) f := by
  unfold energy
  rw [ip_avg, mul_assoc, sum_mul, mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  have : ∑ x, (f x - f (s⁻¹ * x)) ^ 2 = 2 * nsq f - 2 * ∑ x, f (s⁻¹ * x) * f x := by
    have h1 := nsq_sub f fun x => f (s⁻¹ * x)
    have h2 : nsq (fun x => f (s⁻¹ * x)) = nsq f := sum_mul_left' s⁻¹ fun x => f x ^ 2
    rw [h2, ip_comm] at h1
    refine h1.trans ?_
    unfold ip
    ring
  rw [this]; ring

theorem energy_nonneg {w : G → ℝ} (hw : ∀ s, 0 ≤ w s) (f : G → ℝ) : 0 ≤ energy w f :=
  sum_nonneg fun s _ => mul_nonneg (hw s) (sum_nonneg fun _ _ => sq_nonneg _)

theorem energy_mono {u v : G → ℝ} (h : ∀ s, u s ≤ v s) (f : G → ℝ) :
    energy u f ≤ energy v f :=
  sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (h s) (sum_nonneg fun _ _ => sq_nonneg _)

theorem energy_smul (c : ℝ) (w f : G → ℝ) : energy (fun s => c * w s) f = c * energy w f := by
  simp [energy, mul_sum, mul_assoc]

theorem energy_sub_const (w f : G → ℝ) (c : ℝ) :
    energy w (fun x => f x - c) = energy w f := by simp [energy]

theorem ip_avg_symm {w : G → ℝ} (hw : IsSymm w) (f g : G → ℝ) :
    ip (avg w f) g = ip f (avg w g) := by
  rw [ip_comm f, ip_avg, ip_avg, ← sum_inv']
  refine sum_congr rfl fun s _ => ?_
  rw [hw s, inv_inv]
  congr 1
  rw [← sum_mul_left' s⁻¹]
  exact sum_congr rfl fun x _ => by rw [mul_inv_cancel_left, mul_comm]

theorem avg_assoc (u v f : G → ℝ) : avg (avg u v) f = avg u (avg v f) := by
  funext x
  simp only [avg, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [← sum_mul_left' s]
  exact sum_congr rfl fun t _ => by simp [mul_assoc]

theorem avg_inv (u v : G → ℝ) (x : G) :
    avg u v x⁻¹ = avg (fun s => v s⁻¹) (fun s => u s⁻¹) x := by
  unfold avg
  refine Fintype.sum_equiv ⟨fun s => x * s, fun t => x⁻¹ * t, by intro; simp, by intro; simp⟩ _ _ fun s => ?_
  simp [mul_comm]

theorem IsSymm.sq {u : G → ℝ} (hu : IsSymm u) : IsSymm (avg u u) := fun x => by
  rw [avg_inv]
  congr 1 <;> exact funext hu

theorem IsSymm.triple {u : G → ℝ} (hu : IsSymm u) (v : G → ℝ) (hv : IsSymm v) :
    IsSymm (avg u (avg v u)) := fun x => by
  rw [avg_inv]
  have h1 : (fun s => u s⁻¹) = u := funext hu
  have h2 : (fun s => avg v u s⁻¹) = avg u v := by
    funext s; rw [avg_inv, h1, show (fun s => v s⁻¹) = v from funext hv]
  rw [h1, h2, avg_assoc]

theorem avg_nonneg {u v : G → ℝ} (hu : ∀ s, 0 ≤ u s) (hv : ∀ s, 0 ≤ v s) (x : G) :
    0 ≤ avg u v x := sum_nonneg fun s _ => mul_nonneg (hu s) (hv _)

theorem avg_mono {w f g : G → ℝ} (hw : ∀ s, 0 ≤ w s) (h : ∀ x, f x ≤ g x) (x : G) :
    avg w f x ≤ avg w g x := sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h _) (hw s)

theorem avg_mono_left {u v f : G → ℝ} (hf : ∀ s, 0 ≤ f s) (h : ∀ x, u x ≤ v x) (x : G) :
    avg u f x ≤ avg v f x := sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (h _) (hf _)

theorem IsProb.mul {u v : G → ℝ} (hu : IsProb u) (hv : IsProb v) : IsProb (avg u v) :=
  ⟨avg_nonneg hu.nonneg hv.nonneg, by rw [sum_avg, hu.sum_eq, hv.sum_eq, one_mul]⟩

theorem IsProb.le_one {u : G → ℝ} (hu : IsProb u) (x : G) : u x ≤ 1 :=
  hu.sum_eq ▸ single_le_sum (fun s _ => hu.nonneg s) (mem_univ x)

theorem IsProb.nsq_le_one {u : G → ℝ} (hu : IsProb u) : nsq u ≤ 1 := by
  rw [← hu.sum_eq]
  exact sum_le_sum fun s _ => by nlinarith [hu.nonneg s, hu.le_one s]

/-- Averaging by a probability measure does not increase the squared norm. -/
theorem IsProb.nsq_avg_le {w : G → ℝ} (hw : IsProb w) (f : G → ℝ) : nsq (avg w f) ≤ nsq f := by
  have h : ∀ x, avg w f x ^ 2 ≤ avg w (fun y => f y ^ 2) x := fun x => by
    have := sum_mul_sq_le_sq_mul_sq univ (fun s => √(w s)) (fun s => √(w s) * f (s⁻¹ * x))
    have e1 : ∀ s, √(w s) * (√(w s) * f (s⁻¹ * x)) = w s * f (s⁻¹ * x) := fun s => by
      rw [← mul_assoc, Real.mul_self_sqrt (hw.nonneg s)]
    simp only [e1, mul_pow, Real.sq_sqrt (hw.nonneg _), hw.sum_eq, one_mul] at this
    exact this
  calc nsq (avg w f) ≤ ∑ x, avg w (fun y => f y ^ 2) x := sum_le_sum fun x _ => h x
    _ = nsq f := by rw [sum_avg, hw.sum_eq, one_mul]; rfl

theorem IsProb.nsq_avg_le_left {w : G → ℝ} (hw : IsProb w) (f : G → ℝ) :
    nsq (avg f w) ≤ nsq f := by
  have hw' : IsProb fun s => w s⁻¹ := ⟨fun s => hw.nonneg _, by rw [sum_inv', hw.sum_eq]⟩
  have := hw'.nsq_avg_le fun s => f s⁻¹
  have e1 : nsq (fun s => f s⁻¹) = nsq f := sum_inv' fun s => f s ^ 2
  have e2 : nsq (avg (fun s => w s⁻¹) fun s => f s⁻¹) = nsq (avg f w) := by
    unfold nsq
    rw [← sum_inv' fun x => avg f w x ^ 2]
    simp only [avg_inv]
  rwa [e1, e2] at this

/-- The point mass at `1`. -/
def dirac [DecidableEq G] (x : G) : ℝ := if x = 1 then 1 else 0

theorem dirac_avg [DecidableEq G] (f : G → ℝ) : avg dirac f = f := by
  funext x; simp [avg, dirac]

theorem avg_dirac [DecidableEq G] (f : G → ℝ) : avg f dirac = f := by
  funext x
  rw [← inv_inv x, avg_inv]
  have : (fun s : G => dirac s⁻¹) = dirac := by funext s; simp [dirac]
  rw [this, dirac_avg, inv_inv]

theorem isProb_dirac [DecidableEq G] : IsProb (dirac : G → ℝ) :=
  ⟨fun s => by unfold dirac; split_ifs <;> norm_num, by simp [dirac]⟩

theorem symm_dirac [DecidableEq G] : IsSymm (dirac : G → ℝ) := fun s => by simp [dirac]

/-- The `n`-fold convolution power. -/
def cpow [DecidableEq G] (w : G → ℝ) : ℕ → G → ℝ
  | 0 => dirac
  | n + 1 => avg w (cpow w n)

theorem cpow_zero [DecidableEq G] (w : G → ℝ) : cpow w 0 = dirac := rfl

theorem cpow_succ [DecidableEq G] (w : G → ℝ) (n : ℕ) : cpow w (n + 1) = avg w (cpow w n) := rfl

theorem cpow_one [DecidableEq G] (w : G → ℝ) : cpow w 1 = w := avg_dirac w

theorem cpow_add [DecidableEq G] (w : G → ℝ) (m n : ℕ) :
    cpow w (m + n) = avg (cpow w m) (cpow w n) := by
  induction m with
  | zero => rw [zero_add, cpow_zero, dirac_avg]
  | succ m ih => rw [Nat.succ_add, cpow_succ, cpow_succ, ih, avg_assoc]

theorem cpow_mul [DecidableEq G] (w : G → ℝ) (m n : ℕ) :
    cpow w (m * n) = cpow (cpow w m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ, add_comm, cpow_add, cpow_succ, ih]

theorem isProb_cpow [DecidableEq G] {w : G → ℝ} (hw : IsProb w) (n : ℕ) :
    IsProb (cpow w n) := by
  induction n with
  | zero => exact isProb_dirac
  | succ n ih => exact hw.mul ih

theorem isSymm_cpow [DecidableEq G] {w : G → ℝ} (hw : IsSymm w) (n : ℕ) : IsSymm (cpow w n) := by
  induction n with
  | zero => exact symm_dirac
  | succ n ih =>
    intro x
    rw [cpow_succ, avg_inv, show (fun s => w s⁻¹) = w from funext hw,
      show (fun s => Expansion.cpow w n s⁻¹) = Expansion.cpow w n from funext ih,
      ← cpow_succ]
    have := cpow_add w n 1
    rw [cpow_one] at this
    rw [this]

theorem IsProb.nsq_cpow_anti [DecidableEq G] {w : G → ℝ} (hw : IsProb w) {m n : ℕ}
    (h : m ≤ n) : nsq (cpow w n) ≤ nsq (cpow w m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [cpow_add]
  exact (isProb_cpow hw k).nsq_avg_le_left _

theorem IsProb.cpow_le [DecidableEq G] {w : G → ℝ} (hw : IsProb w) {m n : ℕ} {b : ℝ}
    (h : m ≤ n) (hb : ∀ x, cpow w m x ≤ b) (x : G) : cpow w n x ≤ b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm, cpow_add]
  calc _ ≤ avg (Expansion.cpow w k) (fun _ => b) x := avg_mono (isProb_cpow hw k).nonneg hb x
    _ = b := by rw [avg_const, (isProb_cpow hw k).sum_eq, one_mul]

end

end Expansion
