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

public import Fried.Full.Base
public import Fried.Core.Rounding

/-! Elementary facts about roots, powers and generators (§7). -/

@[expose] public section


set_option linter.unusedSectionVars false

namespace Fried.Full.Roots

open Finset

noncomputable section

variable (R : Roots)

theorem μ_pos : 0 < R.μ := by linarith [R.hμ]

theorem b_ne (θ : R.Θ) : R.b θ ≠ 0 := by
  intro h
  have h0 : (R.μ : ℂ) ≠ 0 := by exact_mod_cast (μ_pos R).ne'
  by_cases e : θ = R.o
  · rw [e, R.ho] at h; exact h0 h
  by_cases e' : θ = R.iv R.o
  · rw [e', R.hiv, R.ho] at h; exact inv_ne_zero h0 h
  have := (R.inside θ e e').1
  rw [h, norm_zero] at this
  linarith [inv_pos.2 (μ_pos R)]

@[simp] theorem iv_iv (θ : R.Θ) : R.iv (R.iv θ) = θ := R.inj (by simp [R.hiv])
@[simp] theorem cj_cj (θ : R.Θ) : R.cj (R.cj θ) = θ := R.inj (by simp [R.hcj])

theorem pw_zero : R.pw 0 = 1 := by ext θ; simp [pw]
theorem pw_add (k l : ℤ) : R.pw (k + l) = R.pw k * R.pw l := by
  ext θ; simp [pw, zpow_add₀ (b_ne R θ)]
theorem pw_nat (n : ℕ) : R.pw n = R.pw 1 ^ n := by ext θ; simp [pw]
theorem ι_pw (k : ℤ) : R.ι (R.pw k) = R.pw (-k) := by ext θ; simp [pw, ι, R.hiv]

theorem pw_mem (k : ℤ) : R.pw k ∈ R.O := Subring.subset_closure ⟨k, rfl⟩

theorem sym_pw (k : ℤ) : Sym R.cj (R.pw k) := fun θ => by simp [pw, R.hcj]

theorem sym_of_mem {f : R.E} (hf : f ∈ R.O) : Sym R.cj f := by
  induction hf using Subring.closure_induction with
  | mem x hx => obtain ⟨k, rfl⟩ := hx; exact sym_pw R k
  | zero => intro θ; simp
  | one => intro θ; simp
  | add x y _ _ hx hy => intro θ; simp [hx θ, hy θ]
  | neg x _ hx => intro θ; simp [hx θ]
  | mul x y _ _ hx hy => intro θ; simp [hx θ, hy θ]

theorem ι_mem {f : R.E} (hf : f ∈ R.O) : R.ι f ∈ R.O := by
  induction hf using Subring.closure_induction with
  | mem x hx => obtain ⟨k, rfl⟩ := hx; rw [ι_pw]; exact pw_mem R _
  | zero => exact R.O.zero_mem
  | one => exact R.O.one_mem
  | add x y _ _ hx hy => exact R.O.add_mem hx hy
  | neg x _ hx => exact R.O.neg_mem hx
  | mul x y _ _ hx hy => exact R.O.mul_mem hx hy

/-! ### Generators -/

@[simp] theorem gen_X (p : Bool → R.E) (i j r : Bool) (z : R.E) (θ : R.Θ) :
    R.gen p i j z ((false, r), θ) = if r = i then z θ * p j θ else 0 := by
  simp only [gen, mk']; split_ifs <;> simp_all

@[simp] theorem gen_Y (p : Bool → R.E) (i j r : Bool) (z : R.E) (θ : R.Θ) :
    R.gen p i j z ((true, r), θ) = if r = j then z (R.iv θ) * p i θ else 0 := by
  simp only [gen, mk']; split_ifs <;> simp_all [ι]

/-- `z ↦ E_ij(z)` as a linear map. -/
def genL (p : Bool → R.E) (i j : Bool) : R.E →ₗ[ℂ] R.V where
  toFun := R.gen p i j
  map_add' z w := by
    ext ⟨⟨_ | _, r⟩, θ⟩ <;> simp only [gen_X, gen_Y, Pi.add_apply] <;> split_ifs <;> ring
  map_smul' c z := by
    ext ⟨⟨_ | _, r⟩, θ⟩ <;> simp only [gen_X, gen_Y, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply] <;> split_ifs <;> ring

theorem genL_apply (p : Bool → R.E) (i j : Bool) (z : R.E) : genL R p i j z = R.gen p i j z := rfl

/-- The difference of the two sides of the equation defining `W`. -/
def defect (p : Bool → R.E) : R.V →ₗ[ℂ] R.E where
  toFun Z := ∑ i, R.ι (p i) * R.X Z i - ∑ j, p j * R.ι (R.Y Z j)
  map_add' Z Z' := by ext θ; simp [ι, X, Y]; ring
  map_smul' c Z := by ext θ; simp [ι, X, Y]; ring

theorem w_iff (p : Bool → R.E) (Z : R.V) : R.W p Z ↔ defect R p Z = 0 := by
  rw [W, ← sub_eq_zero]; rfl

theorem defect_apply (p : Bool → R.E) (Z : R.V) (θ : R.Θ) : defect R p Z θ =
    p true (R.iv θ) * Z ((false, true), θ) + p false (R.iv θ) * Z ((false, false), θ) -
      (p true θ * Z ((true, true), R.iv θ) + p false θ * Z ((true, false), R.iv θ)) := by
  simp [defect, ι, X, Y]

theorem defect_gen (p : Bool → R.E) (i j : Bool) (z : R.E) : defect R p (R.gen p i j z) = 0 := by
  ext θ; rw [defect_apply]; cases i <;> cases j <;> simp <;> ring

/-! ### Integral combinations -/

theorem val_zero {Cl V : Type} [AddCommGroup V] (G : Cl → V) : val G 0 = 0 :=
  Core.Build.val_zero G
theorem val_add {Cl V : Type} [AddCommGroup V] (G : Cl → V) (f g : Cl →₀ ℤ) :
    val G (f + g) = val G f + val G g := Core.Build.val_add G f g
theorem val_single {Cl V : Type} [AddCommGroup V] (G : Cl → V) (c : Cl) (k : ℤ) :
    val G (Finsupp.single c k) = k • G c := Core.Build.val_single G c k

/-- Every power is an integral combination of the powers `0, …, d - 1`. -/
theorem pw_eq_sum (k : ℤ) : ∃ c : ℕ → ℤ,
    R.pw k = ∑ l ∈ range (Fintype.card R.Θ), c l • R.pw l := by
  obtain ⟨c, hc⟩ := R.basis k
  exact ⟨c, funext fun θ => by simp [pw, hc θ]⟩

end

end Fried.Full.Roots
