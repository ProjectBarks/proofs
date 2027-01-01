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

public import DegreeSixKernel.Imports
public import DegreeSixKernel.KernelCore.Ob.Tw
public import DegreeSixKernel.KernelCore.DT.Flt
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! Uniform estimates over a family in a filtered ring. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false

namespace KernelCore.Ob

open KernelCore KernelCore.DT

noncomputable section
/-! ## Uniform estimates over a family -/

section Grp
variable {D : Type} [DivisionRing D] (F : Flt D)

/-- A level of the filtration as a subgroup. -/
def lvl (k : ℕ) : AddSubgroup D where
  carrier := {x | F.sm k x}
  add_mem' := F.add
  zero_mem' := F.zero k
  neg_mem' := F.neg

variable {F} {k : ℕ} {x : D}

theorem sm_zs (h : F.sm k x) (a : ℤ) : F.sm k (a • x) := (lvl F k).zsmul_mem h a
theorem sm_ns (h : F.sm k x) (a : ℕ) : F.sm k (a • x) := (lvl F k).nsmul_mem h a

theorem bd_mul {e e' : ℕ} {y : D} (h : F.sm 0 (F.π ^ e * x)) (h' : F.sm 0 (F.π ^ e' * y)) :
    F.sm 0 (F.π ^ (e + e') * (x * y)) := by
  have := F.mulL h h'
  rwa [show F.π ^ e * x * (F.π ^ e' * y) = F.π ^ (e + e') * (x * y) by
    rw [pow_add, mul_assoc, mul_assoc, ← mul_assoc x, ← ((F.π_comm x).pow_left e').eq,
      mul_assoc]] at this

end Grp

section Fam
variable {D Ω : Type} [DivisionRing D] (F : Flt D) (n : Ω → ℕ)

/-- The family `x` is uniformly bounded. -/
def Ub (x : Ω → D) : Prop := ∃ e : ℕ, ∀ ω, e ≤ n ω → F.sm 0 (F.π ^ e * x ω)

/-- The family `x` is uniformly small. -/
def Us (x : Ω → D) : Prop := ∃ e : ℕ, ∀ ω k, k + e ≤ n ω → F.sm k (x ω)

/-- The families `x` and `y` are uniformly close. -/
def Uc (x y : Ω → D) : Prop := Us F n (fun ω ↦ x ω - y ω) ∧ Ub F n y

variable {F n} {x y x' y' : Ω → D}

theorem Ub.congr (h : Ub F n x) (e : ∀ ω, x ω = y ω) : Ub F n y := funext e ▸ h
theorem Us.congr (h : Us F n x) (e : ∀ ω, x ω = y ω) : Us F n y := funext e ▸ h

theorem ub_const (c : D) : Ub F n fun _ ↦ c := (F.bd c).imp fun _ h _ _ ↦ h

theorem ub_of (h : ∀ ω, F.sm 0 (x ω)) : Ub F n x := ⟨0, fun ω _ ↦ by simpa using h ω⟩

theorem Ub.add (h : Ub F n x) (h' : Ub F n y) : Ub F n fun ω ↦ x ω + y ω :=
  let ⟨e, he⟩ := h; let ⟨e', he'⟩ := h'
  ⟨e + e', fun ω hω ↦ by
    rw [mul_add]
    exact F.add (F.bd_mono (he ω (by omega)) (Nat.le_add_right _ _))
      (F.bd_mono (he' ω (by omega)) (Nat.le_add_left _ _))⟩

theorem Ub.neg (h : Ub F n x) : Ub F n fun ω ↦ -x ω :=
  h.imp fun _ he ω hω ↦ by rw [mul_neg]; exact F.neg (he ω hω)

theorem Ub.sub (h : Ub F n x) (h' : Ub F n y) : Ub F n fun ω ↦ x ω - y ω :=
  (h.add h'.neg).congr fun _ ↦ (sub_eq_add_neg _ _).symm

theorem Ub.mul (h : Ub F n x) (h' : Ub F n y) : Ub F n fun ω ↦ x ω * y ω :=
  let ⟨e, he⟩ := h; let ⟨e', he'⟩ := h'
  ⟨e + e', fun ω hω ↦ bd_mul (he ω (by omega)) (he' ω (by omega))⟩

theorem Ub.zs (h : Ub F n x) (a : Ω → ℤ) : Ub F n fun ω ↦ a ω • x ω :=
  h.imp fun _ he ω hω ↦ by rw [mul_smul_comm]; exact sm_zs (he ω hω) _

theorem Ub.ns (h : Ub F n x) (a : Ω → ℕ) : Ub F n fun ω ↦ a ω • x ω :=
  h.imp fun _ he ω hω ↦ by rw [mul_smul_comm]; exact sm_ns (he ω hω) _

theorem Ub.sum {ι : Type} (s : Finset ι) {z : ι → Ω → D} (h : ∀ i, Ub F n (z i)) :
    Ub F n fun ω ↦ ∑ i ∈ s, z i ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ub_const (F := F) (n := n) 0
  | insert i s hi ih => simpa [Finset.sum_insert hi] using (h i).add ih

theorem Us.add (h : Us F n x) (h' : Us F n y) : Us F n fun ω ↦ x ω + y ω :=
  let ⟨e, he⟩ := h; let ⟨e', he'⟩ := h'
  ⟨e + e', fun ω k hω ↦ F.add (he ω k (by omega)) (he' ω k (by omega))⟩

theorem Us.neg (h : Us F n x) : Us F n fun ω ↦ -x ω :=
  h.imp fun _ he ω k hω ↦ F.neg (he ω k hω)

theorem Us.sub (h : Us F n x) (h' : Us F n y) : Us F n fun ω ↦ x ω - y ω :=
  (h.add h'.neg).congr fun _ ↦ (sub_eq_add_neg _ _).symm

theorem Us.zs (h : Us F n x) (a : Ω → ℤ) : Us F n fun ω ↦ a ω • x ω :=
  h.imp fun _ he ω k hω ↦ sm_zs (he ω k hω) _

theorem Us.mulL (h : Ub F n x) (h' : Us F n y) : Us F n fun ω ↦ x ω * y ω :=
  let ⟨e, he⟩ := h; let ⟨e', he'⟩ := h'
  ⟨e + e', fun ω k hω ↦ F.bdL (he ω (by omega)) (he' ω (k + e) (by omega))⟩

theorem Us.mulR (h : Us F n x) (h' : Ub F n y) : Us F n fun ω ↦ x ω * y ω :=
  let ⟨e, he⟩ := h; let ⟨e', he'⟩ := h'
  ⟨e + e', fun ω k hω ↦ F.bdR (he' ω (by omega)) (he ω (k + e') (by omega))⟩

theorem Us.ub (h : Us F n x) : Ub F n x :=
  h.imp fun e he ω hω ↦ F.mulL (F.mono (Nat.zero_le e) (F.π_pow e)) (he ω 0 (by omega))

theorem Us.ev1 (h : Us F n x) : ∃ e, ∀ ω, e ≤ n ω → F.sm 1 (x ω) :=
  let ⟨e, he⟩ := h; ⟨1 + e, fun ω hω ↦ he ω 1 hω⟩

theorem Ub.tw (g : Ω → Cub) {c : Ω → D} (h : Ub F n x) (h' : Ub F n y) (hc : Ub F n c) :
    Ub F n fun ω ↦ tw (g ω) (x ω) (y ω) (c ω) := by
  simp only [tw_eq]
  exact (((((h.mul h).sub (h.zs _)).add ((ub_const 1).zs _)).mul hc).add
    ((h.sub ((ub_const 1).zs _)).mul (hc.mul h'))).add (hc.mul (h'.mul h'))

theorem Uc.ub (h : Uc F n x y) : Ub F n x := (h.1.ub.add h.2).congr fun _ ↦ sub_add_cancel _ _

theorem uc_const (c : D) : Uc F n (fun _ ↦ c) fun _ ↦ c :=
  ⟨⟨0, fun _ k _ ↦ by simpa using F.zero k⟩, ub_const c⟩

theorem Uc.add (h : Uc F n x y) (h' : Uc F n x' y') :
    Uc F n (fun ω ↦ x ω + x' ω) fun ω ↦ y ω + y' ω :=
  ⟨(h.1.add h'.1).congr fun _ ↦ (add_sub_add_comm _ _ _ _).symm, h.2.add h'.2⟩

theorem Uc.sub (h : Uc F n x y) (h' : Uc F n x' y') :
    Uc F n (fun ω ↦ x ω - x' ω) fun ω ↦ y ω - y' ω :=
  ⟨(h.1.sub h'.1).congr fun _ ↦ (sub_sub_sub_comm _ _ _ _).symm, h.2.sub h'.2⟩

theorem Uc.mul (h : Uc F n x y) (h' : Uc F n x' y') :
    Uc F n (fun ω ↦ x ω * x' ω) fun ω ↦ y ω * y' ω :=
  ⟨((h.1.mulR h'.ub).add (h'.1.mulL h.2)).congr fun _ ↦ by noncomm_ring, h.2.mul h'.2⟩

theorem Uc.zs {a b : Ω → ℤ} (h : Uc F n x y) (ha : Us F n fun ω ↦ (a ω - b ω) • (1 : D)) :
    Uc F n (fun ω ↦ a ω • x ω) fun ω ↦ b ω • y ω :=
  ⟨((h.1.zs a).add (ha.mulR h.2)).congr fun _ ↦ by
    rw [smul_mul_assoc, one_mul, smul_sub, sub_smul, sub_add_sub_cancel], h.2.zs b⟩

theorem Uc.tw {g : Ω → Cub} {f : Cub} {z z' : Ω → D} (c : D)
    (ha : Us F n fun ω ↦ ((g ω).a - f.a) • (1 : D))
    (hb : Us F n fun ω ↦ ((g ω).b - f.b) • (1 : D)) (h : Uc F n x y) (h' : Uc F n z z') :
    Uc F n (fun ω ↦ tw (g ω) (x ω) (z ω) c) fun ω ↦ tw f (y ω) (z' ω) c := by
  simp only [tw_eq]
  exact (((((h.mul h).sub (h.zs ha)).add ((uc_const 1).zs hb)).mul (uc_const c)).add
    ((h.sub ((uc_const 1).zs ha)).mul ((uc_const c).mul h'))).add ((uc_const c).mul (h'.mul h'))

/-- Inverting an element close to one with bounded inverse. -/
theorem Us.inv {s : Ω → D} (hs : Ub F n fun ω ↦ (s ω)⁻¹)
    (hs0 : ∃ e, ∀ ω, e ≤ n ω → s ω ≠ 0) (h : Us F n fun ω ↦ x ω - s ω) :
    (∃ e, ∀ ω, e ≤ n ω → x ω ≠ 0) ∧ Ub F n fun ω ↦ (x ω)⁻¹ := by
  obtain ⟨e₁, h₁⟩ := (h.mulL hs).ev1
  obtain ⟨e₂, h₂⟩ := hs0
  have key : ∀ ω, e₁ + e₂ ≤ n ω → F.nr 1 ((s ω)⁻¹ * x ω) := fun ω hω ↦ by
    have := h₁ ω (by omega)
    rwa [mul_sub, inv_mul_cancel₀ (h₂ ω (by omega))] at this
  have h3 : Ub F n fun ω ↦ ((s ω)⁻¹ * x ω)⁻¹ :=
    ⟨e₁ + e₂, fun ω hω ↦ F.bd_mono (b := 0) (by simpa using F.sm_inv (k := 0) (key ω hω))
      (Nat.zero_le _)⟩
  obtain ⟨e₄, h₄⟩ := h3.mul hs
  refine ⟨⟨e₁ + e₂, fun ω hω ↦ right_ne_zero_of_mul (F.ne (k := 0) (key ω hω))⟩,
    e₂ + e₄, fun ω hω ↦ ?_⟩
  have := F.bd_mono (h₄ ω (by omega)) (Nat.le_add_left e₄ e₂)
  dsimp only at this ⊢
  rwa [mul_inv_rev, inv_inv, mul_inv_cancel_right₀ (h₂ ω (by omega))] at this

end Fam

end

end KernelCore.Ob
end
