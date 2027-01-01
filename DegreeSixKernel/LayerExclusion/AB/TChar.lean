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
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-!
# Characters of subgroups, written as functions on the ambient group

`IsChar H f` says that `f : G → ZMod l` is a homomorphism on the subgroup `H`. Values
outside `H` are ignored. This representation keeps conjugation and restriction free of
casts.
-/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace LayerExclusion.AB.T

variable {G : Type*} [Group G] {l : ℕ}

/-- `f` restricts to a homomorphism `H → ZMod l`. -/
def IsChar (H : Subgroup G) (f : G → ZMod l) : Prop :=
  ∀ x ∈ H, ∀ y ∈ H, f (x * y) = f x + f y

/-- The commutator `s t s⁻¹ t⁻¹`. -/
def comm (s t : G) : G := s * t * s⁻¹ * t⁻¹

theorem comm_eq_one {s t : G} (h : Commute s t) : comm s t = 1 := by
  unfold comm; rw [h.eq]; group

namespace IsChar

variable {H K : Subgroup G} {f g : G → ZMod l}

theorem one (hf : IsChar H f) : f 1 = 0 := by
  have := hf 1 H.one_mem 1 H.one_mem
  simpa using this

theorem inv (hf : IsChar H f) {x : G} (hx : x ∈ H) : f x⁻¹ = -f x := by
  have := hf x hx _ (H.inv_mem hx)
  rw [mul_inv_cancel, hf.one] at this
  exact eq_neg_of_add_eq_zero_right this.symm

theorem pow (hf : IsChar H f) {x : G} (hx : x ∈ H) (n : ℕ) : f (x ^ n) = n * f x := by
  induction n with
  | zero => simp [hf.one]
  | succ n ih => rw [pow_succ, hf _ (H.pow_mem hx n) _ hx, ih]; push_cast; ring

theorem conj (hf : IsChar H f) {x y : G} (hx : x ∈ H) (hy : y ∈ H) : f (x * y * x⁻¹) = f y := by
  rw [hf _ (H.mul_mem hx hy) _ (H.inv_mem hx), hf _ hx _ hy, hf.inv hx]; ring

/-- The conjugate character `x ↦ f (s x s⁻¹)`. -/
theorem translate [H.Normal] (hf : IsChar H f) (s : G) : IsChar H fun x => f (s * x * s⁻¹) :=
  fun x hx y hy => by
    dsimp only
    rw [show s * (x * y) * s⁻¹ = s * x * s⁻¹ * (s * y * s⁻¹) by group]
    exact hf _ (‹H.Normal›.conj_mem x hx s) _ (‹H.Normal›.conj_mem y hy s)

theorem comm_apply [H.Normal] (hf : IsChar H f) (s : G) {t : G} (ht : t ∈ H) :
    f (comm s t) = f (s * t * s⁻¹) - f t := by
  rw [comm, hf _ (‹H.Normal›.conj_mem t ht s) _ (H.inv_mem ht), hf.inv ht, sub_eq_add_neg]

/-- The difference character `t ↦ f [s, t]`. -/
theorem diff [H.Normal] (hf : IsChar H f) (s : G) : IsChar H fun t => f (comm s t) :=
  fun x hx y hy => by
    simp only [hf.comm_apply s hx, hf.comm_apply s hy, hf.comm_apply s (H.mul_mem hx hy),
      hf x hx y hy]
    have := hf.translate s x hx y hy
    simp only at this
    rw [this]; ring

/-- The difference character depends only on the coset of `s`. -/
theorem diff_mul [H.Normal] (hf : IsChar H f) (s : G) {h t : G} (hh : h ∈ H) (ht : t ∈ H) :
    f (comm (s * h) t) = f (comm s t) := by
  have hc : h * t * h⁻¹ ∈ H := H.mul_mem (H.mul_mem hh ht) (H.inv_mem hh)
  rw [hf.comm_apply _ ht, hf.comm_apply _ ht,
    show s * h * t * (s * h)⁻¹ = s * (h * t * h⁻¹) * s⁻¹ by group]
  exact congrArg (· - f t) ((hf.translate s).conj hh ht)

end IsChar

/-- Several characters bundled into one homomorphism to `(ZMod l)^k`. -/
def tupleHom {H : Subgroup G} {k : ℕ} {f : Fin k → G → ZMod l} (hf : ∀ i, IsChar H (f i)) :
    H →* Multiplicative (Fin k → ZMod l) :=
  MonoidHom.mk' (fun x => Multiplicative.ofAdd fun i => f i x) fun x y => by
    apply Multiplicative.toAdd.injective
    funext i
    exact hf i x x.2 y y.2

/-- The `k` functions `f i` jointly map `H` onto `(ZMod l)^k`. -/
def JointlyOnto (H : Subgroup G) {k : ℕ} (f : Fin k → G → ZMod l) : Prop :=
  ∀ v : Fin k → ZMod l, ∃ x ∈ H, ∀ i, f i x = v i

/-- There are `k` characters of `H` whose differences under `s` are jointly onto. This is
the dual form of `rank((s - 1) | A') ≥ k`. -/
def Wide (l : ℕ) (H : Subgroup G) (k : ℕ) (s : G) : Prop :=
  ∃ f : Fin k → G → ZMod l, (∀ i, IsChar H (f i)) ∧ JointlyOnto H fun i t => f i (comm s t)

theorem Wide.mul_right {H : Subgroup G} [H.Normal] {k : ℕ} {s h : G} (hs : Wide l H k s)
    (hh : h ∈ H) : Wide l H k (s * h) := by
  obtain ⟨f, hf, hon⟩ := hs
  refine ⟨f, hf, fun v => ?_⟩
  obtain ⟨t, ht, hv⟩ := hon v
  exact ⟨t, ht, fun i => ((hf i).diff_mul s hh ht).trans (hv i)⟩

end LayerExclusion.AB.T
end
