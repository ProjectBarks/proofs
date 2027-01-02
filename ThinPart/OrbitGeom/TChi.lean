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

public import ThinPart.OrbitGeom.TModels
public import ThinPart.OrbitGeom.TPerm

@[expose] public section

set_option linter.all false

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option autoImplicit false
set_option linter.style.openClassical false

namespace OrbitGeom.Tor

open Module
open scoped Classical

noncomputable section

open AddSubgroup

variable {G X : Type} [Group G] [Fintype G] [MulAction G X] [Fintype X]

/-- The indicator of a point. -/
def dl (x : X) : X → ℤ := fun y => if y = x then 1 else 0

/-- The trace of an endomorphism of `ℤ^X`. -/
def trc (f : (X → ℤ) →+ (X → ℤ)) : ℤ := ∑ x, f (dl x) x

theorem expand_dl (z : X → ℤ) : ∑ x, z x • dl x = z := by
  ext y; simp [dl, Finset.sum_apply]

theorem trc_smulRight (l : (X → ℤ) →+ ℤ) (v : X → ℤ) : ∑ x, l (dl x) * v x = l v := by
  conv_rhs => rw [← expand_dl v, map_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [map_zsmul, smul_eq_mul, mul_comm]

/-- The trace of a quasi-projection. -/
theorem trc_qproj (f : (X → ℤ) →+ (X → ℤ)) {S : AddSubgroup (X → ℤ)} {n : ℕ}
    (h1 : ∀ x, f x ∈ S) (h2 : ∀ x ∈ S, f x = n • x) : trc f = n * rk S := by
  let f' := f.codRestrict S h1
  have e : ∀ x : X, f (dl x) x = ∑ i, co (bas S) i (f' (dl x)) * (bas S i : X → ℤ) x := fun x => by
    have := congrArg (fun z : S => (z : X → ℤ) x) ((bas S).sum_repr (f' (dl x)))
    simp only [val_finsetSum, Finset.sum_apply] at this
    exact this.symm
  rw [trc, Finset.sum_congr rfl fun x _ => e x, Finset.sum_comm]
  have : ∀ i, ∑ x, co (bas S) i (f' (dl x)) * (bas S i : X → ℤ) x = n := fun i => by
    rw [show (∑ x, co (bas S) i (f' (dl x)) * (bas S i : X → ℤ) x) = _ from
      trc_smulRight ((co (bas S) i).comp f') _]
    rw [AddMonoidHom.comp_apply, show f' (bas S i) = n • bas S i from Subtype.ext (h2 _ (bas S i).2)]
    simp [co]
  rw [Finset.sum_congr rfl fun i _ => this i]; simp [mul_comm]

theorem ga_dl (g : G) (x y : X) : ga g (dl x) y = if g • x = y then 1 else 0 := by
  simp [dl, pact_app, inv_smul_eq_iff, @eq_comm _ y]

/-- The character attached to `e`. -/
def chi (e : G → ℤ) (g : G) : ℤ := ∑ x, e (x * g * x⁻¹)

theorem chi_conj (e : G → ℤ) (g h : G) : chi e (h * g * h⁻¹) = chi e g :=
  Fintype.sum_equiv (Equiv.mulRight h) _ _ fun x => by simp [mul_assoc]

theorem orb_dl (e : G → ℤ) (x : G) : orb e (dl x) = ga x e := by simp [orb_app, dl]

variable (X) in
/-- The number of fixed points. -/
def nfix (g : G) : ℤ := ∑ x : X, if g • x = x then 1 else 0

theorem trc_lorb (e : G → ℤ) :
    trc (lorb (X := X) e) = ∑ g, e g * nfix X g := by
  unfold nfix
  simp only [trc, lorb_app, orb_app, Finset.sum_apply, Pi.smul_apply, ga_dl, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_comm

theorem QI.trc_lorb {e : G → ℤ} {n : ℕ} (he : QI e n) :
    trc (lorb (X := X) e) = n * nu e (⊤ : AddSubgroup (X → ℤ)) :=
  trc_qproj _ (fun x => ⟨x, trivial, rfl⟩) (by rintro _ ⟨x, -, rfl⟩; exact he.lorb_lorb x)

theorem sum_coset (H : Subgroup G) (F : G ⧸ H → ℤ) :
    ∑ x : G, F x = Nat.card H * ∑ c, F c := by
  rw [← Fintype.sum_fiberwise (fun x : G => (x : G ⧸ H)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_congr rfl fun x _ => congrArg F x.2, Finset.sum_const, nsmul_eq_mul]
  congr 2
  induction c using QuotientGroup.induction_on with | H g =>
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr ⟨fun x => ⟨g⁻¹ * x, QuotientGroup.eq.1 x.2.symm⟩,
    fun h => ⟨g * h, (QuotientGroup.eq.2 (by simp)).symm⟩, fun x => by simp, fun h => by simp⟩

/-- `nu e` of a permutation lattice. -/
theorem QI.nu_perm {e : G → ℤ} {n : ℕ} (he : QI e n) (H : Subgroup G) :
    (Nat.card H : ℤ) * ((n : ℤ) * (nu e (perm H) : ℤ)) = ∑ h : H, chi e h := by
  have h0 : trc (lorb (X := G ⧸ H) e) = (n : ℤ) * (nu e (perm H) : ℤ) := he.trc_lorb
  rw [← h0, Tor.trc_lorb, Finset.mul_sum]
  have : ∀ g : G, (Nat.card H : ℤ) * (e g * nfix (G ⧸ H) g) =
      ∑ x : G, if x⁻¹ * g * x ∈ H then e g else 0 := fun g => by
    rw [nfix, mul_left_comm, ← sum_coset, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have : g • (x : G ⧸ H) = x ↔ x⁻¹ * g * x ∈ H := by
      rw [eq_comm, MulAction.Quotient.smul_coe, QuotientGroup.eq, smul_eq_mul, mul_assoc]
    rw [← this]; split_ifs <;> simp
  rw [Finset.sum_congr rfl fun g _ => this g]
  rw [Finset.sum_comm]
  have : ∀ x : G, (∑ g : G, if x⁻¹ * g * x ∈ H then e g else 0) =
      ∑ h : H, e (x * h * x⁻¹) := fun x => by
    rw [← Fintype.sum_equiv (MulAut.conj x).toEquiv (fun g => if g ∈ H then e (x * g * x⁻¹) else 0)
      _ fun g => by simp [mul_assoc], ← Finset.sum_filter]
    exact Finset.sum_subtype _ (by simp) _
  rw [Finset.sum_congr rfl fun g _ => this g]
  simp only [chi]
  exact Finset.sum_comm

/-- `nu e` of another ideal. -/
theorem QI.nu_idl {e f : G → ℤ} {n m : ℕ} (he : QI e n) (hf : QI f m) :
    (Fintype.card G : ℤ) * (n * m * nu e (idl' f)) = ∑ g, chi e g * chi f g⁻¹ := by
  have h1 : trc ((lorb e).comp (orb f)) = (n * m : ℕ) * nu e (idl' f) :=
    trc_qproj _ (fun x => ⟨_, ⟨x, trivial, rfl⟩, rfl⟩) (by
      rintro _ ⟨_, ⟨x, -, rfl⟩, rfl⟩
      change orb (orb f (orb (orb f x) e)) e = _ • orb (orb f x) e
      rw [hf.fix (orb_mem (stb_idl' f) ⟨x, trivial, rfl⟩ e), orb_nsmul,
        he.lorb_lorb, mul_comm, mul_smul])
  have h2 : trc ((lorb e).comp (orb f)) = ∑ g, e g * chi f g⁻¹ := by
    simp only [trc, AddMonoidHom.comp_apply, orb_dl]
    simp only [lorb_app, orb_app, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, chi, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    exact Fintype.sum_equiv (Equiv.inv G) _ _ fun x => by simp [pact_app, mul_assoc]
  push_cast at h1
  rw [← h1, h2]
  have h3 : ∀ x : G, ∑ g, e g * chi f g⁻¹ = ∑ g, e (x * g * x⁻¹) * chi f g⁻¹ := fun x =>
    (Fintype.sum_equiv (MulAut.conj x).toEquiv _ _ fun g => by
      rw [show ((MulAut.conj x).toEquiv g) = x * g * x⁻¹ from rfl,
        show (x * g * x⁻¹)⁻¹ = x * g⁻¹ * x⁻¹ by group, chi_conj]).symm
  rw [show (∑ g, chi e g * chi f g⁻¹) = ∑ x, ∑ g, e (x * g * x⁻¹) * chi f g⁻¹ by
    rw [Finset.sum_comm]; simp [chi, Finset.sum_mul],
    Finset.sum_congr rfl fun x _ => (h3 x).symm, Finset.sum_const]; simp

end

end OrbitGeom.Tor
