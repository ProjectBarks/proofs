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

public import Mathlib

/-!
# Comparing indices through a pairing with values in `ℚ/ℤ`
-/

@[expose] public section

namespace QuaternionKernel.Lattice

open AddSubgroup

/-- The rational number `q` is an integer. -/
def IsZ (q : ℚ) : Prop := ∃ n : ℤ, (n : ℚ) = q

theorem isZ_zero : IsZ 0 := ⟨0, by simp⟩
theorem IsZ.add {p q : ℚ} (hp : IsZ p) (hq : IsZ q) : IsZ (p + q) :=
  let ⟨m, hm⟩ := hp; let ⟨n, hn⟩ := hq; ⟨m + n, by simp [hm, hn]⟩
theorem IsZ.neg {q : ℚ} (hq : IsZ q) : IsZ (-q) := let ⟨n, hn⟩ := hq; ⟨-n, by simp [hn]⟩
theorem IsZ.sub {p q : ℚ} (hp : IsZ p) (hq : IsZ q) : IsZ (p - q) :=
  sub_eq_add_neg p q ▸ hp.add hq.neg
theorem IsZ.nat_mul {q : ℚ} (hq : IsZ q) (m : ℕ) : IsZ (m * q) :=
  let ⟨n, hn⟩ := hq; ⟨m * n, by simp [hn]⟩

/-- The character `q ↦ exp (2πiq)` of `ℚ`. -/
noncomputable def qchar (q : ℚ) : ℂ := Complex.exp (q * (2 * Real.pi * Complex.I))

theorem qchar_add (p q : ℚ) : qchar (p + q) = qchar p * qchar q := by
  rw [qchar, qchar, qchar, ← Complex.exp_add]; congr 1; push_cast; ring

theorem qchar_eq_one {q : ℚ} : qchar q = 1 ↔ IsZ q := by
  rw [qchar, Complex.exp_eq_one_iff]
  refine exists_congr fun n => ?_
  have h : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [mul_left_inj' h]
  exact ⟨fun e => by exact_mod_cast e.symm, fun e => by rw [← e]; simp⟩

theorem qchar_congr {p q : ℚ} (h : IsZ (p - q)) : qchar p = qchar q := by
  rw [← sub_add_cancel p q, qchar_add, qchar_eq_one.2 h, one_mul]

theorem isZ_of_qchar_eq {p q : ℚ} (h : qchar p = qchar q) : IsZ (p - q) := by
  rw [← qchar_eq_one]
  exact mul_right_cancel₀ (b := qchar q) (Complex.exp_ne_zero _)
    (by rw [← qchar_add, sub_add_cancel, one_mul, h])

variable {G : Type} [AddCommGroup G]
/-- The character of `B ⧸ B'` induced by an additive map `f : G → ℚ` integral on `B ⊓ B'`. -/
noncomputable def quotChar (f : G →+ ℚ) {B B' : AddSubgroup G}
    (h : ∀ y ∈ B, y ∈ B' → IsZ (f y)) : AddChar (B ⧸ B'.addSubgroupOf B) ℂ :=
  let F : B →+ Additive ℂˣ :=
    { toFun := fun y => Additive.ofMul (Units.mk0 (qchar (f y)) (Complex.exp_ne_zero _))
      map_zero' := by ext; simp [qchar]
      map_add' := fun y z => by ext; simp [qchar_add]; rfl }
  let F' := QuotientAddGroup.lift (B'.addSubgroupOf B) F fun y hy => by
    ext; exact qchar_eq_one.2 (h y y.2 hy)
  { toFun := fun q => ((Additive.toMul (F' q) : ℂˣ) : ℂ)
    map_zero_eq_one' := by simp
    map_add_eq_mul' := fun p q => by simp }

/-- **Duality bound.** Let `ψ` be a biadditive pairing `G × G → ℚ`. If `ψ(A, B ⊓ B') ⊆ ℤ`
and every `x ∈ A` with `ψ(x, B) ⊆ ℤ` lies in `A'`, then `[A : A'] ≤ [B : B']`. -/
theorem relIndex_le_of_pairing (ψ : G →+ G →+ ℚ) {A A' B B' : AddSubgroup G}
    (hfin : B'.relIndex B ≠ 0) (hR : ∀ x ∈ A, ∀ y ∈ B, y ∈ B' → IsZ (ψ x y))
    (hL : ∀ x ∈ A, (∀ y ∈ B, IsZ (ψ x y)) → x ∈ A') :
    A'.relIndex A ≠ 0 ∧ A'.relIndex A ≤ B'.relIndex B := by
  let _ := (B'.addSubgroupOf B).fintypeOfIndexNeZero hfin
  let Φ : A ⧸ A'.addSubgroupOf A → AddChar (B ⧸ B'.addSubgroupOf B) ℂ := fun q =>
    quotChar (ψ q.out) (hR _ q.out.2)
  have hinj : Function.Injective Φ := by
    intro p q hpq
    rw [← QuotientAddGroup.out_eq' p, ← QuotientAddGroup.out_eq' q, QuotientAddGroup.eq]
    change -((p.out : A) : G) + (q.out : A) ∈ A'
    refine hL _ (add_mem (neg_mem p.out.2) q.out.2) fun y hy => ?_
    have := isZ_of_qchar_eq (DFunLike.congr_fun hpq.symm ((⟨y, hy⟩ : B) : B ⧸ B'.addSubgroupOf B))
    change IsZ (ψ q.out y - ψ p.out y) at this
    simpa [neg_add_eq_sub] using this
  have hfinA : Finite (A ⧸ A'.addSubgroupOf A) := Finite.of_injective Φ hinj
  refine ⟨index_ne_zero_of_finite, ?_⟩
  have := Nat.card_le_card_of_injective Φ hinj
  rwa [Nat.card_eq_fintype_card (α := AddChar _ ℂ), AddChar.card_eq,
    ← Nat.card_eq_fintype_card] at this

/-- `[A : C] ≤ [A : B] [B : C]`. -/
theorem relIndex_le_mul {A B C : AddSubgroup G} (h1 : B.relIndex A ≠ 0)
    (h2 : C.relIndex B ≠ 0) : C.relIndex A ≠ 0 ∧ C.relIndex A ≤ B.relIndex A * C.relIndex B := by
  refine ⟨relIndex_ne_zero_trans h2 h1, ?_⟩
  rw [mul_comm]
  calc C.relIndex A ≤ (C ⊓ B).relIndex A :=
        relIndex_le_of_le_left inf_le_left (relIndex_inf_ne_zero (relIndex_ne_zero_trans h2 h1) h1)
    _ = C.relIndex (B ⊓ A) * B.relIndex A := (relIndex_inf_mul_relIndex _ _ _).symm
    _ ≤ C.relIndex B * B.relIndex A :=
        Nat.mul_le_mul_right _ (relIndex_le_of_le_right inf_le_left h2)

/-- Comparison of covolumes inside a common ambient group `T`. -/
theorem relIndex_cross {T A X : AddSubgroup G} (hA : A ≤ T) (hX : X ≤ T) :
    A.relIndex X * X.relIndex T = X.relIndex A * A.relIndex T := by
  rw [← inf_relIndex_right A X, ← inf_relIndex_left A X,
    relIndex_mul_relIndex _ _ _ inf_le_right hX, relIndex_mul_relIndex _ _ _ inf_le_left hA]

end QuaternionKernel.Lattice
