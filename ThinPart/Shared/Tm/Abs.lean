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

public import ThinPart.OrbitGeom.TArtin

@[expose] public section

set_option linter.all false

/-!
# Controlling a mass on all lattices by its values on permutation lattices
-/

set_option autoImplicit false
set_option linter.all false

namespace Shared.Tm

open Module Finset Real OrbitGeom.Tor
open scoped Classical

noncomputable section

variable {G X Y : Type} [Group G] [Fintype G] [MulAction G X] [Fintype X] [MulAction G Y]
  [Fintype Y]

variable (G) in
/-- The norm element of `ℤ[G]`. -/
def all1 : G → ℤ := fun _ => 1

theorem orb_all1 (z : X → ℤ) : orb z (all1 G) = ∑ g : G, ga g z := by simp [orb_app, all1]

theorem qi_all1 : QI (all1 G) (Fintype.card G) := by
  refine ⟨Fintype.card_ne_zero, ?_⟩
  rw [orb_all1]
  ext h
  simp [all1, pact_app, Finset.sum_apply]

variable (G) in
/-- The rank of the invariants. -/
abbrev irk (Z : AddSubgroup (X → ℤ)) : ℕ := nu (all1 G) Z

theorem irk_le {Z : AddSubgroup (X → ℤ)} (hZ : Stb G Z) : irk G Z ≤ rk Z := rk_le (lorb_le hZ)

theorem irk_eq_zero {Z : AddSubgroup (X → ℤ)} (hZ : Stb G Z)
    (h : ∀ z ∈ Z, (∀ g : G, ga g z = z) → z = 0) : irk G Z = 0 := by
  have : Z.map (lorb (all1 G)) = ⊥ := (AddSubgroup.eq_bot_iff_forall _).2 fun x hx => by
    refine h x (lorb_le hZ hx) fun g => ?_
    obtain ⟨z, -, rfl⟩ := hx
    have e := lhom_orb z ⊤ g (all1 G) trivial
    exact e.symm
  rw [irk, nu, this, rk_bot]

theorem irk_perm (H : Subgroup G) : irk G (perm H) = 1 := by
  have h := (qi_all1 (G := G)).nu_perm H
  have hc : ∀ g : G, chi (all1 G) g = Fintype.card G := fun g => by simp [chi, all1]
  simp only [hc, sum_const, card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card (α := H)] at h
  have h1 : (Nat.card H : ℤ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have h2 : (Fintype.card G : ℤ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h3 : (Fintype.card G : ℤ) * (nu (all1 G) (perm H) : ℤ) = Fintype.card G * 1 := by
    rw [mul_one]; exact mul_left_cancel₀ h1 h
  exact_mod_cast mul_left_cancel₀ h2 h3

theorem rk_top : rk (⊤ : AddSubgroup (X → ℤ)) = Fintype.card X := by
  rw [rk, AddSubgroup.topEquiv.toIntLinearEquiv.finrank_eq, finrank_fintype_fun_eq_card]

theorem rk_perm (H : Subgroup G) : rk (perm H) = H.index := by
  rw [rk_top, ← Nat.card_eq_fintype_card]; rfl

theorem rk_perm_le (H : Subgroup G) : rk (perm H) ≤ Fintype.card G := by
  rw [rk_top]; exact Fintype.card_le_of_surjective _ QuotientGroup.mk_surjective

theorem nu_le (e : G → ℤ) {Z : AddSubgroup (X → ℤ)} (hZ : Stb G Z) : nu e Z ≤ rk Z :=
  rk_le (lorb_le hZ)

/-- The main theorem `a rk Z + b irk Z`. -/
def tgt (G : Type) [Group G] [Fintype G] [MulAction G X] [Fintype X] (a b : ℝ)
    (Z : AddSubgroup (X → ℤ)) : ℝ := a * rk Z + b * irk G Z

/-- The conclusion of the abstract comparison. -/
def Ctl (G : Type) [Group G] [Fintype G] (r : ℕ) (A : ℝ) : Prop :=
  ∀ (m : Mass G) (a b Δ : ℝ), 0 ≤ Δ → (∀ H : Subgroup G, |m.μ (perm H) - tgt G a b (perm H)| ≤ Δ) →
    ∀ {X : Type} [MulAction G X] [Fintype X] (Z : AddSubgroup (X → ℤ)), Stb G Z → rk Z ≤ r →
      |m.μ Z - tgt G a b Z| ≤ A * (m.K + Δ)

theorem Ctl.mono {r : ℕ} {A A' : ℝ} (h : Ctl G r A) (hA : A ≤ A') : Ctl G r A' :=
  fun m a b Δ hΔ hH _ _ _ Z hZ hr => (h m a b Δ hΔ hH Z hZ hr).trans
    (mul_le_mul_of_nonneg_right hA (add_nonneg m.K0 hΔ))

theorem abs_comb_le {ι : Type} [Fintype ι] (c : ι → ℤ) (x : ι → ℝ) {E : ℝ}
    (hx : ∀ i, |x i| ≤ E) : |∑ i, (c i : ℝ) * x i| ≤ (∑ i, |(c i : ℝ)|) * E := by
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hx i) (abs_nonneg _)

theorem ext_tgt (D : Models G) (a b : ℝ) {Z : AddSubgroup (X → ℤ)} (hZ : Stb G Z) :
    (D.ext fun i => tgt G a b (D.M i)).μ Z = tgt G a b Z := by
  have h1 : (rk Z : ℝ) = ∑ i, (rk (D.M i) : ℝ) / nu (D.e i) (D.M i) * nu (D.e i) Z :=
    D.exact_eq (m := rkM G) rfl hZ
  have h2 : (irk G Z : ℝ) = ∑ i, (irk G (D.M i) : ℝ) / nu (D.e i) (D.M i) * nu (D.e i) Z :=
    D.exact_eq (m := nuM (all1 G)) rfl hZ
  rw [tgt, h1, h2]
  simp only [Models.ext_app, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [tgt]; ring

variable (G) in
/-- **Abstract comparison** for a fixed group. -/
theorem exists_ctl (r : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ Ctl G r A := by
  obtain ⟨D⟩ := nonempty_models G
  obtain ⟨B, hB, hbd⟩ := D.exists_bound
  choose k c hk hc using D.artin_model
  set S : ℝ := ∑ j, ∑ H, |(c j H : ℝ)| with hS
  have hS0 : 0 ≤ S := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  set g : ℝ := (Fintype.card G : ℝ)
  set T : ℝ := r * S
  have hT : 0 ≤ T := by positivity
  refine ⟨B * r ^ 2 + T * (B * g ^ 2 + 1), by positivity, fun m a b Δ hΔ hH X _ _ Z hZ hr => ?_⟩
  have hK := m.K0
  let v : D.κ → ℝ := fun i => m.μ (D.M i)
  let w : D.κ → ℝ := fun i => v i - tgt G a b (D.M i)
  have hw : ∀ {Y : Type} [MulAction G Y] [Fintype Y] (W : AddSubgroup (Y → ℤ)), Stb G W →
      (D.ext w).μ W = (D.ext v).μ W - tgt G a b W := fun W hW => by
    rw [← ext_tgt D a b hW]
    simp only [Models.ext_app, w, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  set E : ℝ := Δ + m.K * B * g ^ 2 with hE
  have hE0 : 0 ≤ E := by positivity
  have hP : ∀ H : Subgroup G, |(D.ext w).μ (perm H)| ≤ E := fun H => by
    rw [hw (perm H) stb_top]
    have h1 := hbd (perm H) stb_top m
    change |m.μ (perm H) - (D.ext v).μ (perm H)| ≤ _ at h1
    have h2 : m.K * B * (rk (perm H)) ^ 2 ≤ m.K * B * g ^ 2 := by
      gcongr; exact Nat.cast_le.2 (rk_perm_le H)
    have h3 := hH H
    rw [abs_le] at h1 h3 ⊢
    constructor <;> linarith [h1.1, h1.2, h3.1, h3.2]
  have hM : ∀ j, |w j| ≤ (∑ H, |(c j H : ℝ)|) * E := fun j => by
    have h1 := abs_comb_le (c j) _ hP
    rw [← D.ext_artin (hc j) w, D.ext_M, abs_mul, Nat.abs_cast] at h1
    exact (le_mul_of_one_le_left (abs_nonneg _) (Nat.one_le_cast.2 (Nat.pos_of_ne_zero (hk j)))).trans h1
  have hr' : (rk Z : ℝ) ≤ r := Nat.cast_le.2 hr
  have hW : |(D.ext w).μ Z| ≤ T * E := by
    rw [Models.ext_app]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |w i / nu (D.e i) (D.M i) * nu (D.e i) Z|
        ≤ ∑ i, (∑ H, |(c i H : ℝ)|) * E * r := sum_le_sum fun i _ => by
          rw [abs_mul, abs_div, Nat.abs_cast, Nat.abs_cast]
          gcongr
          · exact (div_le_self (abs_nonneg _) (Nat.one_le_cast.2
              (nu_self_pos (D.qi i) (D.simp i)))).trans (hM i)
          · exact Nat.cast_le.2 ((nu_le _ hZ).trans hr)
      _ = T * E := by rw [← sum_mul, ← sum_mul]; ring
  rw [hw Z hZ] at hW
  have h1 := hbd Z hZ m
  have h2 : m.K * B * (rk Z) ^ 2 ≤ m.K * B * r ^ 2 := by gcongr
  have h3 : 0 ≤ (B * r ^ 2 + T * (B * g ^ 2)) * Δ + T * m.K := by positivity
  rw [hE] at hW
  change |m.μ Z - (D.ext v).μ Z| ≤ _ at h1
  rw [abs_le] at h1 hW ⊢
  constructor <;> linarith [h1.1, h1.2, hW.1, hW.2]

end

end Shared.Tm
