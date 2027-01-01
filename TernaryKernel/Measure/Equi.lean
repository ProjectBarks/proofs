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

public import TernaryKernel.Measure.Mix
public import TernaryKernel.Core.Defs

/-! # The measure on the lattice and its equidistribution -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace ShellLib.Sh

noncomputable section

open MeasureTheory Filter Topology Finset CoreLib

open Classical in
/-- Indicator of a set. -/
def ind {Q : Type*} (A : Set Q) (q : Q) : ℝ := if q ∈ A then 1 else 0

theorem ind_mem {Q : Type*} {A : Set Q} {q : Q} (h : q ∈ A) : ind A q = 1 := if_pos h
theorem ind_not {Q : Type*} {A : Set Q} {q : Q} (h : q ∉ A) : ind A q = 0 := if_neg h
theorem ind_nonneg {Q : Type*} (A : Set Q) (q : Q) : 0 ≤ ind A q := by
  unfold ind; split_ifs <;> simp
theorem ind_le {Q : Type*} (A : Set Q) (q : Q) : ind A q ≤ 1 := by
  unfold ind; split_ifs <;> simp

theorem sum_ind {Q : Type} [Fintype Q] (A : Set Q) : ∑ q, ind A q = Nat.card A := by
  classical
  simp [ind, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem sum_ind_one {Q : Type} [Group Q] [Fintype Q] (c : Q → ℝ) (p : Q) :
    ∑ q, ind {1} q * c (q * p) = c p := by
  rw [Fintype.sum_eq_single 1 fun q hq ↦ by rw [ind_not hq, zero_mul], ind_mem rfl, one_mul,
    one_mul]

theorem mass_eq {Γ : Type*} (μ : Γ →₀ ℝ) (A : Set Γ) {T : Finset Γ} (hT : μ.support ⊆ T) :
    mass μ A = ∑ g ∈ T, ind A g * μ g := by
  classical
  rw [← sum_subset hT fun g _ hg ↦ by simp [Finsupp.notMem_support_iff.1 hg]]
  exact sum_congr rfl fun g _ ↦ by unfold ind; split_ifs <;> simp

theorem sum_le_mass {Γ : Type*} (μ : Γ →₀ ℝ) (hμ : ∀ g, 0 ≤ μ g) {A : Set Γ} (T : Finset Γ)
    (hT : ∀ g ∈ T, g ∈ A) : ∑ g ∈ T, μ g ≤ mass μ A := by
  classical
  rw [mass_eq μ A (subset_union_left (s₂ := T))]
  calc ∑ g ∈ T, μ g = ∑ g ∈ T, ind A g * μ g := sum_congr rfl fun g hg ↦ by
        rw [ind_mem (hT g hg), one_mul]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg subset_union_right fun g _ _ ↦
        mul_nonneg (ind_nonneg _ _) (hμ g)

section Perm
variable {Γ Q : Type} [Group Γ] [Fintype Q] [MulAction Γ Q]

variable (Γ Q) in
/-- The permutation representation. -/
def permF : Fib Γ Q where
  act :=
    { toFun := fun γ ↦ LinearMap.funLeft ℝ ℝ fun q : Q ↦ γ⁻¹ • q
      map_one' := LinearMap.ext fun u ↦ funext fun q ↦ by simp
      map_mul' := fun γ δ ↦ LinearMap.ext fun u ↦ funext fun q ↦ by simp [mul_smul] }
  inv γ u v := Fintype.sum_equiv (MulAction.toPerm γ⁻¹) _ _ fun _ ↦ rfl

theorem permF_act (γ : Γ) (u : Q → ℝ) (q : Q) : (permF Γ Q).act γ u q = u (γ⁻¹ • q) := rfl

variable (Q) in
/-- Mean-zero vectors. -/
def W0 : Submodule ℝ (Q → ℝ) where
  carrier := {u | ∑ q, u q = 0}
  add_mem' {u v} hu hv := by
    change ∑ q, u q = 0 at hu; change ∑ q, v q = 0 at hv
    change ∑ q, (u q + v q) = 0
    rw [sum_add_distrib, hu, hv, add_zero]
  zero_mem' := by change ∑ q : Q, (0 : ℝ) = 0; simp
  smul_mem' c u hu := by
    change ∑ q, u q = 0 at hu
    change ∑ q, c * u q = 0
    rw [← mul_sum, hu, mul_zero]

theorem mem_W0 {u : Q → ℝ} : u ∈ W0 Q ↔ ∑ q, u q = 0 := Iff.rfl

theorem permF_W0 (γ : Γ) : ∀ u ∈ W0 Q, (permF Γ Q).act γ u ∈ W0 Q := fun u hu ↦
  (Fintype.sum_equiv (MulAction.toPerm γ⁻¹) _ u fun _ ↦ rfl).trans hu

theorem rigid_perm [Nonempty Q] [MulAction.IsPretransitive Γ Q] :
    Lat.Rigid (permF Γ Q) (· ∈ W0 Q) := by
  classical
  choose δ hδ using fun q r : Q ↦ MulAction.exists_smul_eq Γ r q
  let S : Finset Γ := univ.image fun p : Q × Q ↦ δ p.1 p.2
  have hN : (0 : ℝ) < Fintype.card Q := by exact_mod_cast Fintype.card_pos
  refine ⟨S, 1 / Fintype.card Q, by positivity, fun u v hu hv ↦ ?_⟩
  have h1 : ∑ q, ∑ r, (v r - u q) * (v r - u q) =
      Fintype.card Q * dot v v + Fintype.card Q * dot u u := by
    have e : ∀ q, ∑ r, (v r - u q) * (v r - u q) = dot v v + Fintype.card Q * (u q * u q) :=
      fun q ↦ by
        have := dot_self_sub v fun _ ↦ u q
        change ∑ r, (v r - u q) * (v r - u q) = _ at this
        rw [this]; simp [dot, ← sum_mul, mem_W0.1 hv]
    simp only [e, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]; rfl
  have h2 : ∑ q, ∑ r, (v r - u q) * (v r - u q) ≤
      Fintype.card Q * (Fintype.card Q * Lat.wd (permF Γ Q) S u v) := by
    have e : ∀ q r, (v r - u q) * (v r - u q) ≤ Lat.wd (permF Γ Q) S u v := fun q r ↦ by
      have : (permF Γ Q).act (δ q r) v q = v r := by
        rw [permF_act, inv_smul_eq_iff.2 (hδ q r).symm]
      refine le_trans ?_ (single_le_sum (f := fun γ ↦ d2 ((permF Γ Q).act γ v) u)
        (fun _ _ ↦ d2_nonneg _ _) (mem_image.2 ⟨(q, r), mem_univ _, rfl⟩ : δ q r ∈ S))
      rw [← this]
      exact single_le_sum (f := fun t ↦ ((permF Γ Q).act (δ q r) v - u) t *
        ((permF Γ Q).act (δ q r) v - u) t) (fun _ _ ↦ mul_self_nonneg _) (mem_univ q)
    simpa using sum_le_sum fun q (_ : q ∈ univ) ↦ sum_le_sum fun r (_ : r ∈ univ) ↦ e q r
  rw [h1] at h2
  rw [one_div_mul_eq_div, div_le_iff₀ hN]
  refine le_of_mul_le_mul_left ?_ hN
  nlinarith [dot_self_nonneg u]

open Classical in
/-- Indicator of `p`. -/
def ind1 (p : Q) : Q → ℝ := Pi.single p 1

open Classical in
theorem sum_ind1 (p : Q) : ∑ q, ind1 p q = 1 := by simp [ind1]

open Classical in
theorem dot_ind1 (p : Q) (u : Q → ℝ) : dot (ind1 p) u = u p := by simp [dot, ind1, Pi.single_apply]

theorem dot_cst (c : ℝ) (u : Q → ℝ) : dot (fun _ ↦ c) u = c * ∑ q, u q := by simp [dot, mul_sum]

/-- Centred indicator of `p`. -/
def cen1 (p : Q) : Q → ℝ := ind1 p - fun _ ↦ (1 / Fintype.card Q : ℝ)

theorem cen1_mem (p : Q) : cen1 p ∈ W0 Q := by
  have : Nonempty Q := ⟨p⟩
  rw [mem_W0]; simp [cen1, sum_sub_distrib, sum_ind1]

theorem dot_cen1_left (p : Q) {u : Q → ℝ} (hu : u ∈ W0 Q) : dot (cen1 p) u = u p := by
  rw [cen1, dot_sub_left, dot_ind1, dot_cst, mem_W0.1 hu, mul_zero, sub_zero]

theorem dot_cen1_le (p : Q) : dot (cen1 p) (cen1 p) ≤ 1 := by
  rw [dot_cen1_left p (cen1_mem p)]
  simp [cen1, ind1]

open Classical in
theorem dot_cen1 (p r : Q) (γ : Γ) : dot (cen1 p) ((permF Γ Q).act γ (cen1 r)) =
    (if γ⁻¹ • p = r then 1 else 0) - 1 / Fintype.card Q := by
  rw [dot_cen1_left p (permF_W0 γ _ (cen1_mem r))]
  simp [permF_act, cen1, ind1, Pi.single_apply]

/-- Centred indicator of a set. -/
def cenS (A : Set Q) : Q → ℝ := ∑ r, ind A r • cen1 r

theorem cenS_mem (A : Set Q) : cenS A ∈ W0 Q := (W0 Q).sum_mem fun r _ ↦ (W0 Q).smul_mem _ (cen1_mem r)

theorem dot_cenS (p : Q) (A : Set Q) (γ : Γ) : dot (cen1 p) ((permF Γ Q).act γ (cenS A)) =
    ind A (γ⁻¹ • p) - Nat.card A / Fintype.card Q := by
  rw [cenS, map_sum, dot_sum_right]
  simp only [map_smul, dot_smul_right, dot_cen1, mul_sub, sum_sub_distrib, ← sum_mul, sum_ind,
    mul_ite, mul_one, mul_zero]
  simp [div_eq_mul_inv]
  rw [Fintype.sum_eq_single (γ⁻¹ • p) fun x hx ↦ if_neg hx.symm, if_pos rfl]

theorem dot_cenS_le (_ : Γ) (A : Set Q) : dot (cenS A) (cenS A) ≤ Fintype.card Q := by
  have : dot (cenS A) (cenS A) = ∑ r, ind A r * cenS A r := by
    rw [show dot (cenS A) (cenS A) = dot (∑ r, ind A r • cen1 r) (cenS A) from rfl, dot_sum_left]
    exact sum_congr rfl fun r _ ↦ by rw [dot_smul_left, dot_cen1_left r (cenS_mem A)]
  rw [this]
  refine (sum_le_card_nsmul univ _ 1 fun r _ ↦ ?_).trans (by simp)
  have h := dot_cenS r A (1 : Γ)
  rw [Fib.act_one, inv_one, one_smul, dot_cen1_left r (cenS_mem A)] at h
  rw [h]
  have : 0 ≤ (Nat.card A : ℝ) / Fintype.card Q := by positivity
  unfold ind; split_ifs <;> linarith

end Perm

theorem equi_arith {A V N E m s B k : ℝ} (hA : 0 < A) (hV : 0 < V) (hN : 0 < N) (hs : 0 < s)
    (hm : s / 2 ≤ m) (hB : 0 ≤ B)
    (hk : k ≤ A * (E * A) / (N * V) + (4 * N * B) / m) :
    V / A ^ 2 * k ≤ E / N + (8 * (V / A ^ 2) * B + 1) * N ^ 1 * s⁻¹ := by
  have hκ : 0 < V / A ^ 2 := by positivity
  have hm0 : 0 < m := by linarith
  refine (mul_le_mul_of_nonneg_left hk hκ.le).trans ?_
  rw [mul_add, show V / A ^ 2 * (A * (E * A) / (N * V)) = E / N by field_simp]
  refine add_le_add le_rfl ?_
  calc _ ≤ V / A ^ 2 * ((4 * N * B) / (s / 2)) := by gcongr
    _ = 8 * (V / A ^ 2) * B * N * s⁻¹ := by field_simp; ring
    _ ≤ _ := by rw [pow_one]; gcongr; linarith

namespace Lat

variable {v : TernaryKernel.Place} {Γ : Type} [Group Γ] (Λ : Lat (Gv v) Γ) (b : Bump v)

/-- Normalizing constant. -/
def kap : ℝ := (Λ.I fun _ ↦ 1) / (∫ x, b.a x ∂haar) ^ 2

theorem kap_pos : 0 < Λ.kap b := div_pos Λ.vol_pos (pow_pos b.pos 2)

/-- The measure on the lattice. -/
def mu (J : ℕ) : Γ →₀ ℝ :=
  Finsupp.onFinset (Λ.suppF b J) (fun γ ↦ Λ.kap b * Λ.kk b J γ) fun γ h ↦ by
    by_contra hγ
    exact h (by rw [Λ.kk_supp b J hγ, mul_zero])

theorem mu_apply (J : ℕ) (γ : Γ) : Λ.mu b J γ = Λ.kap b * Λ.kk b J γ := rfl

theorem mu_nonneg (J : ℕ) (γ : Γ) : 0 ≤ Λ.mu b J γ :=
  mul_nonneg (Λ.kap_pos b).le (ker_nonneg b.nonneg _ _)

variable {Λ b}

theorem sum_kk {Q : Type} [Fintype Q] [MulAction Γ Q] [MulAction.IsPretransitive Γ Q]
    (p : Q) (J : ℕ) (Ev : Set Q) :
    ∑ γ ∈ Λ.suppF b J, ind Ev (γ⁻¹ • p) * Λ.kk b J γ ≤
      (∫ x, b.a x ∂haar) * (Nat.card Ev * ∫ x, b.a x ∂haar) / (Fintype.card Q * Λ.I fun _ ↦ 1) +
      4 * Fintype.card Q * (∫ y, b.a y * Λ.per b.a y ∂haar) / rate v J := by
  have : Nonempty Q := ⟨p⟩
  set B := ∫ y, b.a y * Λ.per b.a y ∂haar
  set N : ℝ := (Fintype.card Q : ℝ)
  have hB : 0 ≤ B := integral_nonneg fun y ↦ mul_nonneg (b.nonneg y) (Λ.per_nonneg b.nonneg y)
  have hr := rate_pos v J
  have hN : 0 < N := by simp only [N]; exact_mod_cast Fintype.card_pos
  have hN1 : 1 ≤ N := by simp only [N]; exact_mod_cast Fintype.card_pos
  have hE : (Nat.card Ev : ℝ) / N ≤ 1 := (div_le_one hN).2 (by
    simp only [N]; exact_mod_cast (Nat.card_le_card_of_injective _ (Subtype.val_injective (p := (· ∈ Ev)))).trans (Nat.card_eq_fintype_card (α := Q)).le)
  have hE0 : 0 ≤ (Nat.card Ev : ℝ) / N := by positivity
  have h1 := (abs_le.1 ((decay_sum (Λ := Λ) (b := b) permF_W0 rigid_perm (cen1_mem p) (cenS_mem Ev)
    J).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (add_le_add (dot_cenS_le (1 : Γ) Ev) (dot_cen1_le p)) hB) hr.le))).2
  have h2 := (abs_le.1 (Λ.tot_err b J)).2
  have e : ∑ γ ∈ Λ.suppF b J, ind Ev (γ⁻¹ • p) * Λ.kk b J γ =
      ∑ γ ∈ Λ.suppF b J, dot (cen1 p) ((permF Γ Q).act γ (cenS Ev)) * Λ.kk b J γ +
        Nat.card Ev / N * Λ.tot b J := by
    simp only [dot_cenS, sub_mul, sum_sub_distrib, ← mul_sum, tot, N]; ring
  have h3 := mul_le_mul_of_nonneg_left h2 hE0
  have h4 : Nat.card Ev / N * (2 * B / rate v J) ≤ 2 * B / rate v J :=
    mul_le_of_le_one_left (by positivity) hE
  have h5 : (N + 1) * B / rate v J + 2 * B / rate v J ≤ 4 * N * B / rate v J := by
    rw [← add_div]; gcongr; nlinarith
  have h6 : Nat.card Ev / N * ((∫ x, b.a x ∂haar) ^ 2 / Λ.I fun _ ↦ 1) =
      (∫ x, b.a x ∂haar) * (Nat.card Ev * ∫ x, b.a x ∂haar) / (N * Λ.I fun _ ↦ 1) := by ring
  rw [e, ← h6]
  rw [mul_sub] at h3
  linarith

variable (Λ b) in
/-- **Equidistribution** of the family of measures. -/
theorem equidistributes :
    Equidistributes (fun J ↦ ((v.prime ^ J : ℕ) : ℝ)) fun J ↦ Λ.mu b J := by
  set B := ∫ y, b.a y * Λ.per b.a y ∂haar
  have hB : 0 ≤ B := integral_nonneg fun y ↦ mul_nonneg (b.nonneg y) (Λ.per_nonneg b.nonneg y)
  have hV := Λ.vol_pos
  refine ⟨8 * (Λ.I (fun _ ↦ 1) / (∫ x, b.a x ∂haar) ^ 2) * B + 1, 1 / 2, 1, by positivity,
    by norm_num, Eventually.of_forall fun J ↦ ?_⟩
  intro Q _ _ pr hpr Ev
  have hr := rate_pos v J
  have hX0 : (0 : ℝ) ≤ ((v.prime ^ J : ℕ) : ℝ) := Nat.cast_nonneg _
  have hs : ((v.prime ^ J : ℕ) : ℝ) ^ (1 / 2 : ℝ) = rate v J := by
    rw [← Real.sqrt_eq_rpow, rate]; push_cast; rfl
  have := Fintype.ofFinite Q
  let _ : MulAction Γ Q := MulAction.compHom Q ((MulEquiv.inv' Q).toMonoidHom.comp pr)
  have hact : ∀ (γ : Γ) (q : Q), γ⁻¹ • q = q * pr γ := fun γ q ↦ by
    change q * (pr γ⁻¹)⁻¹ = _; rw [map_inv, inv_inv]
  have : MulAction.IsPretransitive Γ Q := ⟨fun x y ↦ by
    obtain ⟨γ, hγ⟩ := hpr (x⁻¹ * y)
    exact ⟨γ⁻¹, by rw [hact, hγ, mul_inv_cancel_left]⟩⟩
  have h := sum_kk (Λ := Λ) (b := b) (1 : Q) J Ev
  simp only [hact, one_mul] at h
  rw [mass_eq (Λ.mu b J) _ (T := Λ.suppF b J) Finsupp.support_onFinset_subset]
  have e : ∑ g ∈ Λ.suppF b J, ind (pr ⁻¹' Ev) g * Λ.mu b J g =
      Λ.kap b * ∑ γ ∈ Λ.suppF b J, ind Ev (pr γ) * Λ.kk b J γ := by
    rw [mul_sum]
    exact sum_congr rfl fun γ _ ↦ mul_left_comm _ _ _
  rw [e, Real.rpow_neg hX0, Nat.card_eq_fintype_card (α := Q), hs]
  exact equi_arith b.pos hV (by exact_mod_cast Fintype.card_pos) hr (by linarith) hB h

end Lat

end

end ShellLib.Sh
