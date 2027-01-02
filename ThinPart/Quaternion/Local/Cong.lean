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

-- Copied from an earlier Lean development on quaternion groups from the same proof search.

public import ThinPart.Quaternion.Local.Basic

@[expose] public section

set_option linter.all false

/-!
# Congruence subgroups of `SL₂(F)`

Indices, an intersection of congruence subgroups and the pro-`p` property.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace GapTheory.QF.Local

open Matrix Topology Filter

variable {F : Type} [Field F] [LField F]

/-! ### Indices -/

/-- If a map to a finite type separates left cosets, it bounds the relative index. -/
theorem relIndex_le_of_sep {Γ α : Type*} [Group Γ] [Finite α] {H L : Subgroup Γ} (f : Γ → α)
    (hf : ∀ g ∈ L, ∀ h ∈ L, f g = f h → g⁻¹ * h ∈ H) :
    H.relIndex L ≠ 0 ∧ H.relIndex L ≤ Nat.card α := by
  let F : L ⧸ H.subgroupOf L → α := fun q => f q.out
  have hF : Function.Injective F := by
    intro q r hqr
    rw [← q.out_eq', ← r.out_eq']
    exact QuotientGroup.eq.2 (hf _ q.out.2 _ r.out.2 hqr)
  have := Finite.of_injective F hF
  exact ⟨Nat.card_pos.ne', Nat.card_le_card_of_injective F hF⟩

/-- A finite set of representatives for the left cosets of `H` in `L`. -/
theorem exists_cover {Γ : Type*} [Group Γ] {H L : Subgroup Γ} (h : H.relIndex L ≠ 0) :
    ∃ T : Finset Γ, T.card ≤ H.relIndex L ∧ (∀ t ∈ T, t ∈ L) ∧ ∀ g ∈ L, ∃ t ∈ T, t⁻¹ * g ∈ H := by
  classical
  have : Finite (L ⧸ H.subgroupOf L) := Nat.finite_of_card_ne_zero h
  have := Fintype.ofFinite (L ⧸ H.subgroupOf L)
  refine ⟨Finset.univ.image fun q : L ⧸ H.subgroupOf L => (q.out : Γ), ?_, ?_, ?_⟩
  · exact Finset.card_image_le.trans (by rw [Finset.card_univ, ← Nat.card_eq_fintype_card]; rfl)
  · intro t ht
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 ht
    exact q.out.2
  · intro g hg
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (QuotientGroup.mk ⟨g, hg⟩)), ?_⟩
    exact Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 (QuotientGroup.out_eq' _))

theorem inv_mul_mem_cong_of {m : ℕ} {g h : G F} (hg : g ∈ K F) (hd : MSm m (mat h - mat g)) :
    g⁻¹ * h ∈ cong F m := by
  rw [mem_cong, mat_mul, ← mat_inv_mul g, ← mul_sub]
  exact (msm_of_mem_cong (inv_mem hg)).mul' hd (by omega)

theorem msm_sub_iff {k : ℤ} {g h : G F} :
    MSm k (mat g - mat h) ↔ Sm k (g 0 0 - h 0 0) ∧ Sm k (g 0 1 - h 0 1) ∧
      Sm k (g 1 0 - h 1 0) ∧ Sm k (g 1 1 - h 1 1) :=
  ⟨fun H => ⟨H 0 0, H 0 1, H 1 0, H 1 1⟩, fun ⟨h0, h1, h2, h3⟩ => forall2 h0 h1 h2 h3⟩


/-- Three entries determine an element of `K` modulo `ϖ ^ m`. -/
theorem inv_mul_mem_cong_of_three {m : ℕ} {g h : G F} (hg : g ∈ K F) (hh : h ∈ K F)
    (h0 : Sm m (h 0 0 - g 0 0)) (h1 : Sm m (h 0 1 - g 0 1))
    (h2 : ¬ Sm 1 (g 0 0) → Sm m (h 1 0 - g 1 0)) (h3 : Sm 1 (g 0 0) → Sm m (h 1 1 - g 1 1)) :
    g⁻¹ * h ∈ cong F m := by
  obtain ⟨g0, g1, g2, g3⟩ := mem_K'.1 hg
  obtain ⟨k0, k1, k2, k3⟩ := mem_K'.1 hh
  have dg' := det_eq g
  have dh := det_eq h
  refine inv_mul_mem_cong_of hg (msm_sub_iff.2 ⟨h0, h1, ?_⟩)
  by_cases hs : Sm 1 (g 0 0)
  · have h3 := h3 hs
    have hu : vl (g 0 1) = 1 := vl_eq_one_of g1 fun hc => by
      have := (hs.mul' g3 (m := 1) (by omega)).sub (hc.mul' g2 (m := 1) (by omega))
      rw [dg'] at this; exact not_sm_one_one this
    refine ⟨?_, h3⟩
    rw [← sm_unit_mul_iff hu]
    have e : (h 1 0 - g 1 0) * g 0 1 =
        (h 0 0 - g 0 0) * h 1 1 + g 0 0 * (h 1 1 - g 1 1) - (h 0 1 - g 0 1) * h 1 0 := by
      linear_combination dg' - dh
    rw [e]
    exact ((h0.mul' k3 (by omega)).add (g0.mul' h3 (by omega))).sub (h1.mul' k2 (by omega))
  · have h2 := h2 hs
    refine ⟨h2, ?_⟩
    rw [← sm_unit_mul_iff (vl_eq_one_of g0 hs)]
    have e : (h 1 1 - g 1 1) * g 0 0 =
        (h 0 1 - g 0 1) * h 1 0 + g 0 1 * (h 1 0 - g 1 0) - (h 0 0 - g 0 0) * h 1 1 := by
      linear_combination dh - dg'
    rw [e]
    exact ((h1.mul' k2 (by omega)).add (g1.mul' h2 (by omega))).sub (h0.mul' k3 (by omega))

/-- `[K : K(m)] ≤ q ^ (3 m)`. -/
theorem relIndex_cong_le (m : ℕ) :
    (cong F m).relIndex (K F) ≠ 0 ∧ (cong F m).relIndex (K F) ≤ q F ^ (3 * m) := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  let f : G F → (Fin m → Res F) × (Fin m → Res F) × (Fin m → Res F) := fun g =>
    (res m (g 0 0), res m (g 0 1), if Sm 1 (g 0 0) then res m (g 1 1) else res m (g 1 0))
  have := relIndex_le_of_sep (H := cong F m) (L := K F) f fun g hg h hh e => by
    obtain ⟨g0, g1, g2, g3⟩ := mem_K'.1 hg
    obtain ⟨k0, k1, k2, k3⟩ := mem_K'.1 hh
    simp only [f, Prod.mk.injEq] at e
    obtain ⟨e0, e1, e2⟩ := e
    have h0 := (res_eq_iff k0 g0).1 e0.symm
    have h1 := (res_eq_iff k1 g1).1 e1.symm
    have h0' : Sm 1 (h 0 0 - g 0 0) := h0.mono (by exact_mod_cast hm)
    have hiff : Sm 1 (h 0 0) ↔ Sm 1 (g 0 0) :=
      ⟨fun H => by simpa using H.sub h0', fun H => by simpa using h0'.add H⟩
    refine inv_mul_mem_cong_of_three hg hh h0 h1 (fun hs => ?_) (fun hs => ?_)
    · rw [ite_eq_right hs, ite_eq_right (mt hiff.1 hs)] at e2
      exact (res_eq_iff k2 g2).1 e2.symm
    · rw [ite_eq_left hs, ite_eq_left (hiff.2 hs)] at e2
      exact (res_eq_iff k3 g3).1 e2.symm
  refine ⟨this.1, this.2.trans (le_of_eq ?_)⟩
  simp only [Nat.card_prod, card_resn]; ring

variable (F) in
/-- `J = K(m) ∩ b ^ e K(m) b ^ (-e)`, an intersection of congruence subgroups. -/
def J (m e : ℕ) : Subgroup (G F) :=
  cong F m ⊓ (cong F m).comap (MulAut.conj (b ^ e)⁻¹).toMonoidHom

theorem mem_J {m e : ℕ} {g : G F} :
    g ∈ J F m e ↔ g ∈ cong F m ∧ (b ^ e)⁻¹ * g * b ^ e ∈ cong F m := by
  simp only [J, Subgroup.mem_inf, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply, inv_inv]

theorem mem_J' {m e : ℕ} {g : G F} : g ∈ J F m e ↔ g ∈ cong F m ∧ Sm (m + 2 * e) (g 0 1) := by
  rw [mem_J, mem_cong_and_bconj_iff]

theorem cong_le_J (m e : ℕ) : cong F (m + 2 * e) ≤ J F m e :=
  fun _ hg => mem_J.2 ⟨cong_anti (by omega) hg, bconj_mem_cong e hg⟩

/-- `[K(m) : J] ≤ q ^ (2 e)` for `m ≥ 1`. -/
theorem relIndex_J_le {m : ℕ} (hm : 1 ≤ m) (e : ℕ) :
    (J F m e).relIndex (cong F m) ≠ 0 ∧ (J F m e).relIndex (cong F m) ≤ q F ^ (2 * e) := by
  have key : ∀ g ∈ cong F m, Sm m (g 0 1 * (g 1 1)⁻¹) := fun g hg =>
    (sm_unit_mul_iff (unit_inv (unit_diag_of_mem_cong hm hg).2)).2 (mem_cong'.1 hg).2.1
  have := relIndex_le_of_sep (H := J F m e) (L := cong F m)
    (fun g => resAt m (2 * e) (g 0 1 * (g 1 1)⁻¹)) fun g hg h hh e' => by
    have hd := (resAt_eq_iff (key h hh) (key g hg)).1 e'.symm
    have ng := (unit_diag_of_mem_cong hm hg).2
    have nh := (unit_diag_of_mem_cong hm hh).2
    have zg : g 1 1 ≠ 0 := ne_zero_of_unit ng
    have zh : h 1 1 ≠ 0 := ne_zero_of_unit nh
    refine mem_J'.2 ⟨mul_mem (inv_mem hg) hh, ?_⟩
    have : (g⁻¹ * h) 0 1 = (h 0 1 * (h 1 1)⁻¹ - g 0 1 * (g 1 1)⁻¹) * (g 1 1 * h 1 1) := by
      simp only [mul_apply, inv_00, inv_01]; field_simp; ring
    rw [this, sm_unit_mul_iff (unit_mul ng nh)]
    simpa using hd
  rwa [card_resn] at this

/-- `[K : J] ≤ [K : K(m)] q ^ (2 e)`. -/
theorem relIndex_J_K_le {m : ℕ} (hm : 1 ≤ m) (e : ℕ) :
    (J F m e).relIndex (K F) ≠ 0 ∧
      (J F m e).relIndex (K F) ≤ (cong F m).relIndex (K F) * q F ^ (2 * e) := by
  obtain ⟨a0, a1⟩ := relIndex_J_le (F := F) hm e
  obtain ⟨c0, -⟩ := relIndex_cong_le (F := F) m
  have hle : J F m e ≤ cong F m := inf_le_left
  rw [← Subgroup.relIndex_mul_relIndex _ _ _ hle (cong_le_K m), mul_comm]
  exact ⟨mul_ne_zero c0 a0, Nat.mul_le_mul_left _ a1⟩

/-! ### Approximate additivity and the pro-`p` property -/

theorem msm_mul_approx {k l : ℤ} {A B : M2 F} (hA : MSm k (A - 1)) (hB : MSm l (B - 1)) :
    MSm (k + l) (A * B - 1 - ((A - 1) + (B - 1))) := by
  have : A * B - 1 - ((A - 1) + (B - 1)) = (A - 1) * (B - 1) := by noncomm_ring
  rw [this]; exact hA.mul hB

theorem msm_pow_sub_one {k : ℤ} (hk : 0 ≤ k) {A : M2 F} (hA : MSm k (A - 1)) (n : ℕ) :
    MSm k (A ^ n - 1) := by
  induction n with
  | zero => simpa using MSm.zero k
  | succ n ih => rw [pow_succ]; exact msm_mul_sub_one hk ih hA

/-- `A ^ n - 1 ≡ n (A - 1)` modulo `ϖ ^ (2 k)`. -/
theorem msm_pow_approx {k : ℤ} (hk : 0 ≤ k) {A : M2 F} (hA : MSm k (A - 1)) (n : ℕ) :
    MSm (k + k) (A ^ n - 1 - n • (A - 1)) := by
  induction n with
  | zero => simpa using MSm.zero (F := F) (k + k)
  | succ n ih =>
    have : A ^ (n + 1) - 1 - (n + 1) • (A - 1) =
        (A ^ n * A - 1 - ((A ^ n - 1) + (A - 1))) + (A ^ n - 1 - n • (A - 1)) := by
      rw [pow_succ, succ_nsmul]; abel
    rw [this]
    exact (msm_mul_approx (msm_pow_sub_one hk hA n) hA).add ih

theorem msm_nsmul_rc {k : ℤ} {A : M2 F} (hA : MSm k A) : MSm (k + 1) (rc F • A) := fun i j => by
  rw [Matrix.smul_apply, nsmul_eq_mul]
  exact sm_rc.mul' (hA i j) (by omega)

theorem pow_rc_mem_cong_succ {m : ℕ} (hm : 1 ≤ m) {g : G F} (hg : g ∈ cong F m) :
    g ^ rc F ∈ cong F (m + 1) := by
  rw [mem_cong, mat_pow]
  have hA : MSm m (mat g - 1) := hg
  have := ((msm_pow_approx (Nat.cast_nonneg m) hA (rc F)).mono (k := m + 1) (by omega)).add
    (msm_nsmul_rc (mem_cong.1 hg))
  simpa using this

/-- `K(m)` is pro-`p` for `m ≥ 1`, where `p` is the residue characteristic. -/
theorem pow_rc_pow_mem_cong {m : ℕ} (hm : 1 ≤ m) {g : G F} (hg : g ∈ cong F m) (k : ℕ) :
    g ^ rc F ^ k ∈ cong F (m + k) := by
  induction k with
  | zero => simpa using hg
  | succ k ih => rw [pow_succ, pow_mul]; exact pow_rc_mem_cong_succ (by omega : 1 ≤ m + k) ih

/-- Every quotient of `K(m)`, `m ≥ 1`, killing some `K(n)` is a `p`-group. -/
theorem isPGroup_of_cong {m n : ℕ} (hm : 1 ≤ m) {Q : Type*} [Group Q] (f : cong F m →* Q)
    (hf : Function.Surjective f) (hf1 : ∀ g : cong F m, (g : G F) ∈ cong F n → f g = 1) :
    IsPGroup (rc F) Q := by
  intro c
  obtain ⟨g, rfl⟩ := hf c
  refine ⟨n, ?_⟩
  rw [← map_pow]
  exact hf1 _ (cong_anti (Nat.le_add_left n m) (pow_rc_pow_mem_cong hm g.2 n))

/-- Some fixed power sends all of `K` into `K(m)`. -/
theorem exists_pow_mem_cong (m : ℕ) : ∃ n : ℕ, 0 < n ∧ ∀ g ∈ K F, g ^ n ∈ cong F m := by
  obtain ⟨h0, -⟩ := relIndex_cong_le (F := F) m
  have : ((cong F m).subgroupOf (K F)).FiniteIndex := ⟨h0⟩
  refine ⟨_, Nat.pos_of_ne_zero h0, fun g hg => ?_⟩
  exact Subgroup.pow_index_mem ((cong F m).subgroupOf (K F)) ⟨g, hg⟩

end GapTheory.QF.Local

end
