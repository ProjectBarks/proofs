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

public import ThinPart.Quaternion.Local.Cong

@[expose] public section

set_option linter.all false

/-!
# The sphere `K b^l K / K`

It has at least `q ^ (2 l)` points, is fixed pointwise by `K(2 l)`, and a shallow diagonal
element fixes at most two of its points.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace GapTheory.QF.Local

variable {F : Type} [Field F] [LField F]

/-- `g` is `K`-conjugate to `diag(w, w⁻¹)` with `w² ≢ 1 mod ϖ`. -/
def Shal (g : G F) : Prop :=
  ∃ k ∈ K F, ∃ w : Fˣ, vl ((w : F)) = 1 ∧ vl ((w : F) ^ 2 - 1) = 1 ∧ g = k * dg w * k⁻¹

variable (F) in
/-- The base point `b ^ l K`. -/
def base (l : ℕ) : G F ⧸ K F := ((b ^ l : G F) : G F ⧸ K F)

variable (F) in
/-- The sphere `K b^l K / K`. -/
def sphere (l : ℕ) : Set (G F ⧸ K F) := {y | ∃ k ∈ K F, y = ((k * b ^ l : G F) : G F ⧸ K F)}

theorem smul_base (l : ℕ) (k : G F) : k • base F l = ((k * b ^ l : G F) : G F ⧸ K F) := rfl

theorem mem_sphere {l : ℕ} {y : G F ⧸ K F} : y ∈ sphere F l ↔ ∃ k ∈ K F, y = k • base F l :=
  Iff.rfl

theorem smul_base_eq_iff {l : ℕ} {g k : G F} (hk : k ∈ K F) (hg : g ∈ K F) :
    g • base F l = k • base F l ↔ Sm (2 * l) ((k⁻¹ * g) 0 1) := by
  rw [smul_base, smul_base, eq_comm, QuotientGroup.eq]
  have : (k * b ^ l)⁻¹ * (g * b ^ l) = (b ^ l)⁻¹ * (k⁻¹ * g) * b ^ l := by group
  rw [this]
  have hmem : k⁻¹ * g ∈ cong F 0 := mul_mem (inv_mem hk) hg
  have := mem_cong_and_bconj_iff (m := 0) l (k⁻¹ * g)
  simp only [hmem, true_and, Nat.cast_zero, zero_add] at this
  exact this

theorem smul_smul_base_eq_iff {l : ℕ} {g k : G F} (hk : k ∈ K F) (hg : g ∈ K F) :
    g • k • base F l = k • base F l ↔ Sm (2 * l) ((k⁻¹ * g * k) 0 1) := by
  rw [smul_smul, smul_base_eq_iff hk (mul_mem hg hk), mul_assoc]

theorem sphere_fix {l : ℕ} {g : G F} (hg : g ∈ cong F (2 * l)) {y : G F ⧸ K F}
    (hy : y ∈ sphere F l) : g • y = y := by
  obtain ⟨k, hk, rfl⟩ := mem_sphere.1 hy
  rw [smul_smul_base_eq_iff hk (cong_le_K _ hg)]
  have := conj_mem_cong (inv_mem hk) hg
  rw [inv_inv] at this
  simpa using (mem_cong'.1 this).2.1

theorem finite_sphere (l : ℕ) : (sphere F l).Finite := by
  obtain ⟨T, -, -, hT⟩ := exists_cover (relIndex_cong_le (F := F) (2 * l)).1
  refine (T.finite_toSet.image fun t => t • base F l).subset ?_
  rintro _ ⟨k, hk, rfl⟩
  obtain ⟨t, ht, h⟩ := hT k hk
  refine ⟨t, ht, ?_⟩
  change t • base F l = k • base F l
  rw [eq_comm, smul_base, smul_base, eq_comm, QuotientGroup.eq]
  have : (t * b ^ l)⁻¹ * (k * b ^ l) = (b ^ l)⁻¹ * (t⁻¹ * k) * b ^ l := by group
  rw [this]
  exact bconj_mem_cong (m := 0) l (by simpa using h)

theorem le_ncard_sphere (l : ℕ) : q F ^ (2 * l) ≤ (sphere F l).ncard := by
  let f : (Fin (2 * l) → Res F) → G F ⧸ K F := fun i => un (rep _ i) • base F l
  have hK : ∀ i, un (rep (2 * l) i) ∈ K F := fun i => un_mem_cong.2 (sm_rep _ i)
  have hinj : Function.Injective f := by
    intro i j e
    have h := (smul_base_eq_iff (hK j) (hK i)).1 e
    rw [← un_neg, ← un_add, un_01, neg_add_eq_sub] at h
    have := (res_eq_iff (n := 2 * l) (sm_rep _ i) (sm_rep _ j)).2 (by exact_mod_cast h)
    rwa [res_rep, res_rep] at this
  have hsub : Set.range f ⊆ sphere F l := by
    rintro _ ⟨i, rfl⟩; exact ⟨_, hK i, rfl⟩
  have := Set.ncard_le_ncard hsub (finite_sphere l)
  rwa [Set.ncard_range_of_injective hinj, card_resn] at this

theorem unit_sub_inv {w : Fˣ} (hw : vl ((w : F)) = 1) (h : vl ((w : F) ^ 2 - 1) = 1) :
    vl ((w : F) - (w : F)⁻¹) = 1 := by
  have : (w : F) - (w : F)⁻¹ = ((w : F) ^ 2 - 1) * (w : F)⁻¹ := by
    field_simp
  rw [this]; exact unit_mul h (unit_inv hw)

theorem sm_of_sm_mul {n : ℤ} {x y : F} (hx : Sm 0 x) (hy : Sm 0 y)
    (hxy : ¬ (Sm 1 x ∧ Sm 1 y)) (h : Sm n (x * y)) : Sm n x ∨ Sm n y := by
  by_cases h1 : Sm 1 x
  · left; rwa [sm_unit_mul_iff (vl_eq_one_of hy fun h2 => hxy ⟨h1, h2⟩)] at h
  · right; rwa [mul_comm, sm_unit_mul_iff (vl_eq_one_of hx h1)] at h

/-- A shallow diagonal element fixes at most two points of the sphere. -/
theorem fix_dg_subset {l : ℕ} {w : Fˣ} (hw : vl ((w : F)) = 1)
    (h : vl ((w : F) ^ 2 - 1) = 1) {k : G F} (hk : k ∈ K F)
    (hfix : dg w • k • base F l = k • base F l) :
    k • base F l = base F l ∨ k • base F l = (wl : G F) • base F l := by
  rw [smul_smul_base_eq_iff hk (dg_mem_K hw)] at hfix
  have e : (k⁻¹ * dg w * k) 0 1 = k 0 1 * k 1 1 * ((w : F) - (w : F)⁻¹) := by
    simp; ring
  rw [e, sm_unit_mul_iff (unit_sub_inv hw h)] at hfix
  obtain ⟨k0, k1, k2, k3⟩ := mem_K'.1 hk
  have hxy : ¬ (Sm 1 (k 0 1) ∧ Sm 1 (k 1 1)) := fun ⟨a, c⟩ => by
    have := (k0.mul' c (m := 1) (by omega)).sub (a.mul' k2 (m := 1) (by omega))
    rw [det_eq] at this; exact not_sm_one_one this
  rcases sm_of_sm_mul k1 k3 hxy hfix with h1 | h1
  · left
    have := (smul_base_eq_iff (l := l) (one_mem _) hk).2 (by simpa using h1)
    rwa [one_smul] at this
  · right
    rw [smul_base_eq_iff wl_mem_K hk]
    simpa using h1.neg

theorem ncard_fix_le {l : ℕ} {g : G F} (hg : Shal g) :
    {y ∈ sphere F l | g • y = y}.ncard ≤ 2 := by
  obtain ⟨c, hc, w, hw, h, rfl⟩ := hg
  have hsub : {y ∈ sphere F l | (c * dg w * c⁻¹) • y = y} ⊆
      {c • base F l, (c * wl) • base F l} := by
    rintro y ⟨⟨k, hk, rfl⟩, hfix⟩
    change (c * dg w * c⁻¹) • k • base F l = k • base F l at hfix
    change k • base F l ∈ _
    have hfix' : dg w • (c⁻¹ * k) • base F l = (c⁻¹ * k) • base F l := by
      apply MulAction.injective c
      change c • _ = c • _
      simpa [mul_smul] using hfix
    have ek : k • base F l = c • (c⁻¹ * k) • base F l := by simp [mul_smul]
    rcases fix_dg_subset hw h (mul_mem (inv_mem hc) hk) hfix' with e | e
    · left; rw [ek, e]
    · right; rw [ek, e, mul_smul]; rfl
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ((Set.ncard_insert_le _ _).trans (by simp))

theorem sphere_moves {l : ℕ} (hl : 1 ≤ l) {g : G F} (hg : Shal g) :
    2 * {y ∈ sphere F l | g • y = y}.ncard ≤ (sphere F l).ncard := by
  have h1 := ncard_fix_le (l := l) hg
  have h2 := le_ncard_sphere (F := F) l
  have h3 : 2 ^ 2 ≤ q F ^ (2 * l) :=
    (Nat.pow_le_pow_right two_pos (by omega)).trans
      (Nat.pow_le_pow_left two_le_q _)
  omega

end GapTheory.QF.Local

end
