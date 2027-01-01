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

public import CubicKernel.Base
public import CubicKernel.AbelianQuotients.Section

@[expose] public section

/-! # The abelian case of the Margulis–Platonov conjecture -/

open TensorProduct CubicKernel.Defs Module WithZero Polynomial

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace CubicKernel.Core.AM

open CubicKernel.Arith

noncomputable section

variable {Z : Setup} {k e : ℕ}

theorem uv_cm (x y : U Z k) : uv (cm x y) = uv x * uv y * (uv x)⁻¹ * (uv y)⁻¹ := by
  rw [cm, uv_mul, uv_mul, uv_mul, uv_inv, uv_inv]

theorem nrd_cm (x y : U Z k) : nrdQ (uv (cm x y)) = 1 := by
  have := nrd_uv_ne x; have := nrd_uv_ne y
  rw [uv_cm, map_mul, map_mul, map_mul, nrdQ_inv (uv_ne x), nrdQ_inv (uv_ne y)]; field_simp

/-- A nonzero multiple of any element is deep. -/
theorem exists_dm (j : ℕ) (a : Z.D) : ∃ t : ℚ, t ≠ 0 ∧ Dm j (t • a) := by
  obtain ⟨n, hn⟩ := exists_ram_bound (Z := Z) (fun v n ↦ Dp v (-n) (Z.loc v a))
    (fun v _ _ hle H ↦ H.mono (by omega)) fun v _ ↦ exists_dp _
  refine ⟨(md Z : ℚ) ^ (j + n), pow_ne_zero _ md_cast_ne, fun v hv ↦ ?_⟩
  rw [loc_smul, Rat.cast_pow, Rat.cast_natCast]
  have hv' : Valued.v ((md Z : Kv v) ^ (j + n)) = exp (-((j + n : ℕ) : ℤ)) := by
    rw [map_pow, valued_md hv, ← exp_nsmul]; simp
  exact (Dp.smul (vdeep_of_valued hv') (hn v hv)).mono (by push_cast; omega)

theorem exists_one_add {j : ℕ} (hj : Into Z k j) (a : Z.D) :
    ∃ (t : ℚ) (u : U Z k), t ≠ 0 ∧ Dm j (uv u - 1) ∧ uv u = 1 + t • a := by
  obtain ⟨t, ht, hta⟩ := exists_dm j a
  obtain ⟨t, ht, hta, h0⟩ : ∃ t : ℚ, t ≠ 0 ∧ Dm j (t • a) ∧ 1 + t • a ≠ 0 := by
    by_cases h0 : 1 + t • a = 0
    · refine ⟨t + t, by intro e; exact ht (by linarith), by rw [add_smul]; exact hta.add hta,
        fun e ↦ one_ne_zero (α := Z.D) ?_⟩
      rw [add_smul] at e
      linear_combination (norm := abel) h0 + h0 - e
    · exact ⟨t, ht, hta, h0⟩
  have hd : Dm j (1 + t • a - 1) := by rwa [add_sub_cancel_left]
  obtain ⟨u, hu⟩ := hj _ h0 hd
  exact ⟨t, u, ht, hu ▸ hd, hu⟩

/-- Two noncommuting elements near `1`. -/
theorem exists_pair_near {j : ℕ} (hj : Into Z k j) :
    ∃ x y : U Z k, Dm j (uv x - 1) ∧ Dm j (uv y - 1) ∧ uv (cm x y) ≠ 1 := by
  obtain ⟨a, ha⟩ := exists_nonRat (D := Z.D)
  obtain ⟨b, hb⟩ := exists_not_commute ha
  obtain ⟨s, x, hs, hx, ex⟩ := exists_one_add hj a
  obtain ⟨t, y, ht, hy, ey⟩ := exists_one_add hj b
  refine ⟨x, y, hx, hy, fun e ↦ hb ?_⟩
  have : uv (x * y) = uv (y * x) := congrArg uv (by
    have : cm x y = 1 := uv_inj e
    rw [cm, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at this; exact this)
  rw [uv_mul, uv_mul, ex, ey] at this
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul,
    mul_comm s t] at this
  refine (smul_right_injective Z.D (mul_ne_zero ht hs)) ?_
  linear_combination (norm := module) -this

/-- `Into` at a deeper level, with membership recorded. -/
theorem exists_into' (k j : ℕ) : ∃ j', Into Z k j' ∧
    ∀ x : Z.D, x ≠ 0 → Dm j' (x - 1) → ∃ u : U Z k, uv u = x ∧ (u : Z.Dˣ) ∈ U Z j := by
  obtain ⟨j', hj'⟩ := exists_mem_U (Z := Z) (k + j)
  have H (x : Z.D) (hx : x ≠ 0) (hd : Dm j' (x - 1)) :
      ∃ u : U Z k, uv u = x ∧ (u : Z.Dˣ) ∈ U Z j :=
    let ⟨u, hu, e⟩ := hj' x hx hd
    ⟨⟨u, U_anti (Nat.le_add_right _ _) hu⟩, e, U_anti (Nat.le_add_left _ _) hu⟩
  exact ⟨j', fun x hx hd ↦ (H x hx hd).imp fun _ h ↦ h.1, H⟩

theorem dm_near {j : ℕ} {x y : Z.D} (hx : Dm j (x - 1)) (hy : Dm j (y - x)) : Dm j (y - 1) := by
  simpa using hy.add hx

/-- The verbal subgroup of `G(ℚ) ∩ U(k)` is open. -/
theorem exists_open (k : ℕ) (he : e ≠ 0) : ∃ m, ∀ g : U Z k, g ∈ F1 Z k →
    Dm m (uv g - 1) → g ∈ vsub (F1 Z k) e := by
  obtain ⟨j, hj⟩ := exists_cm_mem (Z := Z) k he
  obtain ⟨j', hj', H⟩ := exists_into' (Z := Z) k j
  have lift {x y : Z.D} {g : U Z k} (hx : x ≠ 0) (hy : y ≠ 0) (dx : Dm j' (x - 1))
      (dy : Dm j' (y - 1)) (E : x * y * x⁻¹ * y⁻¹ = uv g) : g ∈ vsub (F1 Z k) e := by
    obtain ⟨u, rfl, hu⟩ := H x hx dx
    obtain ⟨w, rfl, hw⟩ := H y hy dy
    rw [← uv_inj ((uv_cm u w).trans E)]; exact hj u w hu hw
  by_cases hr : ∃ v, Z.Ram v
  swap
  · push Not at hr
    refine ⟨0, fun g hg _ ↦ ?_⟩
    by_cases g1 : uv g = 1
    · rw [show g = 1 from uv_inj g1]; exact one_mem _
    obtain ⟨x, y, hx, hy, E⟩ := exists_cm (mem_F1.1 hg) g1
    exact lift hx hy (fun v hv ↦ (hr v hv).elim) (fun v hv ↦ (hr v hv).elim) E
  obtain ⟨v₀, hv₀⟩ := hr
  obtain ⟨j₁, hj₁⟩ := exists_nr (Z := Z) 1
  have nz {x : Z.D} (hx : Dm (j' + j₁) (x - 1)) : x ≠ 0 := by
    rintro rfl
    have := nr_md.1 (hj₁ 0 (hx.mono (Nat.le_add_left _ _))) v₀ hv₀
    rw [nrdQ_zero, Rat.cast_zero, zero_sub] at this
    exact not_vdeep_one (map_one _) (by simpa using VDeep.neg this)
  have le {x : Z.D} (hx : Dm (j' + j₁) (x - 1)) : Dm j' (x - 1) := hx.mono (Nat.le_add_right _ _)
  obtain ⟨x, y, hx, hy, h1⟩ := exists_pair_near (j := j' + j₁) fun x hx hd ↦ hj' x hx (le hd)
  have E : uv x * uv y = uv (cm x y) * uv y * uv x := by
    rw [uv_cm, inv_mul_cancel_right₀ (uv_ne y), inv_mul_cancel_right₀ (uv_ne x)]
  obtain ⟨X, Y, cX, cY, Xh, Yh, hXY⟩ := exists_section (nrd_cm x y) h1 (uv_ne x) (uv_ne y) E
  obtain ⟨m₁, hm₁⟩ := cX.near (uv (cm x y)) (j' + j₁)
  obtain ⟨m₂, hm₂⟩ := cY.near (uv (cm x y)) (j' + j₁)
  rw [Xh] at hm₁; rw [Yh] at hm₂
  refine ⟨m₁ + m₂, fun g hg dg ↦ ?_⟩
  have hc : cm x y ∈ vsub (F1 Z k) e := by
    obtain ⟨u, hu, hu'⟩ := H _ (uv_ne x) (le hx)
    obtain ⟨w, hw, hw'⟩ := H _ (uv_ne y) (le hy)
    rw [uv_inj hu, uv_inj hw] at *; exact hj _ _ hu' hw'
  have dc : Dm (m₁ + m₂) (uv (cm x y * g) - uv (cm x y)) := by
    rw [uv_mul, ← mul_sub_one]
    exact (dm_of_sub_one (dm_of_mem_U (cm x y).2)).mul_left dg
  have dx := dm_near hx (hm₁ _ (dc.mono (Nat.le_add_right _ _)))
  have dy := dm_near hy (hm₂ _ (dc.mono (Nat.le_add_left _ _)))
  have ng : nrdQ (uv (cm x y * g)) = 1 := by rw [uv_mul, map_mul, nrd_cm, mem_F1.1 hg, one_mul]
  have := lift (nz dx) (nz dy) (le dx) (le dy) (cm_eq_of (nz dx) (nz dy) (hXY _ ng))
  exact (Subgroup.mul_mem_cancel_left _ hc).1 this

/-! ### Transfer to `G(ℚ)` -/

variable (Z k) in
/-- `G(ℚ) ∩ U(k)` as a subgroup of `Dˣ`. -/
def FU : Subgroup Z.Dˣ := (F1 Z k).map (U Z k).subtype

theorem mem_FU {u : Z.Dˣ} : u ∈ FU Z k ↔ u ∈ U Z k ∧ nrdQ (u : Z.D) = 1 :=
  ⟨fun ⟨w, hw, e⟩ ↦ e ▸ ⟨w.2, hw⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨u, h1⟩, h2, rfl⟩⟩

theorem map_vsub : (vsub (F1 Z k) e).map (U Z k).subtype ≤ vsub (FU Z k) e :=
  Subgroup.map_le_iff_le_comap.2 <| vsub_le
    (fun a ha b hb ↦ cm_mem_vsub (F := FU Z k) ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩)
    fun a ha ↦ pow_mem_vsub (F := FU Z k) (e := e) ⟨a, ha, rfl⟩

/-- Elements of norm one close to `1` lie in `U(k)`. -/
theorem mem_U_of_nrd {u : Z.Dˣ} (hn : nrdQ (u : Z.D) = 1) (h : Dm k ((u : Z.D) - 1)) :
    u ∈ U Z k := by
  refine ⟨h, fun v hv ↦ ?_⟩
  have := h v hv
  let g : Z.G := ⟨u, (mem_G_iff _ _).2 hn⟩
  have h' : Dp v k (Z.lval (Z.toLoc v g) - 1) := by
    rw [map_sub, map_one] at this; exact this
  have := dp_sub_one_inv h'
  rw [← map_inv] at this
  change Dp v k (Z.loc v (_ - 1))
  rw [map_sub, map_one]; exact this

/-- **Abelian Margulis–Platonov.** If `K` contains the commutators and `e`-th powers of the
elements of `G(ℚ)` in `U(k)`, then `K` contains every element of `G(ℚ)` close enough to `1`. -/
theorem abelian_open (k : ℕ) (he : e ≠ 0) : ∃ m, ∀ K : Subgroup Z.G,
    (∀ a b : Z.G, Dm k (val a - 1) → Dm k (val b - 1) → cm a b ∈ K) →
    (∀ a : Z.G, Dm k (val a - 1) → a ^ e ∈ K) →
    ∀ g : Z.G, Dm m (val g - 1) → g ∈ K := by
  obtain ⟨m, hm⟩ := exists_open (Z := Z) k he
  refine ⟨k + m, fun K h1 h2 g hg ↦ ?_⟩
  have hu : (g : Z.Dˣ) ∈ U Z k := mem_U_of_nrd (nrdQ_val g) (hg.mono (Nat.le_add_right _ _))
  have := map_vsub ⟨_, hm ⟨g, hu⟩ (nrdQ_val g) (hg.mono (Nat.le_add_left _ _)), rfl⟩
  have back {u : Z.Dˣ} (hu : u ∈ FU Z k) : ∃ a : Z.G, (a : Z.Dˣ) = u ∧ Dm k (val a - 1) :=
    ⟨⟨u, (mem_G_iff _ _).2 (mem_FU.1 hu).2⟩, rfl, dm_of_mem_U (mem_FU.1 hu).1⟩
  have le : vsub (FU Z k) e ≤ K.map (CubicKernel.Defs.G Z.φ).subtype := vsub_le
    (fun a ha' b hb' ↦ by
      obtain ⟨a, rfl, ha⟩ := back ha'
      obtain ⟨b, rfl, hb⟩ := back hb'
      exact ⟨_, h1 a b ha hb, rfl⟩)
    fun a ha' ↦ by
      obtain ⟨a, rfl, ha⟩ := back ha'
      exact ⟨_, h2 a ha, rfl⟩
  obtain ⟨g', hg', e'⟩ := le this
  rwa [← Subtype.ext e']

/-! ### Comparison with `NearRam` -/

theorem nearRam_iff (k : ℕ) (g : Z.G) : Z.NearRam (md Z ^ k) g ↔ Dm k (val g - 1) := by
  refine forall₂_congr fun v hv ↦ ?_
  have : (md Z ^ k).factorization v.prime = k := by
    have := valued_natCast (v := v) (md_ne (Z := Z))
    rw [valued_md hv] at this
    have h1 : (md Z).factorization v.prime = 1 := by simpa using this.symm
    rw [Nat.factorization_pow, Finsupp.smul_apply, h1, smul_eq_mul, mul_one]
  rw [Setup.InKn, this, inK_iff, lval_toLoc, map_sub, map_one]

theorem exists_dm_of_nearRam {n : ℕ} (hn : n ≠ 0) :
    ∃ k, ∀ g : Z.G, Dm k (val g - 1) → Z.NearRam n g :=
  ⟨n, fun g hg v hv ↦ inK_iff.2 (by
    have := hg v hv
    rw [map_sub, map_one] at this
    exact this.mono (Int.ofNat_le.2 (Nat.factorization_lt _ hn).le))⟩

end

end CubicKernel.Core.AM
