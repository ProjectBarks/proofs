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

public import HomologyGrowth.ReductionTheory.Cob

@[expose] public section

/-!
# Coboundedness: finitely many classes
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ReductionTheory

open Matrix

noncomputable section

variable {n a b : ℕ}

/-- The vector `z / N`. -/
def fr' (N : ℕ) (z : Fin n → ℤ) : VQ n := (N : ℚ)⁻¹ • zq z

/-- Residues of the vectors `z / N` lying in `M`. -/
def res (N : ℕ) (M : Lat n) : Set (Fin n → Fin N) := {r | fr' N (fun i => (r i : ℕ)) ∈ M}

theorem zq_add (z w : Fin n → ℤ) : zq (z + w) = zq z + zq w := by ext i; simp

theorem eq_of_res_eq {N : ℕ} (hN : 0 < N) {M M' : Lat n}
    (h1 : L0 ≤ M) (h2 : ∀ x ∈ M, (N : ℚ) • x ∈ L0) (h1' : L0 ≤ M')
    (h2' : ∀ x ∈ M', (N : ℚ) • x ∈ L0) (h : res N M = res N M') : M = M' := by
  have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  have key : ∀ {M : Lat n}, L0 ≤ M → ∀ z : Fin n → ℤ,
      (fun i => (⟨(z i % N).toNat, by
        have := Int.emod_lt_of_pos (z i) (show (0 : ℤ) < N by omega)
        have := Int.emod_nonneg (z i) (show (N : ℤ) ≠ 0 by omega); omega⟩ : Fin N)) ∈ res N M ↔
        fr' N z ∈ M := by
    intro M hM z
    set r : Fin n → ℤ := fun i => z i % N
    have e : fr' N z = fr' N r + zq fun i => z i / N := by
      ext i
      simp only [fr', r, Pi.add_apply, Pi.smul_apply, zq_apply, smul_eq_mul]
      conv_lhs => rw [← Int.emod_add_mul_ediv (z i) N]
      push_cast; field_simp
    have e' : (fun i => (((z i % N).toNat : ℕ) : ℤ)) = r := by
      ext i; exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    change fr' N (fun i => (((z i % N).toNat : ℕ) : ℤ)) ∈ M ↔ _
    rw [e', e, M.add_mem_iff_left (hM (zq_mem _))]
  have sub : ∀ {M M' : Lat n}, L0 ≤ M → (∀ x ∈ M, (N : ℚ) • x ∈ L0) → L0 ≤ M' →
      res N M = res N M' → M ≤ M' := by
    intro M M' h1 h2 h1' h x hx
    obtain ⟨z, hz⟩ := exists_zq (h2 x hx)
    have : fr' N z = x := by rw [fr', hz, inv_smul_smul₀ hN']
    rw [← this] at hx ⊢
    exact (key h1' z).1 (h ▸ (key h1 z).2 hx)
  exact le_antisymm (sub h1 h2 h1' h) (sub h1' h2' h1 h.symm)

/-- A nonzero integer of absolute value at most `M` divides `M!`. -/
theorem dvd_fact {q : ℚ} (hq : IsI q) (h0 : q ≠ 0) {M : ℕ} (hM : |(q : ℝ)| ≤ M) :
    ∃ k : ℤ, (M.factorial : ℚ) = k * q := by
  obtain ⟨z, rfl⟩ := hq
  have hz : z ≠ 0 := by rintro rfl; simp at h0
  have : z.natAbs ≤ M := by
    have : ((z.natAbs : ℤ) : ℝ) ≤ M := by simpa using hM
    exact_mod_cast this
  obtain ⟨k, hk⟩ := Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2
    (Nat.dvd_factorial (Int.natAbs_pos.2 hz) this))
  exact ⟨k, by rw [mul_comm]; exact_mod_cast hk⟩

namespace Dat
variable (D : Dat n a b)

/-- The invariant of a lattice with a spanning set. -/
def inv (N : ℕ) (L : Lat n) (B : GQ n) :
    (Option (Fin a) → MQ n) × (Fin b → VQ n) × Set (Fin n → Fin N) :=
  (fun o => (gm B)ᵀ * D.fm o * gm B, fun l => (gm B)ᵀ *ᵥ D.Jm *ᵥ D.w l, res N (im B⁻¹ L))

/-- `B` is a short spanning set of `L` with denominator `N`. -/
structure Short (N : ℕ) (R : ℝ) (L : Lat n) (F : Fr n) (B : GQ n) : Prop where
  le : im B L0 ≤ L
  col : ∀ j, F.q (mr (gm B) *ᵥ Pi.single j 1) ≤ R
  den : ∀ x ∈ im B⁻¹ L, (N : ℚ) • x ∈ L0

variable {D}

theorem col_mem {L : Lat n} {B : GQ n} (hB : im B L0 ≤ L) (j : Fin n) :
    gm B *ᵥ Pi.single j 1 ∈ L := hB (mv_mem_im.2 (single_mem j))

theorem col_q {F : Fr n} {B : GQ n} {R : ℝ} (h : ∀ j, F.q (mr (gm B) *ᵥ Pi.single j 1) ≤ R)
    (j : Fin n) : F.q (qr (gm B *ᵥ Pi.single j 1)) ≤ R := by
  rw [qr_mulVec, qr_single]; exact h j

theorem bnd_q {K : ℝ} {M : MQ n} {F : Fr n} (hK : 0 ≤ K) (h : Bnd K (mr M) F.q) {x y : VQ n}
    {R S : ℝ} (hx : F.q (qr x) ≤ R) (hy : F.q (qr y) ≤ S) :
    ((bil M x y : ℚ) : ℝ) ^ 2 ≤ K * R * S := by
  rw [← bil_mr]
  have := F.q_nonneg (qr x); have := F.q_nonneg (qr y)
  have : 0 ≤ R := (F.q_nonneg _).trans hx
  exact (h _ _).trans (by gcongr)

theorem le_im_inv {L : Lat n} {B : GQ n} (hB : im B L0 ≤ L) : L0 ≤ im B⁻¹ L :=
  fun _ hx => hB (mv_mem_im.2 hx)

/-- Equal invariants differ by an element of `Δ`. -/
theorem exists_of_inv_eq {N : ℕ} (hN : 0 < N) {R : ℝ} {L L' : Lat n} {F F' : Fr n}
    {B B' : GQ n} (hL : D.Good L) (hL' : D.Good L') (hB : Short N R L F B)
    (hB' : Short N R L' F' B') (h : D.inv N L B = D.inv N L' B') :
    ∃ g : D.Δ, gm g.1 * gm B = gm B' ∧ im g.1 L = L' := by
  simp only [inv, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hres := eq_of_res_eq hN (le_im_inv hB.le)
    hB.den (le_im_inv hB'.le) hB'.den h3

  have main : ∀ {L L' : Lat n} {B B' : GQ n}, D.Good L → D.Good L' →
      (∀ o, (gm B)ᵀ * D.fm o * gm B = (gm B')ᵀ * D.fm o * gm B') →
      (∀ l, (gm B)ᵀ *ᵥ D.Jm *ᵥ D.w l = (gm B')ᵀ *ᵥ D.Jm *ᵥ D.w l) →
      im B⁻¹ L = im B'⁻¹ L' →
      D.Ok (gm (B' * B⁻¹)) ∧ im (B' * B⁻¹) L = L' := by
    intro L L' B B' hL hL' h1 h2 h3
    set g := B' * B⁻¹
    have hg : gm g * gm B = gm B' := by rw [gm_mul, gm_inv, mul_assoc, gi_gm, mul_one]
    have him : im g L = L' := by rw [im_mul, h3, im_im_inv]
    have hfm : ∀ o, (gm g)ᵀ * D.fm o * gm g = D.fm o := fun o =>
      gram_cancel B (by rw [← gram_mul, hg, h1])
    have hJ : (gm g)ᵀ * D.Jm * gm g = D.Jm := hfm none
    have hcan : ∀ {M M' : MQ n}, (gm g)ᵀ * D.Jm * M = (gm g)ᵀ * D.Jm * M' → M = M' :=
      fun {M M'} e => by
        have := congrArg (fun X => gi D.J * (gi g)ᵀ * X) e
        simpa only [← mul_assoc, show gi D.J * (gi g)ᵀ * (gm g)ᵀ = gi D.J by
          rw [mul_assoc, ← transpose_mul, gm_gi, transpose_one, mul_one], gi_gm, one_mul]
          using this
    have hc : ∀ j, gm g * D.c j = D.c j * gm g := fun j => hcan (by
      have := hfm (some j)
      change (gm g)ᵀ * (D.Jm * D.c j) * gm g = D.Jm * D.c j at this
      rw [← mul_assoc, hJ, ← this]; simp only [mul_assoc])
    obtain ⟨j0, hj0⟩ := D.smem
    refine ⟨⟨hJ, hc, hj0 ▸ hc j0, fun l => ?_, ?_⟩, him⟩
    · have e := h2 l
      rw [← hg, transpose_mul] at e
      have e2 : (gm g)ᵀ * D.Jm * gm g = D.Jm := hJ
      simp only [mulVec_mulVec] at e
      have e3 : ((gm B)ᵀ * (gm g)ᵀ * D.Jm) *ᵥ (gm g *ᵥ D.w l) =
          ((gm B)ᵀ * (gm g)ᵀ * D.Jm) *ᵥ D.w l := by
        rw [← e, mulVec_mulVec, mul_assoc, mul_assoc, ← mul_assoc _ D.Jm, e2]
      have e4 : (gi D.J * (gi g)ᵀ * (gi B)ᵀ) * ((gm B)ᵀ * (gm g)ᵀ * D.Jm) = 1 := by
        calc _ = gi D.J * ((gi g)ᵀ * ((gm B * gi B)ᵀ) * (gm g)ᵀ) * D.Jm := by
              simp only [transpose_mul, mul_assoc]
          _ = 1 := by rw [gm_gi, transpose_one, mul_one, ← transpose_mul, gm_gi, transpose_one,
            mul_one, gi_gm]
      have := congrArg (fun v => (gi D.J * (gi g)ᵀ * (gi B)ᵀ) *ᵥ v) e3
      simpa only [mulVec_mulVec _ _ ((gm B)ᵀ * (gm g)ᵀ * D.Jm), e4, one_mulVec] using this
    · obtain ⟨k, hk, -⟩ := hL.comm
      obtain ⟨l, -, hl⟩ := hL'.comm
      refine ⟨l + k, fun x hx => ?_⟩
      have hs : ∀ y, D.sh k (gm g *ᵥ y) = gm g *ᵥ D.sh k y := fun y => by
        rw [sh, sh, mulVec_mulVec, mulVec_mulVec, gm_pow,
          (Commute.pow_right (show Commute (gm g) (gm D.s) from hj0 ▸ hc j0) k).eq]
      rw [sh_add, hs]
      exact hl (him ▸ mv_mem_im.2 (D.le_up.1 hk x hx))
  obtain ⟨o1, o2⟩ := main hL hL' (congrFun h1) (congrFun h2) hres
  obtain ⟨o3, -⟩ := main hL' hL (fun o => (congrFun h1 o).symm) (fun l => (congrFun h2 l).symm)
    hres.symm
  have : B * B'⁻¹ = (B' * B⁻¹)⁻¹ := by simp
  rw [this] at o3
  exact ⟨⟨_, o1, o3⟩, by change gm (B' * B⁻¹) * _ = _; rw [gm_mul, gm_inv, mul_assoc, gi_gm,
    mul_one], o2⟩

end Dat

end

end ReductionTheory
