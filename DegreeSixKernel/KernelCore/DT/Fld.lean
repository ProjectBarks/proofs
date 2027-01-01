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
public import DegreeSixKernel.KernelCore.DT.Gen
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Factorization through the determinant over a field -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false

namespace KernelCore.DT

open Matrix Flt

noncomputable section
section
variable {K : Type} [Field K] {n : ℕ}

theorem det_dg (a : K) (M : Mx n K) : (dg a M).det = a * M.det := by
  rw [det_succ_row_zero, Fin.sum_univ_succ]
  simp [dg, submatrix]
  exact Or.inl rfl

theorem det_out (c r : Fin n → K) : (1 + out c r).det = 1 + r ⬝ᵥ c := by
  change (1 + vecMulVec c r).det = _
  rw [vecMulVec_eq Unit, det_one_add_mul_comm, det_unique]
  simp [Matrix.mul_apply, dotProduct]

theorem det_low (c : Fin n → K) : (low c).det = 1 := by
  rw [low_eq, det_out, dot_cv]; simp

theorem det_upp (r : Fin n → K) : (upp r).det = 1 := by
  rw [upp_eq, det_out, dot_cv]; simp

theorem piv_eq_det {F : Flt K} {k : ℕ} : ∀ {n : ℕ} {X : Mx n K}, F.mnr k X → piv X = X.det
  | 0, _, _ => by simp [piv]
  | n + 1, X, h => by
    rw [piv_succ, piv_eq_det h.sch]
    conv_rhs => rw [← blk_eta X, ldu' (F.ne h.hd)]
    simp [det_low, det_upp, det_dg, sch]

end

section
variable {K D : Type} [DivisionRing K] [DivisionRing D] (ι : K →+* D) {n : ℕ}

theorem map_blk (a : K) (r c : Fin n → K) (M : Mx n K) :
    (blk a r c M).map ι = blk (ι a) (fun i ↦ ι (r i)) (fun i ↦ ι (c i)) (M.map ι) := by
  rw [← blk_eta ((blk a r c M).map ι)]; rfl

theorem map_piv : ∀ {n : ℕ} (X : Mx n K), piv (X.map ι) = ι (piv X)
  | 0, _ => (map_one ι).symm
  | n + 1, X => by
    have : sch (X.map ι) = (sch X).map ι := by
      ext i j; simp [sch, tl, cl, rw', hd]
    rw [piv_succ, piv_succ, this, map_piv, map_mul]; rfl

end

/-- A map on matrices near `1`, multiplicative and invariant under fixed conjugations. -/
structure MHom {D : Type} [DivisionRing D] (F : Flt D) (n : ℕ) (Q : Type) [CommGroup Q] where
  ψ : Mx n D → Q
  k₀ : ℕ
  mul : ∀ {X Y : Mx n D}, F.mnr k₀ X → F.mnr k₀ Y → ψ (X * Y) = ψ X * ψ Y
  conj : ∀ g g' : Mx n D, g * g' = 1 → g' * g = 1 → ∃ k, ∀ X, F.mnr k X → ψ (g * X * g') = ψ X

/-- The controlled determinant as such a map. -/
def Hom.toM {D : Type} [DivisionRing D] {F : Flt D} {Q : Type} [CommGroup Q] (H : Hom F Q)
    (n : ℕ) : MHom F n Q where
  ψ := H.det
  k₀ := (H.det_mul n).choose
  mul := (H.det_mul n).choose_spec.2 _ _
  conj _ _ := H.det_conj

namespace MHom
variable {D : Type} [DivisionRing D] {F : Flt D} {Q : Type} [CommGroup Q] {n : ℕ}

theorem one (H : MHom F n Q) : H.ψ 1 = 1 := by
  have := H.mul (mnr_one (F := F)) (mnr_one (F := F))
  rw [mul_one] at this
  exact left_eq_mul.1 this

/-- Restriction to the tail block. -/
def tail (H : MHom F (n + 1) Q) : MHom F n Q where
  ψ M := H.ψ (dg 1 M)
  k₀ := H.k₀
  mul hX hY := by
    rw [← H.mul (mnr_dg.2 ⟨F.nr_one _, hX⟩) (mnr_dg.2 ⟨F.nr_one _, hY⟩), dg_mul, one_mul]
  conj g g' h h' := by
    obtain ⟨k, hk⟩ := H.conj (dg 1 g) (dg 1 g') (by simp [h]) (by simp [h'])
    exact ⟨k, fun X hX ↦ by simpa using hk _ (mnr_dg.2 ⟨F.nr_one _, hX⟩)⟩

/-- The value on the first diagonal entry. -/
def top (H : MHom F (n + 1) Q) (a : D) : Q := H.ψ (dg a 1)

theorem top_mul (H : MHom F (n + 1) Q) {a b : D} (ha : F.nr (H.k₀ + 1) a)
    (hb : F.nr (H.k₀ + 1) b) : H.top (a * b) = H.top a * H.top b := by
  rw [top, top, top, ← H.mul (mnr_dg.2 ⟨ha, mnr_one⟩) (mnr_dg.2 ⟨hb, mnr_one⟩), dg_mul, one_mul]

theorem top_one (H : MHom F (n + 1) Q) : H.top 1 = 1 := by rw [top, dg_one, H.one]

/-- Unipotent groups scaled by a fixed conjugation are killed. -/
theorem kill (H : MHom F (n + 1) Q) (u : (Fin n → D) → Mx (n + 1) D)
    (hu : ∀ c d, H.ψ (u (c + d)) = H.ψ (u c * u d))
    (hm : ∀ k c, F.vsm (k + 1) c → F.mnr k (u c)) {g g' : Mx (n + 1) D}
    (hg : g * g' = 1) (hg' : g' * g = 1) (hc : ∀ c, g * u c * g' = u (c + ls F.π c)) :
    ∃ k, ∀ c, F.vsm (k + 1) c → H.ψ (u c) = 1 := by
  obtain ⟨k, hk⟩ := H.conj g g' hg hg'
  refine ⟨H.k₀ + k + 1, fun c h ↦ ?_⟩
  have h1 : F.vsm (H.k₀ + k + 1) (ls F.π⁻¹ c) := fun i ↦ by
    simpa using F.sm_rescale (b := 1) (k := H.k₀ + k + 1) (by simpa using h i)
  have e : ls F.π (ls F.π⁻¹ c) = c := by rw [ls_ls, mul_inv_cancel₀ F.π_ne, ls_one]
  have := hk _ (hm k _ (h1.mono (by omega)))
  rw [hc, e, hu, H.mul (hm _ _ (h1.mono (by omega))) (hm _ _ (h.mono (by omega)))] at this
  exact mul_eq_left.1 this

theorem kill_low (H : MHom F (n + 1) Q) : ∃ k, ∀ c, F.vsm (k + 1) c → H.ψ (low c) = 1 := by
  have h2 : (1 + F.π) ≠ 0 := F.ne (k := 0) (F.nr_add F.π_sm)
  refine H.kill low (fun c d ↦ by rw [low_mul]) (fun _ _ ↦ mnr_low.2)
    (g := dg (1 + F.π)⁻¹ 1) (g' := dg (1 + F.π) 1) (by simp [h2]) (by simp [h2]) fun c ↦ ?_
  simp only [dg, low, blk_mul]
  simp [h2]
  congr 1; ext i; simp [mul_add, (F.π_comm _).eq]

theorem kill_upp (H : MHom F (n + 1) Q) : ∃ k, ∀ c, F.vsm (k + 1) c → H.ψ (upp c) = 1 := by
  have h2 : (1 + F.π) ≠ 0 := F.ne (k := 0) (F.nr_add F.π_sm)
  refine H.kill upp (fun c d ↦ by rw [upp_mul, add_comm d]) (fun _ _ ↦ mnr_upp.2)
    (g := dg (1 + F.π) 1) (g' := dg (1 + F.π)⁻¹ 1) (by simp [h2]) (by simp [h2]) fun c ↦ ?_
  simp only [dg, upp, blk_mul]
  simp [h2, ls_add_r]
  congr 1; ext i; simp [add_mul]

end MHom

/-- The transposition of the first two coordinates. -/
def swp {D : Type} [Ring D] (n : ℕ) : Mx (n + 2) D := blk 0 (cv 1 0) (cv 1 0) (dg 0 1)

section
variable {D : Type} [Ring D] {n : ℕ}

theorem dg_mulVec (a x : D) (M : Mx n D) (c : Fin n → D) :
    dg a M *ᵥ cv x c = cv (a * x) (M *ᵥ c) := by
  rw [← cv_eta (dg a M *ᵥ cv x c)]; congr 1
  · simp [dg, mulVec, dotProduct, Fin.sum_univ_succ]
  · ext i; simp [dg, mulVec, dotProduct, Fin.sum_univ_succ]

theorem cv_vecMul (a x : D) (M : Mx n D) (c : Fin n → D) :
    cv x c ᵥ* dg a M = cv (x * a) (c ᵥ* M) := by
  rw [← cv_eta (cv x c ᵥ* dg a M)]; congr 1
  · simp [dg, vecMul, dotProduct, Fin.sum_univ_succ]
  · ext i; simp [dg, vecMul, dotProduct, Fin.sum_univ_succ]

theorem cv_zero : cv (0 : D) (0 : Fin n → D) = 0 := by
  rw [← cv_eta (0 : Fin (n + 1) → D)]; rfl

theorem cv_add (a b : D) (c d : Fin n → D) : cv a c + cv b d = cv (a + b) (c + d) := by
  rw [← cv_eta (cv a c + cv b d)]; rfl

theorem rs_cv (a b : D) (c : Fin n → D) : rs (cv a c) b = cv (a * b) (rs c b) := by
  rw [← cv_eta (rs (cv a c) b)]; rfl

theorem ls_cv (a b : D) (c : Fin n → D) : ls b (cv a c) = cv (b * a) (ls b c) := by
  rw [← cv_eta (ls b (cv a c))]; rfl

theorem swp_mul : swp (D := D) n * swp n = 1 := by
  rw [swp, blk_mul, ← dg_one, ← dg_one]
  simp only [dg_mulVec, cv_vecMul, dot_cv, out_cv, dg_mul, ls_zero', rs_zero']
  simp [dg, blk_add, cv_zero]

theorem swp_conj (a : D) : swp n * dg 1 (dg a (1 : Mx n D)) * swp n = dg a 1 := by
  have e1 (a : D) (M : Mx (n + 1) D) : dg a M = blk a 0 0 M := rfl
  rw [swp, ← dg_one (n := n), e1, e1]
  simp only [blk_mul, dg_mulVec, cv_vecMul, dot_cv, out_cv, dg_mul, ls_cv, rs_cv, zero_add,
    add_zero, mul_zero, zero_mul, one_mul, mul_one, out_zero_l, out_zero_r, mulVec_zero,
    zero_vecMul, zero_dotProduct, dotProduct_zero, cv_zero, cv_add, ls_zero, rs_zero,
    ls_zero', rs_zero', ls_one, rs_one]
  simp [dg, blk_add]

end

namespace MHom
variable {D : Type} [DivisionRing D] {F : Flt D} {Q : Type} [CommGroup Q]

/-- Such a map factors through the product of the pivots. -/
theorem factor : ∀ {n : ℕ} (H : MHom F (n + 1) Q), ∃ k, H.k₀ ≤ k ∧
    ∀ X, F.mnr k X → H.ψ X = H.top (piv X)
  | 0, H => ⟨H.k₀, le_rfl, fun X _ ↦ by
      rw [piv_succ, show piv (sch X) = 1 from rfl, mul_one, top]
      congr 1
      conv_lhs => rw [← blk_eta X]
      rw [dg, mx_zero_ext (tl X) 1, Subsingleton.elim (rw' X) 0, Subsingleton.elim (cl X) 0]⟩
  | n + 1, H => by
    obtain ⟨k₁, -, ih⟩ := factor H.tail
    obtain ⟨k₂, hl⟩ := H.kill_low
    obtain ⟨k₃, hu⟩ := H.kill_upp
    obtain ⟨k₄, hs⟩ := H.conj (swp n) (swp n) swp_mul swp_mul
    refine ⟨H.k₀ + k₁ + k₂ + k₃ + k₄, by omega, fun X hX ↦ ?_⟩
    rw [piv_succ]
    rw [← blk_eta X] at hX ⊢
    have hS := hX.sch
    obtain ⟨ha, hr, hc, -⟩ := mnr_blk.1 hX
    have hL := hc.rs (F.sm_inv ha)
    have hU := hr.ls (F.sm_inv ha)
    have dn {m : ℕ} {Y : Mx m D} (h : F.mnr (H.k₀ + k₁ + k₂ + k₃ + k₄) Y) : F.mnr H.k₀ Y :=
      h.mono (by omega)
    have up {x : D} (h : F.nr (H.k₀ + k₁ + k₂ + k₃ + k₄ + 1) x) : F.nr (H.k₀ + 1) x :=
      F.nr_mono (by omega) h
    have hA : F.mnr H.k₀ (dg (hd X) (1 : Mx (n + 1) D)) := mnr_dg.2 ⟨up ha, mnr_one⟩
    have hB := mnr_dg.2 ⟨F.nr_one _, dn hS⟩
    have hL' := mnr_low.2 (hL.mono (j := H.k₀ + 1) (by omega))
    have hU' := mnr_upp.2 (hU.mono (j := H.k₀ + 1) (by omega))
    have hP := hs _ (mnr_dg.2 ⟨F.nr_one _, mnr_dg.2 ⟨F.nr_mono (j := k₄ + 1) (by omega) hS.piv,
      mnr_one⟩⟩)
    rw [swp_conj] at hP
    have hT := ih _ (hS.mono (by omega))
    conv_lhs => rw [ldu' (F.ne ha)]
    rw [H.mul (hL'.mul (hA.mul hB)) hU', H.mul hL' (hA.mul hB), H.mul hA hB,
      hl _ (hL.mono (by omega)), hu _ (hU.mono (by omega)), one_mul, mul_one,
      hd_blk, H.top_mul (up ha) (up hS.piv)]
    exact congrArg _ (hT.trans hP.symm)

end MHom

end
end KernelCore.DT
end
