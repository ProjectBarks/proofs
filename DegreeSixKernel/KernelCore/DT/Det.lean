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
public import DegreeSixKernel.KernelCore.DT.Blk
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # The controlled determinant -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false

namespace KernelCore.DT

open Matrix

noncomputable section
namespace Flt
variable {D : Type} [DivisionRing D] (F : Flt D) {n j k : ℕ}

def vsm (k : ℕ) (c : Fin n → D) : Prop := ∀ i, F.sm k (c i)
def msm (k : ℕ) (X : Mx n D) : Prop := ∀ i j, F.sm k (X i j)
/-- `X ≡ 1` modulo level `k + 1`. -/
def mnr (k : ℕ) (X : Mx n D) : Prop := F.msm (k + 1) (X - 1)

variable {F} {c r : Fin n → D} {X Y : Mx n D} {a : D}

theorem vsm.mono (h : F.vsm k c) (hjk : j ≤ k) : F.vsm j c := fun i ↦ F.mono hjk (h i)
theorem vsm_zero : F.vsm k (0 : Fin n → D) := fun _ ↦ F.zero k
theorem vsm.add {d : Fin n → D} (h : F.vsm k c) (h' : F.vsm k d) : F.vsm k (c + d) :=
  fun i ↦ F.add (h i) (h' i)
theorem vsm.neg (h : F.vsm k c) : F.vsm k (-c) := fun i ↦ F.neg (h i)
theorem vsm.ls (ha : F.sm 0 a) (h : F.vsm k r) : F.vsm k (DT.ls a r) := fun i ↦ F.mulL ha (h i)
theorem vsm.rs (h : F.vsm k c) (ha : F.sm 0 a) : F.vsm k (DT.rs c a) := fun i ↦ F.mulR (h i) ha
theorem vsm.rs' (h : F.vsm 0 c) (ha : F.sm k a) : F.vsm k (DT.rs c a) := fun i ↦ F.mulL (h i) ha
theorem vsm.dot (h : F.vsm k r) (h' : F.vsm 0 c) : F.sm k (r ⬝ᵥ c) :=
  F.sum _ fun i _ ↦ F.mulR (h i) (h' i)
theorem vsm.dot' (h : F.vsm 0 r) (h' : F.vsm k c) : F.sm k (r ⬝ᵥ c) :=
  F.sum _ fun i _ ↦ F.mulL (h i) (h' i)
theorem vsm.out (h : F.vsm k c) (h' : F.vsm 0 r) : F.msm k (DT.out c r) :=
  fun i j ↦ F.mulR (h i) (h' j)
theorem vsm.out' (h : F.vsm 0 c) (h' : F.vsm k r) : F.msm k (DT.out c r) :=
  fun i j ↦ F.mulL (h i) (h' j)
theorem vsm.cv {x : D} (hx : F.sm k x) (h : F.vsm k c) : F.vsm k (DT.cv x c) :=
  forall_cv.2 ⟨hx, h⟩

theorem msm.mono (h : F.msm k X) (hjk : j ≤ k) : F.msm j X := fun i j ↦ F.mono hjk (h i j)
theorem msm.add (h : F.msm k X) (h' : F.msm k Y) : F.msm k (X + Y) :=
  fun i j ↦ F.add (h i j) (h' i j)
theorem msm.sub (h : F.msm k X) (h' : F.msm k Y) : F.msm k (X - Y) :=
  fun i j ↦ F.sub (h i j) (h' i j)
theorem msm.mulL (h : F.msm 0 X) (h' : F.msm k Y) : F.msm k (X * Y) :=
  fun i j ↦ F.sum Finset.univ fun l _ ↦ F.mulL (h i l) (h' l j)
theorem msm.mulR (h : F.msm k X) (h' : F.msm 0 Y) : F.msm k (X * Y) :=
  fun i j ↦ F.sum Finset.univ fun l _ ↦ F.mulR (h i l) (h' l j)
theorem msm.mulVec (h : F.msm 0 X) (h' : F.vsm k c) : F.vsm k (X *ᵥ c) :=
  fun i ↦ F.sum Finset.univ fun l _ ↦ F.mulL (h i l) (h' l)
theorem msm.vecMul (h : F.vsm k r) (h' : F.msm 0 X) : F.vsm k (r ᵥ* X) :=
  fun i ↦ F.sum Finset.univ fun l _ ↦ F.mulR (h l) (h' l i)
theorem msm_one : F.msm 0 (1 : Mx n D) := fun i j ↦ by
  rw [Matrix.one_apply]; split_ifs
  exacts [F.one, F.zero 0]

theorem mnr_one : F.mnr k (1 : Mx n D) := fun i j ↦ by simpa using F.zero (k + 1)
theorem mnr.mono (h : F.mnr k X) (hjk : j ≤ k) : F.mnr j X := msm.mono h (by omega)
theorem mnr_add (h : F.msm (k + 1) X) : F.mnr k (1 + X) := by rwa [mnr, add_sub_cancel_left]
theorem mnr_sub (h : F.msm (k + 1) X) : F.mnr k (1 - X) := by
  rw [mnr, sub_sub_cancel_left]; exact fun i j ↦ F.neg (h i j)
theorem mnr.msm (h : F.mnr k X) : F.msm 0 X := by
  simpa using (msm.mono h (Nat.zero_le _)).add msm_one
theorem mnr.mul (h : F.mnr k X) (h' : F.mnr k Y) : F.mnr k (X * Y) := by
  have := (h.msm.mulL h').add h
  rwa [mul_sub, mul_one, sub_add_sub_cancel] at this

theorem mnr_blk {M : Mx n D} :
    F.mnr k (blk a r c M) ↔ F.nr (k + 1) a ∧ F.vsm (k + 1) r ∧ F.vsm (k + 1) c ∧ F.mnr k M := by
  rw [mnr, blk_one, blk_sub, sub_zero, sub_zero, msm, forall_blk (P := F.sm (k + 1))]; rfl

theorem mnr.sch {X : Mx (n + 1) D} (h : F.mnr k X) : F.mnr k (DT.sch X) := by
  rw [← blk_eta X] at h ⊢
  obtain ⟨ha, hr, hc, hM⟩ := mnr_blk.1 h
  rw [sch_blk, mnr, sub_right_comm]
  exact msm.sub hM ((hc.rs (F.sm_inv ha)).out (hr.mono (Nat.zero_le _)))

theorem mnr.hd {X : Mx (n + 1) D} (h : F.mnr k X) : F.nr (k + 1) (DT.hd X) := by
  have := h 0 0
  rwa [Matrix.sub_apply, Matrix.one_apply_eq] at this

theorem mnr.piv : ∀ {n : ℕ} {X : Mx n D}, F.mnr k X → F.nr (k + 1) (DT.piv X)
  | 0, _, _ => F.nr_one _
  | _ + 1, _, h => F.nr_mul h.hd h.sch.piv

end Flt

open Flt

theorem piv_one {D : Type} [DivisionRing D] : ∀ n : ℕ, piv (1 : Mx n D) = 1
  | 0 => rfl
  | n + 1 => by rw [blk_one, piv_succ]; simp [piv_one n]

namespace Hom
variable {D : Type} [DivisionRing D] {F : Flt D} {Q : Type} [CommGroup Q] (H : Hom F Q)

/-- The controlled determinant. -/
def det {n : ℕ} (X : Mx n D) : Q := H.φ (DT.piv X)

theorem det_succ {n k : ℕ} {X : Mx (n + 1) D} (hk : H.k₀ ≤ k) (h : F.mnr k X) :
    H.det X = H.φ (hd X) * H.det (sch X) :=
  H.mul (F.nr_mono (by omega) h.hd) (F.nr_mono (by omega) h.sch.piv)

theorem det_zero (X : Mx 0 D) : H.det X = 1 := H.one

/-- Rank one updates. -/
theorem det_out : ∀ n : ℕ, ∃ k, H.k₀ ≤ k ∧ ∀ c r : Fin n → D, F.vsm (k + 1) c →
    F.vsm (k + 1) r → H.det (1 + out c r) = H.φ (1 + r ⬝ᵥ c)
  | 0 => ⟨H.k₀, le_rfl, fun c r _ _ ↦ by simp [det_zero, H.one]⟩
  | n + 1 => by
    obtain ⟨k, hk, ih⟩ := det_out n
    refine ⟨k, hk, fun c r hc hr ↦ ?_⟩
    obtain ⟨x, c', rfl⟩ : ∃ x c', c = cv x c' := ⟨_, _, (cv_eta c).symm⟩
    obtain ⟨y, r', rfl⟩ : ∃ x c', r = cv x c' := ⟨_, _, (cv_eta r).symm⟩
    obtain ⟨hx, hc⟩ : F.sm (k + 1) x ∧ F.vsm (k + 1) c' := forall_cv.1 hc
    obtain ⟨hy, hr⟩ : F.sm (k + 1) y ∧ F.vsm (k + 1) r' := forall_cv.1 hr
    have up {x : D} (h : F.nr (k + 1) x) : F.nr (H.k₀ + 1) x := F.nr_mono (by omega) h
    have h1 := F.nr_add (F.mulR hx (F.mono (Nat.zero_le _) hy))
    have h2 := F.nr_add (F.mulR hy (F.mono (Nat.zero_le _) hx))
    have hr2 := hr.ls (F.sm_inv h2)
    have h3 := F.nr_add (hr2.dot (hc.mono (Nat.zero_le _)))
    have hm : F.mnr k (1 + out (cv x c') (cv y r')) :=
      mnr_add ((hc.cv hx).out ((hr.cv hy).mono (Nat.zero_le _)))
    have e : hd (1 + out (cv x c') (cv y r')) = 1 + x * y := by simp [hd]
    rw [H.det_succ hk hm, e, sch_out x y c' r' (F.ne h1) (F.ne h2), out_rs, ih _ _ hc hr2,
      H.comm (F.mono (by omega) hx) (F.mono (by omega) hy), ← H.mul (up h2) (up h3), ls_dot,
      dot_cv, mul_add, mul_one, mul_inv_cancel_left₀ (F.ne h2), add_assoc]

theorem det_mul_aux {n k₁ k₂ : ℕ} (hk : H.k₀ ≤ k₁)
    (ih : ∀ X Y : Mx n D, F.mnr k₁ X → F.mnr k₁ Y → H.det (X * Y) = H.det X * H.det Y)
    (ho : ∀ c r : Fin n → D, F.vsm (k₂ + 1) c → F.vsm (k₂ + 1) r →
      H.det (1 + out c r) = H.φ (1 + r ⬝ᵥ c))
    {a b : D} {r c s d : Fin n → D} {M P : Mx n D}
    (hX : F.mnr (k₁ + k₂) (blk a r c M)) (hY : F.mnr (k₁ + k₂) (blk b s d P)) :
    H.det (blk a r c M * blk b s d P) = H.det (blk a r c M) * H.det (blk b s d P) := by
  have up {x : D} (h : F.nr (k₁ + k₂ + 1) x) : F.nr (H.k₀ + 1) x := F.nr_mono (by omega) h
  have dn {Z : Mx n D} (h : F.mnr (k₁ + k₂) Z) : F.mnr k₁ Z := h.mono (by omega)
  rw [H.det_succ (by omega) (hX.mul hY), H.det_succ (by omega) hX, H.det_succ (by omega) hY]
  have hα := (hX.mul hY).hd
  rw [blk_mul, hd_blk] at hα
  obtain ⟨ha, hr, -, -⟩ := mnr_blk.1 hX
  obtain ⟨hb, -, hd', -⟩ := mnr_blk.1 hY
  rw [sch_mul (F.ne ha) (F.ne hb) r c s d M P (F.ne hα), blk_mul, hd_blk, hd_blk, hd_blk, out_rs]
  obtain ⟨α, hαe⟩ : ∃ α, a * b + r ⬝ᵥ d = α := ⟨_, rfl⟩
  rw [hαe] at hα ⊢
  have hr2 := hr.ls (F.sm_inv hα)
  have hZ : F.mnr (k₁ + k₂) (1 - out d (ls α⁻¹ r)) := mnr_sub (hd'.out (hr2.mono (Nat.zero_le _)))
  have h3 := F.nr_add (F.neg (hr2.dot (hd'.mono (Nat.zero_le _))))
  have e1 : (1 - out d (ls α⁻¹ r)) = 1 + out (-d) (ls α⁻¹ r) := by
    rw [sub_eq_add_neg]; congr 1; ext; simp
  have e2 : α * (1 + -(ls α⁻¹ r ⬝ᵥ d)) = a * b := by
    rw [ls_dot, mul_add, mul_one, mul_neg, mul_inv_cancel_left₀ (F.ne hα), ← hαe]; abel
  rw [ih _ _ (dn (hX.sch.mul hZ)) (dn hY.sch), ih _ _ (dn hX.sch) (dn hZ), e1,
    ho _ _ (hd'.neg.mono (by omega)) (hr2.mono (by omega)), dotProduct_neg, mul_comm (H.det (sch (blk a r c M))),
    ← mul_assoc, ← mul_assoc, ← H.mul (up hα) (up h3), e2, H.mul (up ha) (up hb)]
  ac_rfl

/-- Multiplicativity. -/
theorem det_mul : ∀ n : ℕ, ∃ k, H.k₀ ≤ k ∧ ∀ X Y : Mx n D, F.mnr k X → F.mnr k Y →
    H.det (X * Y) = H.det X * H.det Y
  | 0 => ⟨H.k₀, le_rfl, fun _ _ _ _ ↦ by simp [det_zero]⟩
  | n + 1 => by
    obtain ⟨k₁, hk, ih⟩ := det_mul n
    obtain ⟨k₂, -, ho⟩ := H.det_out n
    refine ⟨k₁ + k₂, by omega, fun X Y ↦ ?_⟩
    rw [← blk_eta X, ← blk_eta Y]
    exact H.det_mul_aux hk ih ho

end Hom

end
end KernelCore.DT
end
