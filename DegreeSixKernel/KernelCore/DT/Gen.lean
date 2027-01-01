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
public import DegreeSixKernel.KernelCore.DT.Det
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Generation by rank one updates and invariance under conjugation -/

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
variable {D : Type} [Ring D] {n : ℕ}

/-- `diag(a, M)`. -/
def dg (a : D) (M : Mx n D) : Mx (n + 1) D := blk a 0 0 M
def low (c : Fin n → D) : Mx (n + 1) D := blk 1 0 c 1
def upp (r : Fin n → D) : Mx (n + 1) D := blk 1 r 0 1

@[simp] theorem dg_mul (a b : D) (M P : Mx n D) : dg a M * dg b P = dg (a * b) (M * P) := by
  simp [dg, blk_mul]
@[simp] theorem dg_one : dg (1 : D) (1 : Mx n D) = 1 := blk_one.symm
@[simp] theorem low_mul (c d : Fin n → D) : low c * low d = low (c + d) := by
  simp [low, blk_mul]
@[simp] theorem upp_mul (c d : Fin n → D) : upp c * upp d = upp (d + c) := by
  simp [upp, blk_mul]
theorem low_zero : low (0 : Fin n → D) = 1 := blk_one.symm
theorem upp_zero : upp (0 : Fin n → D) = 1 := blk_one.symm

theorem low_eq (c : Fin n → D) : low c = 1 + out (cv 0 c) (cv 1 0) := by
  rw [blk_one, out_cv, blk_add]; simp [low]
theorem upp_eq (r : Fin n → D) : upp r = 1 + out (cv 1 0) (cv 0 r) := by
  rw [blk_one, out_cv, blk_add]; simp [upp]
theorem dg_eq (a : D) : dg (1 + a) (1 : Mx n D) = 1 + out (cv 1 0) (cv a 0) := by
  rw [blk_one, out_cv, blk_add]; simp [dg]
theorem dg_out (c r : Fin n → D) : dg 1 (1 + out c r) = 1 + out (cv 0 c) (cv 0 r) := by
  rw [blk_one, out_cv, blk_add]; simp [dg]

end

theorem ldu' {D : Type} [DivisionRing D] {n : ℕ} {a : D} (ha : a ≠ 0) (r c : Fin n → D)
    (M : Mx n D) : blk a r c M = low (rs c a⁻¹) * (dg a 1 * dg 1 (sch (blk a r c M))) *
      upp (ls a⁻¹ r) := by
  rw [dg_mul, one_mul, mul_one]; exact ldu ha r c M

namespace Flt
variable {D : Type} [DivisionRing D] {F : Flt D}

theorem mnr_dg {n k : ℕ} {a : D} {M : Mx n D} : F.mnr k (dg a M) ↔ F.nr (k + 1) a ∧ F.mnr k M := by
  simp [dg, mnr_blk, vsm_zero]
theorem mnr_low {n k : ℕ} {c : Fin n → D} : F.mnr k (low c) ↔ F.vsm (k + 1) c := by
  simp [low, mnr_blk, vsm_zero, F.nr_one, mnr_one]
theorem mnr_upp {n k : ℕ} {c : Fin n → D} : F.mnr k (upp c) ↔ F.vsm (k + 1) c := by
  simp [upp, mnr_blk, vsm_zero, F.nr_one, mnr_one]

/-- A rank one update with one integral and one small factor. -/
def Rk1 (F : Flt D) {n : ℕ} (k : ℕ) (c r : Fin n → D) : Prop :=
  (F.vsm 0 c ∧ F.vsm (k + 1) r) ∨ (F.vsm (k + 1) c ∧ F.vsm 0 r)

theorem Rk1.mnr {n k : ℕ} {c r : Fin n → D} (h : F.Rk1 k c r) : F.mnr k (1 + out c r) :=
  h.elim (fun h ↦ mnr_add (h.1.out' h.2)) fun h ↦ mnr_add (h.1.out h.2)

theorem Rk1.cv {n k : ℕ} {c r : Fin n → D} (h : F.Rk1 k c r) :
    F.Rk1 k (DT.cv 0 c) (DT.cv 0 r) :=
  h.imp (fun h ↦ ⟨h.1.cv (F.zero _), h.2.cv (F.zero _)⟩)
    fun h ↦ ⟨h.1.cv (F.zero _), h.2.cv (F.zero _)⟩

variable (F) in
/-- Matrices near `1` are products of rank one updates. -/
theorem gen (n k : ℕ) : ∃ k', ∀ P : Mx n D → Prop, P 1 →
    (∀ X Y, F.mnr k X → F.mnr k Y → P X → P Y → P (X * Y)) →
    (∀ c r, F.Rk1 k c r → P (1 + out c r)) → ∀ X, F.mnr k' X → P X := by
  induction n with
  | zero => exact ⟨0, fun P h1 _ _ X _ ↦ by rwa [mx_zero_ext X 1]⟩
  | succ n ih =>
    obtain ⟨k', ih⟩ := ih
    refine ⟨k + k', fun P h1 hm hr X hX ↦ ?_⟩
    rw [← blk_eta X] at hX ⊢
    have hS := hX.sch
    obtain ⟨ha, hr', hc, -⟩ := mnr_blk.1 hX
    have le : k + 1 ≤ k + k' + 1 := by omega
    have hL := hc.rs (F.sm_inv ha)
    have hU := hr'.ls (F.sm_inv ha)
    have hA : F.mnr k (dg (hd X) (1 : Mx n D)) := mnr_dg.2 ⟨F.nr_mono le ha, mnr_one⟩
    have hB : F.mnr k (dg 1 (sch (blk (hd X) (rw' X) (cl X) (tl X)))) :=
      mnr_dg.2 ⟨F.nr_one _, hS.mono (by omega)⟩
    have pL : P (low (rs (cl X) (hd X)⁻¹)) := by
      rw [low_eq]; exact hr _ _ (Or.inr ⟨(hL.mono le).cv (F.zero _), vsm_zero.cv F.one⟩)
    have pU : P (upp (ls (hd X)⁻¹ (rw' X))) := by
      rw [upp_eq]; exact hr _ _ (Or.inl ⟨vsm_zero.cv F.one, (hU.mono le).cv (F.zero _)⟩)
    have pA : P (dg (hd X) 1) := by
      rw [← add_sub_cancel 1 (hd X), dg_eq]
      exact hr _ _ (Or.inl ⟨vsm_zero.cv F.one, vsm_zero.cv (F.mono le ha)⟩)
    have pB : P (dg 1 (sch (blk (hd X) (rw' X) (cl X) (tl X)))) :=
      ih (fun M ↦ P (dg 1 M)) (by simpa using h1)
        (fun M N hM hN p q ↦ by
          simpa using hm _ _ (mnr_dg.2 ⟨F.nr_one _, hM⟩) (mnr_dg.2 ⟨F.nr_one _, hN⟩) p q)
        (fun c r h ↦ by rw [dg_out]; exact hr _ _ h.cv) _ (hS.mono (by omega))
    rw [ldu' (F.ne ha)]
    exact hm _ _ ((mnr_low.2 (hL.mono le)).mul (hA.mul hB)) (mnr_upp.2 (hU.mono le))
      (hm _ _ (mnr_low.2 (hL.mono le)) (hA.mul hB) pL (hm _ _ hA hB pA pB)) pU

/-- Every matrix is bounded. -/
theorem exists_mbd {n : ℕ} (X : Mx n D) : ∃ b, ∀ k (Y : Mx n D), F.msm (k + b) Y →
    F.msm k (X * Y) ∧ F.msm k (Y * X) := by
  obtain ⟨b, hb⟩ := F.exists_bd_all fun p : Fin n × Fin n ↦ X p.1 p.2
  exact ⟨b, fun k Y h ↦ ⟨fun i j ↦ F.sum Finset.univ fun l _ ↦ F.bdL (hb (i, l)) (h l j),
    fun i j ↦ F.sum Finset.univ fun l _ ↦ F.bdR (hb (l, j)) (h i l)⟩⟩

theorem exists_mnr_conj {n : ℕ} {g g' : Mx n D} (hg : g * g' = 1) (k : ℕ) :
    ∃ k', ∀ X, F.mnr k' X → F.mnr k (g * X * g') := by
  obtain ⟨b, hb⟩ := exists_mbd (F := F) g
  obtain ⟨b', hb'⟩ := exists_mbd (F := F) g'
  refine ⟨k + b' + b, fun X hX ↦ ?_⟩
  have := (hb' (k + 1) _ (hb (k + 1 + b') _ (msm.mono hX (by omega))).1).2
  rwa [mul_sub, sub_mul, mul_one, hg] at this

end Flt

namespace Hom
variable {D : Type} [DivisionRing D] {F : Flt D} {Q : Type} [CommGroup Q] (H : Hom F Q)

theorem out_scale {n : ℕ} (b : ℕ) (c r : Fin n → D) :
    out (ls (F.π ^ b) c) (ls (F.π ^ b)⁻¹ r) = out c r := by
  ext i j; exact F.rescale b _ _
theorem out_scale' {n : ℕ} (b : ℕ) (c r : Fin n → D) :
    out (ls (F.π ^ b)⁻¹ c) (ls (F.π ^ b) r) = out c r := by
  ext i j; exact F.rescale' b _ _
theorem dot_scale {n : ℕ} (b : ℕ) (c r : Fin n → D) :
    ls (F.π ^ b)⁻¹ r ⬝ᵥ ls (F.π ^ b) c = r ⬝ᵥ c :=
  Finset.sum_congr rfl fun i _ ↦ F.rescale' b _ _
theorem dot_scale' {n : ℕ} (b : ℕ) (c r : Fin n → D) :
    ls (F.π ^ b) r ⬝ᵥ ls (F.π ^ b)⁻¹ c = r ⬝ᵥ c :=
  Finset.sum_congr rfl fun i _ ↦ F.rescale b _ _

/-- Rank one updates with one bounded factor. -/
theorem det_out_bd (n b : ℕ) : ∃ k, ∀ c r : Fin n → D,
    ((∀ i, F.sm 0 (F.π ^ b * c i)) ∧ F.vsm (k + 1) r) ∨
      (F.vsm (k + 1) c ∧ ∀ i, F.sm 0 (F.π ^ b * r i)) →
    H.det (1 + out c r) = H.φ (1 + r ⬝ᵥ c) := by
  obtain ⟨k, -, ho⟩ := H.det_out n
  refine ⟨k + (k + 1 + b), fun c r h ↦ ?_⟩
  rcases h with ⟨hc, hr⟩ | ⟨hc, hr⟩
  · rw [← out_scale (F := F) (k + 1 + b) c r, ← dot_scale (F := F) (k + 1 + b) c r]
    exact ho _ _ (fun i ↦ F.sm_scale (hc i)) fun i ↦ F.sm_rescale (F.mono (by omega) (hr i))
  · rw [← out_scale' (F := F) (k + 1 + b) c r, ← dot_scale' (F := F) (k + 1 + b) c r]
    exact ho _ _ (fun i ↦ F.sm_rescale (F.mono (by omega) (hc i))) fun i ↦ F.sm_scale (hr i)

/-- Invariance under conjugation by a fixed invertible matrix. -/
theorem det_conj {n : ℕ} {g g' : Mx n D} (hg : g * g' = 1) (hg' : g' * g = 1) :
    ∃ k, ∀ X, F.mnr k X → H.det (g * X * g') = H.det X := by
  obtain ⟨k₁, -, hm⟩ := H.det_mul n
  obtain ⟨k₂, hc⟩ := exists_mnr_conj (F := F) hg k₁
  obtain ⟨b, hb⟩ := F.exists_bd_all fun p : Fin n × Fin n ↦ g p.1 p.2
  obtain ⟨b', hb'⟩ := F.exists_bd_all fun p : Fin n × Fin n ↦ g' p.1 p.2
  obtain ⟨k₃, ho⟩ := H.det_out_bd n (b + b')
  have hgc (c : Fin n → D) (h : F.vsm 0 c) (i : Fin n) : F.sm 0 (F.π ^ (b + b') * (g *ᵥ c) i) := by
    rw [mulVec, dotProduct, Finset.mul_sum]
    exact F.sum _ fun l _ ↦ by
      rw [← mul_assoc]; exact F.mulR (F.bd_mono (hb (i, l)) (by omega)) (h l)
  have hgr (r : Fin n → D) (h : F.vsm 0 r) (i : Fin n) :
      F.sm 0 (F.π ^ (b + b') * (r ᵥ* g') i) := by
    rw [vecMul, dotProduct, Finset.mul_sum]
    exact F.sum _ fun l _ ↦ by
      rw [← mul_assoc, ((F.π_comm _).pow_left _).eq, mul_assoc]
      exact F.mulL (h l) (F.bd_mono (hb' (l, i)) (by omega))
  have hgc' (c : Fin n → D) (h : F.vsm (k₃ + b + b' + 1) c) : F.vsm (k₃ + 1) (g *ᵥ c) :=
    fun i ↦ F.sum Finset.univ fun l _ ↦ F.bdL (k := k₃ + 1) (hb (i, l)) (F.mono (by omega) (h l))
  have hgr' (r : Fin n → D) (h : F.vsm (k₃ + b + b' + 1) r) : F.vsm (k₃ + 1) (r ᵥ* g') :=
    fun i ↦ F.sum Finset.univ fun l _ ↦ F.bdR (k := k₃ + 1) (hb' (l, i)) (F.mono (by omega) (h l))
  obtain ⟨k, hk⟩ := F.gen n (k₁ + k₂ + (k₃ + b + b'))
  refine ⟨k, hk (fun X ↦ H.det (g * X * g') = H.det X) (by rw [mul_one, hg]) ?_ ?_⟩
  · intro X Y hX hY p q
    have e : g * (X * Y) * g' = g * X * g' * (g * Y * g') := by
      simp only [mul_assoc]; rw [← mul_assoc g' g, hg', one_mul]
    rw [e, hm _ _ (hc _ (hX.mono (by omega))) (hc _ (hY.mono (by omega))),
      hm _ _ (hX.mono (by omega)) (hY.mono (by omega)), p, q]
  · intro c r h
    have e : g * (1 + out c r) * g' = 1 + out (g *ᵥ c) (r ᵥ* g') := by
      rw [mul_add, add_mul, mul_one, hg, mul_out, out_mul]
    have e' : r ᵥ* g' ⬝ᵥ g *ᵥ c = r ⬝ᵥ c := by
      rw [← dotProduct_mulVec, mulVec_mulVec, hg', one_mulVec]
    have z {v : Fin n → D} (h : F.vsm 0 v) (i : Fin n) : F.sm 0 (F.π ^ (b + b') * v i) :=
      F.bd_mono (b := 0) (by simpa using h i) (Nat.zero_le _)
    rw [e]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [ho _ _ (Or.inl ⟨hgc c h1, hgr' r (h2.mono (by omega))⟩), e',
        ho _ _ (Or.inl ⟨z h1, h2.mono (by omega)⟩)]
    · rw [ho _ _ (Or.inr ⟨hgc' c (h1.mono (by omega)), hgr r h2⟩), e',
        ho _ _ (Or.inr ⟨h1.mono (by omega), z h2⟩)]

end Hom

end
end KernelCore.DT
end
