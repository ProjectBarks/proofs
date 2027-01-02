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

public import HomologyGrowth.AcyclicityTheory.Spec

@[expose] public section

/-!
# The self-dual mean of a positive definite form

Throughout, `J` is a symmetric invertible matrix. A frame `M` is self-dual when
`J M⁻¹ J = M`, i.e. when `J` is an involution in the coordinates of `M`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace AcyclicityTheory.Iso

open Matrix ReductionTheory

noncomputable section

variable {n : ℕ}

theorem gr_mul (F G : Fr n) : gr (F.mul G) = G.Aᵀ * gr F * G.A := by
  simp only [gr, Fr.mul, transpose_mul, mul_assoc]

theorem cf_mul (F G : Fr n) (J : MR n) : cf (F.mul G) J = cf F (cf G J) := by
  simp only [cf, Fr.mul, transpose_mul, mul_assoc]

theorem cj_mul' (F G : Fr n) (a : MR n) : cj (F.mul G) a = cj F (cj G a) := by
  simp only [cj, Fr.mul, mul_assoc]

theorem cj_back (F : Fr n) (a : MR n) : cj F.inv (cj F a) = a := by
  change F.B * (F.A * a * F.B) * F.A = a
  rw [← mul_assoc, ← mul_assoc, F.BA, one_mul, mul_assoc, F.BA, mul_one]

theorem cj_comm (F : Fr n) {a b : MR n} : cj F a * cj F b = cj F b * cj F a ↔ a * b = b * a := by
  rw [← cj_mul, ← cj_mul]; exact ⟨cj_inj F, congrArg _⟩

/-- `gri F * gr G` in the coordinates of `F`. -/
theorem cj_rel (F : Fr n) (G : MR n) : cj F (gri F * G) = cf F G := by
  rw [cj, gri, cf, ← mul_assoc, ← mul_assoc, F.AB, one_mul]

theorem rel_eq (F : Fr n) (G : MR n) : gri F * (F.Aᵀ * G * F.A) = cj F.inv G := by
  apply cj_inj F; rw [cj_rel, back_cf]; exact (cj_back F.inv G).symm

theorem gri_mul (F G : Fr n) : gri (F.mul G) = G.B * gri F * G.Bᵀ := by
  simp only [gri, Fr.mul, transpose_mul, mul_assoc]

/-- Self-duality. -/
def SD (J : MR n) (M : Fr n) : Prop := cf M J * cf M J = 1

theorem sd_iff (J : MR n) (M : Fr n) : SD J M ↔ J * gri M * J = gr M := by
  have : cf M (J * gri M * J) = cf M J * cf M J := by simp only [cf, gri, mul_assoc]
  rw [SD, ← this, ← cf_gr M]; exact ⟨cf_inj M, congrArg _⟩



theorem SD.nsq {J : MR n} {M : Fr n} (hJ : Jᵀ = J) (h : SD J M) (x : VR n) :
    nsq (cf M J *ᵥ x) = nsq x :=
  nsq_orth (by rw [cf_t, hJ]; exact h) x

theorem SD.bnd {J : MR n} {M : Fr n} (hJ : Jᵀ = J) (h : SD J M) : Bnd 1 J M.q := fun x y => by
  rw [← bil_cf M, bil, one_mul]
  have := dot_sq_le (M.A *ᵥ x) (cf M J *ᵥ M.A *ᵥ y)
  rwa [h.nsq hJ] at this

theorem SD.d {J : MR n} {M : Fr n} (hJ : Jᵀ = J) (h : SD J M) (x : VR n) :
    M.d (J *ᵥ x) = M.q x := by
  rw [Fr.d, Fr.q, ← h.nsq hJ (M.A *ᵥ x), cf, mulVec_mulVec, mulVec_mulVec, mul_assoc, M.BA,
    mul_one]

/-! ### Duality of comparisons -/

theorem d_le_of_q_le {F G : Fr n} {c : ℝ} (hc : 0 ≤ c) (h : ∀ x, F.q x ≤ c * G.q x) (ξ : VR n) :
    G.d ξ ≤ c * F.d ξ := by
  set y := G.B *ᵥ (G.Bᵀ *ᵥ ξ)
  have hy : G.Aᵀ *ᵥ G.A *ᵥ y = ξ := by
    rw [G.A_B, mulVec_mulVec, ← transpose_mul, G.BA, transpose_one, one_mulVec]
  have h1 := F.dot_le ξ y
  have h2 := G.dot_dual y
  have h3 := G.d_dual y
  rw [hy] at h2 h3
  rw [h2] at h1
  rw [h3]
  have h4 := mul_le_mul_of_nonneg_left (h y) (F.d_nonneg ξ)
  rcases (G.q_nonneg y).eq_or_lt with h0 | h0
  · rw [← h0]; exact mul_nonneg hc (F.d_nonneg ξ)
  · nlinarith

/-! ### The mean -/

/-- `M` is the geometric mean of `F` and its `J`-dual. -/
def IsMean (J : MR n) (F M : Fr n) : Prop := gr M * gri F * gr M = J * gri F * J

theorem cf_sand (F : Fr n) (G H : MR n) : cf F (G * gri F * H) = cf F G * cf F H := by
  simp only [cf, gri, mul_assoc]

theorem isMean_iff (J : MR n) (F M : Fr n) :
    IsMean J F M ↔ cf F (gr M) * cf F (gr M) = cf F J * cf F J := by
  rw [IsMean, ← cf_sand, ← cf_sand]; exact ⟨congrArg _, cf_inj F⟩

theorem nsq_cf_sq (F : Fr n) (G : MR n) (x : VR n) :
    nsq (cf F G *ᵥ x) = F.d (G *ᵥ F.B *ᵥ x) := by
  rw [Fr.d, cf, mulVec_mulVec, mulVec_mulVec]

theorem pd_cf (F G : Fr n) : PD (cf F (gr G)) := by
  rw [cf, show F.Bᵀ * gr G * F.B = gr (G.mul F.inv) from (gr_mul G F.inv).symm]; exact pd_gr _

theorem cf_nonneg (F G : Fr n) (x : VR n) : 0 ≤ qf (cf F (gr G)) x := by
  rw [cf, qf_congr, qf_gr]; exact G.q_nonneg _

/-- Comparison of means. -/
theorem IsMean.le {J : MR n} (hJ : Jᵀ = J) {F F' M M' : Fr n} (h : IsMean J F M)
    (h' : IsMean J F' M') {c : ℝ} (hc : 0 < c) (h1 : ∀ x, F.q x ≤ c * F'.q x)
    (h2 : ∀ x, F'.q x ≤ c * F.q x) (x : VR n) : M'.q x ≤ c * M.q x := by
  have key : ∀ y, nsq (cf F (gr M') *ᵥ y) ≤ nsq ((c • cf F (gr M)) *ᵥ y) := fun y => by
    have e1 : nsq (cf F (gr M) *ᵥ y) = nsq (cf F J *ᵥ y) := by
      rw [← qf_gram, ← qf_gram, cf_t, cf_t, gr_t, hJ, (isMean_iff _ _ _).1 h]
    have e2 : nsq (cf F' (gr M') *ᵥ F'.A *ᵥ F.B *ᵥ y) = nsq (cf F' J *ᵥ F'.A *ᵥ F.B *ᵥ y) := by
      rw [← qf_gram, ← qf_gram, cf_t, cf_t, gr_t, hJ, (isMean_iff _ _ _).1 h']
    rw [nsq_cf_sq, nsq_cf_sq, F'.B_A] at e2
    rw [smul_mulVec, nsq_smul, e1, nsq_cf_sq, nsq_cf_sq]
    calc _ ≤ c * F'.d _ := d_le_of_q_le hc.le h2 _
      _ = c * F'.d (J *ᵥ F.B *ᵥ y) := by rw [e2]
      _ ≤ c * (c * F.d _) := by gcongr; exact d_le_of_q_le hc.le h1 _
      _ = _ := by ring
  have t1 : (cf F (gr M'))ᵀ = cf F (gr M') := by rw [cf_t, gr_t]
  have t2 : (c • cf F (gr M))ᵀ = c • cf F (gr M) := by rw [transpose_smul, cf_t, gr_t]
  have := lo_of_sq t1 t2 (cf_nonneg F M') ⟨t2, fun y hy => by
    rw [qf_smul]; exact mul_pos hc ((pd_cf F M).2 y hy)⟩ key (F.A *ᵥ x)
  rwa [qf_smul, qf_cf, qf_cf, qf_gr, qf_gr] at this

theorem IsMean.eq {J : MR n} (hJ : Jᵀ = J) {F M M' : Fr n} (h : IsMean J F M)
    (h' : IsMean J F M') (x : VR n) : M.q x = M'.q x := by
  have := h.le hJ h' one_pos (fun _ => by simp) (fun _ => by simp) x
  have := h'.le hJ h one_pos (fun _ => by simp) (fun _ => by simp) x
  linarith

/-- The mean is determined by the form of `F`. -/
theorem IsMean.congr {J : MR n} {F F' M : Fr n} (e : ∀ x, F.q x = F'.q x) (h : IsMean J F M) :
    IsMean J F' M := by rwa [IsMean, ← gri_eq (gr_eq e)]

/-! ### Square roots -/

/-- A positive square root of a positive definite matrix, with its inverse. -/
structure Sqrt (H : MR n) where
  R : MR n
  Ri : MR n
  F : Fr n
  RR : R * R = H
  RRi : R * Ri = 1
  t : Rᵀ = R
  fr : gr F = R
  comm : ∀ X, H * X = X * H → R * X = X * R

theorem nonempty_sqrt {H : MR n} (h : PD H) : Nonempty (Sqrt H) := by
  obtain ⟨E⟩ := nonempty_spec h.1
  have hl : ∀ i, 0 < E.l i := fun i => E.l_eig i ▸ h.2 _ (E.eig_ne i)
  refine ⟨⟨E.fn Real.sqrt, E.fn fun t => (√t)⁻¹, E.fr (fun i => √(E.l i)) fun i =>
    Real.sqrt_pos.2 (hl i), ?_, ?_, E.dg_t _, E.gr_fr _ _, fun X h => E.fn_comm h _⟩⟩
  · rw [E.fn_mul, E.fn_congr (g := id) fun i => Real.mul_self_sqrt (hl i).le, E.fn_id]
  · rw [E.fn_mul, E.fn_congr (g := fun _ => 1) fun i =>
      mul_inv_cancel₀ (Real.sqrt_pos.2 (hl i)).ne', E.fn_one]

theorem Sqrt.comm_i {H X : MR n} (S : Sqrt H) (h : H * X = X * H) : S.Ri * X = X * S.Ri :=
  (Commute.units_inv_left (u := ⟨S.R, S.Ri, S.RRi, mul_eq_one_comm.1 S.RRi⟩) (S.comm X h)).eq

theorem Sqrt.inv {H : MR n} (S : Sqrt H) : gri S.F = S.Ri := by
  have := gri_gr S.F
  rw [S.fr] at this
  rw [← mul_one (gri S.F), ← S.RRi, ← mul_assoc, this, one_mul]

/-- Existence of the mean. -/
theorem exists_mean {J Ji : MR n} (hJ : Jᵀ = J) (hJi : J * Ji = 1) (F : Fr n) :
    ∃ M : Fr n, IsMean J F M ∧ SD J M ∧
      ∀ a, (gri F * (J * gri F * J)) * a = a * (gri F * (J * gri F * J)) →
        (gri F * gr M) * a = a * (gri F * gr M) := by
  set K := cf F J with hK
  have hKt : Kᵀ = K := by rw [hK, cf_t, hJ]
  have hpd : PD (K * K) := ⟨by rw [transpose_mul, hKt], fun x hx => by
    have := qf_gram K x
    rw [hKt] at this
    rw [this]
    refine nsq_pos fun h0 => hx ?_
    have : (F.A * Ji * F.Aᵀ) * K = 1 := by
      rw [hK, cf]
      calc _ = F.A * Ji * ((F.Aᵀ * F.Bᵀ) * J * F.B) := by simp only [mul_assoc]
        _ = 1 := by
          rw [← transpose_mul, F.BA, transpose_one, one_mul, ← mul_assoc, mul_assoc F.A,
            mul_eq_one_comm.1 hJi, mul_one, F.AB]
    rw [← one_mulVec x, ← this, ← mulVec_mulVec, h0, mulVec_zero]⟩
  obtain ⟨S⟩ := nonempty_sqrt hpd
  have hc : K * K * K = K * (K * K) := mul_assoc _ _ _
  have e : gr (S.F.mul F) = F.Aᵀ * S.R * F.A := by rw [gr_mul, S.fr]
  refine ⟨S.F.mul F, ?_, ?_, fun a ha => ?_⟩
  · rw [isMean_iff, e, back_cf, S.RR]
  · rw [sd_iff, gri_mul, S.inv, e]
    apply cf_inj F
    rw [back_cf]
    have : cf F (J * (F.B * S.Ri * F.Bᵀ) * J) = K * S.Ri * K := by
      simp only [hK, cf, mul_assoc]
    have e3 : S.Ri * (S.R * S.R) = S.R := by rw [← mul_assoc, mul_eq_one_comm.1 S.RRi, one_mul]
    rw [S.RR] at e3
    rw [this, ← S.comm_i hc, mul_assoc, e3]
  · rw [e, rel_eq, ← cj_comm F]
    have : cj F (cj F.inv S.R) = S.R := cj_back F.inv S.R
    rw [this]
    apply S.comm
    rwa [← cj_comm F, cj_rel, cf_sand] at ha

/-- If `gri F * gr G` commutes with `a`, bounds for `a` pass from `F` to `G`. -/
theorem bound_transfer {F G : Fr n} {a : MR n} {C : ℝ} (hC : ∀ x, F.q (a *ᵥ x) ≤ C * F.q x)
    (h : (gri F * gr G) * a = a * (gri F * gr G)) (x : VR n) : G.q (a *ᵥ x) ≤ C * G.q x := by
  obtain ⟨S⟩ := nonempty_sqrt (pd_cf F G)
  rw [← cj_comm F, cj_rel] at h
  have e : ∀ y, G.q y = nsq (S.R *ᵥ F.A *ᵥ y) := fun y => by
    rw [← qf_gram, S.t, S.RR, qf_cf, qf_gr]
  have := hC (F.B *ᵥ S.R *ᵥ F.A *ᵥ x)
  rw [Fr.q, Fr.q, F.A_B] at this
  rw [e, e, ← cj_mv, mulVec_mulVec, S.comm _ h, ← mulVec_mulVec]
  simpa only [cj, mulVec_mulVec, mul_assoc] using this

end

end AcyclicityTheory.Iso
