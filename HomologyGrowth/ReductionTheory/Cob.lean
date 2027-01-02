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

public import HomologyGrowth.ReductionTheory.Good

@[expose] public section

/-!
# Coboundedness
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ReductionTheory

open Matrix

noncomputable section

variable {n a b : ℕ}

/-! ### Auxiliary facts -/

/-- A bounded integer. -/
def BI (R : ℝ) (q : ℚ) : Prop := IsI q ∧ (q : ℝ) ^ 2 ≤ R

theorem finite_BI (R : ℝ) : {q | BI R q}.Finite := by
  obtain ⟨M, hM⟩ := exists_nat_ge R
  refine ((Set.finite_Icc (-(M : ℤ)) M).image fun z : ℤ => (z : ℚ)).subset ?_
  rintro _ ⟨⟨z, rfl⟩, hz⟩
  refine ⟨z, ?_, rfl⟩
  have h1 : ((z ^ 2 : ℤ) : ℝ) ≤ ((M : ℤ) : ℝ) := by push_cast at hz ⊢; linarith
  have h2 : z ^ 2 ≤ M := by exact_mod_cast h1
  constructor <;> nlinarith

theorem finite_pi' {ι α : Type} [Finite ι] {S : Set α} (hS : S.Finite) :
    {f : ι → α | ∀ i, f i ∈ S}.Finite :=
  (Set.Finite.pi' fun _ => hS)

theorem finite_mat {S : Set ℚ} (hS : S.Finite) : {M : MQ n | ∀ i j, M i j ∈ S}.Finite :=
  finite_pi' (finite_pi' hS)

theorem IsI.one_le {q : ℚ} (h : IsI q) (h0 : q ≠ 0) : (1 : ℝ) ≤ (q : ℝ) ^ 2 := by
  obtain ⟨z, rfl⟩ := h
  have : z ≠ 0 := by rintro rfl; simp at h0
  have : 1 ≤ z ^ 2 := by have := Int.one_le_abs this; nlinarith [sq_abs z]
  exact_mod_cast this

/-- A common bound over a finite set. -/
theorem exists_common {α : Type} {S : Set α} (hS : S.Finite) (P : α → ℝ → Prop)
    (hmono : ∀ x c c', c ≤ c' → P x c → P x c') (h : ∀ x ∈ S, ∃ c, P x c) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ x ∈ S, P x c := by
  have := hS.to_subtype
  choose f hf using fun x : S => h x x.2
  obtain ⟨M, hM⟩ := Finite.exists_le f
  exact ⟨max 1 M, le_max_left _ _, fun x hx =>
    hmono x _ _ ((hM ⟨x, hx⟩).trans (le_max_right _ _)) (hf ⟨x, hx⟩)⟩

theorem gram_apply (M B : MQ n) (i j : Fin n) :
    (Bᵀ * M * B) i j = bil M (B *ᵥ Pi.single i 1) (B *ᵥ Pi.single j 1) := by
  rw [← bil_mul', bil_single']

theorem gram_mul (M g B : MQ n) : (g * B)ᵀ * M * (g * B) = Bᵀ * (gᵀ * M * g) * B := by
  simp only [transpose_mul, mul_assoc]

theorem gram_cancel (B : GQ n) {M M' : MQ n}
    (h : (gm B)ᵀ * M * gm B = (gm B)ᵀ * M' * gm B) : M = M' := by
  have e : ∀ M : MQ n, (gi B)ᵀ * ((gm B)ᵀ * M * gm B) * gi B = M := fun M => by
    rw [← gram_mul, gm_gi]; simp
  rw [← e M, h, e]

theorem qr_single (i : Fin n) : qr (Pi.single i 1 : VQ n) = Pi.single i 1 := by
  ext j; by_cases h : j = i <;> simp [h]

theorem qr_smul (c : ℚ) (x : VQ n) : qr (c • x) = (c : ℝ) • qr x := by ext i; simp

theorem col_apply (M : MQ n) (x : VQ n) (i : Fin n) :
    (Mᵀ *ᵥ x) i = (M *ᵥ Pi.single i 1) ⬝ᵥ x := by
  rw [col_eq]; rfl

/-- Upper bound for a form in terms of its values on the columns of `B`. -/
theorem q_le_of_cols (F : Fr n) (B : MR n) {R : ℝ}
    (h : ∀ j, F.q (B *ᵥ Pi.single j 1) ≤ R) (u : VR n) : F.q (B *ᵥ u) ≤ n * R * nsq u := by
  have e : ∀ i, ((F.A * B) *ᵥ u) i ^ 2 ≤ nsq u * ∑ j, (F.A * B) i j ^ 2 := fun i => by
    rw [mul_comm, ← nsq_eq]; exact dot_sq_le ((F.A * B) i) u
  rw [Fr.q, mulVec_mulVec, nsq_eq]
  refine (Finset.sum_le_sum fun i _ => e i).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm, mul_comm]
  gcongr
  · exact nsq_nonneg u
  · have := Finset.sum_le_card_nsmul Finset.univ (fun j => ∑ i, (F.A * B) i j ^ 2) R fun j _ => by
      have := h j
      rw [Fr.q, mulVec_mulVec, nsq_eq] at this
      simpa using this
    simpa using this

/-- Lower bound through a Gram matrix. -/
theorem le_q_of_cols (G : GQ n) : ∃ C : ℝ, 0 < C ∧ ∀ (F : Fr n) (J B : MR n) (K R : ℝ),
    0 ≤ K → 0 ≤ R → Bᵀ * J * B = mr (gm G) → Bnd K J F.q →
    (∀ j, F.q (B *ᵥ Pi.single j 1) ≤ R) → ∀ u, nsq u ≤ C * (n * (K * R)) * F.q (B *ᵥ u) := by
  obtain ⟨C, hC, h⟩ := Fr.exists_le (mr (gi G))
  refine ⟨C, hC, fun F J B K R hK hR hG hb hcol u => ?_⟩
  have e : mr (gi G) *ᵥ mr (gm G) *ᵥ u = u := by
    rw [mulVec_mulVec, ← mr_mul, gi_gm, mr_one, one_mulVec]
  have h' := h (mr (gm G) *ᵥ u)
  rw [e] at h'
  refine h'.trans ?_
  rw [mul_assoc, mul_assoc]
  gcongr
  refine nsq_le fun i => ?_

  have : (mr (gm G) *ᵥ u) i = bil J (B *ᵥ Pi.single i 1) (B *ᵥ u) := by
    rw [← bil_mul, hG, bil, single_dotProduct, one_mul]
  rw [this]
  refine (hb _ _).trans ?_
  have := F.q_nonneg (B *ᵥ u)
  have := hcol i
  gcongr


namespace Dat
variable (D : Dat n a b)

/-- The bilinear forms `J` and `J c_j`. -/
def fm : Option (Fin a) → MQ n
  | none => D.Jm
  | some j => D.Jm * D.c j

theorem bil_fm (j : Fin a) (x y : VQ n) : bil (D.fm (some j)) x y = bil D.Jm x (D.c j *ᵥ y) := by
  simp only [fm, bil, mulVec_mulVec]

/-- Admissible frames. -/
structure GoodF (K : ℝ) (F : Fr n) : Prop where
  bnd : ∀ o, Bnd K (mr (D.fm o)) F.q
  bndd : Bnd K (mr (gi D.J)) F.d
  w : ∀ l, F.q (qr (D.w l)) ≤ K

variable {D}

theorem Good.fm {L : Lat n} (h : D.Good L) (o : Option (Fin a)) {x y : VQ n} (hx : x ∈ L)
    (hy : y ∈ L) : IsI (bil (D.fm o) x y) := by
  cases o with
  | none => exact h.bilI hx hy
  | some j => rw [bil_fm]; exact h.bilI hx (h.stab j y hy)

theorem Ok.fm {g : MQ n} (h : D.Ok g) (o : Option (Fin a)) : gᵀ * D.fm o * g = D.fm o := by
  cases o with
  | none => exact h.isom
  | some j =>
    change gᵀ * (D.Jm * D.c j) * g = D.Jm * D.c j
    rw [mul_assoc, mul_assoc, ← h.comm, ← mul_assoc, ← mul_assoc, h.isom]

theorem Good.gap {K : ℝ} {L : Lat n} {F : Fr n} (hL : D.Good L) (hF : D.GoodF K F) {x : VQ n}
    (hx : x ∈ L) (h0 : x ≠ 0) : 1 ≤ K * F.q (qr x) * F.q (qr x) := by
  obtain ⟨j, hj⟩ := D.aniso x h0
  rw [← bil_fm] at hj
  have := hF.bnd (some j) (qr x) (qr x)
  rw [bil_mr] at this
  exact ((hL.fm _ hx hx).one_le hj).trans this

/-- The Gram matrix of a basis. -/
def gram (D : Dat n a b) (B : GQ n) : GQ n :=
  mkG ((gm B)ᵀ * D.Jm * gm B) (gi B * gi D.J * (gi B)ᵀ) (by
    calc (gm B)ᵀ * D.Jm * gm B * (gi B * gi D.J * (gi B)ᵀ)
        = (gm B)ᵀ * (D.Jm * ((gm B * gi B) * gi D.J)) * (gi B)ᵀ := by simp only [mul_assoc]
      _ = 1 := by rw [gm_gi, one_mul, gm_gi, mul_one, ← transpose_mul, gi_gm, transpose_one])

theorem gram_eq (B : GQ n) : gm (D.gram B) = (gm B)ᵀ * D.Jm * gm B := rfl

/-- If `x ∈ dual (B L0)` then `G (B⁻¹ x) ∈ L0`. -/
theorem gram_dual {B : GQ n} {x : VQ n} (hx : x ∈ dual D.Jm (im B L0)) :
    gm (D.gram B) *ᵥ gi B *ᵥ x ∈ L0 := by
  rw [gram_eq, mulVec_mulVec, mul_assoc, gm_gi, mul_one, ← mulVec_mulVec]
  exact (mem_dual_im D.symm B x).1 hx

theorem dual_gram {B : GQ n} {u : VQ n} (hu : u ∈ L0) :
    gm B *ᵥ gi (D.gram B) *ᵥ u ∈ dual D.Jm (im B L0) := by
  rw [mem_dual_im D.symm, mulVec_mulVec, mulVec_mulVec, ← gram_eq, mulVec_mulVec, gm_gi, one_mulVec]
  exact hu

theorem gram_int {L : Lat n} (hL : D.Good L) {B : GQ n} (hB : im B L0 ≤ L) (o : Option (Fin a))
    (i j : Fin n) : IsI (((gm B)ᵀ * D.fm o * gm B) i j) := by
  rw [gram_apply]
  exact hL.fm o (hB (mv_mem_im.2 (single_mem i))) (hB (mv_mem_im.2 (single_mem j)))

theorem abs_det_gram_le {L : Lat n} (hL : D.Good L) {P : GQ n} (hP : im P L0 = L) :
    |(gm (D.gram P)).det| ≤ |(D.m : ℚ)| ^ n := by
  subst hP
  obtain ⟨Z, hZ⟩ := exists_mz (M := gm (D.gram P)) (gram_int hL le_rfl none)
  obtain ⟨W, hW⟩ := exists_mz (M := (D.m : ℚ) • gi (D.gram P)) (isI_of_maps fun u hu => by
    have := hL.idx _ (dual_gram hu)
    rw [mem_im, mulVec_smul, gi_gm_v] at this
    rwa [smul_mulVec, Int.cast_smul_eq_zsmul])
  have e : (gm (D.gram P)).det * (mz W).det = (D.m : ℚ) ^ n := by
    rw [← det_mul, hW, Matrix.mul_smul, gm_gi, det_smul]; simp
  rw [← hZ, det_mz, det_mz] at e
  rw [← hZ, det_mz]
  have e' : Z.det * W.det = D.m ^ n := by exact_mod_cast e
  have : |Z.det| ≤ |D.m| ^ n := by
    rw [← abs_pow]
    exact Int.le_of_dvd (abs_pos.2 (pow_ne_zero _ D.m0)) ((abs_dvd_abs _ _).2 ⟨_, e'.symm⟩)
  exact_mod_cast this

variable (D)

/-- Short spanning sets in good lattices. -/
theorem exists_short {K : ℝ} (hK : 1 ≤ K) : ∃ R : ℝ, 0 < R ∧ ∀ L F, D.Good L → D.GoodF K F →
    ∃ B : GQ n, im B L0 ≤ L ∧ ∀ j, F.q (mr (gm B) *ᵥ Pi.single j 1) ≤ R := by
  have hK0 : 0 ≤ K := by linarith
  obtain ⟨R, hR, H⟩ := short_span n (ε := 1 / K)
    (C := n.factorial * (K + 1) ^ n * |(D.m : ℝ)| ^ n + 1) (by positivity)
  refine ⟨R, hR, fun L F hL hF => ?_⟩
  obtain ⟨P, hP⟩ := hL.basis
  have hdet : |(F.mul (fr P)).A.det| ≤ n.factorial * (K + 1) ^ n * |(D.m : ℝ)| ^ n + 1 := by
    have h1 := Fr.det_sq_le (F := F.mul (fr P)) (J := mr (gm (D.gram P)))
      (Ji := mr (gi (D.gram P))) (by rw [← mr_mul, gm_gi, mr_one]) hK0 fun x y => by
        rw [Fr.d_mul, Fr.d_mul]
        have e : bil (mr (gi (D.gram P))) x y =
            bil (mr (gi D.J)) ((fr P).Bᵀ *ᵥ x) ((fr P).Bᵀ *ᵥ y) := by
          rw [← bil_mul, transpose_transpose,
            show gi (D.gram P) = gi P * gi D.J * (gi P)ᵀ from rfl, mr_mul, mr_mul]; rfl
        rw [e]; exact hF.bndd _ _
    rw [det_mr] at h1
    have h2 : |((gm (D.gram P)).det : ℝ)| ≤ |(D.m : ℝ)| ^ n := by
      exact_mod_cast abs_det_gram_le hL hP
    have h3 : (F.mul (fr P)).A.det ^ 2 ≤ n.factorial * (K + 1) ^ n * |(D.m : ℝ)| ^ n :=
      h1.trans (by gcongr)
    rw [← sq_abs] at h3
    nlinarith [abs_nonneg (F.mul (fr P)).A.det]
  obtain ⟨Z, hZ, hZR⟩ := H _ (F.mul (fr P)).det_ne hdet fun z hz => by
    change _ ≤ (F.mul (fr P)).q _
    rw [Fr.q_mul, ← qr_zq]
    change _ ≤ F.q (mr (gm P) *ᵥ _)
    rw [← qr_mulVec]
    have := hL.gap hF (hP ▸ mv_mem_im.2 (zq_mem z)) fun e => hz (by
      have e' : zq z = 0 := by rw [← gi_gm_v P (zq z), e, mulVec_zero]
      ext i; simpa using congrFun e' i)
    have := F.q_nonneg (qr (gm P *ᵥ zq z))
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hZ' : (mz Z).det ≠ 0 := by rw [det_mz]; exact_mod_cast hZ
  refine ⟨P * ofDet (mz Z) hZ', ?_, fun j => ?_⟩
  · rw [im_mul, ← hP]
    refine im_le fun x hx => ?_
    rw [← gm_gi_v (ofDet (mz Z) hZ') x]
    exact maps_of_isI (M := mz Z) (fun i j => isI_int _) hx
  · have e : zr (fun i => Z i j) = mr (mz Z) *ᵥ Pi.single j 1 := by ext i; simp [zr]
    rw [gm_mul, gm_ofDet, mr_mul, ← mulVec_mulVec, ← e]
    exact (Fr.q_mul F (fr P) _).symm.trans_le (hZR j)


end Dat

end

end ReductionTheory
