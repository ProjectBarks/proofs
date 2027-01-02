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

public import ThinPart.GapTheory.QFrame

@[expose] public section

set_option linter.all false

/-!
# The frame attached to a point and the integrality and size of its gauge
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.openClassical false

namespace GapTheory

open Matrix Finset ThinPart OrbitGeom Shared Real
open LieArith (repLat mem_repLat intLat_repLat cju)
open GapTheory.QF GapTheory.QF.Algebra
open scoped Classical

noncomputable section

/-! ### The frame of a model built from a pair -/

section Gen

variable {F : Type} [Field F] [CharZero F] {D : ℕ} {c : Bracket D F}

theorem bas_one {a b : F} : (bas 1 : Q F a b) = qI := by ext <;> simp [bas, ofCoord, qI]
theorem bas_two {a b : F} : (bas 2 : Q F a b) = qJ := by ext <;> simp [bas, ofCoord, qJ]
theorem bas_three {a b : F} : (bas 3 : Q F a b) = qK := by ext <;> simp [bas, ofCoord, qK]

theorem Tri.mod_fr (h : Tri c) (x y : Vec D F) (hxy : killing c x y = 0)
    (hx : killing c x x ≠ 0) (hy : killing c y y ≠ 0) :
    (h.mod x y hxy hx hy).fr 1 = x ∧ (h.mod x y hxy hx hy).fr 2 = y ∧
      (h.mod x y hxy hx hy).fr 3 = (1 / 2 : F) • br c x y := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [QMod.fr]
  · rw [bas_one]; change (1 : F) • x + (0 : F) • y + (0 : F) • _ = x; simp
  · rw [bas_two]; change (0 : F) • x + (1 : F) • y + (0 : F) • _ = y; simp
  · rw [bas_three]; change (0 : F) • x + (0 : F) • y + (1 : F) • ((1 / 2 : F) • br c x y) = _
    simp

namespace QMod

variable (B : QMod c)

theorem kil_fr1 : killing c (B.fr 1) (B.fr 1) = 8 * B.a := by
  have := B.kil_fr 0
  rw [show (Fin.succ 0 : Fin 4) = 1 from rfl] at this
  rw [this]; simp [GapTheory.QF.Algebra.gram]; ring
theorem kil_fr2 : killing c (B.fr 2) (B.fr 2) = 8 * B.b := by
  have := B.kil_fr 1
  rw [show (Fin.succ 1 : Fin 4) = 2 from rfl] at this
  rw [this]; simp [GapTheory.QF.Algebra.gram]; ring
theorem kil_fr3 : killing c (B.fr 3) (B.fr 3) = -(8 * B.a * B.b) := by
  have := B.kil_fr 2
  rw [show (Fin.succ 2 : Fin 4) = 3 from rfl] at this
  rw [this]; simp [GapTheory.QF.Algebra.gram]; ring

theorem gau_zero (M : Mat D F) : B.gau M 0 = M.trace + 1 := rfl

theorem gau_ne (M : Mat D F) {i : Fin 4} (hi : i ≠ 0) :
    B.gau M i = (M * (ad c (B.fr i) * ad c (B.fr i))).trace / 2 -
      killing c (B.fr i) (B.fr i) * (M.trace + 1) / 8 := ite_eq_right hi

/-- The gauge values scaled by `8ab`, written through the pairings `κ(f, M f)`. -/
theorem gau_scaled (h : Tri c) (M : Mat D F) :
    let q := fun i => killing c (B.fr i) (M *ᵥ B.fr i)
    let t := B.b * q 1 + B.a * q 2 - q 3
    (8 * B.a * B.b) * B.gau M 0 = t + 8 * B.a * B.b ∧
    (8 * B.a * B.b) * B.gau M 1 = B.a * (t - 8 * B.a * B.b) - 2 * B.a * B.b * q 1 ∧
    (8 * B.a * B.b) * B.gau M 2 = B.b * (t - 8 * B.a * B.b) - 2 * B.a * B.b * q 2 ∧
    (8 * B.a * B.b) * B.gau M 3 = -(B.a * B.b) * (t - 8 * B.a * B.b) - 2 * B.a * B.b * q 3 := by
  have ha := B.ha; have hb := B.hb
  have g1 := B.gau_succ h M 0
  have g2 := B.gau_succ h M 1
  have g3 := B.gau_succ h M 2
  have ht := B.trace_eq M
  simp only [Fin.sum_univ_three, show (Fin.succ 0 : Fin 4) = 1 from rfl,
    show (Fin.succ 1 : Fin 4) = 2 from rfl, show (Fin.succ 2 : Fin 4) = 3 from rfl,
    kil_fr1, kil_fr2, kil_fr3] at g1 g2 g3 ht
  simp only [gau_zero, g1, g2, g3, ht]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

end QMod

end Gen

/-! ### The frame at a point -/

variable {A : Amb} {P : Arith A}

/-- A quaternion model whose gauge is controlled at the point `x` by the profile `β`. -/
structure QFrame (r : Rat P) (x : A.G) (β : (P.k →+* ℂ) → ℝ) where
  B : QMod P.ck
  tri : Tri P.ck
  ia : IsIntegral ℤ B.a
  ib : IsIntegral ℤ B.b
  ba : ∀ σ, ‖σ B.a‖ ≤ exp (β σ)
  bb : ∀ σ, ‖σ B.b‖ ≤ exp (β σ)
  gau_le : ∀ M g, P.Realizes M g → displ g x ≤ 4 → ∀ i σ, ‖σ (B.gau M i)‖ ≤ exp (β σ)
  gau_int : ∀ (u : (Mat P.D P.k)ˣ) g, IsNormz r u g → ∀ i,
    IsIntegral ℤ ((8 * B.a * B.b) * B.gau u i)

variable {r : Rat P} {x : A.G}

theorem SmW.br {L L' m m' : ℝ} (hc : IsSemisimple P.ck) {u v : Vec P.D P.k}
    (hu : SmW r x L m (ad P.ck u)) (hv : SmW r x L' m' (ad P.ck v)) :
    SmW r x (L + L') (m * m' + m' * m) (ad P.ck (br P.ck u v)) := by
  rw [ad_br hc]; exact (hu.mul hv).sub ((hv.mul hu).mono (by linarith) le_rfl)

theorem SmW.kil_le (Q : Compl P.pr) {L m : ℝ} {u : Vec P.D P.k}
    (hu : SmW r x L m (ad P.ck u)) (σ : P.k →+* ℂ) :
    ‖σ (killing P.ck u u)‖ ≤ m * m * exp (trProf P.pr (0 + (L + L)) σ) := by
  have := (hu.mul hu).tr_le Q (realizes_rat r 1) (S := 0) (by simp [displ_one]) σ
  rwa [map_one, one_mul] at this

theorem SmW.kil_int {L m : ℝ} {u : Vec P.D P.k} (hu : SmW r x L m (ad P.ck u)) :
    IsIntegral ℤ (killing P.ck u u) := intLat_repLat r.σ r.integral _ hu.mem _ hu.mem

theorem SmW.nsmul {L m : ℝ} {u : Vec P.D P.k} (hu : SmW r x L m (ad P.ck u)) (n : ℕ) :
    SmW r x L (n * m) (ad P.ck ((n : P.k) • u)) := by
  simpa [ad_smul] using hu.smul n

/-- The candidate attached to a pair of group elements. -/
def cand (r : Rat P) (γ δ : P.Γ) : Vec P.D P.k := (2 : P.k) • xi P.ck (r.σ γ + r.σ δ)

theorem smW_xi (h : Tri P.ck) {R : ℝ} {γ : P.Γ} (hγ : displ (γ : A.G) x ≤ R) :
    SmW r x R 2 (ad P.ck ((2 : P.k) • xi P.ck (r.σ γ))) := by
  rw [h.ad_xi (N := r.σ γ⁻¹) fun u v => by
    rw [← killing_rep (r.aut γ) u, mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one,
      one_mulVec]]
  have := (SmW.of (r := r) γ hγ).sub (SmW.of γ⁻¹ (by simpa [displ_inv] using hγ))
  norm_num at this; exact this

theorem smW_cand (h : Tri P.ck) {R : ℝ} {γ δ : P.Γ} (hγ : displ (γ : A.G) x ≤ R)
    (hδ : displ (δ : A.G) x ≤ R) : SmW r x R 4 (ad P.ck (cand r γ δ)) := by
  rw [cand, xi_add, smul_add, ad_add]
  have := (smW_xi (r := r) h hγ).add (smW_xi h hδ)
  norm_num at this; exact this

theorem exists_cands (h : Tri P.ck) {S : Set P.Γ} {R : ℝ} (hR : 0 ≤ R)
    (hS : ∀ γ ∈ S, displ (γ : A.G) x ≤ R) (hsp : Submodule.span P.k (r.σ '' S) = ⊤) :
    ∃ u v : Vec P.D P.k, SmW r x R 4 (ad P.ck u) ∧ SmW r x R 4 (ad P.ck v) ∧
      killing P.ck u u ≠ 0 ∧ killing P.ck (br P.ck u v) (br P.ck u v) ≠ 0 := by
  have one : displ ((1 : P.Γ) : A.G) x ≤ R := by simpa [displ_one] using hR
  have pick : ∀ M ∈ insert 0 (r.σ '' S), ∃ γ : P.Γ, displ (γ : A.G) x ≤ R ∧
      xi P.ck (r.σ γ) = xi P.ck M := by
    rintro _ (rfl | ⟨γ, hγ, rfl⟩)
    · refine ⟨1, one, ?_⟩
      have := h.ad_xi (M := 1) (N := 1) fun _ _ => by simp
      rw [sub_self] at this
      have h1 : xi P.ck 1 = 0 := (smul_eq_zero.1 (ad_injective h.ss (this.trans (ad_zero _).symm))).resolve_left two_ne_zero
      rw [map_one, h1]; simp [xi, br_zero_left]
    · exact ⟨γ, hS γ hγ, rfl⟩
  obtain ⟨s₁, h₁, s₂, h₂, t₁, h₃, t₂, h₄, hu, hv⟩ := h.exists_pair P.simple.1 hsp
  obtain ⟨γ₁, g₁, e₁⟩ := pick _ h₁
  obtain ⟨γ₂, g₂, e₂⟩ := pick _ h₂
  obtain ⟨γ₃, g₃, e₃⟩ := pick _ h₃
  obtain ⟨γ₄, g₄, e₄⟩ := pick _ h₄
  rw [xi_add] at hu hv
  rw [xi_add] at hv
  refine ⟨_, _, smW_cand h g₁ g₂, smW_cand h g₃ g₄, ?_, ?_⟩
  · simp only [cand, xi_add, e₁, e₂, kil_smul_l, kil_smul_r]; simp [hu]
  · simp only [cand, xi_add, e₁, e₂, e₃, e₄, br_smul_left, br_smul_right, kil_smul_l,
      kil_smul_r]; simp [hv]

/-! ### Numerical bounds -/

/-- The profile of the gauge bounds. -/
def fprof (P : Arith A) (R : ℝ) (σ : P.k →+* ℂ) : ℝ := 3 * trProf P.pr (4 + 6 * R) σ + 100

theorem trProf_mono {R S : ℝ} (h : R ≤ S) (σ : P.k →+* ℂ) :
    trProf P.pr R σ ≤ trProf P.pr S σ := by
  unfold trProf; split_ifs <;> linarith

theorem SmW.tr_le' (Q : Compl P.pr) {L m R : ℝ} {Z : Mat P.D P.k} (h : SmW r x L m Z)
    (hL : L ≤ 6 * R) {M : Mat P.D P.k} {g : A.G} (hM : P.Realizes M g) (hS : displ g x ≤ 4)
    (σ : P.k →+* ℂ) : ‖σ (M * Z).trace‖ ≤ m * exp (trProf P.pr (4 + 6 * R) σ) := by
  have h' := h.mono hL le_rfl
  exact h'.tr_le Q hM hS σ

theorem SmW.tr_le0 (Q : Compl P.pr) {L m R : ℝ} {Z : Mat P.D P.k} (h : SmW r x L m Z)
    (hL : L ≤ 6 * R) (σ : P.k →+* ℂ) : ‖σ Z.trace‖ ≤ m * exp (trProf P.pr (4 + 6 * R) σ) := by
  have := h.tr_le' Q hL (realizes_rat r 1) (by simp [displ_one]) σ
  rwa [map_one, one_mul] at this

/-- Bound for a gauge value. -/
theorem norm_gau_le (σ : P.k →+* ℂ) {t k s : P.k} {e : ℝ} (he : 1 ≤ e)
    (ht : ‖σ t‖ ≤ 2 ^ 24 * e) (hk : ‖σ k‖ ≤ 2 ^ 24 * e) (hs : ‖σ s‖ ≤ e) :
    ‖σ (t / 2 - k * (s + 1) / 8)‖ ≤ 2 ^ 30 * e ^ 3 := by
  simp only [map_sub, map_div₀, map_mul, map_add, map_one, map_ofNat]
  have h1 : ‖σ s + 1‖ ≤ 2 * e := (norm_add_le _ _).trans (by simp; linarith)
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_div, norm_mul, Complex.norm_ofNat]
  have h2 : ‖σ k‖ * ‖σ s + 1‖ ≤ 2 ^ 24 * e * (2 * e) :=
    mul_le_mul hk h1 (norm_nonneg _) (by positivity)
  have h3 : e ^ 2 ≤ e ^ 3 := pow_le_pow_right₀ he (by norm_num)
  nlinarith

theorem le_exp_fprof {R : ℝ} (hR : 0 ≤ R) (σ : P.k →+* ℂ) {z : ℝ}
    (hz : z ≤ 2 ^ 30 * exp (trProf P.pr (4 + 6 * R) σ) ^ 3) : z ≤ exp (fprof P R σ) := by
  refine hz.trans ?_
  rw [fprof, exp_add, ← exp_nat_mul]
  have : (2 : ℝ) ^ 30 ≤ exp 100 := by
    calc (2 : ℝ) ^ 30 ≤ exp 1 ^ 30 := by gcongr; linarith [add_one_le_exp (1 : ℝ)]
      _ = exp 30 := by rw [← exp_nat_mul]; norm_num
      _ ≤ exp 100 := exp_le_exp.2 (by norm_num)
  rw [mul_comm]; push_cast; gcongr

theorem exists_qframe (Q : Compl P.pr) (h : Tri P.ck) {R : ℝ} (hR : 0 ≤ R) (hx : r.Seen R x) :
    Nonempty (QFrame r x (fprof P R)) := by
  obtain ⟨N, t, ht, htx⟩ := hx
  obtain ⟨u, v, su, sv, hu, hv⟩ := exists_cands (r := r) h (S := Set.range fun i => t (.inl i))
    hR (by rintro _ ⟨i, rfl⟩; exact htx _) (by
      rw [← Set.range_comp]; exact span_of_disc_ne_zero ht.1)
  set w := br P.ck u v with hw
  set f₁ := ((4 : ℕ) : P.k) • u with hf₁
  set f₂ := ((4 : ℕ) : P.k) • w with hf₂
  set f₃ := ((8 : ℕ) : P.k) • br P.ck u w with hf₃
  have sw := su.br h.ss sv
  have s₁ : SmW r x (3 * R) (2 ^ 12) (ad P.ck f₁) := (su.nsmul 4).mono (by linarith) (by norm_num)
  have s₂ : SmW r x (3 * R) (2 ^ 12) (ad P.ck f₂) := (sw.nsmul 4).mono (by linarith) (by norm_num)
  have s₃ : SmW r x (3 * R) (2 ^ 12) (ad P.ck f₃) :=
    ((su.br h.ss sw).nsmul 8).mono (by linarith) (by norm_num)
  have h12 : killing P.ck f₁ f₂ = 0 := by
    simp [hf₁, hf₂, hw, kil_smul_l, kil_smul_r, kil_self_br' h.ss]
  have ea : killing P.ck f₁ f₁ / 8 = 2 * killing P.ck u u := by
    simp only [hf₁, kil_smul_l, kil_smul_r]; push_cast; ring
  have eb' : killing P.ck f₂ f₂ / 8 = 2 * killing P.ck w w := by
    simp only [hf₂, kil_smul_l, kil_smul_r]; push_cast; ring
  have k1 : killing P.ck f₁ f₁ ≠ 0 := by simp [hf₁, kil_smul_l, kil_smul_r, hu]
  have k2 : killing P.ck f₂ f₂ ≠ 0 := by simp [hf₂, kil_smul_l, kil_smul_r, hv]
  obtain ⟨B, ha, hb, e1, e2, e3⟩ : ∃ B : QMod P.ck, B.a = 2 * killing P.ck u u ∧
      B.b = 2 * killing P.ck w w ∧ B.fr 1 = f₁ ∧ B.fr 2 = f₂ ∧ B.fr 3 = f₃ := by
    obtain ⟨e1, e2, e3⟩ := h.mod_fr f₁ f₂ h12 k1 k2
    refine ⟨_, ea, eb', e1, e2, ?_⟩
    rw [e3, hf₃]; simp only [hf₁, hf₂, br_smul_left, br_smul_right, smul_smul]; norm_num
  have sfr : ∀ i : Fin 4, i ≠ 0 → SmW r x (3 * R) (2 ^ 12) (ad P.ck (B.fr i)) := by
    intro i hi; fin_cases i
    · exact absurd rfl hi
    · exact e1 ▸ s₁
    · exact e2 ▸ s₂
    · exact e3 ▸ s₃
  have i2 : IsIntegral ℤ (2 : P.k) := isIntegral_natCast 2
  have i8 : IsIntegral ℤ (8 : P.k) := isIntegral_natCast 8
  have ia : IsIntegral ℤ B.a := ha ▸ i2.mul su.kil_int
  have ib : IsIntegral ℤ B.b := hb ▸ i2.mul sw.kil_int
  have he : ∀ σ, 1 ≤ exp (trProf P.pr (4 + 6 * R) σ) := fun σ =>
    one_le_exp (trProf_nonneg _ (by positivity) σ)
  have small : ∀ σ (z : P.k), ‖σ z‖ ≤ 2 ^ 24 * exp (trProf P.pr (4 + 6 * R) σ) →
      ‖σ z‖ ≤ exp (fprof P R σ) := fun σ z hz => le_exp_fprof hR σ (hz.trans (by
    have := he σ
    have : exp (trProf P.pr (4 + 6 * R) σ) ≤ exp (trProf P.pr (4 + 6 * R) σ) ^ 3 :=
      le_self_pow₀ this (by norm_num)
    nlinarith))
  have kb : ∀ {L m} {z : Vec P.D P.k}, SmW r x L m (ad P.ck z) → L + L ≤ 6 * R → 0 ≤ m →
      2 * (m * m) ≤ 2 ^ 24 → ∀ σ, ‖σ (2 * killing P.ck z z)‖ ≤ exp (fprof P R σ) :=
    fun {L m z} sz hL hm hm' σ => small σ _ (by
      have := (sz.mul sz).tr_le0 Q hL σ
      rw [map_mul, norm_mul, map_ofNat, Complex.norm_ofNat]
      have := mul_le_mul_of_nonneg_right hm' (exp_pos (trProf P.pr (4 + 6 * R) σ)).le
      unfold killing; linarith)
  refine ⟨⟨B, h, ia, ib, ha ▸ kb su (by linarith) (by norm_num) (by norm_num),
    hb ▸ kb sw (by linarith) (by norm_num) (by norm_num), fun M g hM hg i σ => ?_,
    fun g' g hg' i => ?_⟩⟩
  · have hs := Q.tr_le A.adm.1 hM.1 hM.2 (hg.trans (by linarith : (4 : ℝ) ≤ 4 + 6 * R)) σ
    by_cases hi : i = 0
    · subst hi
      refine small σ _ ?_
      rw [QMod.gau_zero, map_add, map_one]
      exact (norm_add_le _ _).trans (by rw [norm_one]; linarith [he σ])
    · have sq := (sfr i hi).mul (sfr i hi)
      have t1 := sq.tr_le' Q (R := R) (by linarith) hM hg σ
      have t2 := sq.tr_le0 Q (R := R) (by linarith) σ
      rw [B.gau_ne M hi]
      rw [show (2 : ℝ) ^ 12 * 2 ^ 12 = 2 ^ 24 by norm_num] at t1 t2
      exact le_exp_fprof hR σ (norm_gau_le σ (he σ) t1 t2 hs)
  · have hq : ∀ j : Fin 4, j ≠ 0 → IsIntegral ℤ (killing P.ck (B.fr j) ((g' : Mat P.D P.k) *ᵥ
        B.fr j)) := fun j hj => by
      have e : ad P.ck ((g' : Mat P.D P.k) *ᵥ B.fr j) = cju g' (ad P.ck (B.fr j)) := by
        rw [cju, ← ad_mulVec_of_preserves hg'.1.1, Units.mul_inv_cancel_right]
      rw [killing, e]
      exact intLat_repLat r.σ r.integral _ (sfr j hj).mem _ ((hg'.2 _).2 (sfr j hj).mem)
    have q1 := hq 1 (by decide); have q2 := hq 2 (by decide); have q3 := hq 3 (by decide)
    have it := ((ib.mul q1).add (ia.mul q2)).sub q3
    have iab := (i8.mul ia).mul ib
    have jab := (i2.mul ia).mul ib
    obtain ⟨g0, g1, g2, g3⟩ := B.gau_scaled h g'
    fin_cases i
    · exact g0.symm ▸ it.add iab
    · exact g1.symm ▸ (ia.mul (it.sub iab)).sub (jab.mul q1)
    · exact g2.symm ▸ (ib.mul (it.sub iab)).sub (jab.mul q2)
    · exact g3.symm ▸ ((ia.mul ib).neg.mul (it.sub iab)).sub (jab.mul q3)

end

end GapTheory
