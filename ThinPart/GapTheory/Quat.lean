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

public import ThinPart.GapTheory.QColl
public import ThinPart.GapTheory.QPath
public import ThinPart.GapTheory.QNum
public import ThinPart.Shared.Tor.Vol
public import ThinPart.LieArith.IdxFin
public import ThinPart.LieArith.ClassNumber

@[expose] public section

set_option linter.all false

/-!
# The covolume lower bound in dimension three
-/

set_option linter.all false
set_option linter.style.openClassical false

namespace GapTheory

open Matrix Finset ThinPart OrbitGeom Shared NumberField Module Real
open GapTheory.QF (nrd)
open scoped Classical

noncomputable section

variable {A : Amb} {P : Arith A} {r : Rat P} {x : A.G} {β : (P.k →+* ℂ) → ℝ}

/-- Some place is noncompact. -/
theorem exists_not_om (B : QMod P.ck) : ∃ w : InfinitePlace P.k, ¬ QF.Algebra.Om B.a B.b w := by
  obtain ⟨σ, z, hz, hk⟩ := exists_kil_nonneg P.pr A.adm
  refine ⟨InfinitePlace.mk σ, fun h => hk.not_gt ?_⟩
  rw [B.kil]
  exact neg_of_om h fun ⟨h1, h2, h3⟩ => hz (B.toQ_inj (by
    rw [map_zero]; ext <;> simp [B.re, h1, h2, h3]))

/-- Labels act through `G`. -/
theorem exists_realizes (B : QMod P.ck) {l : P.k} (hl : l ≠ 0) {T : ℕ} (hT : 0 < T)
    (y : B.A) : ∃ g : A.G, Lab l T y → P.Realizes (B.adm y) g := by
  by_cases hy : Lab l T y
  · obtain ⟨μ, hμ, hseg⟩ := exists_seg hl hT hy.2.1
    obtain ⟨g, hg⟩ := exists_G_adm (P := P.pr) B _ A.adm.2.1 hseg
    rw [B.adm_smul hμ] at hg
    exact ⟨g, fun _ => ⟨B.preserves_adm (hy.2.1.ne hT), hg⟩⟩
  · exact ⟨1, fun h => absurd h hy⟩

theorem ar_tot {B N o h u X V m : ℝ} (hB : 0 ≤ B) (hh : 0 ≤ h) (ho0 : 0 ≤ o) (hV : 0 ≤ V)
    (hN : N ≤ B ^ 10 * h) (ho : o ≤ B ^ 120 * (u ^ 4 * X ^ 2)) (hm : m ≤ N * o * V) :
    m ≤ B ^ 130 * h * (u ^ 4 * X ^ 2) * V := by
  refine hm.trans (mul_le_mul_of_nonneg_right ?_ hV)
  calc N * o ≤ B ^ 10 * h * (B ^ 120 * (u ^ 4 * X ^ 2)) := mul_le_mul hN ho ho0 (by positivity)
    _ = _ := by ring

theorem ar_tot2 {J v B h u V : ℝ} (e : J * v ≤ B ^ 20 * (B ^ 130 * h) * u ^ 3 * V) :
    J * v ≤ B ^ 150 * h * u ^ 3 * V := by
  rwa [show B ^ 150 * h = B ^ 20 * (B ^ 130 * h) by ring]

theorem ar_tot3 {L C K : ℝ} {d : ℕ} (hC : 0 ≤ C) (hK0 : 0 ≤ K) (hK : K ≤ exp L) :
    exp L ^ 150 * C ^ d * K ^ 3 ≤ exp (153 * L + C * d) := by
  have h1 : C ^ d ≤ exp (C * d) := by
    rw [mul_comm, exp_nat_mul]
    exact pow_le_pow_left₀ hC (by linarith [add_one_le_exp C]) _
  calc exp L ^ 150 * C ^ d * K ^ 3 ≤ exp L ^ 150 * exp (C * d) * exp L ^ 3 := by gcongr
    _ = _ := by rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add]; congr 1; push_cast; ring

/-- The conclusion of `exists_le_vol`. -/
def VolLow (A : Amb) (v : ℝ) : Prop := ∀ (P : Arith A) (r : Rat P) (ι : Type)
    [Fintype ι] (y : ι → A.G) (m : ℝ), r.idx ≠ 0 → 0 ≤ m →
    (∀ (a : ι) (F : Finset (A.G × ι)), (∀ p ∈ F, p.1 ∈ r.over ∧ A.dst (y a) (p.1 * y p.2) ≤ 2) →
      (F.card : ℝ) ≤ m) →
    (r.idx : ℝ) * Fintype.card ι * v ≤ m * P.vol.toReal

/-- The covolume bound at a frame. -/
theorem QFrame.le_vol (Fr : QFrame r x β) (hβ : ∀ σ, 0 ≤ β σ) (hJ : r.idx ≠ 0) {v C : ℝ}
    (hv : 0 < v) (hvol : VolLow A v) (hC : 0 ≤ C)
    (hh : (classNumber P.k : ℝ) ≤ C ^ finrank ℚ P.k * P.dsc) :
    (r.idx : ℝ) * √P.dsc * v ≤ exp (153 * budg β + C * finrank ℚ P.k) * P.vol.toReal := by
  have H := bud hβ
  have hB : 0 ≤ exp (budg β) := (exp_pos _).le
  have ha := cap_nrm Fr.ba
  have hb := cap_nrm Fr.bb
  have hV : 0 ≤ P.vol.toReal := ENNReal.toReal_nonneg
  obtain ⟨l, hl0, hlβ, hl1, hl2⟩ := exists_scale β hβ
  obtain ⟨w, hw⟩ := exists_not_om Fr.B
  obtain ⟨T₀, hsup⟩ := H.supply Fr.ia Fr.ib Fr.B.ha Fr.B.hb ha hb hl0 hl1 hw
  obtain ⟨T, hT0, hT⟩ : ∃ T : ℕ, T₀ ≤ T ∧ 0 < T := ⟨T₀ + 1, Nat.le_succ _, Nat.succ_pos _⟩
  obtain ⟨F, hF1, hF, hsep⟩ := hsup T hT0
  choose g hg using exists_realizes Fr.B hl0 hT
  obtain ⟨S, hS, hL⟩ := exists_lifts Fr
  have h1 := hvol P r F (fun y => g y * x) (S.card * ovB' Fr.B.a Fr.B.b l T) hJ
    (mul_nonneg (Nat.cast_nonneg _) (ovB'_nonneg _ _ _ _))
    fun _ G hG => Fr.card_coll hl0 hlβ hT hF hsep (fun y hy => hg y (hF y hy)) hL G hG
  rw [Fintype.card_coe] at h1
  have h2 := ar_tot hB (Nat.cast_nonneg _) (ovB'_nonneg _ _ _ _) hV (H.cls_le ha hb hS)
    (H.ovB_le Fr.ia Fr.ib Fr.B.ha Fr.B.hb ha hb (cap_scale hβ hl2) T) h1
  have h3 := ar_tot2 (ar_comb (Nat.cast_nonneg _) hv.le u1_pos (scX_pos hT)
    (pow_nonneg hB _) hF1 h2)
  have h4 := ar_save (zero_lt_one.trans_le P.one_le_dsc) u1_pos.le (Nat.cast_nonneg _)
    (pow_nonneg hB _) hV h3 u1_bounds.2 hh
  have h5 : (4 : ℝ) ^ finrank ℚ P.k ≤ exp (budg β) := by
    simpa using (H.pw 4 (by norm_num) (by norm_num)).2
  exact h4.trans (mul_le_mul_of_nonneg_right (ar_tot3 hC (by positivity) h5) hV)

/-- The exponent of the loss. -/
def qexp (n C v d R : ℝ) : ℝ :=
  153 * (3 * (n * d + n * (4 + 6 * R)) + 104 * d) + C * d + v⁻¹

theorem budg_le (Q : Compl P.pr) {R : ℝ} (hR : 0 ≤ R) :
    budg (fprof P R) ≤ 3 * (A.n * P.deg + A.n * (4 + 6 * R)) + 104 * P.deg := by
  have := sum_trProf_le Q.free (R := 4 + 6 * R) (by positivity)
  rw [budg, Arith.deg]
  simp only [fprof, sum_add_distrib, ← mul_sum, sum_const, card_univ,
    NumberField.Embeddings.card, nsmul_eq_mul]
  linarith

theorem fprof_nonneg {R : ℝ} (hR : 0 ≤ R) (σ : P.k →+* ℂ) : 0 ≤ fprof P R σ := by
  have := trProf_nonneg P.pr (R := 4 + 6 * R) (by positivity) σ
  unfold fprof; positivity

theorem qexp_le {n C v d R : ℝ} (hn : 0 ≤ n) (hC : 0 ≤ C) (hv : 0 < v) (hd : 1 ≤ d)
    (hR : 0 ≤ R) : qexp n C v d R ≤ (qexp n C v 1 0 + qexp n C v 0 1) * (R + d) :=
  affine_le (f := qexp n C v) (fun _ _ => by unfold qexp; ring)
    (by unfold qexp; positivity) (by unfold qexp; nlinarith) (by unfold qexp; nlinarith) hd hR

theorem qexp_nonneg {n C v d R : ℝ} (hn : 0 ≤ n) (hC : 0 ≤ C) (hv : 0 < v) (hd : 0 ≤ d)
    (hR : 0 ≤ R) : 0 ≤ qexp n C v d R := by unfold qexp; positivity

/-- **The covolume lower bound in dimension at most three.** -/
theorem quat (A : Shared.Amb) : Shared.BaseC A (fun D => D ≤ 3) := by
  obtain ⟨v, hv, hvol⟩ := Shared.Tor.exists_le_vol A
  obtain ⟨C, hC, hh⟩ := LieArith.classNumber_le (ε := 1 / 2) (by norm_num)
  have hn : (0 : ℝ) ≤ A.n := Nat.cast_nonneg _
  refine ⟨Probe.none A _, qexp A.n C v 1 0 + qexp A.n C v 0 1, 1 / 2,
    add_nonneg (qexp_nonneg hn hC.le hv zero_le_one le_rfl)
      (qexp_nonneg hn hC.le hv le_rfl zero_le_one), by norm_num, ?_⟩
  intro P r hD R x hR hx
  have hJ := LieArith.idx_ne_zero r
  refine ⟨hJ, ?_⟩
  obtain ⟨Q⟩ := nonempty_compl P.simple P.proj
  obtain ⟨Fr⟩ := exists_qframe Q (tri_of_le P.simple.1 hD P.simple.2.1) hR hx.1
  have hh' := hh P.k
  rw [add_halves, rpow_one] at hh'
  have h := Fr.le_vol (fprof_nonneg hR) hJ hv hvol hC.le hh'
  rw [← sqrt_eq_rpow]
  refine ar_fin hv ENNReal.toReal_nonneg h (le_trans ?_ (qexp_le hn hC.le hv P.one_le_deg hR))
  have := budg_le Q hR
  rw [qexp, show P.deg = finrank ℚ P.k from rfl]
  rw [show P.deg = finrank ℚ P.k from rfl] at this
  linarith

end

end GapTheory
