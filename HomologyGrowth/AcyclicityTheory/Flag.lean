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

public import HomologyGrowth.AcyclicityTheory.Proj

@[expose] public section

/-!
# Pushing a self-dual form along a flag of isotropic subspaces
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace AcyclicityTheory.Iso

open Matrix ReductionTheory

noncomputable section

/-! ### Scalar bookkeeping -/

/-- The weight `4 ^ k`. -/
def wt (k : ℕ) : ℝ := 4 ^ k

theorem wt_pos (k : ℕ) : 0 < wt k := by unfold wt; positivity
theorem wt_succ (k : ℕ) : wt (k + 1) = 4 * wt k := by unfold wt; ring
theorem wt_zero : wt 0 = 1 := by simp [wt]
theorem wt_mono {k l : ℕ} (h : k ≤ l) : wt k ≤ wt l := pow_le_pow_right₀ (by norm_num) h

/-- The inverse weight. -/
def iw (k : ℕ) : ℝ := (1 / 4) ^ k

theorem iw_pos (k : ℕ) : 0 < iw k := by unfold iw; positivity
theorem iw_succ (k : ℕ) : iw k = 4 * iw (k + 1) := by unfold iw; ring
theorem iw_zero : iw 0 = 1 := by simp [iw]
theorem iw_wt (k : ℕ) : iw k * wt k = 1 := by rw [iw, wt, ← mul_pow]; norm_num
theorem iw_anti {k l : ℕ} (h : k ≤ l) : iw l ≤ iw k :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

/-- Accumulated upper part. -/
def upS (p : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => upS p k + 3 * wt k * p k

/-- Accumulated lower part. -/
def loS (r : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => loS r k + 3 * iw (k + 1) * r k

theorem upS_succ (p : ℕ → ℝ) (k : ℕ) : upS p (k + 1) = upS p k + 3 * wt k * p k := rfl
theorem loS_succ (r : ℕ → ℝ) (k : ℕ) : loS r (k + 1) = loS r k + 3 * iw (k + 1) * r k := rfl

/-- The pushed value. -/
def val (m : ℝ) (p d : ℕ → ℝ) (k : ℕ) : ℝ :=
  loS (fun j => m - d j) k + iw k * m + upS p k

theorem val_zero (m : ℝ) (p d : ℕ → ℝ) : val m p d 0 = m := by simp [val, loS, upS, iw_zero]

theorem val_succ (m : ℝ) (p d : ℕ → ℝ) (k : ℕ) :
    val m p d (k + 1) = val m p d k + 3 * wt k * p k - 3 * iw (k + 1) * d k := by
  simp only [val, loS, upS, iw_succ k]; ring

theorem loS_nonneg {r : ℕ → ℝ} (hr : ∀ k, 0 ≤ r k) (k : ℕ) : 0 ≤ loS r k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => have := iw_pos (k + 1); have := hr k; rw [loS]; positivity

theorem val_congr {m : ℝ} {p d : ℕ → ℝ} {k l : ℕ} (hkl : k ≤ l)
    (h : ∀ j, k ≤ j → p j = 0 ∧ d j = 0) : val m p d l = val m p d k := by
  induction l, hkl using Nat.le_induction with
  | base => rfl
  | succ l hl ih => rw [val_succ, ih, (h l hl).1, (h l hl).2]; ring

theorem le_val_of_up {m : ℝ} {p d : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k)
    (hd : ∀ k, d k = 0) {i : ℕ} (hi : ∀ j ≤ i, p j = m) {k : ℕ} (hk : i < k) :
    wt (i + 1) * m ≤ val m p d k := by
  have h2 : ∀ l ≤ i + 1, val m p d l = wt l * m := fun l => by
    induction l with
    | zero => simp [val_zero, wt_zero]
    | succ l ih => intro hl; rw [val_succ, ih (by omega), hi l (by omega), hd, wt_succ]; ring
  rw [← h2 _ le_rfl]
  induction k, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ l _ ih =>
    rw [val_succ m p d l, hd l]; linarith [mul_nonneg (wt_pos l).le (hp l)]

theorem le_val_of_lo {m : ℝ} (hm : 0 ≤ m) {p d : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k)
    (hd : ∀ k, d k ≤ m) {i : ℕ} (hi : ∀ j, i ≤ j → d j = 0) (k : ℕ) :
    iw i * m ≤ val m p d k := by
  have h1 : ∀ k, iw (min i k) * m ≤ loS (fun j => m - d j) k + iw k * m := fun k => by
    induction k with
    | zero => simp [loS]
    | succ k ih =>
      rcases le_or_gt i k with h | h
      · rw [min_eq_left (by omega)]; rw [min_eq_left h] at ih
        rw [iw_succ k] at ih; rw [loS_succ]; simp only [hi k h]; linarith
      · rw [min_eq_right h]
        have := loS_nonneg (r := fun j => m - d j) (fun j => sub_nonneg.2 (hd j)) (k + 1)
        linarith
  have := mul_le_mul_of_nonneg_right (iw_anti (min_le_left i k)) hm
  have h2 : ∀ k, 0 ≤ upS p k := fun k => by
    induction k with
    | zero => exact le_rfl
    | succ k ih => rw [upS_succ]; linarith [mul_nonneg (wt_pos k).le (hp k)]
  rw [val]; linarith [h1 k, h2 k]

/-- Comparison of pushed values under a shift of the flag by one step. -/
theorem val_le {m m' e : ℝ} {p d p' d' : ℕ → ℝ} {K : ℕ}
    (h1 : ∀ k, m' - d' k ≤ m - d (k + 1) + e) (h2 : ∀ k, p' (k + 1) ≤ p k + e)
    (h3 : p' 0 ≤ m - d 0 + e) (h4 : m' ≤ m + e) (h5 : d K = 0) (h6 : p' K = 0) :
    val m' p' d' K ≤ 4 * val m p d K + 4 * wt K * e := by
  have a1 : ∀ k, loS (fun j => m' - d' j) k ≤
      4 * loS (fun j => m - d j) (k + 1) - 3 * (m - d 0) + e - iw k * e := fun k => by
    induction k with
    | zero => simp only [loS, iw]; linarith
    | succ k ih =>
      rw [loS_succ _ k, loS_succ _ (k + 1)]
      have := mul_le_mul_of_nonneg_left (h1 k) (iw_pos (k + 1)).le
      rw [iw_succ k] at ih
      rw [show 4 * (loS (fun j => m - d j) (k + 1) + 3 * iw (k + 1 + 1) * (m - d (k + 1))) =
        4 * loS (fun j => m - d j) (k + 1) + 3 * iw (k + 1) * (m - d (k + 1)) by
          rw [iw_succ (k + 1)]; ring]
      linarith
  have a2 : ∀ k, upS p' (k + 1) ≤ 3 * p' 0 + 4 * upS p k + 4 * wt k * e - 4 * e := fun k => by
    induction k with
    | zero => simp only [upS, wt_zero]; linarith
    | succ k ih =>
      rw [upS_succ p' (k + 1), upS_succ p k]
      have := mul_le_mul_of_nonneg_left (h2 k) (wt_pos k).le
      rw [wt_succ k]; linarith
  have b1 := a1 K
  have b2 := a2 K
  have b3 := mul_le_mul_of_nonneg_left h4 (iw_pos K).le
  rw [loS_succ _ K, h5] at b1
  have b4 : 4 * (3 * iw (K + 1) * (m - 0)) = 3 * (iw K * m) := by rw [iw_succ K]; ring
  rw [upS_succ p' K, h6] at b2
  rw [val, val]
  linarith

/-! ### The operator in Euclidean coordinates -/

variable {n : ℕ}

theorem qf_proj {P : MR n} (ht : Pᵀ = P) (hP : P * P = P) (w : VR n) :
    qf P w = nsq (P *ᵥ w) := by
  have := qf_gram P w; rwa [ht, hP] at this

/-- A combination `1 + a P + b Q`. -/
def cmb (P Q : MR n) (a b : ℝ) : MR n := 1 + a • P + b • Q

/-- Two orthogonal symmetric projections exchanged by the involution `S`. -/
structure Cell (S P Q : MR n) : Prop where
  sym : Sᵀ = S
  SS : S * S = 1
  Pt : Pᵀ = P
  Qt : Qᵀ = Q
  PP : P * P = P
  QQ : Q * Q = Q
  PQ : P * Q = 0
  QP : Q * P = 0
  PS : P * S = S * Q
  QS : Q * S = S * P

namespace Cell
variable {S P Q : MR n} (h : Cell S P Q)
include h

theorem cmb_mul (a b c d : ℝ) :
    cmb P Q a b * cmb P Q c d = cmb P Q (a + c + a * c) (b + d + b * d) := by
  simp only [cmb, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, h.PP, h.QQ, h.PQ, h.QP,
    mul_one, one_mul, smul_zero, add_zero]
  module

theorem cmb_S (a b : ℝ) : cmb P Q a b * S = S * cmb P Q b a := by
  simp only [cmb, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, h.PS, h.QS, mul_one, one_mul]
  abel

theorem cmb_t (a b : ℝ) : (cmb P Q a b)ᵀ = cmb P Q a b := by
  simp [cmb, h.Pt, h.Qt]

theorem cmb_P (a b : ℝ) : cmb P Q a b * P = (1 + a) • P := by
  simp only [cmb, add_mul, smul_mul_assoc, h.PP, h.QP, one_mul, smul_zero, add_zero, add_smul,
    one_smul]

theorem cmb_Q (a b : ℝ) : cmb P Q a b * Q = (1 + b) • Q := by
  simp only [cmb, add_mul, smul_mul_assoc, h.QQ, h.PQ, one_mul, smul_zero, add_zero, add_smul,
    one_smul]


theorem nsq_cmb (w : VR n) :
    nsq (cmb P Q 1 (-1 / 2) *ᵥ w) = nsq w + 3 * nsq (P *ᵥ w) - 3 / 4 * nsq (Q *ᵥ w) := by
  rw [← qf_gram, h.cmb_t, h.cmb_mul, ← qf_proj h.Pt h.PP, ← qf_proj h.Qt h.QQ, cmb, qf_add, qf_add, qf_smul, qf_smul,
    qf_one]; ring

end Cell

theorem cmb_zero (P Q : MR n) : cmb P Q 0 0 = 1 := by simp [cmb]

theorem cmb_comm {P Q X : MR n} (hP : Commute X P) (hQ : Commute X Q) (a b : ℝ) :
    Commute X (cmb P Q a b) :=
  ((Commute.one_right X).add_right (hP.smul_right a)).add_right (hQ.smul_right b)

/-- A nested family of projections onto isotropic subspaces. -/
structure Nest (S : MR n) (P : ℕ → MR n) : Prop where
  sym : Sᵀ = S
  SS : S * S = 1
  Pt : ∀ k, (P k)ᵀ = P k
  abs : ∀ k l, k ≤ l → P k * P l = P l
  iso : ∀ k l, P k * S * P l = 0

namespace Nest
variable {S : MR n} {P : ℕ → MR n} (h : Nest S P)
include h

theorem abs' {k l : ℕ} (hkl : k ≤ l) : P l * P k = P l := by
  have := congrArg transpose (h.abs k l hkl); rwa [transpose_mul, h.Pt, h.Pt] at this

theorem SS' (X : MR n) : S * (S * X) = X := by rw [← mul_assoc, h.SS, one_mul]

theorem cell (k : ℕ) : Cell S (P k) (S * P k * S) where
  sym := h.sym
  SS := h.SS
  Pt := h.Pt k
  Qt := by simp [h.sym, h.Pt, mul_assoc]
  PP := h.abs k k le_rfl
  QQ := by simp only [mul_assoc, h.SS', ← mul_assoc (P k), h.abs k k le_rfl]
  PQ := by simp only [← mul_assoc, h.iso, zero_mul]
  QP := by rw [mul_assoc S, mul_assoc S, h.iso, mul_zero]
  PS := by simp only [mul_assoc, h.SS']
  QS := by simp only [mul_assoc, h.SS, mul_one]

end Nest

/-- The state after `k` steps. -/
structure Stg (S : MR n) (P : ℕ → MR n) (k : ℕ) (T : MR n) : Prop where
  t : Tᵀ = T
  dual : T * S * T = S
  hi : ∀ j, k ≤ j → T * P j = (2 ^ k : ℝ) • P j
  lo : ∀ j, k ≤ j → T * (S * P j * S) = ((1 / 2) ^ k : ℝ) • (S * P j * S)
  ev : ∀ w, nsq (T *ᵥ w) =
    val (nsq w) (fun j => nsq (P j *ᵥ w)) (fun j => nsq ((S * P j * S) *ᵥ w)) k
  comm : ∀ X, (∀ j, Commute X (P j) ∧ Commute X (S * P j * S)) → Commute X T

theorem Stg.hi' {S : MR n} {P : ℕ → MR n} (h : Nest S P) {k : ℕ} {T : MR n} (H : Stg S P k T)
    {j : ℕ} (hj : k ≤ j) : P j * T = (2 ^ k : ℝ) • P j := by
  have := congrArg transpose (H.hi j hj); rwa [transpose_mul, transpose_smul, h.Pt, H.t] at this

theorem Stg.lo' {S : MR n} {P : ℕ → MR n} (h : Nest S P) {k : ℕ} {T : MR n} (H : Stg S P k T)
    {j : ℕ} (hj : k ≤ j) : S * P j * S * T = ((1 / 2) ^ k : ℝ) • (S * P j * S) := by
  have := congrArg transpose (H.lo j hj)
  rwa [transpose_mul, transpose_smul, (h.cell j).Qt, H.t] at this

theorem stg_zero {S : MR n} {P : ℕ → MR n} : Stg S P 0 1 :=
  ⟨transpose_one, by simp, by simp, by simp, fun w => by simp [val_zero],
    fun X _ => Commute.one_right X⟩

theorem Stg.step {S : MR n} {P : ℕ → MR n} (h : Nest S P) {k : ℕ} {T : MR n}
    (H : Stg S P k T) : Stg S P (k + 1) (T * cmb (P k) (S * P k * S) 1 (-1 / 2)) := by
  have c := h.cell k
  have cP : Commute T (P k) := by rw [Commute, SemiconjBy, H.hi k le_rfl, H.hi' h le_rfl]
  have cQ : Commute T (S * P k * S) := by
    rw [Commute, SemiconjBy, H.lo k le_rfl, H.lo' h le_rfl]
  have cE := (cmb_comm cP cQ 1 (-1 / 2)).eq
  have cF := (cmb_comm cP cQ (-1 / 2) 1).eq
  have hQ : ∀ j, k ≤ j → S * P k * S * (S * P j * S) = S * P j * S := fun j hj => by
    simp only [mul_assoc, h.SS', ← mul_assoc (P k), h.abs k j hj]
  refine ⟨by rw [transpose_mul, c.cmb_t, H.t, cE], ?_, fun j hj => ?_, fun j hj => ?_,
    fun w => ?_, fun X hX => (H.comm X hX).mul_right (cmb_comm (hX k).1 (hX k).2 _ _)⟩
  · calc _ = T * (cmb (P k) (S * P k * S) 1 (-1 / 2) * S) * T *
          cmb (P k) (S * P k * S) 1 (-1 / 2) := by simp only [mul_assoc]
      _ = T * S * (cmb (P k) (S * P k * S) (-1 / 2) 1 * T) *
          cmb (P k) (S * P k * S) 1 (-1 / 2) := by rw [c.cmb_S]; simp only [mul_assoc]
      _ = T * S * T * (cmb (P k) (S * P k * S) (-1 / 2) 1 *
          cmb (P k) (S * P k * S) 1 (-1 / 2)) := by rw [← cF]; simp only [mul_assoc]
      _ = S := by rw [H.dual, c.cmb_mul]; norm_num [cmb_zero]
  · rw [← h.abs k j (by omega), ← mul_assoc, mul_assoc T, c.cmb_P, Matrix.mul_smul,
      H.hi k le_rfl, Matrix.smul_mul, Matrix.smul_mul, smul_smul, pow_succ]
    congr 1; ring
  · rw [← hQ j (by omega), ← mul_assoc, mul_assoc T, c.cmb_Q, Matrix.mul_smul,
      H.lo k le_rfl, Matrix.smul_mul, Matrix.smul_mul, smul_smul, pow_succ]
    congr 1; ring
  · have e1 : ((2 : ℝ) ^ k) ^ 2 = wt k := by rw [wt, ← pow_mul, mul_comm, pow_mul]; norm_num
    have e2 : ((1 / 2 : ℝ) ^ k) ^ 2 = 4 * iw (k + 1) := by
      rw [← iw_succ, iw, ← pow_mul, mul_comm, pow_mul]; norm_num
    rw [cE, ← mulVec_mulVec, c.nsq_cmb, H.ev, mulVec_mulVec, mulVec_mulVec, H.hi' h le_rfl,
      H.lo' h le_rfl, smul_mulVec, smul_mulVec, nsq_smul, nsq_smul, e1, e2, val_succ]
    ring

theorem exists_stg {S : MR n} {P : ℕ → MR n} (h : Nest S P) (k : ℕ) : ∃ T, Stg S P k T := by
  induction k with
  | zero => exact ⟨1, stg_zero⟩
  | succ k ih => obtain ⟨T, H⟩ := ih; exact ⟨_, H.step h⟩

/-- The frame attached to a stage. -/
def Stg.fr {S : MR n} {P : ℕ → MR n} (h : Nest S P) {k : ℕ} {T : MR n} (H : Stg S P k T) :
    Fr n :=
  have e : T * (S * T * S) = 1 := by rw [← mul_assoc, ← mul_assoc, H.dual, h.SS]
  ⟨T, S * T * S, e, mul_eq_one_comm.1 e⟩

theorem Stg.sd {S : MR n} {P : ℕ → MR n} (h : Nest S P) {k : ℕ} {T : MR n} (H : Stg S P k T) :
    SD S (H.fr h) := by
  have e : cf (H.fr h) S = S := by
    change (S * T * S)ᵀ * S * (S * T * S) = S
    rw [transpose_mul, transpose_mul, h.sym, H.t]
    calc _ = S * (T * (S * S * S) * T) * S := by simp only [mul_assoc]
      _ = S := by rw [h.SS, one_mul, H.dual, h.SS, one_mul]
  rw [SD, e, h.SS]

/-! ### The pushed frame -/

/-- The pushed value attached to `M` and the flag `W`. -/
def pv (J : MR n) (M : Fr n) (W : ℕ → Sb n) (K : ℕ) (v : VR n) : ℝ :=
  val (M.q v) (fun k => pr M (W k) v) (fun k => du J M (W k) v) K

/-- A decreasing flag of isotropic subspaces, eventually zero. -/
structure Flag (J : MR n) (W : ℕ → Sb n) (K : ℕ) : Prop where
  anti : Antitone W
  iso : Isot J (W 0)
  bot : W K = ⊥

theorem Flag.bot' {J : MR n} {W : ℕ → Sb n} {K : ℕ} (h : Flag J W K) {k : ℕ} (hk : K ≤ k) :
    W k = ⊥ := le_bot_iff.1 (h.bot ▸ h.anti hk)

theorem pr_bot (F : Fr n) (v : VR n) : pr F ⊥ v = 0 := by
  rw [pr, (Submodule.mem_bot ℝ).1 ((isPr F ⊥).mem v), q_zero]

theorem du_bot (J : MR n) (F : Fr n) (v : VR n) : du J F ⊥ v = 0 := pr_bot _ _

theorem du_nonneg (J : MR n) (F : Fr n) (W : Sb n) (v : VR n) : 0 ≤ du J F W v := pr_nonneg _ _ _

theorem du_le_q {J : MR n} (hJ : Jᵀ = J) {F : Fr n} (h : SD J F) (W : Sb n) (v : VR n) :
    du J F W v ≤ F.q v := (pr_le_q F W _).trans_eq (q_sw hJ h v)

theorem Flag.pv_eq {J : MR n} {W : ℕ → Sb n} {K : ℕ} (h : Flag J W K) (M : Fr n) {L : ℕ}
    (hL : K ≤ L) (v : VR n) : pv J M W L v = pv J M W K v :=
  val_congr hL fun j hj => by rw [h.bot' hj]; exact ⟨pr_bot _ _, du_bot _ _ _⟩

theorem sw_cj (J : MR n) (M : Fr n) : cj M (sw J M) = cf M J := cj_rel M J

theorem cj_sw_conj (J : MR n) (M : Fr n) (a : MR n) :
    cj M (sw J M * a * sw J M) = cf M J * cj M a * cf M J := by
  rw [cj_mul, cj_mul, sw_cj]

/-- Existence of the pushed frame. -/
theorem exists_push {J : MR n} (hJ : Jᵀ = J) {M : Fr n} (hM : SD J M) {W : ℕ → Sb n} {K : ℕ}
    (hW : Flag J W K) : ∃ Φ : Fr n, SD J Φ ∧ (∀ L, K ≤ L → ∀ v, Φ.q v = pv J M W L v) ∧
      ∀ a, (∀ k, Commute a (op M (W k)) ∧ Commute (sw J M * a * sw J M) (op M (W k))) →
        Commute (gri M * gr Φ) a := by
  set S := cf M J with hS
  set P : ℕ → MR n := fun k => cj M (op M (W k)) with hP
  have hN : Nest S P :=
    { sym := by rw [hS, cf_t, hJ]
      SS := hM
      Pt := fun k => (adj_gr M _ _).1 (isPr M (W k)).adj
      abs := fun k l hkl => by rw [hP]; dsimp only; rw [← cj_mul, (isPr M _).absorb (isPr M _) (hW.anti hkl)]
      iso := fun k l => by
        have : op M (W k) * sw J M * op M (W l) = 0 := ext_mv fun v => by
          rw [← mulVec_mulVec, ← mulVec_mulVec, zero_mulVec]
          exact op_du_zero (du_of_isot M hW.iso (hW.anti (Nat.zero_le k))
            (hW.anti (Nat.zero_le l) ((isPr M _).mem v)))
        rw [hS, ← sw_cj, hP]; dsimp only; rw [← cj_mul, ← cj_mul, this]; simp [cj] }
  obtain ⟨T, H⟩ := exists_stg hN K
  have hQ : ∀ k v, nsq ((S * P k * S) *ᵥ M.A *ᵥ v) = du J M (W k) v := fun k v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hM.nsq hJ, hS, ← sw_cj, cj_mv, hP]
    dsimp only; rw [cj_mv]; rfl
  refine ⟨(H.fr hN).mul M, ?_, fun L hL v => ?_, fun a ha => ?_⟩
  · rw [SD, cf_mul]; exact H.sd hN
  · rw [hW.pv_eq M hL, Fr.q_mul]
    change nsq (T *ᵥ M.A *ᵥ v) = _
    rw [H.ev, pv]
    congr 1
    · ext k; rw [hP]; dsimp only; rw [cj_mv]; rfl
    · ext k; exact hQ k v
  · rw [gr_mul, rel_eq]
    have e : cj M (cj M.inv (gr (H.fr hN))) = gr (H.fr hN) := cj_back M.inv _
    rw [Commute, SemiconjBy, ← cj_comm M, e]
    have c1 : ∀ k, Commute (cj M a) (P k) := fun k => (cj_comm M).2 (ha k).1
    have c2 : ∀ k, Commute (cj M a) (S * P k * S) := fun k => by
      have := (cj_comm M).2 (ha k).2
      rw [cj_sw_conj] at this
      change cj M a * (S * P k * S) = S * P k * S * cj M a
      calc _ = S * ((S * cj M a * S) * P k) * S := by simp only [mul_assoc, hN.SS']
        _ = S * (P k * (S * cj M a * S)) * S := by rw [this]
        _ = _ := by simp only [mul_assoc, hN.SS, mul_one]
    have c3 : Commute (cj M a) (gr (H.fr hN)) := by
      change Commute _ (Tᵀ * T); rw [H.t]
      exact (H.comm _ fun k => ⟨c1 k, c2 k⟩).mul_right (H.comm _ fun k => ⟨c1 k, c2 k⟩)
    exact c3.symm.eq

/-! ### Bounds and comparison -/

section
variable {J : MR n} (hJ : Jᵀ = J) {M : Fr n} (hM : SD J M) {W : ℕ → Sb n} {K : ℕ}
  (hW : Flag J W K)
include hW

theorem le_pv_of_mem {i : ℕ} {v : VR n} (hv : v ∈ W i) (h0 : v ≠ 0) :
    wt (i + 1) * M.q v ≤ pv J M W K v := by
  have hi : i < K := by
    by_contra hc
    rw [hW.bot' (not_lt.1 hc)] at hv; exact h0 hv
  exact le_val_of_up (fun _ => pr_nonneg _ _ _)
    (fun k => du_of_isot M hW.iso (hW.anti k.zero_le) (hW.anti i.zero_le hv))
    (fun j hj => pr_of_mem M (hW.anti hj hv)) hi

include hJ hM in
theorem le_pv_of_perp {i : ℕ} {v : VR n} (hv : ∀ w ∈ W i, bil J w v = 0) :
    iw i * M.q v ≤ pv J M W K v :=
  le_val_of_lo (M.q_nonneg v) (fun _ => pr_nonneg _ _ _) (fun _ => du_le_q hJ hM _ v)
    (fun j hj => le_antisymm (du_le le_rfl fun w hw => by simp [hv w (hW.anti hj hw)])
      (du_nonneg _ _ _ _)) K

include hJ hM in
theorem le_pv (v : VR n) : iw K * M.q v ≤ pv J M W K v :=
  le_val_of_lo (M.q_nonneg v) (fun _ => pr_nonneg _ _ _) (fun _ => du_le_q hJ hM _ v)
    (fun j hj => by rw [hW.bot' hj, du_bot]) K

end

/-- If `W'` is `J`-orthogonal to `W`, then `pr W' + du W ≤ q`. -/
theorem pr_add_du_le {J : MR n} (hJ : Jᵀ = J) {M : Fr n} (hM : SD J M) {W W' : Sb n}
    (h : ∀ x ∈ W, ∀ y ∈ W', bil J x y = 0) (v : VR n) : pr M W' v + du J M W v ≤ M.q v := by
  -- the projection of `v` to `S W` is `S`-image of the projection of `S v`
  set u := sw J M *ᵥ op M W *ᵥ sw J M *ᵥ v with hu
  have h1 : ∀ w ∈ W', bil (gr M) w u = 0 := fun w hw => by
    rw [hu, bil_sw, symm_bil hJ]; exact h _ ((isPr M W).mem _) w hw
  have h2 : op M W' *ᵥ u = 0 := (isPr M W').eq_of W'.zero_mem fun w hw => by
    rw [sub_zero]; exact h1 w hw
  have h3 : pr M W' v = pr M W' (v - u) := by rw [pr, pr, mulVec_sub, h2, sub_zero]
  have h4 : M.q (v - u) = M.q v - du J M W v := by
    rw [← q_sw hJ hM, mulVec_sub, hu, sw_sw hM, q_sub_op, q_sw hJ hM]; rfl
  rw [h3]; linarith [pr_le_q M W' (v - u)]

/-- Comparison of pushed values. -/
theorem pv_le {J : MR n} (hJ : Jᵀ = J) {M M' : Fr n} (hM : SD J M) (hM' : SD J M')
    {W W' : ℕ → Sb n} {K : ℕ} (hW : Flag J W K) (hW' : Flag J W' K)
    (s1 : ∀ k, W' (k + 1) ≤ W k) (s2 : ∀ k, W (k + 1) ≤ W' k)
    (s3 : ∀ x ∈ W 0, ∀ y ∈ W' 0, bil J x y = 0) {e : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1)
    (c1 : ∀ x, M.q x ≤ (1 + e) * M'.q x) (c2 : ∀ x, M'.q x ≤ (1 + e) * M.q x) (v : VR n) :
    pv J M' W' K v ≤ 4 * pv J M W K v + 4 * wt K * (4 * e * M.q v) := by
  have m0 := M.q_nonneg v
  have m1 := M'.q_nonneg v
  have a1 := c1 v
  have a2 := c2 v
  have a3 : e * M'.q v ≤ 2 * (e * M.q v) := by nlinarith
  have a4 : 0 ≤ e * M.q v := mul_nonneg he m0
  have a5 : 0 ≤ e * M'.q v := mul_nonneg he m1
  refine val_le (fun k => ?_) (fun k => ?_) ?_ (by linarith) (by rw [hW.bot, du_bot])
    (by rw [hW'.bot, pr_bot])
  · have b1 := du_cmp J (s2 k) (by linarith) c2 v
    have b2 := mul_le_mul_of_nonneg_left (du_le_q hJ hM' (W' k) v) he
    linarith
  · have := pr_cmp (s1 k) he c1 c2 v; linarith
  · have := pr_cmp (le_refl (W' 0)) he c1 c2 v
    have := pr_add_du_le hJ hM s3 v
    linarith

end

end AcyclicityTheory.Iso
