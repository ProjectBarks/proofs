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
public import DegreeSixKernel.CountCover.En.Pair
public import DegreeSixKernel.CountCover.En.Gen
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-!
# Detecting residues modulo a test prime

A symmetric matrix `M` modulo `v` is detecting when the characteristic polynomial `f` of `J M`
is generic and `-f'(r) ⟨u, u⟩` is a nonsquare for some eigenvector `u` with eigenvalue `r`.
At least `v⁶/2000` of the residues are detecting.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace CountCover.En

open Matrix hiding J
open CountCover.Sg (pb pb_pb pb_apply pb_one J mat SL3 un3 dg)
open CountCover.Cnt (chi chi_eq chi_pb V6 sym co)
open Finset

attribute [local instance] Classical.propDecidable

noncomputable section
/-- The cubic with coefficients `(A, B, C)`. -/
def cbOf {R : Type*} [CommRing R] (f : R × R × R) : Cb R := ⟨-f.1, f.2.1, -f.2.2⟩

theorem cbOf_ev {R : Type*} [CommRing R] (f : R × R × R) (z : R) :
    (cbOf f).ev z = z ^ 3 - f.1 * z ^ 2 + f.2.1 * z - f.2.2 := by
  simp [cbOf, Cb.ev]; ring

section Field
variable {K : Type*} [Field K]

/-- Lower unipotent isometries. -/
def lo (t : K) : SL3 K := ⟨!![1, 0, 0; 2 * t, 1, 0; 2 * t ^ 2, 2 * t, 1], by simp [det_fin_three]⟩

theorem mat_lo (t : K) : mat (lo t) = !![1, 0, 0; 2 * t, 1, 0; 2 * t ^ 2, 2 * t, 1] := rfl

theorem pb_lo (t : K) : pb (mat (lo t)) J = J := by
  ext i j; rw [pb_apply]
  fin_cases i <;> fin_cases j <;> simp [mat_lo, J, Fin.sum_univ_three] <;> ring

/-- Diagonal isometries. -/
def tor (k : Kˣ) : SL3 K := dg ![(k : K), 1, ((k⁻¹ : Kˣ) : K)] (by simp)

theorem mat_tor (k : Kˣ) : mat (tor k) = diagonal ![(k : K), 1, ((k⁻¹ : Kˣ) : K)] := rfl

theorem pb_tor (k : Kˣ) : pb (mat (tor k)) J = J := by
  ext i j
  simp only [mat_tor, pb, diagonal_transpose, mul_diagonal, diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [J]

/-- A three-parameter family of isometries. -/
def fam (p : K × K × Kˣ) : SL3 K := un3 p.1 * tor p.2.2 * lo p.2.1

theorem pb_fam (p : K × K × Kˣ) : pb (mat (fam p)) J = J := by
  rw [fam, Sg.pb_mul, Sg.pb_mul, Sg.pb_un3, pb_tor, pb_lo]

theorem fam_col (a b : K) (k : Kˣ) :
    mat (fam (a, b, k)) *ᵥ ![0, 0, 1] =
      ![((k⁻¹ : Kˣ) : K) * (2 * a ^ 2), ((k⁻¹ : Kˣ) : K) * (2 * a), ((k⁻¹ : Kˣ) : K)] := by
  rw [fam, Sg.mat_mul, Sg.mat_mul, ← mulVec_mulVec, ← mulVec_mulVec, mat_lo, mat_tor, un3,
    Sg.mat_ut]
  ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem fam_inj (h2 : (2 : K) ≠ 0) : Function.Injective (fam (K := K)) := by
  rintro ⟨a, b, k⟩ ⟨a', b', k'⟩ h
  have e := fam_col a b k
  rw [h, fam_col] at e
  have e1 := congrFun e 1
  have e2 := congrFun e 2
  simp at e1 e2
  obtain rfl : k' = k := Units.ext e2
  obtain rfl : a' = a := mul_left_cancel₀ h2 (mul_left_cancel₀ (inv_ne_zero k'.ne_zero) e1)
  have e3 := congrArg (fun g => mat g 1 0) (mul_left_cancel h)
  simp [mat_lo, h2] at e3
  rw [e3]

/-- An orthogonal frame. -/
def frm (m : K) : Mat3 K := !![m / 2, -m / 2, 0; 0, 0, 1; 1, 1, 0]

def frmI (m : K) : Mat3 K := !![1 / m, 0, 1 / 2; -1 / m, 0, 1 / 2; 0, 1, 0]

def fc (m : K) : Vec3 K := ![m, -m, -1]

theorem frm_mul_frmI (h2 : (2 : K) ≠ 0) {m : K} (hm : m ≠ 0) : frm m * frmI m = 1 := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [frm, frmI] <;> field_simp <;> ring

theorem pb_frm (h2 : (2 : K) ≠ 0) (m : K) : pb (frm m) J = diagonal (fc m) := by
  ext i j; rw [pb_apply]
  fin_cases i <;> fin_cases j <;> simp [frm, fc, J, Fin.sum_univ_three] <;> field_simp <;> ring

/-- The model matrix. -/
def mdlM (m : K) (r : Vec3 K) : Mat3 K := pb (frmI m) (diagonal fun i => fc m i * r i)

theorem pb_mdlM (h2 : (2 : K) ≠ 0) {m : K} (hm : m ≠ 0) (r : Vec3 K) :
    pb (frm m) (mdlM m r) = diagonal fun i => fc m i * r i := by
  rw [mdlM, pb_pb, mul_eq_one_comm.1 (frm_mul_frmI h2 hm), pb_one]

theorem det_frm_sq (h2 : (2 : K) ≠ 0) (m : K) : (frm m).det ^ 2 = fc m 0 * fc m 1 * fc m 2 := by
  rw [← Sg.det_diag3, ← pb_frm h2, det_pb', Cnt.J_det, mul_one]

theorem fc_ne {m : K} (hm : m ≠ 0) (i : Fin 3) : fc m i ≠ 0 := by
  fin_cases i <;> simp [fc, hm]

theorem chi_mdlM (h2 : (2 : K) ≠ 0) {m : K} (hm : m ≠ 0) (r : Vec3 K) (z : K) :
    chi (mdlM m r) z = (z - r 0) * (z - r 1) * (z - r 2) := by
  have hF : (frm m).det ^ 2 ≠ 0 := by
    rw [det_frm_sq h2]; exact mul_ne_zero (mul_ne_zero (fc_ne hm 0) (fc_ne hm 1)) (fc_ne hm 2)
  apply mul_left_cancel₀ hF
  rw [chi, ← det_pb' (frm m), pb_sub', pb_smul_right, pb_frm h2, pb_mdlM h2 hm,
    ← diagonal_smul, diagonal_sub, Sg.det_diag3, det_frm_sq h2]
  simp; ring

theorem eig_mdlM (h2 : (2 : K) ≠ 0) {m : K} (hm : m ≠ 0) (r : Vec3 K) :
    mdlM m r *ᵥ (frm m *ᵥ ![1, 0, 0]) = r 0 • J *ᵥ (frm m *ᵥ ![1, 0, 0]) := by
  have c : ∀ w : Vec3 K, (frmI m)ᵀ *ᵥ ((frm m)ᵀ *ᵥ w) = w := fun w => by
    rw [mulVec_mulVec, ← transpose_mul, frm_mul_frmI h2 hm, transpose_one, one_mulVec]
  have e : pb (frm m) (mdlM m r) *ᵥ ![1, 0, 0] = r 0 • pb (frm m) J *ᵥ ![1, 0, 0] := by
    rw [pb_mdlM h2 hm, pb_frm h2]
    ext i; fin_cases i <;> simp [mulVec_diagonal]; ring
  rw [pb_mv, pb_mv, ← mulVec_smul] at e
  simpa only [c] using congrArg ((frmI m)ᵀ *ᵥ ·) e

theorem qf_frm (h2 : (2 : K) ≠ 0) (m : K) : qf J (frm m *ᵥ ![1, 0, 0]) = m := by
  rw [← qf_pb', pb_frm h2, qf_e0]; simp [fc]

/-- An isometry fixing the model is a sign change in the frame. -/
theorem stab_mdlM (h2 : (2 : K) ≠ 0) {m : K} (hm : m ≠ 0) {r : Vec3 K}
    (hr : Function.Injective r) {E : Mat3 K} (hJ : pb E J = J) (hM : pb E (mdlM m r) = mdlM m r) :
    ∃ t : Vec3 K, (∀ i, t i = 1 ∨ t i = -1) ∧ E = frm m * diagonal t * frmI m := by
  have h1 := frm_mul_frmI h2 hm
  have h1' := mul_eq_one_comm.1 h1
  set T := frmI m * E * frm m with hT
  have hE : frm m * T = E * frm m := by
    rw [hT, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  have a1 : pb T (diagonal (fc m)) = diagonal (fc m) := by
    rw [← pb_frm h2, pb_pb, hE, ← pb_pb, hJ]
  have a2 : pb T (diagonal fun i => fc m i * r i) = diagonal fun i => fc m i * r i := by
    rw [← pb_mdlM h2 hm, pb_pb, hE, ← pb_pb, hM]
  have split : (diagonal fun i => fc m i * r i) = diagonal (fc m) * diagonal r :=
    (diagonal_mul_diagonal _ _).symm
  have comm : T * diagonal r = diagonal r * T := by
    have a3 : pb T (diagonal (fc m)) * diagonal r = Tᵀ * diagonal (fc m) * (diagonal r * T) := by
      conv_lhs => rw [a1]
      rw [← split, ← a2, split]; simp only [pb, Matrix.mul_assoc]
    have a4 : Tᵀ * diagonal (fc m) * (T * diagonal r) =
        Tᵀ * diagonal (fc m) * (diagonal r * T) := by rw [← a3, ← Matrix.mul_assoc]; rfl
    have hu : IsUnit (Tᵀ * diagonal (fc m)).det := by
      have : IsUnit (pb T (diagonal (fc m))).det := by
        rw [a1, Sg.det_diag3]
        exact (mul_ne_zero (mul_ne_zero (fc_ne hm 0) (fc_ne hm 1)) (fc_ne hm 2)).isUnit
      rw [pb, det_mul] at this; exact isUnit_of_mul_isUnit_left this
    have := congrArg ((Tᵀ * diagonal (fc m))⁻¹ * ·) a4
    simpa only [← Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.one_mul] using this
  have hd : T = diagonal fun i => T i i := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · rw [diagonal_apply_ne _ hij]
      have := congrFun (congrFun comm i) j
      rw [mul_diagonal, diagonal_mul] at this
      have : T i j * (r j - r i) = 0 := by linear_combination this
      exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 (hr.ne (Ne.symm hij)))
  refine ⟨fun i => T i i, fun i => ?_, by rw [← hd, hE, Matrix.mul_assoc, h1, Matrix.mul_one]⟩
  rw [hd, Sg.pb_diag_diag] at a1
  have := congrFun (diagonal_injective a1) i
  exact mul_self_eq_one_iff.1 (by
    rw [← sq]; exact mul_left_cancel₀ (fc_ne hm i) (by rw [this, mul_one]))

theorem pb_iso_inv {g : SL3 K} (hg : pb (mat g) J = J) : pb (mat g⁻¹) J = J := Sg.pb_inv_of hg

/-- The orbit of the model under the family is large. -/
theorem le_card_orbit [Fintype K] [DecidableEq K] (h2 : (2 : K) ≠ 0) {m : K} (hm : m ≠ 0) {r : Vec3 K}
    (hr : Function.Injective r) :
    Fintype.card (K × K × Kˣ) ≤
      8 * (univ.image fun p : K × K × Kˣ => pb (mat (fam p)) (mdlM m r)).card := by
  rw [← card_univ]
  refine card_le_mul_card_image _ 8 fun M hM => ?_
  obtain ⟨q, -, rfl⟩ := mem_image.1 hM
  let sgn : Vec3 Bool → Vec3 K := fun t i => if t i then 1 else -1
  let back : Vec3 Bool → Mat3 K := fun t => frm m * diagonal (sgn t) * frmI m * mat (fam q)
  refine (card_le_card_of_injOn (t := univ.image back) (fun p => mat (fam p)) ?_
    fun p _ p' _ e => fam_inj h2 (Subtype.ext e)).trans (card_image_le.trans (by simp))
  intro p hp
  have e : pb (mat (fam p)) (mdlM m r) = pb (mat (fam q)) (mdlM m r) := (mem_filter.1 hp).2
  have e1 : pb (mat (fam p * (fam q)⁻¹)) (mdlM m r) = mdlM m r := by
    rw [Sg.pb_mul, e, Sg.pb_inv_cancel]
  have e2 : pb (mat (fam p * (fam q)⁻¹)) J = J := by
    rw [Sg.pb_mul, pb_fam, pb_iso_inv (pb_fam q)]
  obtain ⟨t, ht, et⟩ := stab_mdlM h2 hm hr e2 e1
  refine mem_image.2 ⟨fun i => decide (t i = 1), mem_univ _, ?_⟩
  have : sgn (fun i => decide (t i = 1)) = t := funext fun i => by
    rcases ht i with h | h
    · simp [sgn, h]
    · have : (-1 : K) ≠ 1 := fun e => h2 (by linear_combination -e)
      simp [sgn, h, this]
  simp only [back, this, ← et, ← Sg.mat_mul, inv_mul_cancel_right]

end Field

/-! ### Over `ZMod v` -/

variable {v : ℕ} [hv : Fact v.Prime]

/-- The roots of a generic triple. -/
def rts (l : Vec3 (ZMod v)) : Vec3 (ZMod v) := fun i => Gen.hl (l i) - 1

theorem rts_inj {l : Vec3 (ZMod v)} (h : Gen.GenT l) : Function.Injective (rts l) :=
  fun _ _ e => h.inj (sub_left_injective e)

theorem ev_rts (l : Vec3 (ZMod v)) (z : ZMod v) :
    (cbOf (Gen.coefL l)).ev z = (z - rts l 0) * (z - rts l 1) * (z - rts l 2) := by
  rw [cbOf_ev]; exact Gen.ev_coef _ z

theorem ev_rts_zero (l : Vec3 (ZMod v)) (i : Fin 3) : (cbOf (Gen.coefL l)).ev (rts l i) = 0 := by
  rw [cbOf_ev]; exact Gen.ev_coef_eq_zero.2 ⟨i, rfl⟩

theorem der_rts (l : Vec3 (ZMod v)) :
    (cbOf (Gen.coefL l)).der (rts l 0) = (rts l 0 - rts l 1) * (rts l 0 - rts l 2) := by
  simp only [cbOf, Cb.der, Gen.coefL, Gen.coef, rts]; ring

/-- Detecting residues. -/
def Det (M : Mat3 (ZMod v)) : Prop :=
  ∃ l, Gen.GenT l ∧ (∀ z, chi M z = (cbOf (Gen.coefL l)).ev z) ∧
    ∃ r u, (cbOf (Gen.coefL l)).ev r = 0 ∧ M *ᵥ u = r • J *ᵥ u ∧
      ¬ IsSquare (-((cbOf (Gen.coefL l)).der r * qf J u))

theorem Det.pull {M : Mat3 (ZMod v)} (h : Det M) {g : SL3 (ZMod v)} (hg : pb (mat g) J = J) :
    Det (pb (mat g) M) := by
  obtain ⟨l, hl, hc, r, u, hr, hu, hs⟩ := h
  have e : mat g *ᵥ (mat g⁻¹ *ᵥ u) = u := by rw [mulVec_mulVec, Sg.mat_mul_inv, one_mulVec]
  refine ⟨l, hl, fun z => by rw [chi_pb hg, hc], r, mat g⁻¹ *ᵥ u, hr, ?_, ?_⟩
  · conv_rhs => rw [← hg]
    rw [pb_mv, pb_mv, e, hu, mulVec_smul]
  · rwa [← qf_pb', pb_iso_inv hg]

theorem exists_det (h4 : v % 4 = 1) {l : Vec3 (ZMod v)} (hl : Gen.GenT l) :
    ∃ S : Finset (Mat3 (ZMod v)), v ^ 2 * (v - 1) ≤ 8 * S.card ∧
      ∀ M ∈ S, Det M ∧ (∀ z, chi M z = (cbOf (Gen.coefL l)).ev z) ∧ Mᵀ = M := by
  have h2 := Gen.two_ne h4
  obtain ⟨n, hn⟩ := FiniteField.exists_nonsquare (Gen.char_ne h4)
  have hr := rts_inj hl
  have hd : (cbOf (Gen.coefL l)).der (rts l 0) ≠ 0 := by
    rw [der_rts]
    exact mul_ne_zero (sub_ne_zero.2 (hr.ne (by decide))) (sub_ne_zero.2 (hr.ne (by decide)))
  set d := (cbOf (Gen.coefL l)).der (rts l 0) with hdd
  have hn0 : n ≠ 0 := by rintro rfl; exact hn ⟨0, by simp⟩
  have hm : -n / d ≠ 0 := div_ne_zero (neg_ne_zero.2 hn0) hd
  have hc : ∀ z, chi (mdlM (-n / d) (rts l)) z = (cbOf (Gen.coefL l)).ev z := fun z => by
    rw [chi_mdlM h2 hm, ev_rts]
  have hD : Det (mdlM (-n / d) (rts l)) := by
    refine ⟨l, hl, hc, rts l 0, _, ev_rts_zero l 0, eig_mdlM h2 hm _, ?_⟩
    rw [qf_frm h2, ← hdd, show -(d * (-n / d)) = n by field_simp]; exact hn
  have := le_card_orbit h2 hm hr
  rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card_units_eq_totient,
      Nat.totient_prime hv.out, ← mul_assoc, ← sq] at this
  refine ⟨_, this, fun M hM => ?_⟩
  · obtain ⟨p, -, rfl⟩ := mem_image.1 hM
    exact ⟨hD.pull (pb_fam p), fun z => by rw [chi_pb (pb_fam p), hc],
      Sg.pb_tr (Sg.pb_tr (diagonal_transpose _) _) _⟩

theorem cb_inj (h2 : (2 : ZMod v) ≠ 0) {f f' : ZMod v × ZMod v × ZMod v}
    (h : ∀ z, (cbOf f).ev z = (cbOf f').ev z) : f = f' := by
  obtain ⟨a, b, c⟩ := f; obtain ⟨a', b', c'⟩ := f'
  have h0 := h 0; have h1 := h 1; have h3 := h (-1)
  simp only [cbOf, Cb.ev] at h0 h1 h3
  obtain rfl : c = c' := by linear_combination -h0
  obtain rfl : a = a' := mul_left_cancel₀ h2 (by linear_combination 2 * h0 - h1 - h3)
  obtain rfl : b = b' := by linear_combination h1 - h0
  rfl

/-- The detecting residues in coordinates. -/
def detSet (v : ℕ) [Fact v.Prime] : Finset (V6 (ZMod v)) := univ.filter fun x => Det (sym x)

theorem le_card_detSet (h4 : v % 4 = 1) (hv' : 1000 < v) : v ^ 6 ≤ 2000 * (detSet v).card := by
  have h2 := Gen.two_ne h4
  have key : ∀ f ∈ Gen.genSet v, ∃ S : Finset (V6 (ZMod v)), v ^ 2 * (v - 1) ≤ 8 * S.card ∧
      ∀ x ∈ S, x ∈ detSet v ∧ ∀ z, chi (sym x) z = (cbOf f).ev z := by
    intro f hf
    obtain ⟨l, hl, rfl⟩ := Gen.mem_genSet.1 hf
    obtain ⟨S, hS, hS'⟩ := exists_det h4 hl
    refine ⟨S.image co, hS.trans (Nat.mul_le_mul_left _ ?_), fun x hx => ?_⟩
    · exact (card_image_of_injOn fun M hM M' hM' e => by
        rw [← Cnt.sym_co (hS' M hM).2.2, e, Cnt.sym_co (hS' M' hM').2.2]).ge
    · obtain ⟨M, hM, rfl⟩ := mem_image.1 hx
      obtain ⟨a, b, c⟩ := hS' M hM
      exact ⟨mem_filter.2 ⟨mem_univ _, by rwa [Cnt.sym_co c]⟩, by rwa [Cnt.sym_co c]⟩
  choose! S hS hS' using key
  have hdisj : (Gen.genSet v : Set _).PairwiseDisjoint S := fun f hf f' hf' hne =>
    disjoint_left.2 fun x hx hx' => hne (cb_inj h2 fun z => ((hS' f hf x hx).2 z).symm.trans
      ((hS' f' hf' x hx').2 z))
  have hle : ((Gen.genSet v).biUnion S).card ≤ (detSet v).card := card_le_card fun x hx => by
    obtain ⟨f, hf, hx⟩ := mem_biUnion.1 hx; exact (hS' f hf x hx).1
  rw [card_biUnion hdisj] at hle
  have hsum : (Gen.genSet v).card * (v ^ 2 * (v - 1)) ≤ 8 * ∑ f ∈ Gen.genSet v, (S f).card := by
    rw [mul_sum, ← smul_eq_mul, ← sum_const]; exact sum_le_sum hS
  have hg := Gen.le_card_genSet h4 hv'
  have hhalf : v ^ 3 ≤ 2 * (v ^ 2 * (v - 1)) := by
    calc v ^ 3 = v ^ 2 * v := by ring
      _ ≤ v ^ 2 * (2 * (v - 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  calc v ^ 6 = v ^ 3 * v ^ 3 := by ring
    _ ≤ (100 * (Gen.genSet v).card) * (2 * (v ^ 2 * (v - 1))) := Nat.mul_le_mul hg hhalf
    _ = 200 * ((Gen.genSet v).card * (v ^ 2 * (v - 1))) := by ring
    _ ≤ 200 * (8 * (detSet v).card) :=
      Nat.mul_le_mul_left _ (hsum.trans (Nat.mul_le_mul_left _ hle))
    _ ≤ _ := by omega

end

end CountCover.En
end
