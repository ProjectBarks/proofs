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

public import OddDegreeKernel.Forms.Pairs
public import OddDegreeKernel.Forms.Reps
import all OddDegreeKernel.Forms.Pairs
import all OddDegreeKernel.Forms.Reps

/-!
# Encoding bad members by pairs of forms
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace LayerPart.Enc

open Matrix Polynomial NumberField Module Inputs LayerPart.Pencil LayerPart.Lift LayerPart.Gen
open LayerPart.Gen.Fld LayerPart.Density LayerPart.Forms

noncomputable section

section Transport
variable {n : ℕ} {R : Req n}

theorem good_move {F : Fam R} {p : ℕ} {A U h k : Mat n (ZMod p)} (hG : Good F p A U)
    (hhk : h * k = 1) (hkh : k * h = 1) : Good F p (kᵀ * A * k) (h * U * k) := by
  have hU : h * U * k * h = h * U := by rw [mul_assoc, hkh, mul_one]
  have hU' : U * k = k * (h * U * k) := by rw [← mul_assoc, ← mul_assoc, hkh, one_mul]
  unfold Good at *
  by_cases hQ : p ∈ R.Qv
  · rw [ite_eq_left hQ] at hG ⊢
    obtain ⟨K, h1, h2⟩ := hG
    refine ⟨h * K, ?_, ?_⟩
    · rw [← mul_assoc, hU, mul_assoc, h1, mul_assoc]
    · rw [← h2]
      calc (h * K)ᵀ * (kᵀ * A * k) * (h * K) = ((k * h) * K)ᵀ * A * ((k * h) * K) := by
            simp only [transpose_mul, mul_assoc]
        _ = _ := by rw [hkh, one_mul]
  · rw [ite_eq_right hQ] at hG ⊢
    refine ⟨hG.1, hG.2.1, hG.2.2.1.congr hU', ?_⟩
    have := aeval_mul_eq hU (castP (ZMod p) (F.res p))
    rw [hG.2.2.2, mul_zero] at this
    rw [← mul_one (aeval _ _), ← hhk, ← mul_assoc, this, zero_mul]

theorem adj_move {A h k : Mat n ℤ} (hA : A.det = 1) (hhk : h * k = 1) (hkh : k * h = 1)
    (M : Mat n ℤ) : (kᵀ * A * k).adjugate * (kᵀ * M * k) = h * (A.adjugate * M) * k := by
  have h1 : (kᵀ * A * k) * (h * A.adjugate * hᵀ) = 1 := by
    calc (kᵀ * A * k) * (h * A.adjugate * hᵀ) = kᵀ * (A * (k * h) * A.adjugate) * hᵀ := by
          simp only [mul_assoc]
      _ = (h * k)ᵀ := by rw [hkh, mul_one, self_mul_adj hA, mul_one, transpose_mul]
      _ = 1 := by rw [hhk, transpose_one]
  have h2 : (kᵀ * A * k).det = 1 := by
    have := congrArg det h1
    rw [det_mul, det_one] at this
    have e : (kᵀ * A * k).det = k.det * k.det := by simp [hA]
    rw [e] at this ⊢
    rcases Int.isUnit_iff.1 (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left
      (this ▸ isUnit_one : IsUnit (k.det * k.det * _)))) with e' | e' <;> simp [e']
  have h3 : (kᵀ * A * k).adjugate = h * A.adjugate * hᵀ := by
    rw [← mul_one (kᵀ * A * k).adjugate, ← h1, ← mul_assoc, adj_mul_self h2, one_mul]
  rw [h3]
  calc h * A.adjugate * hᵀ * (kᵀ * M * k) = h * A.adjugate * (k * h)ᵀ * M * k := by
        simp only [transpose_mul, mul_assoc]
    _ = _ := by rw [hkh, transpose_one, mul_one, mul_assoc h]

theorem cond_move {F : Fam R} {A B h k : Mat n ℤ} (hA : A.det = 1) (hhk : h * k = 1)
    (hkh : k * h = 1) (hc : Cond F A B) : Cond F (kᵀ * A * k) (kᵀ * B * k) := by
  obtain ⟨M, hM, rfl, hL⟩ := hc
  refine ⟨kᵀ * M * k, isSymm_congr hM k, ?_, fun p hp => ?_⟩
  · rw [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]
  · unfold Loc
    rw [adj_move hA hhk hkh, castM_mul, castM_mul, castM_mul, castM_mul, castM_transpose]
    exact good_move (hL p hp) (by rw [← castM_mul, hhk, castM_one])
      (by rw [← castM_mul, hkh, castM_one])

end Transport

section Cover
variable {r : ℕ} {R : Req (2 * r + 1)}

theorem irr_of_mem (hr : 2 ≤ r) (F : Fam R) {η X : ℝ} {g : ℤ[X]}
    (hg : Member R η F.N X g) : Irreducible g := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2 : 2 ∈ F.N.primeFactors :=
    Nat.mem_primeFactors.2 ⟨Nat.prime_two, F.small 2 Nat.prime_two (by omega), F.fits.1⟩
  exact hg.monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) g
    (hg.inert 2 h2 fun h => by have := (R.adm 2 h).2.1; omega)

theorem exists_unit {L : Type} [Field L] [NumberField L] {y : 𝓞 L}
    (hy : Algebra.norm ℚ (y : L) = 1) : ∃ t : (𝓞 L)ˣ, (t : 𝓞 L) = y := by
  have : Algebra.norm ℤ y = 1 := by
    have h := Algebra.coe_norm_int y
    rw [hy] at h; exact_mod_cast h
  have hu : IsUnit y := by
    rw [← Ideal.span_singleton_eq_top, ← Ideal.absNorm_eq_one_iff, Ideal.absNorm_span_singleton,
      this]; rfl
  exact ⟨hu.unit, rfl⟩

/-- The pair attached to a bad member, in the power basis. -/
theorem exists_pair (hr : 2 ≤ r) (F : Fam R) {η X : ℝ} {g : ℤ[X]} (hF : F.Mem g)
    (hg : Member R η F.N X g) (hD : ¬ Detected R g) :
    ∃ A B : Mat (2 * r + 1) ℤ, Unimod A ∧ Unimod B ∧ Cond F A B ∧
      (A.adjugate * B).charpoly = fPoly F.N g ∧ Admissible (castM ℚ A) (castM ℚ B) := by
  unfold Detected at hD
  push Not at hD
  obtain ⟨L, _, _, u, hu, hD⟩ := hD
  obtain ⟨hreal, hΩ, hidx⟩ := hg.props L u hu
  have hodd : Odd (2 * r + 1) := ⟨r, rfl⟩
  have hn : 0 < 2 * r + 1 := by omega
  let E : Fld (2 * r + 1) g L := ⟨u, hg.monic, hg.deg, irr_of_mem hr F hg, hu.1, hu.2⟩
  have hN := F.fits.1
  have h0 := hF.2.2.1
  have hT := det_tq E hN h0
  have hrk : rk (2 * r + 1) = r := by unfold rk; omega
  have hI : Odd (idx u) := by
    rw [Nat.odd_iff, ← Nat.two_dvd_ne_zero]
    intro h2
    have := (hidx 2 (Nat.mem_primeFactors.2 ⟨Nat.prime_two, h2, E.idx_ne_zero⟩)).1
    omega
  obtain ⟨t, ht⟩ := exists_unit (y := aeval u (tq F.N)) (by
    rw [coe_aeval]; change Algebra.norm ℚ (aeval E.x _) = 1; rw [E.norm_aeval, hT]; simp)
  obtain ⟨s, hs1, hsZ, hs2, hs3⟩ := NonExc.exists_nonexc hr hu.1
    (Algebra.adjoin ℤ ({u} : Set (𝓞 L))) hI (by rw [hrk] at hΩ; exact hΩ) t
  obtain ⟨q, hq⟩ := E.exists_poly hsZ
  have hqs : aeval E.x q = (s : L) := by
    change _ = ((s : 𝓞 L) : L); rw [← hq]; exact (coe_aeval u q).symm
  have hqt : aeval E.x (tq F.N) = (t : L) := by
    change _ = ((t : 𝓞 L) : L); rw [ht]; exact (coe_aeval u _).symm
  have hqd : (mat (2 * r + 1) g q).det = 1 := by
    have := E.norm_aeval q; rw [hqs, hs1] at this; exact_mod_cast this.symm
  have hA : (frm (2 * r + 1) g q).det = 1 := (det_frm hodd q).trans hqd
  have hsq : ∀ v ∈ R.Qv, ∀ z : ZMod v, (castP (ZMod v) g).eval z = 0 →
      IsSquare ((castP (ZMod v) q).eval z) := fun v hv z hz => by
    have hvp := (R.adm v hv).1
    have : Fact v.Prime := ⟨hvp⟩
    obtain ⟨ρ, hρ⟩ := E.exists_red (v := v) (fun hd => (hidx v (Nat.mem_primeFactors.2
      ⟨hvp, hd, E.idx_ne_zero⟩)).2.1 (Nat.dvd_of_mem_primeFactors (mem_of_mem_Qv F hv))) z hz
    rw [← hρ, hq]
    by_contra hns
    exact hD s ⟨hs1, hsZ, v, hv, ρ, hns⟩
  refine ⟨_, _, ⟨frm_isSymm hg.monic hg.deg hn q, hA⟩,
    ⟨?_, by rw [det_mul, hA, hT, one_mul]⟩,
    ⟨_, ?_, (add_smul_eq _ _).symm, fun p hp => loc_frm F hF hn hA hsq hp⟩,
    by rw [adj_frm_mul hA, charpoly_tq E hN],
    admissible_frm E (by omega) hN h0 hqd (hqs ▸ hs2) (hqs ▸ hqt ▸ hs3)⟩
  · rw [frm_mul]; exact frm_isSymm hg.monic hg.deg hn _
  · rw [frm_mul_cmp]; exact frm_isSymm hg.monic hg.deg hn _

/-- Move a pair to a representative. -/
theorem move_pair (F : Fam R) {A A' B γ : Mat (2 * r + 1) ℤ} {f : ℤ[X]} (hA : Unimod A)
    (hB : Unimod B) (hc : Cond F A B) (hf : (A.adjugate * B).charpoly = f)
    (hadm : Admissible (castM ℚ A) (castM ℚ B)) (hγ : γ.det = 1) (hγA : γᵀ * A' * γ = A) :
    ∃ B' : Mat (2 * r + 1) ℤ, Unimod B' ∧ castM _ B' ∈ Phi F A' ∧
      (A'.adjugate * B').charpoly = f ∧ Admissible (castM ℚ A') (castM ℚ B') := by
  have h1 := self_mul_adj hγ
  have h2 := adj_mul_self hγ
  set k := γ.adjugate
  have hk : k.det = 1 := by
    have := congrArg det h1; rwa [det_mul, hγ, one_mul, det_one] at this
  obtain rfl : A' = kᵀ * A * k := by
    rw [← hγA]
    calc A' = (γ * k)ᵀ * A' * (γ * k) := by rw [h1]; simp
      _ = _ := by simp only [transpose_mul, mul_assoc]
  have hB' : Unimod (kᵀ * B * k) := ⟨isSymm_congr hB.1 k, by simp [hk, hB.2]⟩
  refine ⟨_, hB', mem_Phi (isSymm_congr hA.1 k) hB' (cond_move hA.2 h1 h2 hc), ?_, ?_⟩
  · rw [adj_move hA.2 h1 h2, charpoly_mul_comm, ← mul_assoc, h2, one_mul, hf]
  · simp only [castM_mul, castM_transpose]
    exact admissible_congr (by rw [det_castM, hk]; simp) (by rw [det_castM, hA.2]; simp)
      (by rw [det_castM, hB.2]; simp) hadm

theorem encode_aux (hr : 2 ≤ r) : Encode (2 * r + 1) := by
  have hodd : Odd (2 * r + 1) := ⟨r, rfl⟩
  obtain ⟨Rep, hRep, hcov⟩ := Reps.exists_reps hodd
  refine ⟨Rep, slack (2 * r + 1) 2, 1 / 2, by norm_num, by norm_num,
    fun A hA => ⟨hRep A hA, Reps.exists_anu hodd (hRep A hA)⟩, fun R F => ⟨?_⟩⟩
  exact
    { q := F.N * rad F.N
      q_pos := (q_pos F).ne'
      Φ := Phi F
      unimod := fun _ _ _ h => unimod_of_mem_Phi h
      density := fun A hA => dens_Phi_le hr F (hRep A hA)
      stable := fun A hA _ _ _ hg hB h => stable_Phi (hRep A hA) hg hB h
      cover := fun η X g hF hg hD => by
        obtain ⟨A, B, hA, hB, hc, hf, hadm⟩ := exists_pair hr F hF hg hD
        obtain ⟨A', hA', γ, hγ, hγA⟩ := hcov A hA
        exact ⟨A', hA', move_pair F hA hB hc hf hadm hγ hγA⟩ }

end Cover

end
end LayerPart.Enc

/-- Every family has an encoding by pairs of forms, over finitely many forms `A`. -/
theorem LayerPart.encode : Inputs.Contract.Encode := by
  rintro n ⟨⟨r, rfl⟩, h5⟩
  exact LayerPart.Enc.encode_aux (by omega)
