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

-- Copied from an earlier Lean development on quaternion groups from the same proof search.

public import ThinPart.Quaternion.Approx.Open
public import ThinPart.Quaternion.Lattice.Arch

@[expose] public section

set_option linter.all false

/-!
# Indices of principal ideals of the standard order and short vectors
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace GapTheory.QF.Approx

open NumberField IsDedekindDomain Module
open GapTheory.QF.Algebra (Q sc coord emb qinv mul_qinv qinv_mul sc_mul mul_sc)
open GapTheory.QF.Lattice (Idx β castV E E_β β_injective vol abs_det_lmul vol_pos
  exists_short_ker exists_radius)

/-- The index of the range of an injective endomorphism of `ℤ^ι`. -/
theorem index_range_eq {ι : Type} [Fintype ι] [DecidableEq ι] (f : (ι → ℤ) →ₗ[ℤ] (ι → ℤ))
    (hf : Function.Injective f) : f.range.toAddSubgroup.index = (LinearMap.det f).natAbs := by
  have := Submodule.natAbs_det_equiv (LinearMap.range f) (LinearEquiv.ofInjective f hf)
  have e : (LinearMap.range f).subtype ∘ₗ
      AddMonoidHom.toIntLinearMap ((LinearEquiv.ofInjective f hf : _ ≃ₗ[ℤ] _) : _ →+ _) = f :=
    LinearMap.ext fun _ => rfl
  rw [e] at this
  rw [this]; rfl

/-- Comparing an integer endomorphism with its real extension. -/
theorem det_cast {ι : Type} [Fintype ι] [DecidableEq ι] (f : (ι → ℤ) →ₗ[ℤ] (ι → ℤ))
    (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (h : ∀ z, T (castV z) = castV (f z)) :
    LinearMap.det T = LinearMap.det f := by
  rw [← LinearMap.det_toMatrix', ← LinearMap.det_toMatrix', Int.cast_det]
  congr 1
  ext i j
  have : (Pi.single j 1 : ι → ℝ) = castV (Pi.single j 1) := by
    funext l; by_cases hl : l = j <;> simp [castV, hl]
  simp only [LinearMap.toMatrix'_apply, Matrix.map_apply, this, h, castV]

variable {k : Type} [Field k] [NumberField k]

/-- The volume distortion attached to `ν`. -/
def vl (ν : k) : ℝ := vol (mixedEmbedding k ν)

theorem vl_mul (x y : k) : vl (x * y) = vl x * vl y := by
  simp only [vl, vol, map_mul]; ring

theorem vl_nat (n : ℕ) : vl (n : k) = ((n ^ (finrank ℝ (mixedEmbedding.mixedSpace k) * 2) : ℕ)) := by
  simp only [vl, vol, map_natCast, _root_.Algebra.norm_natCast]; push_cast; ring

theorem itg_of_isIntegral {x : k} (h : IsIntegral ℤ x) : Itg x := itg_coe ⟨x, h⟩

theorem Itg.isIntegral {x : k} (h : Itg x) : IsIntegral ℤ x := by
  obtain ⟨y, rfl⟩ := h.exists; exact y.2

namespace Ctx

variable {X : Ctx k}

variable (X) in
abbrev lat : (Idx k → ℤ) →+ X.D := β X.a X.b

variable (X) in
abbrev inf : X.D →+* GapTheory.QF.Lattice.V X.a X.b := GapTheory.QF.Lattice.ι X.a X.b

theorem inO_lat (z : Idx k → ℤ) : InO (X.lat z) :=
  inO_iff.2 fun i => itg_of_isIntegral (GapTheory.QF.Lattice.isIntegral_coord_β z i)

theorem InO.exists_lat {x : X.D} (h : InO x) : ∃ z, X.lat z = x :=
  GapTheory.QF.Lattice.exists_β fun i => (inO_iff.1 h i).isIntegral

theorem InO.mul {x y : X.D} (hx : InO x) (hy : InO y) : InO (x * y) := fun v => (hx v).mul1 (hy v)

/-- Left multiplication by an element of the standard order, in coordinates. -/
theorem exists_lmul {z : X.D} (hz : InO z) :
    ∃ f : (Idx k → ℤ) →ₗ[ℤ] (Idx k → ℤ), ∀ w, X.lat (f w) = z * X.lat w := by
  choose f hf using fun w => ((hz.mul (inO_lat w)).exists_lat)
  exact ⟨(AddMonoidHom.mk' f fun u w => β_injective (a := X.a) (b := X.b) (by
    change X.lat _ = X.lat _
    rw [map_add, hf, hf, hf, map_add, mul_add])).toIntLinearMap, hf⟩

/-- `[O : z O] = vl (nrd z)`. -/
theorem exists_index {z : X.D} (hz : InO z) (h0 : nrd z ≠ 0) :
    ∃ I : AddSubgroup (Idx k → ℤ), (I.index : ℝ) = vl (nrd z) ∧
      ∀ w, w ∈ I ↔ ∃ u, X.lat w = z * X.lat u := by
  classical
  obtain ⟨f, hf⟩ := exists_lmul hz
  have hinj : Function.Injective f := fun u w h => β_injective (a := X.a) (b := X.b) (by
    have := congrArg (fun w => qinv z * X.lat w) h
    simpa only [hf, ← mul_assoc, qinv_mul h0, one_mul] using this)
  refine ⟨f.range.toAddSubgroup, ?_, fun w => ⟨?_, ?_⟩⟩
  · have h1 := det_cast f (GapTheory.QF.Lattice.lmul (X.inf z)) fun w => by
      rw [← E_β (a := X.a) (b := X.b), ← E_β (a := X.a) (b := X.b), GapTheory.QF.Lattice.lmul_apply, hf, map_mul (GapTheory.QF.Lattice.ι X.a X.b)]
    rw [index_range_eq f hinj, vl, ← GapTheory.QF.nrd_qmap, ← abs_det_lmul X.a_ne X.b_ne, h1,
      Nat.cast_natAbs, Int.cast_abs]
  · rintro ⟨u, rfl⟩; exact ⟨u, hf u⟩
  · rintro ⟨u, hu⟩; exact ⟨u, β_injective ((hf u).trans hu.symm)⟩

/-- A sublattice containing `z O` and `n O`, where `nrd z = s n` with `s` prime to `n`, has
index at most `vl n`. -/
theorem index_le {z : X.D} (hz : InO z) {s n : ℕ} (hs : 0 < s) (hn : 0 < n)
    (hsn : Nat.Coprime s n) (hnz : nrd z = s * n) (I : AddSubgroup (Idx k → ℤ))
    (h1 : ∀ w u, X.lat w = z * X.lat u → w ∈ I)
    (h2 : ∀ w u, X.lat w = sc (n : k) * X.lat u → w ∈ I) :
    I.index ≠ 0 ∧ (I.index : ℝ) ≤ vl (n : k) := by
  have hs0 : (s : k) ≠ 0 := Nat.cast_ne_zero.2 hs.ne'
  have hn0 : (n : k) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  obtain ⟨I₁, e₁, m₁⟩ := exists_index hz (by rw [hnz]; exact mul_ne_zero hs0 hn0)
  obtain ⟨I₂, e₂, m₂⟩ := exists_index (z := (sc (n : k) : X.D)) (fun v => at_sc (itg_nat n v))
    (by rw [GapTheory.QF.Algebra.nrd_sc]; exact pow_ne_zero _ hn0)
  have d₁ := AddSubgroup.index_dvd_of_le (H := I₁) (K := I) fun w hw =>
    let ⟨u, hu⟩ := (m₁ w).1 hw; h1 w u hu
  have d₂ := AddSubgroup.index_dvd_of_le (H := I₂) (K := I) fun w hw =>
    let ⟨u, hu⟩ := (m₂ w).1 hw; h2 w u hu
  set d := finrank ℝ (mixedEmbedding.mixedSpace k) * 2
  rw [hnz, vl_mul, vl_nat, vl_nat] at e₁
  rw [GapTheory.QF.Algebra.nrd_sc, ← Nat.cast_pow, vl_nat] at e₂
  have e₁' : I₁.index = s ^ d * n ^ d := by exact_mod_cast e₁
  have e₂' : I₂.index = (n ^ 2) ^ d := by exact_mod_cast e₂
  rw [e₁'] at d₁; rw [e₂'] at d₂
  have hc : Nat.Coprime I.index (s ^ d) :=
    Nat.Coprime.coprime_dvd_left d₂ ((hsn.symm.pow_left 2).pow _ _)
  have d₃ := hc.dvd_of_dvd_mul_left d₁
  have hpos : 0 < n ^ d := pow_pos hn _
  refine ⟨(Nat.pos_of_dvd_of_pos d₃ hpos).ne', ?_⟩
  rw [vl_nat]; exact_mod_cast Nat.le_of_dvd hpos d₃

variable (X) in
/-- Uniformly short vectors in lattices of covolume at most `1`. -/
theorem exists_short : ∃ C : ℝ, ∀ (e : X.D) (I : AddSubgroup (Idx k → ℤ)), nrd e ≠ 0 →
    I.index ≠ 0 → I.index * vl (nrd e) ≤ 1 →
    ∃ w ∈ I, w ≠ 0 ∧ GapTheory.QF.Lattice.sz (X.inf (e * X.lat w)) ≤ C := by
  obtain ⟨r, hr, hv⟩ := exists_radius (ι := Idx k) 1
  refine ⟨2 * r, fun e I he hI hle => ?_⟩
  let _ := I.fintypeOfIndexNeZero hI
  have hdet : |LinearMap.det (GapTheory.QF.Lattice.lmul (X.inf e))| = vl (nrd e) := by
    rw [abs_det_lmul X.a_ne X.b_ne, GapTheory.QF.nrd_qmap]; rfl
  have hcard : (Fintype.card ((Idx k → ℤ) ⧸ I) : ℝ) = I.index := by
    rw [AddSubgroup.index, Nat.card_eq_fintype_card]
  obtain ⟨w, hw, hc, hn⟩ := exists_short_ker (QuotientAddGroup.mk' I) (GapTheory.QF.Lattice.lmul (X.inf e))
    (abs_pos.1 (hdet ▸ vol_pos he)) hr (by rw [hdet, hcard]; exact hle.trans_lt hv)
  refine ⟨w, (QuotientAddGroup.eq_zero_iff w).1 hc, hw, ?_⟩
  rwa [← E_β (a := X.a) (b := X.b), GapTheory.QF.Lattice.lmul_apply, ← map_mul] at hn

end Ctx

end GapTheory.QF.Approx

end
