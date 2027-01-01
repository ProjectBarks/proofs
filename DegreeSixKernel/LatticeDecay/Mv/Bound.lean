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
public import DegreeSixKernel.KernelCore.Ord.Level
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # At an anisotropic place `G_v` is covered by finitely many cosets of `K_v(n)` -/

set_option autoImplicit false
set_option linter.all false

namespace LatticeDecay.Mv

open DegreeSixKernel Filter Topology KernelCore KernelCore.Ord

noncomputable section

variable {Z : Setup} {v : Place}

variable (Z v) in
/-- The reduced norm in coordinates. -/
def nrdC (c : Ix Z → Kv v) : Kv v := MvPolynomial.eval₂ (algebraMap ℚ (Kv v)) c (npoly Z)

theorem continuous_nrdC : Continuous (nrdC Z v) := by
  unfold nrdC
  induction npoly Z using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval₂_C]; exact continuous_const
  | add p q hp hq => simp only [MvPolynomial.eval₂_add]; exact hp.add hq
  | mul_X p i hp => simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
                    exact hp.mul (continuous_apply i)

/-- On the primitive vectors the reduced norm is bounded below. -/
theorem exists_nrdC_bound (hv : Anisotropic Z.D v) : ∃ k : ℕ, ∀ c : Ix Z → Kv v,
    (∀ i, VDeep v 0 (c i)) → VDeep v k (nrdC Z v c) → ∀ i, VDeep v 1 (c i) := by
  by_contra H
  push Not at H
  let t : ℕ → Set (Ix Z → Kv v) := fun k ↦
    {c | (∀ i, VDeep v 0 (c i)) ∧ ¬ (∀ i, VDeep v 1 (c i))} ∩ nrdC Z v ⁻¹' {x | VDeep v k x}
  have h0 : IsClosed {c : Ix Z → Kv v | ∀ i, VDeep v 0 (c i)} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ (isClosed_vdeep (v := v) 0).preimage (continuous_apply (A := fun _ : Ix Z ↦ Kv v) i)
  have h1 : IsOpen {c : Ix Z → Kv v | ∀ i, VDeep v 1 (c i)} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦ (isOpen_vdeep (v := v) 1).preimage (continuous_apply (A := fun _ : Ix Z ↦ Kv v) i)
  have hcl : ∀ k, IsClosed (t k) := fun k ↦
    (h0.inter h1.isClosed_compl).inter ((isClosed_vdeep k).preimage continuous_nrdC)
  have hc0 : IsCompact (t 0) :=
    (isCompact_univ_pi fun _ : Ix Z ↦ isCompact_vdeep (v := v) 0).of_isClosed_subset (hcl 0)
      fun c hc i _ ↦ hc.1.1 i
  obtain ⟨c, hc⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t
    (fun k c hc ↦ ⟨hc.1, vd_mono hc.2 (by omega)⟩)
    (fun k ↦ let ⟨c, a, b, d⟩ := H k; ⟨c, ⟨a, fun h ↦ let ⟨i, hi⟩ := d; hi (h i)⟩, b⟩) hc0 hcl
  rw [Set.mem_iInter] at hc
  have hz : nrdC Z v c = 0 := eq_zero_of_forall_vdeep fun k ↦ (hc k).2
  set x := (co (Kv v)).symm c with hx
  have hcx : co (Kv v) x = c := LinearEquiv.apply_symm_apply _ _
  have hx0 : x ≠ 0 := fun h ↦ (hc 0).1.2 fun i ↦ by
    rw [← hcx, h, map_zero]; exact vdeep_null _
  have := ((hv x hx0).map nrdB).ne_zero
  exact this (by rw [nrdB_apply, hcx]; exact hz)

/-- At an anisotropic place the elements of norm one are bounded. -/
theorem exists_bound (hv : Anisotropic Z.D v) : ∃ k : ℕ, ∀ g : Z.Gv v, Dp v (-k) (Z.lval g) := by
  classical
  obtain ⟨k, hk⟩ := exists_nrdC_bound hv
  refine ⟨k, fun g ↦ Cd.dp ?_⟩
  by_contra H
  have hex : ∃ j : ℕ, Cd v (-(j : ℤ)) (Z.lval g) := exists_cd _
  have hj := Nat.find_spec hex
  have hjk : k < Nat.find hex := by
    by_contra h
    exact H fun i ↦ vd_mono (hj i) (by omega)
  have hval := valued_pw (v := v) (Nat.find hex)
  set c : Kv v := pw v (Nat.find hex)
  have hcd : ∀ i, co (Kv v) (c • Z.lval g) i = c * co (Kv v) (Z.lval g) i := fun i ↦ by
    rw [map_smul]; rfl
  have hA : ∀ i, VDeep v 0 (co (Kv v) (c • Z.lval g) i) := fun i ↦ by
    rw [hcd]; simpa using (vdeep_mul_of_eq hval).2 (hj i)
  have hB : VDeep v k (nrdC Z v (co (Kv v) (c • Z.lval g))) := by
    change VDeep v k (nrdB _)
    rw [nrdB_smul, nrdB_lval, mul_one]
    have : VDeep v ((Nat.find hex * Z.n : ℕ) : ℤ) (c ^ Z.n) := by
      rw [show c ^ Z.n = pw v (Nat.find hex * Z.n) from (pow_mul _ _ _).symm]
      exact vdeep_self (valued_pw _)
    refine vd_mono this (Int.ofNat_le.2 (hjk.le.trans ?_))
    exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (n_ne Z))
  refine Nat.find_min hex (m := Nat.find hex - 1) (by omega) fun i ↦ ?_
  have := hk _ hA hB i
  rw [hcd, show (1 : ℤ) = Nat.find hex + (1 - Nat.find hex) by ring, vdeep_mul_of_eq hval] at this
  exact vd_mono this (by omega)

/-- At an anisotropic place `K_v(n)` has finite index in `G_v`. -/
theorem exists_cover_an (hv : Anisotropic Z.D v) (n : ℕ) :
    ∃ T : Finset (Z.Gv v), ∀ g, ∃ c ∈ T, c⁻¹ * g ∈ Ksub Z v n := by
  classical
  obtain ⟨k, hk⟩ := exists_bound hv
  have hN : nv v ^ (2 * k + n) ≠ 0 := pow_ne_zero _ (nv_ne_zero v)
  obtain ⟨T, hT⟩ := exists_reps (Z := Z) hN
  have hsc : ∀ g : Z.Gv v, Dp v 0 (pw v k • Z.lval g) := fun g ↦ by
    simpa using (dp_smul_of_eq (valued_pw k)).2 (hk g)
  let P : Z.D → Z.Gv v → Prop := fun t g ↦
    Dp v (2 * k + n : ℕ) (pw v k • Z.lval g - Z.loc v t)
  refine ⟨T.image fun t ↦ if h : ∃ g, P t g then h.choose else 1, fun g ↦ ?_⟩
  obtain ⟨y, hy, hd⟩ := exists_near (hsc g) (2 * k + n : ℕ)
  obtain ⟨t, ht, he⟩ := hT y hy
  have hg' : P t g := by
    change Dp v _ _
    rw [← sub_add_sub_cancel _ (Z.loc v y), ← map_sub]
    exact hd.add (((inNO_iff' hN _).1 he v).mono (Int.ofNat_le.2 (le_ordN_nv_pow v _)))
  have hP : ∃ g, P t g := ⟨g, hg'⟩
  refine ⟨hP.choose, Finset.mem_image.2 ⟨t, ht, dite_eq_left hP⟩, ?_⟩
  have h1 : Dp v ((2 * k + n : ℕ) : ℤ) (pw v k • (Z.lval g - Z.lval hP.choose)) := by
    rw [smul_sub, ← sub_sub_sub_cancel_right _ _ (Z.loc v t)]; exact Dp.sub hg' hP.choose_spec
  rw [show ((2 * k + n : ℕ) : ℤ) = k + (k + n) by push_cast; ring,
    dp_smul_of_eq (valued_pw k)] at h1
  change Dp v n _
  rw [lval_mul, ← lval_inv_mul hP.choose, ← mul_sub]
  simpa using (hk _).mul h1

end

end LatticeDecay.Mv
end
