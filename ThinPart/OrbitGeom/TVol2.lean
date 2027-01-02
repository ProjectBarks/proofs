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

public import ThinPart.OrbitGeom.TVol

@[expose] public section

set_option linter.all false

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option autoImplicit false
set_option linter.style.openClassical false

namespace OrbitGeom.Tor

open Module
open scoped Classical

noncomputable section

open AddSubgroup

section
variable {A B : Type} [AddCommGroup A] [Module.Free ℤ A] [Module.Finite ℤ A] [AddCommGroup B]
  [Module.Free ℤ B] [Module.Finite ℤ B]
  {ι κ : Type} [Fintype ι] [Fintype κ] {V W : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
  [Module ℝ W]

/-- A quasi-retraction onto a subgroup. -/
theorem exists_qret (S : AddSubgroup A) :
    ∃ (n : ℕ) (r : A →+ A), n ≠ 0 ∧ (∀ x, r x ∈ S) ∧ ∀ x ∈ S, r x = n • x := by
  obtain ⟨m, F⟩ := S.toIntSubmodule.smithNormalForm (bas A)
  have ha : ∀ i, F.a i ≠ 0 := fun i h => F.bN.ne_zero i (Subtype.ext (by rw [F.snf, h, zero_smul]; rfl))
  let N : ℤ := ∏ i, F.a i
  have hN : N ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => ha i
  let r : A →ₗ[ℤ] A := ∑ i, (F.bM.coord (F.f i)).smulRight ((N / F.a i * N.sign) • (F.bN i : A))
  have hr : ∀ x, r x = ∑ i, F.bM.repr x (F.f i) • (N / F.a i * N.sign) • (F.bN i : A) := fun x => by
    simp [r, LinearMap.sum_apply]
  refine ⟨N.natAbs, r.toAddMonoidHom, Int.natAbs_ne_zero.2 hN, fun x => ?_, fun x hx => ?_⟩
  · change r x ∈ S
    rw [hr]; exact sum_mem fun i _ => zsmul_mem (zsmul_mem (F.bN i).2 _) _
  · change r x = _
    have : ∀ y : S.toIntSubmodule, r y = N.natAbs • (y : A) := fun y => by
      have e : r ∘ₗ S.toIntSubmodule.subtype = (N.natAbs : ℤ) • S.toIntSubmodule.subtype :=
        F.bN.ext fun i => by
          rw [LinearMap.comp_apply, Submodule.subtype_apply, hr, Finset.sum_eq_single i]
          · rw [F.snf i, map_zsmul, Finsupp.smul_apply, Basis.repr_self, Finsupp.single_eq_same,
              smul_eq_mul, mul_one, smul_smul, ← mul_assoc, Int.mul_ediv_cancel' (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)),
              mul_comm, Int.sign_mul_self, LinearMap.smul_apply, Submodule.subtype_apply, F.snf i]
          · intro j _ hj
            rw [F.snf i, map_zsmul, Finsupp.smul_apply, Basis.repr_self,
              Finsupp.single_eq_of_ne (F.f.injective.ne hj), smul_zero, zero_smul]
          · simp
      rw [← natCast_zsmul]; exact LinearMap.congr_fun e y
    exact this ⟨x, hx⟩

/-- Every functional on a subgroup extends up to a scalar. -/
theorem exists_ext {S : AddSubgroup A} (l : S →+ ℤ) :
    ∃ (n : ℕ) (L : A →+ ℤ), n ≠ 0 ∧ ∀ x : S, L x = n * l x := by
  obtain ⟨n, r, hn, h1, h2⟩ := exists_qret S
  exact ⟨n, l.comp (r.codRestrict S h1), hn, fun x => by
    change l ⟨r x, _⟩ = _
    rw [show (⟨r x, h1 x⟩ : S) = n • x from Subtype.ext (h2 x x.2), map_nsmul, nsmul_eq_mul]⟩

theorem Dsc.of_ext {e : A →+ V} {S : AddSubgroup A}
    (h : ∀ l : S →+ ℤ, ∃ (n : ℕ) (L : V →ₗ[ℝ] ℝ), n ≠ 0 ∧ ∀ x : S, L (e x) = n * l x) : Dsc e S :=
  fun l => by
    obtain ⟨n, L, hn, hL⟩ := h l
    refine ⟨(n : ℝ)⁻¹ • L, fun x => ?_⟩
    rw [LinearMap.smul_apply, hL, smul_eq_mul, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hn)]

/-- `e` embeds the whole group as a lattice. -/
def Emb' (e : A →+ V) : Prop := ∀ l : A →+ ℤ, ∃ L : V →ₗ[ℝ] ℝ, ∀ x, L (e x) = l x

theorem Emb'.dsc {e : A →+ V} (h : Emb' e) (S : AddSubgroup A) : Dsc e S := Dsc.of_ext fun l => by
  obtain ⟨n, L, hn, hL⟩ := exists_ext l
  obtain ⟨L', hL'⟩ := h L
  exact ⟨n, L', hn, fun x => by rw [hL', hL]; push_cast; rfl⟩

theorem Emb'.inj {e : A →+ V} (h : Emb' e) : Function.Injective e :=
  (injective_iff_map_eq_zero e).2 fun x hx => (bas A).repr.injective (Finsupp.ext fun i => by
    obtain ⟨L, hL⟩ := h (co (bas A) i)
    have := hL x
    rw [hx, map_zero] at this
    simpa [co] using this.symm)

theorem Emb'.of_basis {e : A →+ V} (b : Basis ι ℤ A) (p : V →ₗ[ℝ] (ι → ℝ))
    (hp : ∀ i, p (e (b i)) = std ι i) : Emb' e := fun l => by
  refine ⟨Fintype.linearCombination ℝ (fun i => (l (b i) : ℝ)) ∘ₗ p, fun x => ?_⟩
  conv_lhs => rw [← b.sum_repr x]
  conv_rhs => rw [← b.sum_repr x, map_sum]
  rw [map_sum, map_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, map_zsmul, map_zsmul, LinearMap.comp_apply, hp, Fintype.linearCombination_apply]
  simp [std]

theorem Dsc.mono {e : A →+ V} {S T : AddSubgroup A} (h : Dsc e S) (hle : T ≤ S) : Dsc e T :=
  Dsc.of_ext fun l => by
    obtain ⟨n, L, hn, hL⟩ := exists_ext (A := S) (S := T.addSubgroupOf S)
      (l.comp (addSubgroupOfEquivOfLe hle).toAddMonoidHom)
    obtain ⟨L', hL'⟩ := h L
    exact ⟨n, L', hn, fun x => (hL' ⟨x, hle x.2⟩).trans (by
      rw [hL ⟨⟨x, hle x.2⟩, x.2⟩]; push_cast; rfl)⟩

theorem Dsc.of_idx {e : A →+ V} {S T : AddSubgroup A} (h : Dsc e T) (hle : T ≤ S)
    (h0 : T.relIndex S ≠ 0) : Dsc e S := Dsc.of_ext fun l => by
  obtain ⟨L, hL⟩ := h (l.comp (inclusion hle))
  refine ⟨_, (T.relIndex S : ℝ) • L, h0, fun x => ?_⟩
  have := hL ⟨_, nsmul_mem_of_idx (T := T) x.1 x.2⟩
  change L (e (_ • (x : A))) = (l (T.relIndex S • x) : ℤ) at this
  rwa [map_nsmul, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast] at this

theorem Dsc.comp {e : B →+ V} {S : AddSubgroup A} (φ : A →+ B) (hφ : ∀ x ∈ S, φ x = 0 → x = 0)
    (h : Dsc e (S.map φ)) : Dsc (e.comp φ) S := fun l => by
  obtain ⟨L, hL⟩ := h (l.comp (mapE φ S hφ).symm.toAddMonoidHom)
  exact ⟨L, fun x => (hL (mapE φ S hφ x)).trans (by simp)⟩

theorem Dsc.of_comp {e : B →+ V} {S : AddSubgroup A} (φ : A →+ B) (hφ : ∀ x ∈ S, φ x = 0 → x = 0)
    (h : Dsc (e.comp φ) S) : Dsc e (S.map φ) := fun l => by
  obtain ⟨L, hL⟩ := h (l.comp (mapE φ S hφ).toAddMonoidHom)
  refine ⟨L, fun y => ?_⟩
  obtain ⟨x, rfl⟩ := (mapE φ S hφ).surjective y
  exact hL x

theorem Dsc.congr {e e' : A →+ V} {S : AddSubgroup A} (h : Dsc e S) (he : ∀ x ∈ S, e x = e' x) :
    Dsc e' S := fun l => by
  obtain ⟨L, hL⟩ := h l
  exact ⟨L, fun x => he x x.2 ▸ hL x⟩

theorem cmp_idx {e : A →+ V} {S T : AddSubgroup A} (hd : Dsc e S) (h : T ≤ S)
    (h0 : T.relIndex S ≠ 0) : Cmp e S e T := ⟨hd, hd.mono h, spn_idx e h h0⟩

theorem rv_idx_left {e : A →+ V} {S S' : AddSubgroup A} {e' : B →+ V} {T : AddSubgroup B}
    (H : Cmp e S e' T) (h : S' ≤ S) (h0 : S'.relIndex S ≠ 0) :
    S'.relIndex S * rv e S' e' T = rv e S e' T := by
  rw [mul_comm, ← rv_idx H.d h h0, ← (cmp_idx H.d h h0).trans ⟨(cmp_idx H.d h h0).d', H.d',
    H.eq.trans (spn_idx e h h0).symm⟩]

theorem rv_self {e : A →+ V} {S : AddSubgroup A} (hd : Dsc e S) : rv e S e S = 1 := vol_ch hd

/-- Scaling the second embedding. -/
theorem rv_nsmul {e : A →+ V} {S : AddSubgroup A} {e' : B →+ V} {T : AddSubgroup B}
    (H : Cmp e S e' T) {n : ℕ} (hn : n ≠ 0) :
    rv e S (n • e') T = (n : ℝ) ^ finrank ℤ T * rv e S e' T := by
  have hv : vol ((ch e S).toAddMonoidHom.comp (n • e')) T =
      vol ((ch e S).toAddMonoidHom.comp e') (T.map (nsmulAddMonoidHom n)) := by
    rw [vol_map _ _ fun x _ hx => ?_]
    · exact vol_congr fun x _ => by simp
    · have : HasUniqueDiv B := .of_isTorsionFree ℤ B
      exact nsmul_right_injective hn (hx.trans (smul_zero n).symm)
  have : Free ℤ T.toIntSubmodule := inferInstanceAs (Free ℤ T)
  have : Module.Finite ℤ T.toIntSubmodule := inferInstanceAs (Module.Finite ℤ T)
  rw [rv, hv, ← rv, rv_idx_right (by rintro _ ⟨x, hx, rfl⟩; exact nsmul_mem hx n), relIndex_map_nsmul]
  · push_cast; rfl
  · rw [relIndex_map_nsmul]; exact pow_ne_zero _ hn

theorem rv_congr {e : A →+ V} {S : AddSubgroup A} {e' e'' : B →+ V} {T : AddSubgroup B}
    (h : ∀ x ∈ T, e' x = e'' x) : rv e S e' T = rv e S e'' T :=
  vol_congr fun x hx => congrArg (ch e S) (h x hx)

end

end

end OrbitGeom.Tor
