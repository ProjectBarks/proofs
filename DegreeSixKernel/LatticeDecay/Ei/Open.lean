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
public import DegreeSixKernel.LatticeDecay.Ei.Fin
public import DegreeSixKernel.LatticeDecay.Ei.Fam
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Comparison of filtrations and openness of the closure. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.deprecated false

namespace LatticeDecay.Ei

open KernelCore KernelCore.Ord KernelCore.Ap KernelCore.Ob DegreeSixKernel Module NumberField LatticeDecay.Ei.BN
open scoped Quaternion

noncomputable section
variable {Z : Setup} {I : Invol Z} {v : Place} {V : Finset Place}

theorem sm_of_coprime {K : Type} [Field K] [NumberField K] {m s : ℕ} (hs : s.Coprime m) {y : K}
    (h : IsIntegral ℤ ((s : K) * y)) : Sm m 0 y := fun w hw ↦ by
  have h1 := sm_int (m := m) (⟨_, h⟩ : 𝓞 K) w hw
  change vl w (s * y) ≤ _ at h1
  rwa [map_mul, AM.vl_coprime hs hw, one_mul] at h1

/-- A nonempty set of places containing `V` and the primes dividing `Δ`. -/
theorem exists_md' {Δ : ℕ} (hΔ : Δ ≠ 0) (V : Finset Place) :
    ∃ S : AM.Md, V ⊆ S.V ∧ ∀ v, Abv Δ v → v ∈ S.V := by
  classical
  obtain ⟨p, -, hp⟩ := Nat.exists_infinite_primes 2
  exact ⟨⟨insert (placeOf p hp) (V ∪ abvSet ℚ Δ), Finset.insert_nonempty _ _⟩,
    fun v hv ↦ Finset.mem_insert_of_mem (Finset.mem_union_left _ hv),
    fun v hv ↦ Finset.mem_insert_of_mem (Finset.mem_union_right _ ((mem_abvSet hΔ).2 hv))⟩

namespace Cen
variable (E : Cen I)

/-- The centre inside `D`. -/
def ιQ : E.F →ₐ[ℚ] Z.D := E.ιF.toRatAlgHom

@[simp] theorem ιQ_apply (c : E.F) : E.ιQ c = E.ιF c := rfl

/-- `x ∈ m^k O_v` on `V`. -/
def DA (V : Finset Place) (k : ℕ) (x : E.A) : Prop := AM.Dm V k (E.ι x)

theorem ι_smul (c : E.F) (x : E.A) : E.ι (c • x) = E.ιF c * E.ι x := by
  rw [Algebra.smul_def, map_mul]; rfl

theorem ι_nat_smul (n : ℕ) (x : E.A) : E.ι ((n : E.F) • x) = (n : ℚ) • E.ι x := by
  rw [← Rat.cast_natCast, ι_smul_rat]

theorem ι_pow_smul (n k : ℕ) (x : E.A) :
    E.ι ((n : E.F) ^ k • x) = ((n ^ k : ℕ) : ℚ) • E.ι x := by
  rw [← Nat.cast_pow, ι_nat_smul]

theorem da_iff {k : ℕ} {x : E.A} :
    E.DA V k x ↔ E.DA V 0 (((modV V : E.F) ^ k)⁻¹ • x) := by
  have e : ((modV V : E.F) ^ k)⁻¹ = ((((modV V ^ k : ℕ) : ℚ)⁻¹ : ℚ) : E.F) := by push_cast; rfl
  rw [DA, DA, e, ι_smul_rat, AM.dm_iff]; rfl

/-- An element integral on `V` has an integral multiple prime to `modV V`. -/
theorem exists_int_mul {x : E.A} (hx : E.DA V 0 x) :
    ∃ s : ℕ, s ≠ 0 ∧ s.Coprime (modV V) ∧ IsIntegral ℤ ((s : E.F) • x) := by
  obtain ⟨s, hs0, hs, h⟩ := exists_coprime_clear V hx
  refine ⟨s, hs0, hs, (isIntegral_algHom_iff E.ι.toIntAlgHom E.inj).1 ?_⟩
  change IsIntegral ℤ (E.ι _)
  rw [ι_nat_smul]; exact isIntegral_of_mem Z.maxO.1 h

theorem sm_tr {x : E.A} (hx : E.DA V 0 x) : Sm (modV V) 0 (tr E.F x) := by
  obtain ⟨s, -, hs, h⟩ := E.exists_int_mul hx
  exact sm_of_coprime hs (by simpa using isIntegral_tr (F := E.F) h)

theorem sm_N {x : E.A} (hx : E.DA V 0 x) : Sm (modV V) 0 (E.N x) := by
  obtain ⟨s, -, hs, h⟩ := E.exists_int_mul hx
  have := isIntegral_nr (F := E.F) h
  rw [nr_smul, ← Nat.cast_pow] at this
  exact sm_of_coprime (hs.pow_left 3) this

theorem sm_of_da {k : ℕ} {c : E.F} (h : AM.Dm V k (E.ιF c)) : Sm (modV V) k c :=
  AM.sm_of_dm E.ιQ h

theorem da_mul {j k : ℕ} {x y : E.A} (hx : E.DA V j x) (hy : E.DA V k y) :
    E.DA V (j + k) (x * y) := fun v hv ↦ by
  rw [map_mul]; simpa using (hx v hv).mul (hy v hv)

theorem exists_da (x : E.A) : ∃ b : ℕ, E.DA V 0 ((modV V : E.F) ^ b • x) :=
  (exists_clear V (E.ι x)).imp fun b h ↦ by rw [DA, ι_pow_smul]; exact h

theorem da_scale {b k : ℕ} {x : E.A} (h : E.DA V 0 ((modV V : E.F) ^ b • x)) :
    E.DA V k ((modV V : E.F) ^ (k + b) • x) := by
  rw [da_iff, smul_smul, pow_add, inv_mul_cancel_left₀ (natCast_pow_ne_zero (modV_ne V) k)]
  exact h

theorem da_mono {b c : ℕ} {x : E.A} (h : E.DA V 0 ((modV V : E.F) ^ b • x)) (hbc : b ≤ c) :
    E.DA V 0 ((modV V : E.F) ^ c • x) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hbc
  exact fun v hv ↦ (E.da_scale (k := d) h v hv).mono (by omega)

theorem ev_da (x : E.A) : Ev fun b ↦ E.DA V 0 ((modV V : E.F) ^ b • x) :=
  let ⟨b, h⟩ := E.exists_da x; ⟨b, fun _ h' ↦ E.da_mono h h'⟩

theorem exists_da_of_co (S : AM.Md) :
    ∃ b : ℕ, ∀ k (x : E.A), Co E.F S.m (k + b) x → E.DA S.V k x := by
  obtain ⟨b, hb⟩ := AM.exists_dm_of_sm E.ιQ S
  obtain ⟨c, hc⟩ := (Ev.all fun i ↦ E.ev_da (V := S.V) (ob E.F E.A i)).ex
  refine ⟨c + b, fun k x hx ↦ ?_⟩
  rw [← add_assoc] at hx
  rw [DA, ← sum_co (F := E.F) x, map_sum]
  refine (S.F Z).sum _ fun i _ ↦ ?_
  have h1 : (S.F Z).sm (k + c) (E.ιF (co E.F i x)) := hb _ _ (hx i)
  have h2 : (S.F Z).sm 0 ((S.F Z).π ^ c * E.ι (ob E.F E.A i)) := by
    change AM.Dm S.V 0 ((S.m : Z.D) ^ c * _)
    rw [AM.cast_pow_mul, ← ι_pow_smul]; exact hc i
  rw [ι_smul]
  exact (S.F Z).bdR h2 h1

theorem exists_co_of_da : ∃ b : ℕ, ∀ k (x : E.A), E.DA V (k + b) x → Co E.F (modV V) k x := by
  obtain ⟨b, hb⟩ := (Ev.all fun i ↦ E.ev_da (V := V) (dl E.F E.A i)).ex
  refine ⟨b, fun k x hx i ↦ ?_⟩
  have h0 := (E.da_iff (V := V)).1 hx
  have h1 : Sm (modV V) 0 (tr E.F (((modV V : E.F) ^ b • dl E.F E.A i) *
      ((modV V : E.F) ^ (k + b))⁻¹ • x)) := E.sm_tr (E.da_mul (j := 0) (k := 0) (hb i) h0)
  rw [smul_mul_smul_comm, map_smul, tr_dl, smul_eq_mul, add_comm k b, pow_add, mul_inv,
    mul_inv_cancel_left₀ (natCast_pow_ne_zero (modV_ne V) b), ← div_eq_inv_mul] at h1
  exact (sm_iff_div (modV_ne V)).2 h1

/-! ### Openness -/

/-- The underlying element as a homomorphism. -/
def avH : E.SL →* E.A where
  toFun := E.av
  map_one' := av_one
  map_mul' := av_mul

theorem exists_seed (V : Finset Place) (n : ℕ) :
    ∃ g : E.SL, (∀ v, g ∈ E.sys.K v 0) ∧ E.DA V n (E.vc g) ∧ E.vc g ≠ 0 := by
  obtain ⟨g, hg, hinf⟩ := E.exists_inf
  have hg0 : ∀ v, g.1 ∈ FG Z v 0 := fun v ↦ mem_Ksub0_toLoc.2 (at_of_mem hg)
  obtain ⟨m, hm, h⟩ := exists_pow_FG_all hg0 V n
  exact ⟨g ^ m, fun v ↦ pow_mem (hg0 v) m, fun v hv ↦ (E.mem_K).1 (h v hv),
    fun e ↦ hinf m hm (sl_ext (by rw [av_one]; exact sub_eq_zero.1 e))⟩

/-- **Openness** of the closure of the elements integral outside `S.V`. -/
theorem openG (Φ : Fam E.F E.A) (S : AM.Md)
    (hΦ : ∀ v ∉ S.V, ∀ c ∈ Φ.C, At v (E.ι c) ∧ At v (E.ι c⁻¹)) : E.sys.OpenG S.V := by
  obtain ⟨Q, hQ⟩ := Φ.exists_bd S.hm
  obtain ⟨b, hb⟩ := E.exists_co_of_da (V := S.V)
  obtain ⟨b', hb'⟩ := E.exists_da_of_co S
  obtain ⟨g, hg0, hg, hg1⟩ := E.exists_seed S.V (Q.B * 10 + b)
  have hf : ∀ g, nr E.F (E.avH g) = 1 := N_av
  obtain ⟨T, a, ha, hx⟩ := exists_sc Q S.ex hg1 (hb _ _ hg) (Sc.nr_f E.avH hf g)
  obtain ⟨c, hc⟩ := exists_sm_mul S.hm (T.c 9)⁻¹
  refine ⟨c + b, fun h hh e ↦ ?_⟩
  have hh9 : h ∈ (T.filt E.avH hf).F (6 + 3) := by
    have := hb c _ fun v hv ↦ (E.mem_K).1 (hh v hv)
    refine T.mem_L.2 fun i ↦ ?_
    rw [co_smul, mul_comm]
    exact sm_of_bd (k := 0) S.hm (by rw [zero_add]; exact this i) hc
  let H : Φ.C → E.SL := fun c ↦ E.cjS (Φ.hc c c.2) g
  obtain ⟨x, hxH, hxh⟩ := Filt.fill (P := T.filt E.avH hf) (r := 6) (δ := 3) (Nat.zero_le _)
    (show 3 + 1 + 1 < 6 by omega) (E.sys.ΓV S.V) H
    (fun c v hv ↦ (E.mem_K0).2 (by
      change At v (E.ι (E.av (E.cjS (Φ.hc c c.2) g)))
      rw [cjS, av_mkS, map_mul, map_mul]
      exact ((hΦ v hv c c.2).1.mul ((E.mem_K0).1 (hg0 v))).mul (hΦ v hv c c.2).2))
    (fun c ↦ show E.vc (E.cjS (Φ.hc c c.2) g) ∈ T.L 6 by rw [vc_cjS]; exact T.cj_mem hQ hx c)
    (fun y hy ↦ by
      obtain ⟨z, hz⟩ := T.spans hQ _ a ha hy
      refine ⟨z, ?_⟩
      have : ∀ c, (T.filt E.avH hf).vec (H c) = cj (k := E.F) c.1 (E.vc g) := fun c ↦
        E.vc_cjS (Φ.hc c c.2) g
      simp only [this]
      exact hz) hh9 (e + b')
  exact ⟨x, hxH, fun v hv ↦ by
    have := inv_mem ((E.mem_K (v := v) (n := e) (g := x⁻¹ * h)).2
      (hb' e _ (T.co_of_mem hxh) v hv))
    rwa [mul_inv_rev, inv_inv] at this⟩

/-- A set of places on which openness and finiteness hold. -/
theorem exists_openG (V : Finset Place) : ∃ W, V ⊆ W ∧ E.sys.OpenG W ∧
    E.sys.FinG (fun _ ↦ True) W := by
  classical
  obtain ⟨Φ⟩ := nonempty_fam (F := E.F) (A := E.A)
  have hfin : (⋃ c : Φ.C, {v : Place | ¬ Dp v 0 (Z.loc v (E.ι c))} ∪
      {v : Place | ¬ Dp v 0 (Z.loc v (E.ι c.1⁻¹))}).Finite :=
    Set.finite_iUnion fun i ↦ (finite_not_dp _).union (finite_not_dp _)
  obtain ⟨S, hS, -⟩ := exists_md' one_ne_zero (V ∪ hfin.toFinset)
  refine ⟨S.V, Finset.subset_union_left.trans hS, E.openG Φ S fun v hv c hc ↦ ?_, E.finG _⟩
  have : ¬ (¬ Dp v 0 (Z.loc v (E.ι c)) ∨ ¬ Dp v 0 (Z.loc v (E.ι c⁻¹))) := fun h ↦
    hv (hS (Finset.mem_union_right _ (hfin.mem_toFinset.2 (Set.mem_iUnion.2 ⟨⟨c, hc⟩, h⟩))))
  push Not at this
  exact this

end Cen

end

end LatticeDecay.Ei
end
