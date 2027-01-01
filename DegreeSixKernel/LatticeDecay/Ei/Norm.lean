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
public import DegreeSixKernel.LatticeDecay.Ei.Shape
public import DegreeSixKernel.LatticeDecay.Ei.Wang
public import DegreeSixKernel.KernelCore.EM.Glob
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Elements close to one at the ramified places are reduced norms. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.deprecated false

namespace LatticeDecay.Ei

open Module Polynomial KernelCore NumberField LatticeDecay.Ei.BN
open scoped Quaternion

noncomputable section
variable {F A : Type} [Field F] [NumberField F] [DivisionRing A] [Algebra F A] [IsCub F A]

/-- A multiple of `m` divisible by every place of `T`. -/
theorem exists_cover_mod (T : Finset (Pl F)) {m : ℕ} (hm : m ≠ 0) :
    ∃ m' : ℕ, m' ≠ 0 ∧ m ∣ m' ∧ ∀ v ∈ T, Abv m' v := by
  refine ⟨m * ∏ v ∈ T, Ideal.absNorm v.asIdeal, mul_ne_zero hm (Finset.prod_ne_zero_iff.2
    fun v _ ↦ fun h ↦ v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)), dvd_mul_right _ _,
    fun v hv ↦ abv_iff.2 ?_⟩
  obtain ⟨c, hc⟩ := (Finset.dvd_prod_of_mem (fun v : Pl F ↦ Ideal.absNorm v.asIdeal) hv).mul_left m
  rw [hc, Nat.cast_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)

theorem Abv.of_dvd {m m' : ℕ} {v : Pl F} (h : Abv m v) (hd : m ∣ m') : Abv m' v := by
  obtain ⟨c, rfl⟩ := hd
  rw [abv_iff] at h ⊢
  rw [Nat.cast_mul]; exact Ideal.mul_mem_right _ _ h

theorem exists_abv {m : ℕ} (hm : 2 ∣ m) : ∃ v : Pl F, Abv m v := by

  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (Ideal.span {(2 : 𝓞 F)}) (by
    rw [Ne, Ideal.span_singleton_eq_top]
    intro h
    have := h.map (Algebra.norm ℤ (S := 𝓞 F))
    have h2 : Algebra.norm ℤ (2 : 𝓞 F) = 2 ^ finrank ℤ (𝓞 F) := by
      simpa using Algebra.norm_algebraMap (R := ℤ) (S := 𝓞 F) (2 : ℤ)
    rw [h2, isUnit_pow_iff Module.finrank_pos.ne'] at this
    exact absurd this (by decide))
  have h2 : (2 : 𝓞 F) ∈ M := hle (Ideal.mem_span_singleton_self _)
  refine ⟨⟨M, hM.isPrime, fun e ↦ by simp [e] at h2⟩, Abv.of_dvd (m := 2) (abv_iff.2 ?_) hm⟩
  simpa using h2

theorem not_rootAt {p : C3 F} {v : Pl F}
    (h : Irreducible (p.poly.map (algebraMap F (v.adicCompletion F)))) : ¬ p.RootAt v := by
  rintro ⟨x, hx⟩
  have hd : (p.poly.map (algebraMap F (v.adicCompletion F))).natDegree = 3 := by
    rw [natDegree_map]; exact cpoly_natDegree ..
  have := degree_eq_one_of_irreducible_of_root h (x := x) (by
    rw [IsRoot, eval_map, C3.ev_eq, hx])
  have h1 : (p.poly.map (algebraMap F (v.adicCompletion F))).natDegree = 1 :=
    natDegree_eq_of_degree_eq_some this
  omega

theorem rootAt_of_splits {p : C3 F} {v : Pl F}
    (h : (p.poly.map (algebraMap F (v.adicCompletion F))).Splits) : p.RootAt v := by
  obtain ⟨x, hx⟩ := h.exists_eval_eq_zero (degree_ne_of_natDegree_ne (n := 0) (by
    rw [natDegree_map, C3.poly, cpoly_natDegree]; omega))
  exact ⟨x, by rwa [eval_map, C3.ev_eq] at hx⟩

theorem no_root {p : C3 F} {v : Pl F} (h : ¬ p.RootAt v) (x : F) : cval p.a p.b p.c x ≠ 0 :=
  fun hx ↦ h ⟨algebraMap F _ x, by
    have := congrArg (algebraMap F (v.adicCompletion F)) hx
    simpa [C3.ev, cval] using this⟩

variable (F A) in
/-- `A` splits at every place of `F` not above `m`. -/
def SplOff (m : ℕ) : Prop := ∀ v : Pl F, ¬ Abv m v → Nonempty (A →ₐ[F] M3 (v.adicCompletion F))

theorem exists_splOff {m : ℕ} (hm : m ≠ 0) : ∃ m' : ℕ, m' ≠ 0 ∧ 2 * m ∣ m' ∧ SplOff F A m' := by
  obtain ⟨m', h0, hd, h⟩ := exists_cover_mod
    (EM.finite_not_split (n := 3) (K := F) (D := A) IsCub.finrank_eq).toFinset
    (mul_ne_zero two_ne_zero hm)
  refine ⟨m', h0, hd, fun v hv ↦ ?_⟩
  obtain ⟨e⟩ := not_isEmpty_iff.1 fun he ↦ hv (h v ((Set.Finite.mem_toFinset _).2 he))
  exact ⟨Ord.restrictHom e⟩

/-- A cubic irreducible above `m` defines a subfield of `A`. -/
theorem with_cub {m : ℕ} (hs : SplOff F A m) {p : C3 F} (hp : ∀ x : F, cval p.a p.b p.c x ≠ 0)
    (hr : ∀ v : Pl F, Abv m v → Irreducible (p.poly.map (algebraMap F (v.adicCompletion F))))
    {P : Prop} (H : ∀ (L : Type) [Field L] [Algebra F L] (f : L →ₐ[F] A) (x : L),
      finrank F L = 3 → p.ev (algebraMap F L) x = 0 → P) : P := by
  have hi := C3.irr3 hp
  obtain ⟨y, hy⟩ := EM.exists_root_of_loc (n := 3) (D := A) (by decide) IsCub.finrank_eq
    hi.monic hi.deg hi.irr fun v ↦ (em (Abv m v)).symm.imp (hs v) (hr v)
  have : Fact (Irreducible p.poly) := ⟨hi.irr⟩
  refine H (AdjoinRoot p.poly) (Loc.liftD _ y hy) (AdjoinRoot.root _) ?_ ?_
  · rw [Loc.finrank_adjoinRoot hi.monic.ne_zero, hi.deg]
  · rw [← C3.aeval_poly, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]

theorem exists_irr_cub {m : ℕ} (hm : m ≠ 0) (T : Finset (Pl F)) (hT : ∀ v ∈ T, ¬ Abv m v) :
    ∃ p : C3 F, (∀ v : Pl F, Abv m v →
      Irreducible (p.poly.map (algebraMap F (v.adicCompletion F)))) ∧ ∀ v ∈ T, p.RootAt v := by
  obtain ⟨p, h1, h2⟩ := Sh.exists_cub (abvSet F m) T
    (Finset.disjoint_right.2 fun v hv h ↦ hT v hv ((mem_abvSet hm).1 h))
  exact ⟨p, fun v hv ↦ h1 v ((mem_abvSet hm).2 hv), fun v hv ↦ rootAt_of_splits (h2 v hv)⟩

theorem exists_nr_of_out {m k : ℕ} (hs : SplOff F A m) {p : C3 F}
    (hp : ∀ x : F, cval p.a p.b p.c x ≠ 0)
    (hr : ∀ v : Pl F, Abv m v → Irreducible (p.poly.map (algebraMap F (v.adicCompletion F))))
    {q : F[X]} {N : F} (h : Out p m k q N) : ∃ x : A, nr F x = N :=
  with_cub hs hp hr fun L _ _ f x hL hx ↦ ⟨f (aeval x q), by rw [nr_emb f hL, (h L x hL hx).1]⟩

/-- **Norm theorem** for elements close to one above `m`. -/
theorem exists_nr_eq {m : ℕ} (hm : m ≠ 0) (h2 : 2 ∣ m) (hs : SplOff F A m) :
    ∃ k : ℕ, ∀ c : F, c ≠ 0 → Nr m k c → ∃ x : A, nr F x = c := by
  obtain ⟨k, hk⟩ := exists_binorm F hm 0
  obtain ⟨v₀, hv₀⟩ := exists_abv (F := F) h2
  obtain ⟨p₁, h₁, -⟩ := exists_irr_cub (F := F) hm ∅ (by simp)
  have hp₁ := no_root (not_rootAt (h₁ v₀ hv₀))
  refine ⟨k, fun c hc hn ↦ ?_⟩
  obtain ⟨T, hT, hT'⟩ := hk p₁ hp₁ (fun v hv ↦ not_rootAt (h₁ v hv)) c hc hn
  obtain ⟨p₂, h₂, h₂'⟩ := exists_irr_cub hm T hT
  have hp₂ := no_root (not_rootAt (h₂ v₀ hv₀))
  obtain ⟨q₁, q₂, N₁, N₂, rfl, o₁, o₂⟩ := hT' p₂ hp₂ h₂'
  obtain ⟨x, rfl⟩ := exists_nr_of_out hs hp₁ h₁ o₁
  obtain ⟨y, rfl⟩ := exists_nr_of_out hs hp₂ h₂ o₂
  exact ⟨x * y, map_mul _ _ _⟩

end

end LatticeDecay.Ei
end
