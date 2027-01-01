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
public import DegreeSixKernel.LayerExclusion.Ar.Base
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Lemma 8(b): global norms

Uses the norm computation of `CubicSupply.Ar.Emb.inv_lin`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false

namespace LayerExclusion.Ar

noncomputable section
open NumberField IsDedekindDomain WithZero DegreeSixKernel KernelCore KernelCore.MN KernelCore.AM KernelCore.Ob

open CubicSupply.Ar

section
variable {L : Type} [Field L] [NumberField L]

theorem prm_dvd_absNorm (v : Pl L) : prm v ∣ Ideal.absNorm v.asIdeal :=
  (memWn v _).1 (Ideal.absNorm_mem _)

theorem norm_lin {g : Cub} {u : 𝓞 L} (F : CF g L u) (r : ℤ) :
    Algebra.norm ℤ (z3 u (-r) 1 0) = -ev g r := by
  have h := ((Emb.any F.deg).inv_lin F.nr F.rt r).2.2
  rw [(Emb.any F.deg).nm_eq, ← Algebra.coe_norm_int] at h
  rw [ev_int]
  exact_mod_cast h

/-- A split prime: `r` is a local square. -/
theorem hs_of_spl {Z : Setup} {I : Invol Z} (hr : I.r ≠ 0) {v : Pl L} (h : SplK I (prm v))
    (b : Lˣ) : hs v (rU L I.r hr) b = 1 := by
  obtain ⟨hp, h2, h3, t, ht⟩ := h
  have h2' : ((2 : ℕ) : 𝓞 L) ∉ v.asIdeal := fun h ↦
    h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 ((memWn v 2).1 h))
  obtain ⟨s, hs'⟩ := (v.exists_pow_eq_adicCompletion_iff (K := L) h2'
    (a := (I.r : 𝓞 L)) (mt (memW v _).1 h3)).2 ⟨t, by
      have := (Ideal.Quotient.eq_zero_iff_mem).2 ((memW v _).2 ht)
      push_cast at this
      exact sub_eq_zero.1 this⟩
  rw [map_intCast] at hs'
  refine hs_of_sq _ (t := s) (fun h0 ↦ hr ?_) (by rw [hs']; simp [rU])
  rw [h0] at hs'
  have : ((I.r : ℤ) : v.adicCompletion L) = 0 := by simpa using hs'.symm
  exact Int.cast_eq_zero.1 this

/-- Outside `m`, an element of admissible norm is a local nonnorm at one place at most. -/
theorem uniq_of_admN {Z : Setup} {I : Invol Z} (hr : I.r ≠ 0) (S : Md)
    (hS : ∀ v ∉ S.V, 5 ≤ v.prime ∧ ¬ (v.prime : ℤ) ∣ I.r) {n : ℕ} {x : 𝓞 L}
    (hN : AdmN I S.m n (Algebra.norm ℤ x)) {b : Lˣ} (hb : (b : L) = x) {P : Pl L → Prop}
    (hin : ∀ v : Pl L, Abv S.m v → ¬ P v)
    (hout : ∀ v : Pl L, ¬ Abv S.m v → P v → hs v (rU L I.r hr) b ≠ 1) (v w : Pl L)
    (hv : P v) (hw : P w) : v = w := by
  have key : ∀ v : Pl L, P v →
      prm v = n ∧ ¬ (prm v : ℤ) ^ 2 ∣ Algebra.norm ℤ x ∧ v.asIdeal ∣ Ideal.span {x} := by
    intro v hv
    have hab : ¬ Abv S.m v := fun h ↦ hin v h hv
    replace hv := hout v hab hv
    obtain ⟨h5, hnd⟩ := hS _ (mt Ap.dvd_modV.2 (mt abvW.2 hab))
    have h2 : vl v 2 = 1 := by
      have := vln_one (w := v) (n := 2) fun h ↦ by
        have := Nat.le_of_dvd two_pos h
        change 5 ≤ prm v at h5; omega
      simpa using this
    have hx : x ∈ v.asIdeal := by
      by_contra hx
      exact hv (hs_of_unit h2 (vlz_one hnd) (by rw [hb]; exact vl_one.2 hx))
    have hd : v.asIdeal ∣ Ideal.span {x} := Ideal.dvd_span_singleton.2 hx
    have hd' : (prm v : ℤ) ∣ Algebra.norm ℤ x := by
      have := (prm_dvd_absNorm v).trans (map_dvd Ideal.absNorm hd)
      rw [Ideal.absNorm_span_singleton] at this; exact Int.natCast_dvd.2 this
    rcases hN.2 _ (prm_prime v) (mt abvW.2 hab) hd' with h | ⟨h1, h2⟩
    · exact absurd (hs_of_spl hr h b) hv
    · exact ⟨h1, h2, hd⟩
  obtain ⟨h1, h2, h3⟩ := key v hv
  obtain ⟨h4, -, h6⟩ := key w hw
  by_contra hne
  have hc : IsCoprime v.asIdeal w.asIdeal :=
    Ideal.isCoprime_of_isMaximal fun e ↦ hne (HeightOneSpectrum.ext e)
  have hd := map_dvd Ideal.absNorm (hc.mul_dvd h3 h6)
  rw [map_mul] at hd
  have := (mul_dvd_mul (prm_dvd_absNorm v) (prm_dvd_absNorm w)).trans hd
  rw [Ideal.absNorm_span_singleton, h4, ← h1, ← pow_two] at this
  exact h2 (by exact_mod_cast Int.natCast_dvd.2 this)

end

theorem exists_glob (Z : Setup) (I : Invol Z) (hr : I.r ≠ 0) (S : Md)
    (hS : ∀ v ∉ S.V, 5 ≤ v.prime ∧ ¬ (v.prime : ℤ) ∣ I.r)
    (f : Cub) (L : Type) [Field L] [NumberField L] (w : 𝓞 L)
    (hi : Irreducible (f.poly ℚ)) (hw : IsField L f w) (hA : Adm I S.m f)
    (w' h' β : Lˣ) (hw' : (w' : L) = w) (hh' : (h' : L) = 1 + w)
    (hβ : ∀ σ : L →+* ℝ, σ β < 0)
    (hin : ∀ v : Pl L, Abv S.m v → hs v (rU L I.r hr) h' = 1 ∧
      hs v (rU L I.r hr) w' = hs v (rU L I.r hr) β)
    (hout : ∀ v : Pl L, ¬ Abv S.m v → hs v (rU L I.r hr) β = 1) :
    IsN (I.r : L) h' ∧ IsN (I.r : L) ((w' : L) / β) := by
  by_cases hsq : IsSquare (I.r : L)
  · exact ⟨isN_of_isSquare (Int.cast_ne_zero.2 hr) hsq _,
      isN_of_isSquare (Int.cast_ne_zero.2 hr) hsq _⟩
  have F := cf_of (noRoot_of_irreducible (poly_eq_pol f ▸ hi)) hw
  obtain ⟨hreal, ⟨n, hn⟩, ⟨n', hn'⟩⟩ := hA
  have hσ : ∀ σ : L →+* ℝ, -1 < σ w ∧ σ w < 0 := fun σ ↦
    hreal _ (by rw [← map_ev, F.evL, map_zero])
  have e1 : Algebra.norm ℤ (z3 w (-(-1)) 1 0) = f.nh := by
    rw [norm_lin F]; unfold ev Cub.nh; simp only [Int.cast_id]; ring
  have e0 : Algebra.norm ℤ (z3 w (-0) 1 0) = f.c := by
    rw [norm_lin F]; unfold ev; simp only [Int.cast_id]; ring
  refine ⟨isN_of_locN (a := rU L I.r hr) hsq (fun σ _ h ↦ ?_)
    (uniq_of_admN hr S hS (e1 ▸ hn) (by rw [hh', coe_z3]; simp [el]) (fun v hv h ↦ h (hin v hv).1) fun _ _ h ↦ h),
    isN_div_of_hs (a := rU L I.r hr) hsq (fun σ _ h ↦ ?_)
    (uniq_of_admN hr S hS (e0 ▸ hn') (b := w') (by rw [hw', coe_z3]; simp [el])
      (fun v hv h ↦ h (hin v hv).2) fun v hv h e ↦ h (e.trans (hout v hv).symm))⟩
  · rw [hh', map_add, map_one] at h
    linarith [(hσ σ).1]
  · rw [hw'] at h
    exact h.not_gt (mul_pos_of_neg_of_neg (hσ σ).2 (hβ σ))

end

end LayerExclusion.Ar
end
