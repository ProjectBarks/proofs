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

public import SuperApproximation.Affine.Fill

/-!
# Openness of the Levi factor at several primes
-/

@[expose] public section

set_option linter.all false

namespace Shared

open Finset Matrix SuperApproximation
open Calculus (Dp)
open Calculus.Ad (PVec tp vp vec_eq_sum Ds Dv ds_smul_dp adq dp_adq ds_pow dv_pow_iff
  dp_pow_smul gP dp_gP exists_nat_dv evAt)
open AffModel
open scoped commutatorElement

set_option linter.unusedSectionVars false

noncomputable section

open Calculus.Ad (unq unq_adq adq_vp lgP DpG mem_ker_iff dvdS_iff_ds dv_vp_int prod_mem_moduli
  factorization_prod_pow intV_nat Unif unif_rat dp_lgP)

/-- A finite set of primes not dividing `q₀`. -/
def Primes (q₀ : ℕ) (J : Finset ℕ) : Prop := ∀ p ∈ J, p.Prime ∧ ¬ p ∣ q₀

/-- A family of vectors, one at each prime. -/
abbrev Fam (D : ℕ) := ∀ (p : ℕ) [Fact p.Prime], PVec p D

theorem Primes.mem {q₀ p : ℕ} {J : Finset ℕ} (hJ : Primes q₀ J) (hp : p ∈ J) :
    Fact p.Prime ∧ ¬ p ∣ q₀ := ⟨⟨(hJ p hp).1⟩, (hJ p hp).2⟩

/-- Chinese remainder theorem for vectors. -/
theorem crt_vec {q₀ D : ℕ} {J : Finset ℕ} (hJ : Primes q₀ J) (x : Fam D)
    (hx : ∀ p ∈ J, ∀ [Fact p.Prime], Dv 0 (x p)) (T : ℕ) :
    ∃ n : Fin D → ℕ, ∀ p ∈ J, ∀ [Fact p.Prime], Dv T (x p - fun a => (n a : ℚ_[p])) := by
  have : ∀ p, ∃ n : Fin D → ℕ, p ∈ J → ∀ [Fact p.Prime],
      Dv T (x p - fun a => (n a : ℚ_[p])) := fun p => by
    by_cases hp : p ∈ J
    · have := (hJ.mem hp).1
      obtain ⟨n, hn⟩ := exists_nat_dv (hx p hp) T
      exact ⟨n, fun _ _ => hn⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose n hn using this
  have : ∀ a, ∃ z : ℕ, ∀ p ∈ J, z ≡ n p a [MOD p ^ T] := fun a => by
    obtain ⟨z, hz⟩ := Nat.chineseRemainderOfFinset (fun p => n p a) (fun p => p ^ T) J
      (fun p hp => pow_ne_zero _ (hJ p hp).1.ne_zero)
      (fun p hp r hr hne => Nat.Coprime.pow _ _
        ((Nat.coprime_primes (hJ p hp).1 (hJ r hr).1).2 hne))
    exact ⟨z, hz⟩
  choose z hz using this
  refine ⟨fun a => z a, fun p hp _ a => ?_⟩
  have h1 : Ds T ((n p a : ℚ_[p]) - (z a : ℚ_[p])) := by
    have := (Ds.int_iff (p := p) T ((n p a : ℤ) - (z a : ℕ))).2
      (by exact_mod_cast (Nat.modEq_iff_dvd.1 (hz a p hp)))
    simpa using this
  simpa using (hn p hp a).add h1

variable {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)}

/-- The Levi factor is open at depth `a`, simultaneously at all primes. -/
def LevOpen (M : AffModel q₀ d Ω) (a : ℕ) : Prop :=
  ∀ J, Primes q₀ J → ∀ (T : ℕ) (x : Fam M.𝔤.D), (∀ p ∈ J, ∀ [Fact p.Prime], Dv a (x p)) →
    ∃ g, ∀ p ∈ J, ∀ [Fact p.Prime], M.KH p a g ∧ M.Nr p T g (x p)

theorem LevOpen.mono {M : AffModel q₀ d Ω} {a b : ℕ} (h : LevOpen M a) (ha : 16 ≤ a)
    (hab : a ≤ b) : LevOpen M b := fun J hJ T x hx => by
  obtain ⟨g, hg⟩ := h J hJ (T + b) x fun p hp _ => (hx p hp).mono (by omega)
  refine ⟨g, fun p hp _ => ?_⟩
  obtain ⟨-, hn⟩ := hg p hp
  exact ⟨hn.kh (hJ p hp).2 (hx p hp) (by omega) (by omega), hn.1, hn.2.mono (by omega)⟩

theorem LevOpen.pi {M : AffModel q₀ d Ω} {a : ℕ} (h : LevOpen M a) {ι : Type*} {J : Finset ℕ}
    (hJ : Primes q₀ J) (T : ℕ) (x : ι → Fam M.𝔤.D)
    (hx : ∀ i, ∀ p ∈ J, ∀ [Fact p.Prime], Dv a (x i p)) :
    ∃ g : ι → gen Ω, ∀ i, ∀ p ∈ J, ∀ [Fact p.Prime], M.KH p a (g i) ∧ M.Nr p T (g i) (x i p) :=
  Classical.skolem.1 fun i => h J hJ T (x i) (hx i)

theorem LevOpen.one {M : AffModel q₀ d Ω} {a p : ℕ} [Fact p.Prime] (h : LevOpen M a)
    (hq : ¬ p ∣ q₀) (T : ℕ) {x : PVec p M.𝔤.D} (hx : Dv a x) :
    ∃ g, M.KH p a g ∧ M.Nr p T g x := by
  obtain ⟨g, hg⟩ := h {p} (by simpa [Primes] using ⟨Fact.out, hq⟩) T
    (fun r _ => if e : p = r then e ▸ x else 0) (by simpa using hx)
  exact ⟨g, by simpa using hg p (mem_singleton_self p)⟩

namespace AffModel
variable (M : AffModel q₀ d Ω) {p : ℕ} [hp : Fact p.Prime] {g : gen Ω}

/-- The `(B!)`-th power of a deep element of the adjoint model is deep in the Levi factor. -/
theorem kh_pow (hq : ¬ p ∣ q₀) (hg : DpG p M.toModel 16 g) :
    M.KH p 16 (g ^ M.B.factorial) := by
  by_cases hc : p ∣ M.c
  · exact (M.small p hp.out hc).1 _
  have hm := modp hq 16
  have := M.famH.fin _ hm
  have := M.famH.normal _ hm
  have hg' : g ∈ M.ker (p ^ 16) := (mem_ker_iff hq 16).2 hg
  have h1 := Subgroup.pow_index_mem ((M.kH (p ^ 16)).subgroupOf (M.ker (p ^ 16))) ⟨g, hg'⟩
  obtain ⟨k, hk⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero relIndex_ne_zero')
    (M.bound p 16 hp.out hq hc)
  rw [hk, pow_mul]
  exact pow_mem (Subgroup.mem_subgroupOf.1 h1) k

end AffModel

theorem exists_levOpen (hO : OpenC) (M : AffModel q₀ d Ω) {G : Alg M} {κ : ℕ}
    (hL : ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ q₀ → Nonempty (Loc G p κ)) (hκ : 16 ≤ κ) :
    ∃ a, 16 ≤ a ∧ LevOpen M a := by
  obtain ⟨c, hc, hO⟩ := hO q₀ d Ω M.toModel
  set E := M.B.factorial
  have hE : 0 < E := Nat.factorial_pos _
  have hinv : ∀ (p : ℕ) [Fact p.Prime], Ds (-E) (E : ℚ_[p])⁻¹ := fun p _ =>
    Ds.inv fun h => Calculus.Ad.not_ds_nat hE (h.mono (by omega))
  set a := 16 + c + E
  refine ⟨a, by omega, fun J hJ T x hx => ?_⟩
  set T' := T + κ + a
  obtain ⟨n, hn⟩ := crt_vec hJ (fun p _ => (E : ℚ_[p])⁻¹ • x p)
    (fun p hp _ => dv_smul' (hinv p) (hx p hp) (by omega)) T'
  have hn' : ∀ p ∈ J, ∀ [Fact p.Prime], Dv (16 + c : ℕ) (fun i => (n i : ℚ_[p])) :=
    fun p hp _ => dv_of_sub (dv_symm ((hn p hp).mono (by omega)))
      (dv_smul' (hinv p) (hx p hp) (by omega))
  have hpf : ∀ p ∈ (∏ p ∈ J, p ^ T').primeFactors, p ∈ J := fun p hp => by
    have hpp := Nat.prime_of_mem_primeFactors hp
    obtain ⟨r, hr, hd⟩ := (Prime.dvd_finsetProd_iff hpp.prime _).1 (Nat.dvd_of_mem_primeFactors hp)
    rwa [(Nat.prime_dvd_prime_iff_eq hpp (hJ r hr).1).1 (hpp.dvd_of_dvd_pow hd)]
  obtain ⟨g, hg⟩ := hO _ (prod_mem_moduli J (fun _ => T') hJ) _ (intV_nat n) fun p hp i => by
    have := (hJ.mem (hpf p hp)).1
    have hcp : c.factorization p ≤ c := (Nat.factorization_lt p hc.ne').le
    refine (dvdS_iff_ds (hJ p (hpf p hp)).2 (sint_of_den (intV_nat n i)) _).2 ?_
    simpa using (hn' p (hpf p hp) i).mono (j := (16 + c.factorization p : ℕ)) (by omega)
  refine ⟨g ^ E, fun p hp _ => ?_⟩
  have hq := (hJ p hp).2
  obtain ⟨L⟩ := hL p hq
  have h1 := Calculus.deep_iff.1 (hg p (dvd_trans (dvd_pow_self p (by omega))
    (dvd_prod_of_mem (fun p => p ^ T') hp)))
  rw [factorization_prod_pow _ (fun p hp => (hJ p hp).1) hp] at h1
  set y : PVec p M.𝔤.D := vp p fun i => (n i : ℚ)
  have hy : y = fun i => (n i : ℚ_[p]) := by ext; simp [y]
  have hy16 : Dv 16 y := hy ▸ (hn' p hp).mono (by omega)
  change Dp T' (gP p M.toModel g - pexp (Calculus.Ad.tp p (M.𝔤.ad _))) at h1
  rw [← adq_vp] at h1
  have hay : Dp 16 (adq p M.𝔤 y) := dp_adq hy16
  have hG : DpG p M.toModel 16 g := by
    have := (h1.mono (j := 16) (by omega)).add (Calculus.dp_pexp (by omega) hay)
    rwa [sub_add_sub_cancel] at this
  have hlog : Dp T' (lgP p M.toModel g - adq p M.𝔤 y) := by
    have := Calculus.dp_plog_sub hG.two ((Calculus.dp_pexp (by omega) hay).mono (by omega)) h1
    rwa [Calculus.plog_pexp (hay.mono (by omega))] at this
  have hK := M.kh_pow hq hG
  have h2 : Dv (T + a : ℕ) (M.xP p (g ^ E) - x p) := by
    have hE0 : (E : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hE.ne'
    have h3 : Dp T' (adq p M.𝔤 (M.xP p (g ^ E) - (E : ℚ_[p]) • y)) := by
      rw [map_sub, map_smul, adq_xP hq hK, Calculus.Ad.lgP_pow hG.two, ← smul_sub,
        Nat.cast_smul_eq_nsmul]
      exact hlog.nsmul E
    have h4 := (L.un _ _ h3).mono (j := (T + a : ℕ)) (by omega)
    have h5 : Dv (T + a : ℕ) ((E : ℚ_[p]) • y - x p) := by
      have := dv_nat (dv_symm ((hn p hp).mono (j := (T + a : ℕ)) (by omega))) E
      rwa [smul_sub, smul_smul, mul_inv_cancel₀ hE0, one_smul, ← hy] at this
    exact dv_trans h4 h5
  have hn2 : M.Nr p (T + a) (g ^ E) (x p) := ⟨hK, h2⟩
  exact ⟨hn2.kh hq (hx p hp) (by omega) (by omega), hK, h2.mono (by omega)⟩

end

end Shared
