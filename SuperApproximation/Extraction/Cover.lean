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

public import SuperApproximation.Affine.Openness
public import SuperApproximation.Extraction.Local

/-!
# Covering a deep congruence subgroup of `H ⋉ V`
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

variable {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} {M : AffModel q₀ d Ω} {G : Alg M} {κ : ℕ}

/-- The depth at which vectors are filled. -/
def fillD (R κ k : ℕ) : ℕ := 20 * k + R * (20 * k) + κ + extT k

/-- The depth of the covered subgroup. -/
def covD (R κ k : ℕ) : ℕ := fillD R κ k + fillD R κ k + κ + κ

/-- The length of a covering element. -/
def covLen (G : Alg M) (t C D N : ℕ) : ℕ :=
  fillLen t G.J G.R C D + N * (G.Jb * (C + C + C + C))

theorem fillLen_mono {t t' J R C D : ℕ} (h : t ≤ t') : fillLen t J R C D ≤ fillLen t' J R C D :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)

/-- One prime of the covering step. -/
theorem ka_combine {p : ℕ} [Fact p.Prime] (hq : ¬ p ∣ q₀) {m γ : ℕ} (hγ : 16 ≤ γ + γ)
    {g c h : gen Ω} (hg : M.KH p 16 g) (hc : M.Clean p γ m m (M.xP p g) c)
    (hh : M.IsV p m (M.vP p g - M.vP p c) h) : M.KA p m ((h * c)⁻¹ * g) := by
  obtain ⟨f1, f2⟩ := combine hq hh
  have c16 : M.KH p 16 c := hc.1.mono hq hγ
  have h3 : M.KH p m (c⁻¹ * g) := KH_inv_mul hq c16 hg (by simpa using hc.2.2)
  have h4 : M.KH p m ((h * c)⁻¹ * g) := by
    simpa [mul_assoc] using mul_mem f1 h3
  refine (KA_iff hq).2 ⟨h4, ?_⟩
  have e := vP_mul (M := M) (p := p) (h * c) ((h * c)⁻¹ * g)
  rw [mul_inv_cancel_left] at e
  have h5 : Dv m (M.sP p (h * c) *ᵥ M.vP p ((h * c)⁻¹ * g)) := by
    rw [eq_sub_of_add_eq' e.symm]; exact dv_symm f2
  have h6 := dv_mv (dp_sP hq (h * c)⁻¹) h5 (k := m) (by omega)
  rwa [mulVec_mulVec, sP_inv_mul, one_mulVec] at h6

namespace Board
variable {ι : Type} {B : Board G κ ι} {A : Set (gen Ω)} {C D : ℕ} {a : ι → ℕ}

/-- Covering a deep congruence subgroup on the board. -/
theorem cover (hκ : 16 ≤ κ) (hS : B.Sec (ball A C) a) (k : ι → ℕ)
    (ha : ∀ i, a i ≤ k i) (hk : ∀ i, 8 * κ ≤ k i) (hm : ∀ i, covD G.R κ (k i) ≤ B.m i) (N : ℕ)
    (hN : ∀ i, B.m i ≤ N * k i) {t : ℕ} (u : Fin t → gen Ω) (hu : ∀ j, u j ∈ ball A D)
    (huk : ∀ j i, M.KH (B.p i) (B.m i) (u j))
    (hgen : ∀ i, lat (extT (k i)) ≤ extN (M := M) (B.p i) (k i) u) (g : gen Ω)
    (hg : ∀ i, M.KA (B.p i) (covD G.R κ (k i)) g) :
    ∃ y ∈ ball A (covLen G t C D N), ∀ i, M.KA (B.p i) (B.m i) (y⁻¹ * g) := by
  have har : ∀ i, 20 * k i ≤ fillD G.R κ (k i) ∧ κ + extT (k i) + 2 ≤ 20 * k i ∧
      covD G.R κ (k i) = fillD G.R κ (k i) + fillD G.R κ (k i) + κ + κ := fun i => by
    have := hk i; unfold covD fillD extT; omega
  have hg' := fun i => (KA_iff (B.L i).hq).1 (hg i)
  obtain ⟨c, c', hc, hc', hcl⟩ := clean hS (γ := fun i => fillD G.R κ (k i)) (δ := k)
    (fun i => by have := ha i; have := har i; omega)
    (fun i => by have := hk i; have := har i; omega)
    (fun i => by have := har i; have := hm i; omega) N (fun i => by have := hN i; omega)
    (fun i => M.xP (B.p i) g)
    fun i => (B.L i).dvx' (hg' i).1 (by have := har i; omega) (by have := har i; omega)
  set y := (List.ofFn fun n => cleanElt c (c' n)).prod
  obtain ⟨h, h', hh, hh', hf⟩ := fill hS (β := fun i => 20 * k i) (s := fun i => extT (k i))
    (fun i => by have := ha i; omega) (fun i => (har i).2.1)
    (fun i => by have := har i; have := hm i; omega) u
    (fun i => lat_le_genMod_of (hgen i) _) huk (fun i => M.vP (B.p i) g - M.vP (B.p i) y)
    fun i => ((hg' i).2.mono (j := (fillD G.R κ (k i) : ℕ)) (by have := har i; omega)).sub (hcl i).2.1
  refine ⟨fillElt h h' u * y, mul_mem_ball ?_ ?_, fun i => ka_combine (B.L i).hq
    (by have := har i; omega) ((hg' i).1.mono (B.L i).hq (by have := har i; omega)) (hcl i)
    (hf i)⟩
  · simpa using fillElt_ball hh hh' hu
  · have := prod_mem_ball (List.ofFn fun n => cleanElt c (c' n)) fun z hz => by
      obtain ⟨n, rfl⟩ := List.mem_ofFn.1 hz; exact cleanElt_ball hc (hc' n)
    rwa [List.length_ofFn] at this

end Board

open Calculus.Ad (mem_ker_iff lgP DpG adq_vp factorization_prod_pow intV_nat prod_mem_moduli dvdS_iff_ds)

theorem pow_mem_ball {Γ : Type*} [Group Γ] {A : Set Γ} {C : ℕ} {g : Γ} (hg : g ∈ ball A C)
    (n : ℕ) : g ^ n ∈ ball A (n * C) := by
  have := prod_mem_ball (List.replicate n g) fun a ha => (List.eq_of_mem_replicate ha) ▸ hg
  simpa using this

theorem mem_of_primeFactors_prod {q₀ : ℕ} {J : Finset ℕ} (hJ : Primes q₀ J) {e : ℕ → ℕ} {p : ℕ}
    (hp : p ∈ (∏ p ∈ J, p ^ e p).primeFactors) : p ∈ J := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  obtain ⟨r, hr, hd⟩ := (Prime.dvd_finsetProd_iff hpp.prime _).1 (Nat.dvd_of_mem_primeFactors hp)
  rwa [(Nat.prime_dvd_prime_iff_eq hpp (hJ r hr).1).1 (hpp.dvd_of_dvd_pow hd)]

/-- Realizing logarithms in the adjoint model at several primes. -/
theorem exists_adLog {c : ℕ} (hc : 0 < c) (hO : ∀ q ∈ moduli q₀, ∀ x : QVec M.𝔤.D, IntV x →
    (∀ p ∈ q.primeFactors, ∀ i, DvdS q₀ (p ^ (16 + c.factorization p)) (x i)) →
    ∃ g : gen Ω, ∀ (p : ℕ) [Fact p.Prime], p ∣ q →
      Deep (q.factorization p) (toP p (M.A g) - pexp (toP p (M.𝔤.ad x))))
    {J : Finset ℕ} (hJ : Primes q₀ J) {T : ℕ} (hT : 16 + c ≤ T) (x : Fam M.𝔤.D)
    (hx : ∀ p ∈ J, ∀ [Fact p.Prime], Dv (16 + c : ℕ) (x p)) :
    ∃ g, ∀ p ∈ J, ∀ [Fact p.Prime], DpG p M.toModel (16 + c : ℕ) g ∧
      Dp T (lgP p M.toModel g - adq p M.𝔤 (x p)) := by
  obtain ⟨n, hn⟩ := crt_vec hJ x (fun p hp _ => (hx p hp).mono (by omega)) T
  have hn' : ∀ p ∈ J, ∀ [Fact p.Prime], Dv (16 + c : ℕ) (fun i => (n i : ℚ_[p])) :=
    fun p hp _ => dv_of_sub (dv_symm ((hn p hp).mono (by omega))) (hx p hp)
  obtain ⟨g, hg⟩ := hO _ (prod_mem_moduli J (fun _ => T) hJ) _ (intV_nat n) fun p hp i => by
    have hp' := mem_of_primeFactors_prod hJ hp
    have := (hJ.mem hp').1
    have hcp : c.factorization p ≤ c := (Nat.factorization_lt p hc.ne').le
    refine (dvdS_iff_ds (hJ p hp').2 (sint_of_den (intV_nat n i)) _).2 ?_
    simpa using (hn' p hp' i).mono (j := (16 + c.factorization p : ℕ)) (by omega)
  refine ⟨g, fun p hp _ => ?_⟩
  have h1 := Calculus.deep_iff.1 (hg p (dvd_trans (dvd_pow_self p (by omega))
    (dvd_prod_of_mem (fun p => p ^ T) hp)))
  rw [factorization_prod_pow _ (fun p hp => (hJ p hp).1) hp] at h1
  set y : PVec p M.𝔤.D := vp p fun i => (n i : ℚ)
  have hy : y = fun i => (n i : ℚ_[p]) := by ext; simp [y]
  change Dp T (gP p M.toModel g - pexp (Calculus.Ad.tp p (M.𝔤.ad _))) at h1
  rw [← adq_vp] at h1
  have hay : Dp (16 + c : ℕ) (adq p M.𝔤 y) := dp_adq (hy ▸ hn' p hp)
  have hpe := Calculus.dp_pexp (by omega) hay
  have hG : DpG p M.toModel (16 + c : ℕ) g := by
    have := (h1.mono (j := (16 + c : ℕ)) (by omega)).add hpe
    rwa [sub_add_sub_cancel] at this
  refine ⟨hG, ?_⟩
  have := Calculus.dp_plog_sub (hG.mono (by omega)) (hpe.mono (by omega)) h1
  rw [Calculus.plog_pexp (hay.mono (by omega))] at this
  have h2 : Dp T (adq p M.𝔤 (x p - y)) := dp_adq (hy ▸ hn p hp)
  rw [map_sub] at h2
  exact this.trans h2.symm

/-- The `E`-th power of an element near `g` realizes `E • log g`. -/
theorem nr_pow {p : ℕ} [Fact p.Prime] (L : Loc G p κ) {g y : gen Ω} (hg : DpG p M.toModel 16 g)
    {T m : ℕ} (hT : m + κ ≤ T) (hT16 : 16 ≤ T) (hy : DpG p M.toModel T (y⁻¹ * g)) {x : PVec p M.𝔤.D}
    (hx : Dp T (lgP p M.toModel g - ((M.B.factorial : ℕ) : ℚ_[p])⁻¹ • adq p M.𝔤 x)) :
    M.Nr p m (y ^ M.B.factorial) x := by
  have hq := L.hq
  have hy16 : DpG p M.toModel 16 y := by
    have := (mem_ker_iff hq 16).2 hg
    have h2 := (mem_ker_iff hq 16).2 (hy.mono (by omega))
    exact (mem_ker_iff hq 16).1 (by simpa using mul_mem this (inv_mem h2))
  have hK := M.kh_pow hq hy16
  refine ⟨hK, (L.un T _ ?_).mono (by omega)⟩
  set E := M.B.factorial
  have hE0 : (E : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_pos _).ne'
  have h1 : Dp T (lgP p M.toModel y - lgP p M.toModel g) :=
    ((Calculus.Ad.dpG_inv_mul_iff hy16.two hg.two).1 hy).symm
  have h2 : Dp T ((E : ℚ_[p]) • (lgP p M.toModel y - (E : ℚ_[p])⁻¹ • adq p M.𝔤 x)) := by
    rw [Nat.cast_smul_eq_nsmul]; exact (h1.trans hx).nsmul E
  rw [smul_sub, smul_smul, mul_inv_cancel₀ hE0, one_smul] at h2
  rwa [map_sub, adq_xP hq hK, Calculus.Ad.lgP_pow hy16.two]

theorem ds_inv_fact (p : ℕ) [Fact p.Prime] (B : ℕ) :
    Ds (-(B.factorial : ℕ)) ((B.factorial : ℕ) : ℚ_[p])⁻¹ :=
  Ds.inv fun h => Calculus.Ad.not_ds_nat (Nat.factorial_pos B) (h.mono (by omega))

/-- A cover in the adjoint model yields a section of the Levi factor. -/
theorem exists_levSec (hO : OpenC) (hL : Locs G κ) :
    ∃ c₀ : ℕ, ∀ (J : Finset ℕ), Primes q₀ J → ∀ (e m : ℕ → ℕ) (e₀ l' : ℕ), l' ∈ moduli q₀ →
      e₀ ∈ moduli q₀ → (∀ p ∈ J, e p + c₀ ≤ m p ∧ p ^ (m p + κ + 16) ∣ l') →
      (∀ r ∈ e₀.primeFactors, r ∈ J → e₀.factorization r ≤ e r) → ∀ (A : Set (gen Ω)) (C : ℕ),
      CoversIn (M.ker e₀) (M.ker l') (ball A C) →
      ∀ x : Fam M.𝔤.D, (∀ p ∈ J, ∀ [Fact p.Prime], Dv (e p + c₀ : ℕ) (x p)) →
        ∃ y ∈ ball A (M.B.factorial * C), ∀ p ∈ J, ∀ [Fact p.Prime], M.Nr p (m p) y (x p) := by
  obtain ⟨c, hc, hO⟩ := hO q₀ d Ω M.toModel
  set E := M.B.factorial
  refine ⟨16 + c + E, fun J hJ e m e₀ l' hl' he₀ hJ' he A C hC x hx => ?_⟩
  set T := 16 + c + κ + 16 + e₀ + ∑ p ∈ J, m p
  have hT : ∀ p ∈ J, m p + κ + 16 ≤ T := fun p hp => by
    have := single_le_sum (f := m) (fun _ _ => Nat.zero_le _) hp; omega
  have hU : Primes q₀ (J ∪ e₀.primeFactors) := fun p hp =>
    (mem_union.1 hp).elim (hJ p) (primes_of_moduli he₀ p)
  set x' : Fam M.𝔤.D := fun p _ => if p ∈ J then x p else 0
  have hx' : ∀ p ∈ J, ∀ [Fact p.Prime], x' p = x p := fun p hp _ => ite_eq_left hp
  have hxU : ∀ p ∈ J ∪ e₀.primeFactors, ∀ [Fact p.Prime], Dv (e p + (16 + c + E) : ℕ) (x' p) :=
    fun p _ _ => by
      by_cases hp : p ∈ J
      · rw [hx' p hp]; exact hx p hp
      · simp only [x', hp, ite_false]; exact Dv.zero _
  obtain ⟨g, hg⟩ := exists_adLog (M := M) hc hO hU (T := T) (by omega)
    (fun p _ => (E : ℚ_[p])⁻¹ • x' p) fun p hp _ => dv_smul' (ds_inv_fact p M.B) (hxU p hp)
      (by push_cast; omega)
  have hge : g ∈ M.ker e₀ := (Expansion.mfam M.toModel).mem_of_ppow he₀ fun p hp => by
    have hpU : p ∈ J ∪ e₀.primeFactors := mem_union_right _ hp
    have := (hU.mem hpU).1
    have hpe : e₀.factorization p ≤ e₀ := (Nat.factorization_lt p he₀.1.ne').le
    refine (mem_ker_iff (hU p hpU).2 _).2 (Calculus.Ad.dpG_of_lgP
      (b := max 2 (e₀.factorization p)) (le_max_left _ _) ((hg p hpU).1.mono (by omega)) ?_
      |> fun h => Dp.mono h (by omega))
    refine ((hg p hpU).2.mono (by omega)).of_sub ?_
    by_cases hpJ : p ∈ J
    · have := he p hp hpJ
      exact dp_adq (dv_smul' (ds_inv_fact p M.B) (hxU p hpU) (by push_cast; omega))
    · simp only [x', hpJ, ite_false, smul_zero, map_zero]
      exact Calculus.Dp.zero _
  obtain ⟨y, hy, hy'⟩ := hC g hge
  refine ⟨y ^ E, pow_mem_ball hy E, fun p hp _ => ?_⟩
  obtain ⟨L⟩ := hL p (hJ p hp).2
  have hg2 := hg p (mem_union_left _ hp)
  refine nr_pow L (hg2.1.mono (by omega)) (T := m p + κ + 16) (by omega) (by omega)
    (Calculus.Ad.mem_ker_of_dvd hl' (hJ' p hp).2 hy' (hJ p hp).2) ?_
  have := hg2.2.mono (j := (m p + κ + 16 : ℕ)) (by have := hT p hp; omega)
  rwa [map_smul, hx' p hp] at this

end

end Shared
