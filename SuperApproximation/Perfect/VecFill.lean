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

public import SuperApproximation.Extraction.Lattices
public import SuperApproximation.Return.Pieces
public import SuperApproximation.BoundedAffine.Width
public import SuperApproximation.Adjoint.Indep
public import SuperApproximation.Setup.Cmp

/-!
# Pure vectors modulo every modulus

Every multiple of a fixed constant is realized as a pure vector of the affine model modulo
every modulus. Each prime is treated by an element that is trivial at the other primes:
at small primes through openness of the closure, at large primes through commutators with
elements supported at that prime.
-/

@[expose] public section

set_option linter.all false

namespace ModelSetup.VF

open Finset Matrix SuperApproximation Shared
open Calculus.Ad (PVec vp vp_sub Ds Dv dvdS_iff_ds prod_mem_moduli Big exists_indep_cover
  covers_prime covers_mono mul_mem_sup')
open Expansion (AGood exists_agood Vv RVec SVec va cprod va_congr comm_mem_left kcovers_iff_sup
  mker_normal mker_anti CentralOver vfull_of_vfill dv_iff_dvdV sV sqv sqv_sub sqv_sV)
open Shared.AffModel
open scoped commutatorElement

noncomputable section

variable {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} {M : AffModel q₀ d Ω}

/-- An integer vector over `ℚ_p`. -/
def zv (p : ℕ) [Fact p.Prime] {n : ℕ} (z : Fin n → ℤ) : PVec p n := fun i => z i

/-! ### Large primes -/

theorem der_le' {Γ : Type} [Group Γ] (H : Subgroup Γ) : ∀ t, _root_.Calculus.Ad.der H t ≤ H
  | 0 => le_rfl
  | t + 1 => (Subgroup.commutator_le_self _).trans (der_le' H t)

/-- The derived series of a subgroup of `kH p` gets deeper. -/
theorem der_deep {p : ℕ} [Fact p.Prime] (hq : ¬ p ∣ q₀) {H : Subgroup (gen Ω)}
    (hH : H ≤ M.kH (p ^ 1)) : ∀ t, _root_.Calculus.Ad.der H t ≤ M.kH (p ^ (t + 1))
  | 0 => hH
  | t + 1 => Subgroup.commutator_le.2 fun _ ha _ hb =>
    KH.mono hq (KH.comm hq (der_deep hq hH t ha) (der_deep hq hH t hb)) (by omega)

/-- A cover of the adjoint reduction gives a cover of the Levi reduction. -/
theorem covers_kH {p : ℕ} (G : AGood M p) {D : Subgroup (gen Ω)}
    (hD : KCovers (M.ker (p ^ 1)) D)
    (hC : KCovers (M.ker (p ^ 1)) (⁅(⊤ : Subgroup (gen Ω)), (⊤ : Subgroup (gen Ω))⁆ :
      Subgroup (gen Ω))) : KCovers (M.kH (p ^ 1)) D := by
  have := mker_normal M.toModel (G.pmod 1)
  have := M.famH.normal _ (G.pmod 1)
  have hc : CentralOver (M.ker (p ^ 1)) (M.kH (p ^ 1)) :=
    M.central p 1 G.good.prime G.good.ndvd G.big
  have hperf := M.perfect p 1 G.good.prime G.good.ndvd G.big (kcovers_iff_sup.1 hC)
  refine kcovers_iff_sup.2 (top_le_iff.1 (hperf.ge.trans (sup_le ?_ le_sup_right)))
  refine Subgroup.commutator_le.2 fun a _ b _ => ?_
  obtain ⟨a', ha', ea⟩ := hD a
  obtain ⟨b', hb', eb⟩ := hD b
  exact mul_mem_sup' (D := D) (comm_mem' ha' hb') (hc.congr ea eb)

/-- The primes up to `b` not dividing `q₀`. -/
def smallP (q₀ b : ℕ) : Finset ℕ := (range (b + 1)).filter fun p => p.Prime ∧ ¬ p ∣ q₀

theorem primes_smallP (q₀ b : ℕ) : Primes q₀ (smallP q₀ b) := fun _ h => (mem_filter.1 h).2

theorem mem_smallP {b p : ℕ} (hp : p.Prime) (hq : ¬ p ∣ q₀) (h : p ≤ b) : p ∈ smallP q₀ b :=
  mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le h), hp, hq⟩

/-- At large primes every coset of `kH p` meets the elements deep at all other primes. -/
theorem exists_supp (M : AffModel q₀ d Ω) (hS : StrongC) (hL : LayersC) (hCo : CocycleC) :
    ∃ p₀, ∀ p, p.Prime → ¬ p ∣ q₀ → p₀ < p → AGood M p ∧ ∀ J, Primes q₀ J → p ∉ J → ∀ T,
      KCovers (M.kH (p ^ 1)) (kAll M J T) := by
  obtain ⟨p₁, hSt⟩ := hS q₀ d Ω M.toModel
  obtain ⟨p₂, hI⟩ := exists_indep_cover (M := M.toModel) hS hL
  obtain ⟨p₃, hG⟩ := exists_agood M hL hCo
  obtain ⟨b, hb⟩ : ∃ b, b = p₁ + p₂ + p₃ := ⟨_, rfl⟩
  have hF := primes_smallP q₀ b
  have hm := prod_mem_moduli _ (fun _ => 1) hF
  have : (kAll M (smallP q₀ b) 1).Normal := M.famH.normal _ hm
  have : (kAll M (smallP q₀ b) 1).FiniteIndex := M.famH.fin _ hm
  refine ⟨b + (kAll M (smallP q₀ b) 1).index, fun p hp hq hlt => ?_⟩
  have G := hG p hp hq (by omega)
  have hidx : (kAll M (smallP q₀ b) 1).index < p := by omega
  refine ⟨G, fun J hJ hpJ T => ?_⟩
  let F := J.filter (b < ·)
  have hFJ : Primes q₀ F := fun r hr => hJ r (mem_filter.1 hr).1
  have hB : Big q₀ p₂ F := fun r hr =>
    ⟨(hFJ r hr).1, (hFJ r hr).2, by have := (mem_filter.1 hr).2; omega⟩
  have hcov := hI (kAll M (smallP q₀ b) 1) F {p} T hB
    (fun r hr => by rw [mem_singleton.1 hr]; exact ⟨hp, hq, by omega⟩)
    (disjoint_singleton_right.2 fun h => hpJ (mem_filter.1 h).1)
    (fun r hr => by rw [mem_singleton.1 hr]; exact hidx) (T + 1) 1
  have hC := (covers_prime hSt hp hq (by omega) (H := kAll M (smallP q₀ b) 1)
    Subgroup.FiniteIndex.index_ne_zero hidx).2
  rw [← pow_one p] at hC
  refine covers_mono (covers_kH G (covers_mono hcov (iInf₂_le p (mem_singleton_self p)) le_rfl)
    hC) le_rfl fun g hg => ?_
  refine (mem_prod_iff M.famH hJ).2 fun r hr => ?_
  obtain ⟨_, hrq⟩ := hJ.mem hr
  have hmF := prod_mem_moduli F (fun _ => T) hFJ
  have := mker_normal M.toModel hmF
  by_cases hrb : b < r
  · have hle : _root_.Calculus.Ad.der ⁅kAll M (smallP q₀ b) 1, M.ker (∏ r ∈ F, r ^ T)⁆ T ≤ M.ker (r ^ T) :=
      (der_le' _ T).trans ((Subgroup.commutator_le_right _ _).trans
        (mker_anti M.toModel hmF
          (dvd_prod_of_mem (fun r => r ^ T) (mem_filter.2 ⟨hr, hrb⟩))))
    exact Subgroup.commutator_le.2 (fun x hx y _ =>
      M.central r T (hJ r hr).1 hrq (hG r (hJ r hr).1 hrq (by omega)).big x (hle hx) y) hg
  · have hrS : r ∈ smallP q₀ b := mem_smallP (hJ r hr).1 hrq (by omega)
    have hle : ⁅kAll M (smallP q₀ b) 1, M.ker (∏ r ∈ F, r ^ T)⁆ ≤ M.kH (r ^ 1) :=
      (Subgroup.commutator_le_left _ _).trans fun x hx => (mem_prod_iff M.famH hF).1 hx r hrS
    exact KH.mono hrq (der_deep hrq hle (T + 1) hg) (by omega)

/-- A digit at `p` realized by an element trivial at the primes of `J`. -/
theorem dig_supp {p L j : ℕ} (G : AGood M p) {J : Finset ℕ} (hJ : Primes q₀ J)
    (hcov : KCovers (M.kH (p ^ 1)) (kAll M J L)) (hj : j < L) (x : RVec p M.n) :
    ∃ g ∈ kaAll M J L, Vv M p L j g x := by
  obtain ⟨n, h, hh⟩ := G.vshift
  choose h' hh' eh using fun k => hcov (h k)
  have eva : ∀ k, va M p (h' k) = va M p (h k) := fun k => va_congr G.mod (G.mem_one.1 (eh k))
  have : (kAll M J L).Normal := M.famH.normal _ (prod_mem_moduli J (fun _ => L) hJ)
  have inner : ∀ x : RVec p M.n, ∃ g ∈ kAll M J L, Vv M p L j g x := by
    intro x
    obtain ⟨y, rfl⟩ := hh x
    choose u hu using fun k => G.full hj (y k)
    refine ⟨cprod h' u, prod_mem' fun k => comm_mem_left (hh' k) _,
      Vv.ofFn_prod G hj fun k => ?_⟩
    rw [← eva]; exact (hu k).shift G hj _
  obtain ⟨y, rfl⟩ := hh x
  choose u hu' hu using fun k => inner (y k)
  refine ⟨cprod h' u, prod_mem' fun k => ka_of_comm hJ (hh' k) (hu' k),
    Vv.ofFn_prod G hj fun k => ?_⟩
  rw [← eva]; exact (hu k).shift G hj _

/-- A vector at a large prime realized by an element trivial at the primes of `J`. -/
theorem fill_large {p : ℕ} [Fact p.Prime] (G : AGood M p) {J : Finset ℕ} (hJ : Primes q₀ J)
    {T : ℕ} (hcov : KCovers (M.kH (p ^ 1)) (kAll M J T)) (z : Fin M.n → ℤ) :
    ∃ g ∈ kaAll M J T, M.IsV p T (zv p z) g := by
  let t : SVec q₀ M.n := fun i => z i
  obtain ⟨g, ⟨f, hf, rfl⟩, hg⟩ := vfull_of_vfill (M := M) (J := {p}) (L := T)
    (B := kaAll M J T) (fun r hr => (mem_singleton.1 hr) ▸ G)
    (fun j hj x => let ⟨g, hg, hx⟩ := dig_supp G hJ hcov hj (x p)
      ⟨g, hg, fun r hr => by obtain rfl := mem_singleton.1 hr; exact hx⟩) fun _ => t
  obtain ⟨h1, h2⟩ := hg p (mem_singleton_self p)
  refine ⟨_, prod_mem' hf, h1, dv_symm fun i => ?_⟩
  have h3 : Ds T ((sqv (t - sV M (List.ofFn f).prod) i : ℚ) : ℚ_[p]) :=
    (dvdS_iff_ds G.good.ndvd ((t - sV M (List.ofFn f).prod) i).2 T).1 (dv_iff_dvdV.1 h2 i)
  have e : (sqv t i : ℚ) = z i := by simp [t]
  rw [sqv_sub, sqv_sV, Pi.sub_apply, e, Rat.cast_sub, Rat.cast_intCast] at h3
  exact h3

/-! ### Small primes and assembly -/

/-- A vector at any prime realized by an element trivial at the primes of `J`. -/
theorem fill_small {G : Alg M} {κ a c p : ℕ} [Fact p.Prime] (L : Loc G p κ)
    (hO : LevOpen M a) (ha : 16 ≤ a) (hD : DenseAt M c p) {J : Finset ℕ}
    (hJ : Primes q₀ J) (hpJ : p ∉ J) (T : ℕ) {z : Fin M.n → ℤ}
    (hz : Dv (openDepth G.R κ a c) (zv p z)) :
    ∃ g ∈ kaAll M J T, M.IsV p T (zv p z) g := by
  obtain ⟨g, hg, h1, h2, h3⟩ := L.open1 hO ha hD hJ hpJ T (x := 0) (Dv.zero _) hz
  refine ⟨g, hg, ?_, h3⟩
  have := (KH_inv_mul_iff L.hq (g := 1) (Subgroup.one_mem _) h1 (b := T)).2
    (by rw [xP_one]; exact h2)
  rwa [inv_one, one_mul] at this

theorem isV_of_ka {p T : ℕ} [Fact p.Prime] (hq : ¬ p ∣ q₀) {g : gen Ω} (hg : M.KA p T g) :
    M.IsV p T 0 g :=
  ⟨((KA_iff hq).1 hg).1, by rw [sub_zero]; exact ((KA_iff hq).1 hg).2⟩

/-- Assembling elements supported at single primes. -/
theorem fill_all {J : Finset ℕ} (hJ : Primes q₀ J) (T : ℕ) (z : Fin M.n → ℤ)
    (h : ∀ p ∈ J, ∀ [Fact p.Prime], ∃ g ∈ kaAll M (J.erase p) T, M.IsV p T (zv p z) g) :
    ∃ g, ∀ p ∈ J, ∀ [Fact p.Prime], M.IsV p T (zv p z) g := by
  suffices ∀ I ⊆ J, ∃ g, ∀ p ∈ J, ∀ [Fact p.Prime],
      (p ∈ I → M.IsV p T (zv p z) g) ∧ (p ∉ I → M.KA p T g) by
    obtain ⟨g, hg⟩ := this J subset_rfl
    exact ⟨g, fun p hp _ => (hg p hp).1 hp⟩
  intro I
  induction I using Finset.induction_on with
  | empty => exact fun _ => ⟨1, fun p _ _ => ⟨by simp, fun _ => Subgroup.one_mem _⟩⟩
  | insert r I hrI ih =>
    intro hI
    obtain ⟨g, hg⟩ := ih ((subset_insert r I).trans hI)
    have hr := hI (mem_insert_self r I)
    obtain ⟨_, hq⟩ := hJ.mem hr
    have hJ' : Primes q₀ (J.erase r) := fun p hp => hJ p (mem_of_mem_erase hp)
    obtain ⟨h', hh, h1⟩ := h r hr
    refine ⟨g * h', fun p hp _ => ?_⟩
    by_cases e : p = r
    · subst e
      have h2 := (isV_of_ka hq ((hg p hp).2 hrI)).mul hq h1
      rw [zero_add] at h2
      exact ⟨fun _ => h2, fun hn => absurd (mem_insert_self _ _) hn⟩
    · have hh' : M.KA p T h' := (mem_prod_iff M.famA hJ').1 hh p (mem_erase.2 ⟨e, hp⟩)
      rw [mem_insert, or_iff_right e]
      refine ⟨fun hi => ?_, fun hi => mul_mem ((hg p hp).2 hi) hh'⟩
      have h2 := ((hg p hp).1 hi).mul (hJ p hp).2 (isV_of_ka (hJ p hp).2 hh')
      rwa [add_zero] at h2

end

end ModelSetup.VF

namespace ModelSetup

open Finset Shared ModelSetup.VF

/-- Every multiple of a fixed constant is a pure vector modulo every modulus. -/
theorem vecFill (hO : OpenC) (hS : StrongC) (hLa : LayersC) (hCo : CocycleC) :
    ProductTheory.Ret.VecFillC := fun q₀ d Ω M => by
  obtain ⟨G, κ, hκ, hL⟩ := exists_loc M
  obtain ⟨a, ha, hO⟩ := exists_levOpen hO M hL hκ
  obtain ⟨c, hc⟩ := (unif_dense M).get
  obtain ⟨p₀, hp₀⟩ := exists_supp M hS hLa hCo
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = ∏ p ∈ smallP q₀ p₀, p ^ openDepth G.R κ a c := ⟨_, rfl⟩
  refine ⟨c₀, hc₀ ▸ (Calculus.Ad.prod_mem_moduli _ _ (primes_smallP q₀ p₀)).1,
    fun q hq w => ?_⟩
  have hJ := primes_of_moduli hq
  let z : Fin M.n → ℤ := fun i => c₀ * w i
  obtain ⟨T, hT⟩ : ∃ T, ∀ p ∈ q.primeFactors, q.factorization p ≤ T :=
    ⟨∑ p ∈ q.primeFactors, q.factorization p, fun p hp => single_le_sum
      (f := fun p => q.factorization p) (fun _ _ => Nat.zero_le _) hp⟩
  obtain ⟨g, hg⟩ := fill_all (M := M) hJ T z fun p hp _ => by
    obtain ⟨hp1, hqp⟩ := hJ p hp
    have hJ' : Primes q₀ (q.primeFactors.erase p) := fun r hr => hJ r (mem_of_mem_erase hr)
    by_cases hlt : p₀ < p
    · obtain ⟨Gp, hcov⟩ := hp₀ p hp1 hqp hlt
      exact fill_large Gp hJ' (hcov _ hJ' (notMem_erase p _) T) z
    · obtain ⟨L⟩ := hL p hqp
      refine fill_small L hO ha (hc p) hJ' (notMem_erase p _) T fun i => ?_
      have hd : p ^ openDepth G.R κ a c ∣ c₀ := hc₀ ▸ dvd_prod_of_mem
        (fun p => p ^ openDepth G.R κ a c) (mem_smallP hp1 hqp (by omega))
      refine (Calculus.Ad.Ds.int_iff _ (z i)).2 (Dvd.dvd.mul_right ?_ _)
      exact_mod_cast hd
  have hg' : ∀ p ∈ q.primeFactors, ∀ [Fact p.Prime],
      M.IsV p (q.factorization p) (_root_.ModelSetup.VF.zv p z) g := fun p hp _ => (hg p hp).mono (hJ p hp).2 (hT p hp)
  refine ⟨g, M.famH.mem_of_ppow hq fun p hp => ?_, fun i => ?_⟩
  · have := (hJ.mem hp).1
    exact (hg' p hp).1
  · have e : (c₀ : ℚ) * w i = (z i : ℚ) := by simp [z]
    have hi : (z i : ℚ) ∈ Expansion.sint q₀ := intCast_mem _ _
    rw [Pi.sub_apply, e]
    refine dvdS_of_ds hq (sub_mem (M.v_int g i) hi) fun p hp _ => ?_
    rw [Rat.cast_sub, Rat.cast_intCast]
    exact (hg' p hp).2 i

end ModelSetup
