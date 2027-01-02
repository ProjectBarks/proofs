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

public import SuperApproximation.PerfectMult.Main
public import SuperApproximation.PerfectMult.ShallowTop

@[expose] public section

set_option linter.all false

open SuperApproximation Shared Finset Matrix
open Calculus (Dp br sc dp_sc sc_sc sc_add sc_sub sc_neg sc_nat dp_plog dp_pexp deep_iff sc_sc_neg)
open Calculus.Ad
open ModelSetup
open ModelSetup.PO
open scoped commutatorElement

namespace SumProduct.PT

noncomputable section

/-!
# The multiplicity bound in the given embedding for perfect groups
-/

open ProductTheory.Ret (GenTower shalN shalAt_of quasiOn_of_central nil_of_pow)

section Grp
variable {G : Type} [Group G]

theorem der_anti (H : Subgroup G) {s t : ℕ} (h : s ≤ t) : Calculus.Ad.der H t ≤ Calculus.Ad.der H s := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact (Subgroup.commutator_le_self _).trans ih

theorem der_mono {H H' : Subgroup G} (h : H ≤ H') : ∀ t, Calculus.Ad.der H t ≤ Calculus.Ad.der H' t
  | 0 => h
  | t + 1 => Subgroup.commutator_mono (der_mono h t) (der_mono h t)

theorem der_le_lcs (H : Subgroup G) : ∀ t, Calculus.Ad.der H t ≤ H.lowerCentralSeries t
  | 0 => le_rfl
  | t + 1 => Subgroup.commutator_mono (der_le_lcs H t) (der_anti H (Nat.zero_le t))

theorem der_succ' (H : Subgroup G) : ∀ t, Calculus.Ad.der H (t + 1) = Calculus.Ad.der ⁅H, H⁆ t
  | 0 => rfl
  | t + 1 => by rw [Calculus.Ad.der, der_succ' H t]; rfl

theorem exists_der_all {ι : Type} (S : Finset ι) (H : Subgroup G) (K : ι → Subgroup G)
    (h : ∀ i ∈ S, ∃ t, Calculus.Ad.der H t ≤ K i) : ∃ t, ∀ i ∈ S, Calculus.Ad.der H t ≤ K i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, fun _ h => absurd h (notMem_empty _)⟩
  | insert i S _ ih =>
    obtain ⟨t, ht⟩ := h i (mem_insert_self _ _)
    obtain ⟨t', ht'⟩ := ih fun j hj => h j (mem_insert_of_mem hj)
    refine ⟨t + t', fun j hj => ?_⟩
    rcases mem_insert.1 hj with rfl | hj
    · exact (der_anti H (Nat.le_add_right _ _)).trans ht
    · exact (der_anti H (Nat.le_add_left _ _)).trans (ht' j hj)

end Grp

/-- The product of the primes up to `b` not dividing `q₀`. -/
def smC (q₀ b : ℕ) : ℕ := ∏ l ∈ smallP q₀ b, l ^ 1

theorem smC_mem (q₀ b : ℕ) : smC q₀ b ∈ moduli q₀ := prod_mem_moduli _ _ smallP_spec

theorem dvd_smC {q₀ b l : ℕ} (hl : l.Prime) (hq : ¬ l ∣ q₀) (h : l ≤ b) : l ∣ smC q₀ b := by
  exact (dvd_pow_self l one_ne_zero).trans (dvd_prod_of_mem (fun l => l ^ 1) (mem_smallP.2 ⟨h, hl, hq⟩))

variable {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} {M : AffModel q₀ d Ω}

theorem exists_pow_kO {B p : ℕ} {P : Subgroup (gen Ω)} (hp : p.Prime) (hq : ¬ p ∣ q₀)
    (hP : LeviAt M.toModel B p P) (n : ℕ) : ∀ g ∈ P, ∃ k, g ^ p ^ k ∈ kO M.toModel (p ^ n) :=
  fun g hg => by
    obtain ⟨k, hk⟩ := hP.2.2.2.2.2.2 g hg
    refine ⟨k + n, ?_⟩
    rw [pow_add, pow_mul]
    exact pow_mem_kfam _ (oInt M.toModel) hp hq
      ((origFam M.toModel _ (Expansion.prime_mem_moduli hp hq) _).2 hk) n

/-- At large primes, some subgroup of `kO r` covers the adjoint reduction at `p`. -/
theorem lrg_indep (hS : StrongC) (hLa : LayersC) (L : AffLink M) :
    Lrg fun p _ => ¬ p ∣ q₀ → ∀ r ∈ moduli q₀, p.Coprime r →
      ∃ H : Subgroup (gen Ω), H.Normal ∧ H ≤ kO M.toModel r ∧
        ∀ T, KCovers (M.ker (p ^ T)) H := by
  obtain ⟨p₁, hI⟩ := exists_indep_cover (M := M.toModel) hS hLa
  obtain ⟨B, hB⟩ := L.levi
  obtain ⟨b, hb⟩ : ∃ b, b = p₁ + M.c := ⟨_, rfl⟩
  have fam := fam_kfam (gen Ω).subtype (oInt M.toModel)
  have hm := smC_mem q₀ b
  have := fam.normal _ hm
  have := fam.fin _ hm
  refine ⟨b + (kO M.toModel (smC q₀ b)).index, fun p hp hlt hq r hr hcr => ?_⟩
  let F := r.primeFactors.filter (b < ·)
  have hF : Big q₀ p₁ F := fun l hl =>
    ⟨(prime_of_mem_pf hr (mem_filter.1 hl).1).1, (prime_of_mem_pf hr (mem_filter.1 hl).1).2,
      by have := (mem_filter.1 hl).2; omega⟩
  have hmF := big_moduli hF 1
  have := Expansion.mker_normal M.toModel hmF
  have hdis : Disjoint F {p} := disjoint_singleton_right.2 fun h => hp.out.one_lt.ne'
    (Nat.eq_one_of_dvd_coprimes hcr dvd_rfl (Nat.dvd_of_mem_primeFactors (mem_filter.1 h).1))
  obtain ⟨t, ht⟩ := exists_der_all r.primeFactors
    ⁅kO M.toModel (smC q₀ b), M.ker (∏ l ∈ F, l ^ 1)⁆
    (fun l => kO M.toModel (l ^ r.factorization l)) fun l hl => by
      obtain ⟨hl1, hl2⟩ := prime_of_mem_pf hr hl
      have hml := pow_mem_moduli hl1 hl2 (r.factorization l)
      have := fam.normal _ hml
      have := fam.fin _ hml
      by_cases hlb : b < l
      · obtain ⟨P, hP⟩ := hB l hl1 hl2 (Nat.not_dvd_of_pos_of_lt M.c_mem.1 (by omega))
        obtain ⟨k, hk⟩ := nil_of_pow hl1 (exists_pow_kO hl1 hl2 hP (r.factorization l))
        have hle : M.ker (∏ l ∈ F, l ^ 1) ≤ M.ker l := Expansion.mker_anti M.toModel hmF
          ((dvd_pow_self l one_ne_zero).trans
            (dvd_prod_of_mem (fun l => l ^ 1) (mem_filter.2 ⟨hl, hlb⟩ : l ∈ F)))
        refine ⟨k + 1, ?_⟩
        rw [der_succ']
        exact (der_mono (Subgroup.commutator_le.2 fun x hx y _ => hP.2.2.2.2.1 x
          (hle (Subgroup.commutator_le_right _ _ hx)) y) k).trans ((der_le_lcs P k).trans hk)
      · obtain ⟨k, hk⟩ := nil_of_pow hl1 (P := kO M.toModel l) (N := kO M.toModel
          (l ^ r.factorization l)) fun g hg => ⟨_, pow_mem_kfam _ _ hl1 hl2 hg _⟩
        have hle : kO M.toModel (smC q₀ b) ≤ kO M.toModel l := fam.anti _ hm _
          (dvd_smC hl1 hl2 (not_lt.1 hlb))
        exact ⟨k, (der_mono ((Subgroup.commutator_le_left _ _).trans hle) k).trans
          ((der_le_lcs _ k).trans hk)⟩
  refine ⟨_, der_normal _ t, fun g hg => fam.mem_of_ppow hr fun l hl => ht l hl hg,
    fun T => covers_mono (hI _ F {p} 1 hF
      (fun l hl => by rw [mem_singleton.1 hl]; exact ⟨hp.out, hq, by omega⟩) hdis
      (fun l hl => by rw [mem_singleton.1 hl]; omega) t T)
      (iInf₂_le p (mem_singleton_self p)) le_rfl⟩

/-- The multiplicity bound at one affine model. -/
theorem affMult_at (hPO : PerfOpenC) (hO : OpenC) (hS : StrongC) (hQ : QuasiC) (hLa : LayersC)
    (L : AffLink M) : AffMultAt q₀ Ω := by
  have fam := fam_kfam (gen Ω).subtype (oInt M.toModel)
  obtain ⟨a, s, -, -, -, hD⟩ := hPO q₀ d Ω M.toModel L.π L.quot
  have D := hD _ (origFam M.toModel)
  obtain ⟨C, hC, hK⟩ := exists_kills L
  obtain ⟨b, hb⟩ := exists_deep_indep hO L.quot hC hK
  obtain ⟨B, hB⟩ := L.levi
  obtain ⟨κ, hκ, hQ⟩ := hQ q₀ d Ω M.toModel
  obtain ⟨p₁, hQ⟩ := hQ B
  obtain ⟨p₂, hcov⟩ := lrg_cover hS hLa L (shalN a b s)
  obtain ⟨p₃, hind⟩ := lrg_indep hS hLa L
  obtain ⟨p₄, hperf⟩ := lrg_perf hS hLa M.toModel
  obtain ⟨p₀, hp₀⟩ : ∃ p₀, p₀ = p₁ + p₂ + p₃ + p₄ + M.c := ⟨_, rfl⟩
  have hlt : ∀ p, p.Prime → ¬ p ∣ q₀ → ¬ p ∣ smC q₀ p₀ → p₀ < p := fun p hp hq hc =>
    not_le.1 fun h => hc (dvd_smC hp hq h)
  have hanti : ∀ p, p.Prime → ¬ p ∣ q₀ → ∀ i j, i ≤ j →
      kO M.toModel (p ^ j) ≤ kO M.toModel (p ^ i) := fun p hp hq i j h =>
    fam.anti _ (pow_mem_moduli hp hq j) _ (pow_dvd_pow p h)
  obtain ⟨δ, hδ, hmul⟩ := GenTower.mult (K := kO M.toModel) (c := smC q₀ p₀) (a := a) (b := b)
    { fam := fam
      c_mem := smC_mem q₀ p₀
      κ_pos := hκ
      comm := D.comm
      pow := D.pow
      root := fun p j hp hq hj => D.root p j hp hq (by omega)
      gen := fun p i j n hp hq hi hj => D.gen p i j n hp hq (by omega) (by omega)
      indep := fun p n r hp hq hr hc => (hanti p hp hq _ _ (Nat.le_add_right _ _)).trans
        (hb p r n hp hq hr hc)
      shal := fun p n hp hq hc _ hn => by
        have := Fact.mk hp
        have h0 := hlt p hp hq hc
        obtain ⟨P, hP⟩ := hB p hp hq (Nat.not_dvd_of_pos_of_lt M.c_mem.1 (by omega))
        have := hP.1
        have := hP.2.1
        have := Expansion.mker_normal M.toModel (pow_mem_moduli hp hq (shalN a b s + 17 + shalN a b s))
        have h1 := hcov p (by omega) hq ⊤ (Expansion.kcovers_iff_sup.2 (top_sup_eq _))
        refine shalAt_of (K := kO M.toModel) (D.pow p · hp hq) (hanti p hp hq)
          (top_le_iff.1 (h1.trans (sup_le_sup (Subgroup.commutator_mono le_top le_top)
            (hanti p hp hq _ _ hn.le)))) hP.1 (exists_pow_kO hp hq hP 1) ?_
        exact quasiOn_of_central (hP.2.2.2.2.2.1 (by simpa using hperf p (by omega) hq 1))
          hP.2.2.2.2.1 hP.2.2.2.1 (hQ p hp hq (by omega))
      full := fun p n r hp hq hc hn hr hcr => by
        have := Fact.mk hp
        have h0 := hlt p hp hq hc
        obtain ⟨H, _, hH, hH'⟩ := hind p (by omega) hq r hr hcr
        exact (hcov p (by omega) hq H (hH' _)).trans (sup_le_sup
          ((Subgroup.commutator_le_self _).trans hH) (hanti p hp hq _ _ hn.le)) }
  exact ⟨_, _, δ, origFam M.toModel, fam, hδ, hmul⟩

end

end SumProduct.PT

/-- **The multiplicity bound for perfect groups.** -/
theorem SumProduct.affMult (hPO : PerfOpenC) (hO : OpenC) (hS : StrongC) (hQ : QuasiC)
    (hLa : LayersC) : Shared.AffMultC := fun _ _ _ _ L =>
  SumProduct.PT.affMult_at hPO hO hS hQ hLa L
