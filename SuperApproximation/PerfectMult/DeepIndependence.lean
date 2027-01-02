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

public import SuperApproximation.Shared.AffineLink
public import SuperApproximation.Multiplicity.Deep
public import SuperApproximation.Perfect.Open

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
# Independence of primes at large depth in the given embedding

Below a uniform depth, the congruence subgroup at `p` in the given embedding is covered by
the congruence kernel of every modulus prime to `p`.
-/

/-- If the relative index is at most `B`, the `(B!)`-th power lies in the subgroup. -/
theorem pow_fact_mem {G : Type} [Group G] {A K : Subgroup G} [A.Normal] [A.FiniteIndex] {B : ℕ}
    (hB : A.relIndex K ≤ B) {g : G} (hg : g ∈ K) : g ^ B.factorial ∈ A := by
  have h1 := Subgroup.pow_index_mem (A.subgroupOf K) ⟨g, hg⟩
  obtain ⟨k, hk⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero relIndex_ne_zero') hB
  rw [hk, pow_mul]
  exact pow_mem (Subgroup.mem_subgroupOf.1 h1) k

theorem pow_mem_of_dvd {G : Type} [Group G] {A : Subgroup G} {g : G} {m n : ℕ} (h : m ∣ n)
    (hg : g ^ m ∈ A) : g ^ n ∈ A := by
  obtain ⟨k, rfl⟩ := h; rw [pow_mul]; exact pow_mem hg k

section Lat
variable {p d : ℕ} [hp : Fact p.Prime]

/-- The family realized by elements of a normal subgroup `H`. -/
def rzLatH {Γ : Subgroup (GL (Fin d) ℚ)} {f : Γ →* PMat p d} (R : Rep f (sp p (lieQ Γ)))
    (hf : ∀ g : Γ, f g = tp p ((g : GL (Fin d) ℚ) : QMat d)) (H : Subgroup Γ) [hH : H.Normal]
    (b E : ℕ) (hE : E + 4 ≤ b) : Lat Γ p where
  A w := rz f (sp p (lieQ Γ)) H (w * b + b) E (by omega)
  cl w := cl_rz _
  mono i j hij x hx := Rz.shift' (by omega) hx (by have := Nat.mul_le_mul_right b hij; omega)
  ad w g hg x := by
    rintro ⟨x1, x2, h, h1, h2, h3⟩
    obtain ⟨c1, c2⟩ := R.conj (by omega) h2 ⟨g, hg⟩
    have e : ∀ z : PMat p d, adp g z = f ⟨g, hg⟩ * z * f (⟨g, hg⟩ : Γ)⁻¹ := fun z => by
      rw [hf, hf]; rfl
    refine ⟨adp_sp (fun _ => ModelSetup.AdQ_mem hg) x1, ?_, _, hH.conj_mem _ h1 _, c1, ?_⟩
    · rw [e]; exact (((R.int _).mul x2).mul (R.int _)).mono (by omega)
    · rw [c2, e]
      have := (((R.int ⟨g, hg⟩).mul h3).mul (R.int (⟨g, hg⟩ : Γ)⁻¹)).mono
        (j := (w * b + b + E : ℕ)) (by omega)
      rwa [mul_sub, sub_mul, sc, mul_smul_comm, smul_mul_assoc] at this
  brk i j x hx y hy := by
    have := Rz.comm (K := H) R (by omega) (by omega) (fun g hg h hh => by
      rw [commutatorElement_def]
      exact mul_mem (mul_mem (mul_mem hg hh) (inv_mem hg)) (inv_mem hh)) hx hy
    rwa [show i * b + b + (j * b + b) = (i + j + 1) * b + b by ring] at this

end Lat

variable {d q₀ : ℕ} {Ω : Finset (GL (Fin d) ℚ)}

theorem origFam (M : Model q₀ d Ω) : OrigFam q₀ (kO M) := fun _ hq g =>
  mem_kfam _ (oInt M) hq g

/-- An element trivial modulo `l` in the model for every `l ∣ r` is carried into the kernel
modulo `r` of the given embedding by a power of bounded valuation at `p`. -/
def Kills (M : Model q₀ d Ω) (C : ℕ) : Prop :=
  ∀ p r : ℕ, p.Prime → r ∈ moduli q₀ → p.Coprime r → ∃ m : ℕ, 0 < m ∧ m.Coprime p ∧
    ∀ g : gen Ω, (∀ l ∈ r.primeFactors, g ∈ M.ker (l ^ 1)) → g ^ (C * m) ∈ kO M r

theorem exists_kills {M : AffModel q₀ d Ω} (L : AffLink M) : ∃ C, 0 < C ∧ Kills M.toModel C := by
  obtain ⟨B₀, e, hB₀, hpow⟩ := L.pow
  refine ⟨M.B.factorial * B₀, Nat.mul_pos (Nat.factorial_pos _) hB₀, fun p r hp hr hc => ?_⟩
  have hP : ∀ l ∈ r.primeFactors, l.Prime ∧ ¬ l ∣ q₀ := fun l hl => prime_of_mem_pf hr hl
  have hne : ∀ l ∈ r.primeFactors, l.Prime ∧ l ≠ p := fun l hl => ⟨(hP l hl).1, fun h =>
    hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hc dvd_rfl (h ▸ Nat.dvd_of_mem_primeFactors hl))⟩
  refine ⟨∏ l ∈ r.primeFactors, l ^ (e + r), prod_pos fun l hl => pow_pos (hP l hl).1.pos _,
    coprime_prod_primes hp hne, fun g hg => ?_⟩
  have hF := fam_kfam (gen Ω).subtype (oInt M.toModel)
  refine hF.mem_of_ppow hr fun l hl => ?_
  obtain ⟨hl1, hl2⟩ := hP l hl
  have hm := pow_mem_moduli hl1 hl2 1
  have h1 : g ^ M.B.factorial ∈ M.kH l := by
    have : g ^ M.B.factorial ∈ M.kH (l ^ 1) := by
      by_cases hcl : l ∣ M.c
      · exact M.famH.anti _ (pow_mem_moduli hl1 hl2 16) _ (pow_dvd_pow l (by omega))
          ((M.small l hl1 hcl).1 _)
      · have := M.famH.fin _ hm
        have := M.famH.normal _ hm
        exact pow_fact_mem (M.bound l 1 hl1 hl2 hcl) (hg l hl)
    rwa [pow_one] at this
  have h2 := hpow l hl1 hl2 _ h1
  rw [← pow_mul, ← mul_assoc] at h2
  have h16 := (origFam M.toModel _ (pow_mem_moduli hl1 hl2 16) _).2 h2
  have h3 := hF.anti _ (pow_mem_moduli hl1 hl2 16) _ (dvd_pow_self l (by omega)) h16
  have h4 := pow_mem_kfam _ (oInt M.toModel) hl1 hl2 h3 r
  rw [← pow_mul, mul_assoc _ (l ^ e), ← pow_add] at h4
  exact hF.anti _ (pow_mem_moduli hl1 hl2 r) _
    (pow_dvd_pow l (Nat.factorization_lt l hr.1.ne').le)
    (pow_mem_of_dvd (mul_dvd_mul_left _ (dvd_prod_of_mem (fun l => l ^ (e + r)) hl)) h4)

variable {M : Model q₀ d Ω} {π : QMat d →ₗ[ℚ] QVec M.𝔤.D}

/-- Lifts of the basis of the quotient realized in `kO M r`. -/
theorem exists_lifts_ind (hO : OpenC) (Q : QuotLink M π) {C : ℕ} (hC : 0 < C) (hK : Kills M C) :
    ∃ l, ∀ b E (hE : E + 4 ≤ b), 16 ≤ b →
    ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ q₀ → ∀ r ∈ moduli q₀, p.Coprime r →
      Lifts π (rz (oRep p (gen Ω)) (sp p (lieQ (gen Ω))) (kO M r) b E hE) l := by
  obtain ⟨c, hc, hO⟩ := hO q₀ d Ω M
  have S := radSys Q
  obtain ⟨k, hk⟩ := ((bnd_vmQ S.σ).unif.and (bnd_mvQ (un M.𝔤)).unif).get
  refine ⟨d ^ 2 + C + (16 + c), fun b E hE hb p hp hq r hr hcr i => ?_⟩
  obtain ⟨N, hN, hNi, hdeep⟩ := exists_exp M hq
  obtain ⟨m, hm, hmc, hkill⟩ := hK p r hp.out hr hcr
  have hP : ∀ l ∈ r.primeFactors, l.Prime ∧ ¬ l ∣ q₀ := fun l hl => prime_of_mem_pf hr hl
  have hQ := mul_mem_moduli (pow_mem_moduli hp.out hq 1) hr
  have hpQ : p ∈ (p ^ 1 * r).primeFactors :=
    Nat.mem_primeFactors.2 ⟨hp.out, (dvd_pow_self p one_ne_zero).mul_right _, hQ.1.ne'⟩
  have hv0 : Dv (16 + c : ℕ) ((p : ℚ_[p]) ^ (16 + c) • (Pi.single i 1 : PVec p M.𝔤.D)) := by
    refine ((dv_pow_iff (i := 0) (16 + c)).2 fun j => ?_).mono (by omega)
    by_cases h : j = i
    · simpa [h] using Ds.nat (p := p) 1
    · simpa [h] using Ds.zero (p := p) 0
  obtain ⟨g, ⟨hloc, -⟩, hG0, hg⟩ := StrongApprox.Mu.realizes (M := M) hO hQ hpQ le_rfl
    (n := E + k + k + 16 + c) (by omega) _ hv0
  have hG : DpG p M 16 g := Dp.mono hG0 (by omega)
  have hgm : g ^ (C * m) ∈ kO M r := hkill g fun l hl => by
    have hne : l ≠ p := fun h => hp.out.one_lt.ne'
      (Nat.eq_one_of_dvd_coprimes hcr dvd_rfl (h ▸ Nat.dvd_of_mem_primeFactors hl))
    have hlQ : l ∈ (p ^ 1 * r).primeFactors := Nat.mem_primeFactors.2
      ⟨(hP l hl).1, (Nat.dvd_of_mem_primeFactors hl).mul_left _, hQ.1.ne'⟩
    have hpos : 1 ≤ (p ^ 1 * r).factorization l :=
      (hP l hl).1.factorization_pos_of_dvd hQ.1.ne' (Nat.dvd_of_mem_primeFactors hlQ)
    exact StrongApprox.Mu.k_anti (hP l hl).1 (hP l hl).2 hpos (StrongApprox.Mu.mem_loc.1 hloc l hlQ hne)
  set N' := C * m * N with hN'
  have hN'0 : 0 < N' := Nat.mul_pos (Nat.mul_pos hC hm) hN
  have hCi : Ds (-C) (C : ℚ_[p])⁻¹ := Ds.inv fun h => not_ds_nat hC (h.mono (by omega))
  have hN'i : Ds (-(d ^ 2 + C : ℕ)) (N' : ℚ_[p])⁻¹ := by
    rw [hN', Nat.cast_mul, Nat.cast_mul, mul_inv, mul_inv]
    exact ((hCi.mul (ds_inv_coprime hmc)).mul hNi).mono (by omega)
  have hh : Dg (oRep p (gen Ω)) b ((g ^ N') ^ p ^ b) := by
    rw [hN', pow_mul g (C * m) N]; exact hdeep _ b
  have hmem : (g ^ N') ^ p ^ b ∈ kO M r := by
    rw [hN', pow_mul g (C * m) N]; exact pow_mem (pow_mem hgm _) _
  have hG' : DpG p M 16 (g ^ N') := hG.pow (by omega) N'
  have hv : (p : ℚ_[p]) ^ (b : ℤ) • adq p M.𝔤 (mvQ π (sc (-(b : ℕ)) (lg (oRep p (gen Ω))
      ((g ^ N') ^ p ^ b)))) = (p : ℚ_[p]) ^ b • (N' : ℚ_[p]) • lgP p M g := by
    rw [← map_smul, ← map_smul, ← sc, sc_sc_neg, ← lg_link Q hq (hh.mono hb)
      (hG'.pow (by omega) _), lgP_pow hG'.two, lgP_pow hG.two, Nat.cast_pow]
  have he := lift_aux (E := E + k) hN'0 (hk p).2 (ds_pw hN'i) (hg.mono (by omega)) hv
  obtain ⟨u1, u2, -⟩ := rz_of_lg (E := E) (rep M hq) (by omega) hh
  have hu := (cl_rz hE).smul _ (ds_pw hN'i) _ (⟨u1, u2, _, hmem, hh, by
    rw [sc_sc_neg, sub_self]; exact Dp.zero _⟩ : Rz _ _ (kO M r) b E _)
  refine ⟨_, Rz.perturb hu (vmQ_mem S.σ_mem _) (((hk p).1 _ _ he).mono (by omega)), ?_⟩
  rw [map_sub, S.mvQ_vmQ, map_smul, sub_sub_cancel]

/-- Independence of primes below a uniform depth. -/
theorem exists_deep_indep (hO : OpenC) (Q : QuotLink M π) {C : ℕ} (hC : 0 < C)
    (hK : Kills M C) : ∃ a, ∀ p r n : ℕ, p.Prime → ¬ p ∣ q₀ → r ∈ moduli q₀ → p.Coprime r →
      kO M (p ^ a) ≤ kO M r ⊔ kO M (p ^ n) := by
  obtain ⟨l, hl⟩ := exists_lifts_ind hO Q hC hK
  obtain ⟨w, c, hw⟩ := (radSys Q).exists_fill l
  have hE : c + 1 + 4 ≤ c + 16 := by omega
  refine ⟨w * (c + 16) + (c + 16) + 2 * c + 16, fun p r n hp hq hr hcr h hh => ?_⟩
  have := Fact.mk hp
  have := (fam_kfam (gen Ω).subtype (oInt M)).normal r hr
  have hL : Lifts π ((rzLatH (rep M hq) (fun _ => rfl) (kO M r) _ _ hE).A 0) l := fun i => by
    obtain ⟨y, hy, e⟩ := hl _ _ hE (by omega) p hq r hr hcr i
    exact ⟨y, Rz.shift' (by omega) hy (Nat.le_add_left _ _), e⟩
  have hS := (stp_of_rz (H := kO M r) (E := c + 1) (by omega) (by omega) fun x hx h0 =>
    (hw p (rzLatH (rep M hq) (fun _ => rfl) (kO M r) _ _ hE) hL).exact hx h0).mono (b := w * (c + 16) + (c + 16) + 2 * c + 16)
    (by omega)
  exact hS.cover (rep M hq) (by omega) (fun g => (mem_kO (M := M) hq).2) ((mem_kO hq).1 hh)

end

end SumProduct.PT
