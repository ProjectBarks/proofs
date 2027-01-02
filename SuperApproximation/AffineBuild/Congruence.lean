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

public import SuperApproximation.AffineBuild.Quotient

/-!
# Congruence properties of a polynomial homomorphism

A polynomial homomorphism is `S`-integral on a subgroup of finite index. Elements whose
semisimplification is trivial modulo a large prime `p` are unipotent modulo `p`. The
properties of `Cmp.Choice` pass to any family of kernels containing the joint kernels.
-/

@[expose] public section

set_option linter.all false

open MvPolynomial Module SuperApproximation Shared Finset Matrix
open Calculus (Dp)
open Calculus.Ad (tp vp PVec Ds mat_ind vec_ind ds_smul_dp ds_inv_coprime dp_sqm_iff)
open Expansion (Dv)
open ModelSetup.PO
open scoped commutatorElement

namespace ModelSetup.AB

noncomputable section

/-! ### Integrality -/

theorem sint_of_ds {q₀ : ℕ} (hq₀ : 1 ≤ q₀) {x : ℚ}
    (h : ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ q₀ → Ds 0 (x : ℚ_[p])) : InSInt q₀ x := by
  refine ⟨x.den, (Nat.dvd_pow_self_iff x.den_ne_zero (by omega)).2 fun p hp => ?_⟩
  obtain ⟨hp, hd, -⟩ := Nat.mem_primeFactors.1 hp
  refine Nat.mem_primeFactors.2 ⟨hp, ?_, by omega⟩
  by_contra hq
  have := Fact.mk hp
  have hnum : (x.num : ℚ_[p]) = x * x.den := by
    exact_mod_cast congrArg (Rat.cast : ℚ → ℚ_[p]) (Expansion.num_eq x)
  obtain ⟨k, hk⟩ := hd
  have h1 : Ds (1 : ℕ) (x.den : ℚ_[p]) := by
    rw [hk, Nat.cast_mul]; simpa using (Calculus.Ad.ds_pow (p := p) 1).mul (Ds.nat k)
  have h2 : ((p ^ 1 : ℕ) : ℤ) ∣ x.num := by
    exact_mod_cast (Ds.int_iff 1 x.num).1 (by rw [hnum]; simpa using (h p hq).mul h1)
  rw [pow_one] at h2
  exact hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes x.reduced (Int.ofNat_dvd_left.1 h2) ⟨k, hk⟩)

variable {d e q₀ : ℕ} {Γ : Subgroup (GL (Fin d) ℚ)}

/-- The representation as matrices. -/
abbrev mrep {G : Type} [Group G] (ρ : G →* GL (Fin e) ℚ) : G →* QMat e := (Units.coeHom _).comp ρ

namespace PHom
variable (P : PHom Γ e)

theorem bnd_int : Bnd fun c p _ => ∀ g : Γ, Dp 0 (oRep p Γ g) →
    (c = 0 ∨ Dp c (oRep p Γ g - 1)) → Dp 0 (pRep P.ρ p g) := by
  refine ((Bnd.all fun i => Bnd.all fun j => bnd_evP (P.F i j)).and
    (P.bnd_D.and (bnd_mmQ P.D))).imp fun c p _ ⟨h0, h1, h2⟩ g hg hc => ?_
  rcases hc with rfl | hc
  · intro i j
    have h4 : Ds (-(0 : ℕ)) (evP (tp p ((g : GL (Fin d) ℚ) : QMat d)) (P.F i j)) := h0 i j _ hg
    have h3 : ProductTheory.ev ((g : GL (Fin d) ℚ) : QMat d) (P.F i j) = P.M g i j :=
      congrFun (congrFun (P.ev_F g) i) j
    rw [evP_tp, h3] at h4
    exact h4
  · have e1 := (h1 c g (by omega) hc).mono (j := 0) (by omega)
    have e2 := (h2 c _ hc).mono (j := 0) (by omega)
    exact (e1.of_sub e2).of_sub Dp.one

/-- A polynomial homomorphism is `S`-integral on a subgroup of finite index. -/
theorem exists_int (hq₀ : 1 ≤ q₀) (hΓ : ∀ g : Γ, InGL q₀ (Γ.subtype g)) :
    ∃ Δ : Subgroup Γ, Δ.FiniteIndex ∧ ∀ g ∈ Δ, InGL q₀ (P.ρ g) := by
  obtain ⟨c, hc⟩ := P.bnd_int.unif
  obtain ⟨p₀, hp₀⟩ := P.bnd_int.large
  have hm := Cmp.badC_mem q₀ p₀ c
  have hF := fam_kfam Γ.subtype hΓ
  have key : ∀ g ∈ kfam Γ.subtype hΓ (Cmp.badC q₀ p₀ c), ∀ i j, InSInt q₀ (P.M g i j) :=
    fun g hg i j => sint_of_ds hq₀ fun p hp hq => by
      have h0 := dp_pRep Γ.subtype hΓ hq g
      by_cases hlt : p₀ < p
      · exact hp₀ p hlt g h0 (.inl rfl) i j
      · exact hc c le_rfl p g h0 (.inr ((mem_kfam_pow _ hΓ hq c g).1 (hF.anti _ hm _
          (Cmp.dvd_badC (Calculus.Ad.mem_smallP.2 ⟨not_lt.1 hlt, hp.out, hq⟩)) hg))) i j
  exact ⟨_, hF.fin _ hm, fun g hg i j => ⟨key g hg i j, by
    rw [← map_inv]; exact key _ (inv_mem hg) i j⟩⟩

/-- The displacements of a subgroup with the same Lie algebra span the same space. -/
theorem mem_subSpan_res {Δ : Subgroup (GL (Fin d) ℚ)} (hle : Δ ≤ Γ) (hc : ConnPerfect Δ)
    (he : lieQ Δ = lieQ Γ) (g : Γ) : P.M g - 1 ∈ subSpan (mrep (P.res hle hc).ρ) :=
  sub_one_mem P.conn_range (fun _ hx _ hy => subSpan_mul hx hy) (by
    rw [P.lieQ_range]
    rintro _ ⟨x, hx, rfl⟩
    exact (P.res hle hc).D_mem_of (fun g => mem_subSpan (τ := mrep (P.res hle hc).ρ) g)
      (he ▸ hx)) ⟨g, rfl⟩

end PHom

/-! ### Unipotence modulo `p` -/

theorem exists_sect (T : Submodule ℚ (QMat d)) (δ : QMat d →ₗ[ℚ] QMat d) :
    ∃ s : QMat d →ₗ[ℚ] QMat d, ∀ x ∈ T, x - s (δ x) ∈ T ∧ δ (x - s (δ x)) = 0 := by
  obtain ⟨s, hs⟩ := (δ ∘ₗ T.subtype).rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict _)
  obtain ⟨t, ht⟩ := LinearMap.exists_extend (T.subtype ∘ₗ s)
  refine ⟨t, fun x hx => ?_⟩
  have h1 : t (δ x) = s ((δ ∘ₗ T.subtype).rangeRestrict ⟨x, hx⟩) :=
    LinearMap.congr_fun ht ((δ ∘ₗ T.subtype).rangeRestrict ⟨x, hx⟩)
  have h2 : δ (s ((δ ∘ₗ T.subtype).rangeRestrict ⟨x, hx⟩)) = δ x :=
    congrArg Subtype.val (LinearMap.congr_fun hs ((δ ∘ₗ T.subtype).rangeRestrict ⟨x, hx⟩))
  rw [h1]
  exact ⟨sub_mem hx (s _).2, by rw [map_sub, h2, sub_self]⟩

section Uni
variable {p : ℕ} [hp : Fact p.Prime]

theorem dp_pow_zero {x : PMat p d} (hx : Dp 0 x) (k : ℕ) : Dp 0 (x ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact Dp.one
  | succ k ih => rw [pow_succ]; exact ih.mul' hx le_rfl

theorem dp_pow_sub {i : ℤ} {x y : PMat p d} (hx : Dp 0 x) (hy : Dp 0 y) (h : Dp i (x - y))
    (k : ℕ) : Dp i (x ^ k - y ^ k) := by
  induction k with
  | zero => simpa using Dp.zero i
  | succ k ih =>
    rw [pow_succ, pow_succ, show x ^ k * x - y ^ k * y = (x ^ k - y ^ k) * x + y ^ k * (x - y) by
      noncomm_ring]
    exact (ih.mul' hx (by omega)).add ((dp_pow_zero hy k).mul' h (by omega))

end Uni

/-- If `x ^ r ≡ 0` modulo `p` and `r ≤ p`, then `(1 + x) ^ p ≡ 1`. -/
theorem dv_one_add_pow {R : Type*} [Ring R] {p r : ℕ} (hp : p.Prime) (hr : r ≤ p) {x : R}
    (hx : Dv p (x ^ r)) : Dv p ((x + 1) ^ p - 1) := by
  rw [(Commute.one_right x).add_pow, sum_range_succ']
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_pow, add_sub_cancel_right]
  refine Dv.sum _ _ fun k hk => ?_
  have hk := mem_range.1 hk
  rcases le_or_gt r (k + 1) with h | h
  · obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le h
    rw [hl, pow_add]; exact (hx.mul_right _).mul_right _
  · obtain ⟨l, hl⟩ := hp.dvd_choose_self k.succ_ne_zero (by omega)
    rw [hl, ← nsmul_eq_mul', mul_smul]; exact Dv.smul _ _

/-- At large primes, elements with trivial semisimplification modulo `p` have `p`-th power
trivial modulo `p`. -/
theorem Semi.large_uni (Z : Semi (lieQ Γ)) (hc : ConnPerfect Γ) :
    ∃ p₀ : ℕ, ∀ (q₀ p : ℕ) (hΓ : ∀ g : Γ, InGL q₀ (Γ.subtype g)) [Fact p.Prime], p₀ < p →
      ¬ p ∣ q₀ → ∀ g : Γ, Dp 1 (tp p (Z.δ ((g : GL (Fin d) ℚ) : QMat d)) - 1) →
        g ^ p ∈ kfam Γ.subtype hΓ p := by
  obtain ⟨s, hs⟩ := exists_sect Z.T Z.δ
  obtain ⟨r, hr⟩ := Z.nil
  obtain ⟨p₀, hp₀⟩ := (bnd_mmQ s).large
  refine ⟨p₀ + r, fun q₀ p hΓ hp hlt hq g hg => ?_⟩
  have hm := Expansion.prime_mem_moduli hp.out hq
  set x : QMat d := ((g : GL (Fin d) ℚ) : QMat d) - 1
  obtain ⟨y1, y2⟩ := hs x (sub_mem (Z.mem_T hc g.2) Z.one)
  have hy : (x - s (Z.δ x)) ^ r = 0 := by
    simpa using hr (List.replicate r (x - s (Z.δ x))) (by simp) fun z hz => by
      rw [List.eq_of_mem_replicate hz]; exact ⟨y1, y2⟩
  have h1 : Dp 1 (tp p (s (Z.δ x))) := by
    rw [← mmQ_tp, map_sub, Z.δ_one, map_sub, map_one]
    simpa using hp₀ p (by omega) 1 _ hg
  have hx0 : Dp 0 (tp p x) := by
    rw [map_sub, map_one]; exact (dp_pRep Γ.subtype hΓ hq g).sub Dp.one
  have h2 : Dp 1 (tp p (x ^ r)) := by
    have := dp_pow_sub hx0 (hx0.sub (h1.mono (by omega))) (y := tp p x - tp p (s (Z.δ x)))
      (by simpa using h1) r
    rwa [← map_sub, ← map_pow, ← map_pow, hy, map_zero, sub_zero] at this
  rw [redFam_kfam _ _ p hm, map_pow]
  have h3 : Dv (p ^ 1) ((sRep Γ.subtype hΓ g - 1) ^ r) := by
    rw [dp_sqm_iff hq, map_pow, map_sub, map_one]; exact h2
  rw [pow_one] at h3
  simpa using dv_one_add_pow hp.out (by omega) h3

/-! ### Roots -/

theorem mem_kfam_of_pow {G : Type} [Group G] (ρ : G →* GL (Fin e) ℚ) (h : ∀ g, InGL q₀ (ρ g))
    {p : ℕ} [hp : Fact p.Prime] (hq : ¬ p ∣ q₀) {j m : ℕ} (hj : 1 ≤ j) (hm : m.Coprime p) {g : G}
    (h1 : g ∈ kfam ρ h (p ^ j)) (h2 : g ^ m ∈ kfam ρ h (p ^ (j + 1))) :
    g ∈ kfam ρ h (p ^ (j + 1)) := by
  rw [redFam_kfam ρ h _ (pow_mem_moduli hp.out hq _)] at h1 h2 ⊢
  rw [map_pow] at h2
  have h3 := (dv_pow_rem h1 m).of_dvd (show p ^ (j + 1) ∣ p ^ j * p ^ j by
    rw [← pow_add]; exact pow_dvd_pow p (by omega))
  have h4 := h2.sub h3
  rw [sub_sub_cancel] at h4
  rw [dp_sqm_iff hq] at h4 ⊢
  rw [map_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ_[p]] at h4
  have hm0 : (m : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 fun e => by
    rw [e, Nat.coprime_zero_left] at hm; exact hp.out.one_lt.ne' hm
  have := ds_smul_dp (ds_inv_coprime hm) h4
  rwa [inv_smul_smul₀ hm0, zero_add] at this

/-! ### The choice of a subgroup -/

section Ch
variable {S : AdSys Γ}

/-- `Cmp.exists_choice` with a lower bound for the threshold. -/
theorem exists_choice' {Ω : Finset (GL (Fin d) ℚ)} {T : Cmp S q₀ (gen Ω)} (M : Model q₀ d Ω)
    (hK : M.ker = T.kA) (p₁ : ℕ) :
    ∃ B p₀ l e H, T.Choice B p₀ l e H ∧ p₁ ≤ p₀ ∧ H.FiniteIndex := by
  obtain ⟨B, a, ha⟩ := T.exists_big
  obtain ⟨b, hb⟩ := StrongApprox.large_red M
  obtain ⟨l, hl⟩ := T.bnd_good.unif
  obtain ⟨p₀, hp₀⟩ : ∃ p₀, p₀ = a + b + B + p₁ + 1 := ⟨_, rfl⟩
  have hB : T.Big B p₀ := ha.mono T (by omega)
  have hD := Cmp.badC_mem q₀ p₀ (l + 1 + 16)
  have : (T.deepK p₀ (l + 1)).Normal := by
    have := T.famA.normal _ hD; have := T.famO.normal _ hD
    unfold Cmp.deepK; infer_instance
  have : (T.deepK p₀ (l + 1)).FiniteIndex := by
    have := T.famA.fin _ hD; have := T.famO.fin _ hD
    unfold Cmp.deepK; infer_instance
  obtain ⟨H, hle, hfin, hH⟩ := exists_perfect_sub (Shared.gens Ω) Expansion.closure_gens
    (T.deepK p₀ (l + 1)) T.kA (fun p => T.kA p ⊓ T.kO p) (fun p => p.Prime ∧ ¬ p ∣ q₀ ∧ p₀ < p) B
    fun p ⟨hp, hq, hlt⟩ => by
      have := Fact.mk hp
      have hm := Expansion.prime_mem_moduli hp hq
      have := T.famA.normal _ hm; have := T.famO.normal _ hm
      have := T.famA.fin _ hm; have := T.famO.fin _ hm
      refine ⟨inferInstance, inferInstance, inferInstance, inf_le_left, ?_, fun g hg g' => ?_, ?_⟩
      · rw [Subgroup.inf_relIndex_left]; exact hB.bound p hlt hq
      · have := hB.comm_mem hlt hq (n := 1) (g := g) (by rwa [pow_one]) g'
        rwa [pow_one] at this
      · have := le_comm_sup_ker (hb p hp (by omega) hq) (T.deepK p₀ (l + 1))
        rwa [hK] at this
  exact ⟨B, p₀, l, l + 1, H, ⟨hB, by omega, hl l le_rfl, l.le_succ, l.succ_ne_zero, hle,
    fun p hp hq hlt => hH p ⟨hp, hq, hlt⟩⟩, by omega, hfin⟩

variable {G G' : Type} [Group G] [Group G'] {T : Cmp S q₀ G} {B p₀ l e : ℕ} {H : Subgroup G}
  (X : T.Choice B p₀ l e H) (f : G' →* G)
include X

theorem deep_of {p : ℕ} (hp : p.Prime) (hc : p ∣ Cmp.badC q₀ p₀ e) {g : G} (hg : g ∈ H) :
    ¬ p ∣ q₀ ∧ g ∈ T.kA (p ^ 16) ∧ g ∈ T.kO (p ^ 16) := by
  have hm := Cmp.mem_of_dvd_badC hp hc
  have hd := (pow_dvd_pow p (Nat.le_add_left 16 e)).trans (Cmp.dvd_badC hm)
  exact ⟨(Calculus.Ad.smallP_spec p hm).2, T.famA.anti _ (Cmp.badC_mem q₀ p₀ _) _ hd (X.deep hg).1,
    T.famO.anti _ (Cmp.badC_mem q₀ p₀ _) _ hd (X.deep hg).2⟩

theorem small_of {p : ℕ} (hp : p.Prime) (hc : p ∣ Cmp.badC q₀ p₀ e) {g : G} (hg : g ∈ H) (n : ℕ)
    (h : g ∈ T.kA (p ^ (n + (Cmp.badC q₀ p₀ e).factorization p))) : g ∈ T.kO (p ^ n) := by
  have hm := Cmp.mem_of_dvd_badC hp hc
  have hq := (Calculus.Ad.smallP_spec p hm).2
  have : Fact p.Prime := ⟨hp⟩
  rw [Cmp.badC, Calculus.Ad.factorization_prod_pow (fun _ => e)
    (fun r hr => (Calculus.Ad.smallP_spec r hr).1) hm] at h
  have hU := (T.mem_kO hq _ g).1 (T.famO.anti _ (Cmp.badC_mem q₀ p₀ _) _ (Cmp.dvd_badC hm)
    (X.deep hg).2)
  have hV := (T.mem_kA hq _ g).1 (T.famA.anti _ (Cmp.badC_mem q₀ p₀ _) _ (Cmp.dvd_badC hm)
    (X.deep hg).1)
  have hV' := (T.mem_kA hq _ g).1 h
  have hmax : Dp (max (n + e) (e + 16) : ℕ) (T.aP p g - 1) := by
    rcases le_total (n + e) (e + 16) with h' | h'
    · rwa [max_eq_right h']
    · rwa [max_eq_left h']
  have := X.le
  have := (X.good p).small T (hU.mono (by omega)) (hV.mono (by omega)) (by omega) hmax
  exact (T.mem_kO hq _ g).2 (this.mono (by omega))

theorem pow_fact {p : ℕ} [hp : Fact p.Prime] (hq : ¬ p ∣ q₀) (hlt : p₀ < p) {g : G}
    (hg : g ∈ T.kA p) : g ^ B.factorial ∈ T.kO p := by
  have := T.famO.fin _ (Expansion.prime_mem_moduli hp.out hq)
  exact (Subgroup.pow_mem_of_relIndex_ne_zero_of_dvd relIndex_ne_zero' hg
    fun m hm hle => Nat.dvd_factorial hm (hle.trans (X.big.bound p hlt hq))).1

theorem cop_fact {p : ℕ} (hp : p.Prime) (hlt : p₀ < p) : B.factorial.Coprime p :=
  (hp.coprime_iff_not_dvd.2 fun h => absurd (hp.dvd_factorial.1 h)
    (not_le.2 (X.lt.trans hlt))).symm

theorem perf_of (hf : f.range = H) {p : ℕ} [hp : Fact p.Prime] (hq : ¬ p ∣ q₀) (hlt : p₀ < p)
    (n : ℕ) (htop : commutator G' ⊔ (T.kA (p ^ n)).comap f = ⊤) :
    commutator G' ⊔ (T.kA (p ^ n) ⊓ T.kO (p ^ n)).comap f = ⊤ := by
  have hmem : ∀ g, f g ∈ H := fun g => hf ▸ ⟨g, rfl⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine eq_top_iff.2 (htop.ge.trans (sup_le_sup_left (fun g hg => ⟨hg, ?_⟩) _))
    exact (T.mem_kO hq 0 _).2 ((dp_pRep T.σ T.σ_int hq _).sub Dp.one)
  have hmn := pow_mem_moduli hp.out hq n
  have hm1 := Expansion.prime_mem_moduli hp.out hq
  have := T.famA.normal _ hmn
  have := T.famO.normal _ hmn
  have := T.famO.fin _ hmn
  have := T.famA.normal _ hm1
  have := T.famO.normal _ hm1
  have : ((T.kA (p ^ n) ⊓ T.kO (p ^ n)).comap f).FiniteIndex := by
    have := T.famA.fin _ hmn
    rw [Subgroup.comap_inf]; infer_instance
  have : ((T.kA (p ^ n) ⊓ T.kO (p ^ n)).comap f).Normal := by
    rw [Subgroup.comap_inf]; infer_instance
  have : ((T.kA p ⊓ T.kO p).comap f).Normal := by
    rw [Subgroup.comap_inf]; infer_instance
  have hL : commutator G' ⊔ (T.kA p ⊓ T.kO p).comap f = ⊤ := by
    refine eq_top_iff.2 fun g _ => ?_
    have hmap : (commutator G').map f = ⁅H, H⁆ := by
      rw [commutator_def, Subgroup.map_commutator, ← MonoidHom.range_eq_map, hf]
    obtain ⟨_, ⟨c, hc, rfl⟩, y, hy, e'⟩ := Subgroup.mem_sup_of_normal_right.1
      (hmap ▸ X.perf p hp.out hq hlt (hmem g) : f g ∈ (commutator _).map f ⊔ _)
    refine Subgroup.mem_sup_of_normal_right.2 ⟨c, hc, c⁻¹ * g, ?_, mul_inv_cancel_left _ _⟩
    rw [Subgroup.mem_comap, map_mul, map_inv, ← e', inv_mul_cancel_left]; exact hy
  refine sup_eq_top_of_pow (n := n) hp.out (X.lt.trans hlt) (X.bound f hq hlt n) htop hL
    fun g hg => ?_
  have h2 : f (g ^ p ^ n) ∈ T.kA (p ^ n) := by
    rw [map_pow]; exact pow_mem_kfam _ _ hp.out hq hg.1 n
  refine Subgroup.mem_sup_right ⟨h2, X.big.agree' hlt hq ?_ h2⟩
  rw [map_pow]; exact pow_mem hg.2 _

end Ch

end

end ModelSetup.AB
