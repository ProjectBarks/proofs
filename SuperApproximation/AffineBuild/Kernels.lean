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

public import SuperApproximation.AffineBuild.Tau

/-!
# Logarithms and congruence kernels of the affine homomorphism
-/

@[expose] public section

set_option linter.all false

open MvPolynomial Module SuperApproximation Shared Finset Matrix
open Calculus (Dp)
open Calculus.Ad (tp vp PVec Ds mat_ind vec_ind)
open ModelSetup.PO
open scoped commutatorElement

namespace ModelSetup.AB

noncomputable section

variable {d e n a b q₀ : ℕ}

/-! ### Dense subgroups -/

section Dense
open AdSys (Dense)
variable {Γ Δ : Subgroup (GL (Fin d) ℚ)} {Ω Ω' : Finset (GL (Fin d) ℚ)}

theorem dense_self (Γ : Subgroup (GL (Fin d) ℚ)) : Dense Γ Γ :=
  ⟨le_rfl, ⟨by rw [Subgroup.subgroupOf_self, Subgroup.index_top]; exact one_ne_zero⟩, rfl⟩

theorem dense_conn (hc : ConnPerfect Γ) (h : Dense Γ Δ) : ConnPerfect Δ :=
  connPerfect_of_zclG h.eq hc

theorem dense_lie (h : Dense Γ Δ) : lieQ Δ = lieQ Γ := lieQ_eq_of_zclG h.eq

theorem dense_sub (hT : TransferDownC) (hc : ConnPerfect Γ) (hV : Valid q₀ Ω)
    (h : Dense Γ (gen Ω)) (K : Subgroup (gen Ω)) (hK : K.FiniteIndex) :
    ∃ Ω' : Finset (GL (Fin d) ℚ), Valid q₀ Ω' ∧ ∃ h' : Dense Γ (gen Ω'),
      ∃ hle : gen Ω' ≤ gen Ω, (Subgroup.inclusion hle).range = K := by
  obtain ⟨Ω', hV', hle, e⟩ := exists_sub_gen hT hV K hK
  have hf := finIdx_range hK hle e
  exact ⟨Ω', hV', ⟨hle.trans h.le, relIndex_ne_zero_trans hle h.le hf h.fin,
    (zclG_eq_of_finiteIndex hle hf (h.eq ▸ zirr_of_connPerfect hc)).trans h.eq⟩, hle, e⟩

end Dense

/-! ### Logarithms -/

section Log
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G]

theorem dp_pow_rep (f : G →* PMat p d) {g : G} (hg : Dp 2 (f g - 1)) (m : ℕ) :
    Dp 2 (f (g ^ m) - 1) := by
  rw [map_pow, ← Calculus.pexp_plog hg, Calculus.pexp_pow (Calculus.dp_plog le_rfl hg)]
  exact Calculus.dp_pexp le_rfl ((Calculus.dp_plog le_rfl hg).nsmul m)

theorem plog_pow_rep (f : G →* PMat p d) {g : G} (hg : Dp 2 (f g - 1)) (m : ℕ) :
    plog (f (g ^ m)) = (m : ℚ_[p]) • plog (f g) := by
  rw [map_pow, plog_pow hg, Nat.cast_smul_eq_nsmul]

theorem dp_of_deep {x : PMat p d} (h : Deep 16 x) : Dp 2 x :=
  (Calculus.deep_iff.1 h).mono (by omega)

/-- Two linear images of one vector, after passing to a power. -/
theorem exists_pair {D : ℕ} (f : G →* PMat p d) (f' : G →* PMat p e)
    (A : PVec p D →ₗ[ℚ_[p]] PMat p d) (B : PVec p D →ₗ[ℚ_[p]] PMat p e) {g : G} {m : ℕ}
    (hm : 0 < m) (h : Dp 2 (f g - 1)) (h' : Dp 2 (f' g - 1)) {x : PVec p D}
    (e1 : plog (f (g ^ m)) = A x) (e2 : plog (f' (g ^ m)) = B x) :
    ∃ x, plog (f g) = A x ∧ plog (f' g) = B x := by
  have hm0 : (m : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  rw [plog_pow_rep f h] at e1
  rw [plog_pow_rep f' h'] at e2
  exact ⟨(m : ℚ_[p])⁻¹ • x, by rw [map_smul, ← e1, inv_smul_smul₀ hm0],
    by rw [map_smul, ← e2, inv_smul_smul₀ hm0]⟩

variable {Γ : Subgroup (GL (Fin d) ℚ)}

/-- The logarithm of the image, computed by any map agreeing with the differential. -/
theorem PHom.log_eq (P : PHom Γ e) {D : ℕ} (F : QVec D →ₗ[ℚ] QMat e) (π : QMat d →ₗ[ℚ] QVec D)
    (hD : ∀ x ∈ lieQ Γ, P.D x = F (π x)) {g : Γ} (hU : Dp 2 (oRep p Γ g - 1))
    (hV : Dp 2 (pRep P.ρ p g - 1)) :
    plog (pRep P.ρ p g) = vmQ F (mvQ π (plog (oRep p Γ g))) :=
  (P.log hU hV).trans (sp_eq (mmQ P.D) (vmQ F ∘ₗ mvQ π) (fun x hx => by
    rw [LinearMap.comp_apply, mmQ_tp, mvQ_tp, vmQ_vp, hD x hx]) (lg_mem hU))

/-- The logarithm of a coordinate of the image. -/
theorem PHom.log_vec (P : PHom Γ e) (L : QMat e →ₗ[ℚ] QVec n) (i : Fin n) (j k : Fin e)
    (hL : ∀ x, L x i = x j k) (φ : QMat d →ₗ[ℚ] QVec n)
    (hD : ∀ x ∈ lieQ Γ, L (P.D x) = φ x) {g : Γ} (hU : Dp 2 (oRep p Γ g - 1))
    (hV : Dp 2 (pRep P.ρ p g - 1)) :
    plog (pRep P.ρ p g) j k = mvQ φ (plog (oRep p Γ g)) i := by
  rw [P.log hU hV]
  have h1 : mmQ P.D (plog (oRep p Γ g)) j k = mvQ (L ∘ₗ P.D) (plog (oRep p Γ g)) i :=
    mat_ind (entryLinearMap ℚ_[p] ℚ_[p] j k ∘ₗ mmQ P.D) (LinearMap.proj i ∘ₗ mvQ (L ∘ₗ P.D))
      (fun x => by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, mmQ_tp, mvQ_tp]
        exact congrArg (fun r : ℚ => (r : ℚ_[p])) (hL _).symm) _
  rw [h1, sp_eq (mvQ (L ∘ₗ P.D)) (mvQ φ) (fun x hx => by
    rw [mvQ_tp, mvQ_tp, LinearMap.comp_apply, hD x hx]) (lg_mem hU)]

end Log

/-- A homomorphism `g ↦ A (Ad g - 1) + 1`. -/
def PHom.ofA {Γ : Subgroup (GL (Fin d) ℚ)} (hc : ConnPerfect Γ)
    (A : Module.End ℚ (QMat d) →ₗ[ℚ] QMat e) (ρ : Γ →* GL (Fin e) ℚ)
    (h : ∀ g : Γ, A (cj g - 1) = mrep ρ g - 1) : PHom Γ e :=
  PHom.ofOp hc 0 A 1 ρ fun g => by rw [LinearMap.zero_apply, zero_add, h, add_sub_cancel]; rfl

theorem PHom.D_ofA {Γ : Subgroup (GL (Fin d) ℚ)} (hc : ConnPerfect Γ)
    (A : Module.End ℚ (QMat d) →ₗ[ℚ] QMat e) (ρ : Γ →* GL (Fin e) ℚ) h (y : QMat d) :
    (PHom.ofA hc A ρ h).D y = A (bB d y) :=
  (PHom.D_ofOp hc 0 A 1 ρ _ y).trans (zero_add _)

/-! ### Kernels -/

section Ker
variable {G : Type} [Group G]

theorem dvdS_zero (q : ℕ) : DvdS q₀ q 0 := ⟨0, (Expansion.sint q₀).zero_mem, by simp⟩

theorem mem_kfam_iff (ρ : G →* GL (Fin e) ℚ) (h : ∀ g, InGL q₀ (ρ g)) {q : ℕ}
    (hq : q ∈ moduli q₀) (g : G) :
    g ∈ kfam ρ h q ↔ ∀ i j, DvdS q₀ q ((mrep ρ g - 1 : QMat e) i j) := by
  rw [redFam_kfam ρ h q hq, Expansion.dv_smat_iff]
  refine forall₂_congr fun i j => ?_
  rw [Expansion.dv_iff_dvdS]
  change DvdS q₀ q (Expansion.sqm q₀ _ (sRep ρ h g - 1) i j) ↔ _
  rw [map_sub, map_one]; rfl

theorem afb_forall {K : Type} [CommRing K] (r : K) (s : Matrix (Fin n) (Fin n) K)
    (v : Fin n → K) (P : K → Prop) (hr : P r) (h0 : P 0) :
    (∀ i j, P (afb r s v i j)) ↔ (∀ i j, P (s i j)) ∧ ∀ i, P (v i) := by
  simp only [Fin.forall_fin_succ, afb_zz, afb_zs, afb_sz, afb_ss, hr, h0, implies_true,
    true_and, and_self]
  exact ⟨fun h => ⟨fun i => (h i).2, fun i => (h i).1⟩, fun h i => ⟨h.2 i, h.1 i⟩⟩

theorem dg2_forall {K : Type} [CommRing K] (x : Matrix (Fin a) (Fin a) K)
    (y : Matrix (Fin b) (Fin b) K) (P : K → Prop) (h0 : P 0) :
    (∀ i j, P (dg2 x y i j)) ↔ (∀ i j, P (x i j)) ∧ ∀ i j, P (y i j) := by
  refine ⟨fun h => ⟨fun i j => ?_, fun i j => ?_⟩, fun h i j => ?_⟩
  · rw [← bl1_dg2 x y]; exact h _ _
  · rw [← bl2_dg2 x y]; exact h _ _
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  rcases i with i | i <;> rcases j with j | j <;> simp [dg2, h0, h]

/-- Kernels of an affine representation. -/
theorem mem_kfam_aff (τ : G →* GL (Fin (n + 1)) ℚ) (hτ : ∀ g, InGL q₀ (τ g))
    (σ : G →* GL (Fin n) ℚ) (hσ : ∀ g, InGL q₀ (σ g)) (v : G → QVec n)
    (e : ∀ g, mrep τ g = affMat (mrep σ g) (v g)) {q : ℕ} (hq : q ∈ moduli q₀) (g : G) :
    g ∈ kfam τ hτ q ↔ g ∈ kfam σ hσ q ∧ DvdV q₀ q (v g) := by
  rw [mem_kfam_iff τ hτ hq, mem_kfam_iff σ hσ hq, e, show affMat (mrep σ g) (v g) - 1 =
    afb 0 (mrep σ g - 1) (v g) by
      change afb 1 _ _ - 1 = _
      rw [← afb_one, afb_sub, sub_self, sub_zero], afb_forall _ _ _ _ (dvdS_zero q) (dvdS_zero q)]; rfl

/-- Kernels of a block of a representation. -/
theorem kfam_le_bl2 (ρ : G →* GL (Fin (a + b)) ℚ) (hρ : ∀ g, InGL q₀ (ρ g))
    (σ : G →* GL (Fin b) ℚ) (hσ : ∀ g, InGL q₀ (σ g)) (e : ∀ g, bl2 (mrep ρ g) = mrep σ g)
    {q : ℕ} (hq : q ∈ moduli q₀) : kfam ρ hρ q ≤ kfam σ hσ q := fun g hg => by
  rw [mem_kfam_iff _ _ hq] at hg ⊢
  intro i j
  rw [← e]
  have : (bl2 (mrep ρ g) - 1 : QMat b) i j =
      (mrep ρ g - 1 : QMat (a + b)) (Fin.natAdd a i) (Fin.natAdd a j) := by
    have e1 : bl2 (1 : QMat (a + b)) = 1 := by rw [← dg2_one, bl2_dg2]
    rw [← e1]; rfl
  rw [this]; exact hg _ _

theorem int_of_aff {τ : G →* GL (Fin (n + 1)) ℚ} (hτ : ∀ g, InGL q₀ (τ g))
    {σ : G →* GL (Fin n) ℚ} {v : G → QVec n}
    (e : ∀ g, mrep τ g = affMat (mrep σ g) (v g)) :
    (∀ g, InGL q₀ (σ g)) ∧ ∀ g i, InSInt q₀ (v g i) := by
  have h : ∀ g, (∀ i j, InSInt q₀ (mrep σ g i j)) ∧ ∀ i, InSInt q₀ (v g i) := fun g =>
    (afb_forall 1 _ _ (InSInt q₀) (Expansion.sint q₀).one_mem (Expansion.sint q₀).zero_mem).1
      fun i j => by
        change InSInt q₀ (affMat (mrep σ g) (v g) i j); rw [← e]; exact (hτ g i j).1
  exact ⟨fun g i j => ⟨(h g).1 i j, by rw [← map_inv]; exact (h g⁻¹).1 i j⟩, fun g => (h g).2⟩

end Ker

/-! ### Families above the joint kernels -/

section Ch
variable {Γ : Subgroup (GL (Fin d) ℚ)} {S : AdSys Γ} {G G' : Type} [Group G] [Group G']
  {T : Cmp S q₀ G} {B p₀ l c : ℕ} {H : Subgroup G} (X : T.Choice B p₀ l c H) (f : G' →* G)
  (σ : G' →* GL (Fin n) ℚ) (hσ : ∀ g, InGL q₀ (σ g))
  (hle : ∀ q ∈ moduli q₀, (T.kO q).comap f ≤ kfam σ hσ q)

include X hle

theorem above_small (hf : f.range = H) {p : ℕ} (hp : p.Prime) (hc : p ∣ Cmp.badC q₀ p₀ c) :
    (∀ g, g ∈ (T.kA (p ^ 16)).comap f ⊓ kfam σ hσ (p ^ 16)) ∧
      ∀ j g, g ∈ (T.kA (p ^ (j + (Cmp.badC q₀ p₀ c).factorization p))).comap f →
        g ∈ (T.kA (p ^ j)).comap f ⊓ kfam σ hσ (p ^ j) := by
  have hmem : ∀ g, f g ∈ H := fun g => hf ▸ ⟨g, rfl⟩
  have hq := (Calculus.Ad.smallP_spec p (Cmp.mem_of_dvd_badC hp hc)).2
  refine ⟨fun g => ⟨(deep_of X hp hc (hmem g)).2.1,
    hle _ (pow_mem_moduli hp hq 16) (deep_of X hp hc (hmem g)).2.2⟩, fun j g hg => ⟨?_, ?_⟩⟩
  · exact T.famA.anti _ (pow_mem_moduli hp hq _) _ (pow_dvd_pow p (Nat.le_add_right _ _)) hg
  · exact hle _ (pow_mem_moduli hp hq j) (small_of X hp hc (hmem g) j hg)

theorem above_bound {p : ℕ} (hp : p.Prime) (hq : ¬ p ∣ q₀) (hc : ¬ p ∣ Cmp.badC q₀ p₀ c)
    (j : ℕ) : ((T.kA (p ^ j)).comap f ⊓ kfam σ hσ (p ^ j)).relIndex
      ((T.kA (p ^ j)).comap f) ≤ B := by
  have := Fact.mk hp
  have := T.famO.fin _ (pow_mem_moduli hp hq j)
  have := T.famA.fin _ (pow_mem_moduli hp hq j)
  have : ((T.kA (p ^ j) ⊓ T.kO (p ^ j)).comap f).FiniteIndex := by
    rw [Subgroup.comap_inf]; infer_instance
  have h1 : (T.kA (p ^ j) ⊓ T.kO (p ^ j)).comap f ≤ (T.kA (p ^ j)).comap f ⊓ kfam σ hσ (p ^ j) :=
    fun g hg => ⟨hg.1, hle _ (pow_mem_moduli hp hq j) hg.2⟩
  exact (Subgroup.relIndex_le_of_le_left h1 relIndex_ne_zero').trans (X.bound f hq (X.big' hp hq hc) j)

theorem above_central {p : ℕ} (hp : p.Prime) (hq : ¬ p ∣ q₀) (hc : ¬ p ∣ Cmp.badC q₀ p₀ c)
    {j : ℕ} {g : G'} (hg : g ∈ (T.kA (p ^ j)).comap f) (h : G') :
    ⁅g, h⁆ ∈ (T.kA (p ^ j)).comap f ⊓ kfam σ hσ (p ^ j) := by
  have := Fact.mk hp
  have h1 : f ⁅g, h⁆ ∈ T.kA (p ^ j) ⊓ T.kO (p ^ j) := by
    rw [map_commutatorElement]; exact X.big.comm_mem (X.big' hp hq hc) hq hg _
  exact ⟨h1.1, hle _ (pow_mem_moduli hp hq j) h1.2⟩

theorem above_perfect (hf : f.range = H) {p : ℕ} (hp : p.Prime) (hq : ¬ p ∣ q₀)
    (hc : ¬ p ∣ Cmp.badC q₀ p₀ c) (j : ℕ)
    (htop : commutator G' ⊔ (T.kA (p ^ j)).comap f = ⊤) :
    commutator G' ⊔ ((T.kA (p ^ j)).comap f ⊓ kfam σ hσ (p ^ j)) = ⊤ := by
  have := Fact.mk hp
  exact eq_top_iff.2 ((perf_of X f hf hq (X.big' hp hq hc) j htop).ge.trans
    (sup_le_sup_left (fun g hg => ⟨hg.1, hle _ (pow_mem_moduli hp hq j) hg.2⟩) _))

theorem above_agree {p : ℕ} (hp : p.Prime) (hq : ¬ p ∣ q₀) (hc : ¬ p ∣ Cmp.badC q₀ p₀ c)
    {j : ℕ} (hj : 1 ≤ j) : ((T.kA (p ^ j)).comap f ⊓ kfam σ hσ (p ^ j)) ⊓
      (T.kA (p ^ (j + 1))).comap f ≤ (T.kA (p ^ (j + 1))).comap f ⊓ kfam σ hσ (p ^ (j + 1)) := by
  have := Fact.mk hp
  have hlt := X.big' hp hq hc
  intro g hg
  refine ⟨hg.2, mem_kfam_of_pow σ hσ hq hj (cop_fact X hp hlt) hg.1.2
    (hle _ (pow_mem_moduli hp hq _) ?_)⟩
  rw [Subgroup.mem_comap, map_pow]
  refine X.big.agree' hlt hq (pow_fact X hq hlt ?_) (pow_mem (show f g ∈ T.kA _ from hg.2) _)
  exact T.famA.anti _ (pow_mem_moduli hp hq j) _ (dvd_pow_self p (by omega)) hg.1.1

omit hle σ hσ in
/-- The joint kernel modulo `p`. -/
theorem joint_at (hf : f.range = H) {p : ℕ} (hp : p.Prime) (hq : ¬ p ∣ q₀)
    (hc : ¬ p ∣ Cmp.badC q₀ p₀ c) :
    ((T.kA p ⊓ T.kO p).comap f).Normal ∧ ((T.kA p ⊓ T.kO p).comap f).FiniteIndex ∧
      ((T.kA p ⊓ T.kO p).comap f).relIndex ((T.kA p).comap f) ≤ B ∧
      (∀ g ∈ (T.kA p).comap f, ∀ h, ⁅g, h⁆ ∈ (T.kA p ⊓ T.kO p).comap f) ∧
      (commutator G' ⊔ (T.kA p).comap f = ⊤ →
        commutator G' ⊔ (T.kA p ⊓ T.kO p).comap f = ⊤) := by
  have := Fact.mk hp
  have hlt := X.big' hp hq hc
  have hm := Expansion.prime_mem_moduli hp hq
  have := T.famO.fin _ hm
  have := T.famA.fin _ hm
  have := T.famO.normal _ hm
  have := T.famA.normal _ hm
  have h1 := X.bound f hq hlt 1
  have h2 := perf_of X f hf hq hlt 1
  rw [pow_one] at h1 h2
  refine ⟨by rw [Subgroup.comap_inf]; infer_instance, by rw [Subgroup.comap_inf]; infer_instance,
    h1, fun g hg h => ?_, h2⟩
  have := X.big.comm_mem hlt hq (n := 1) (g := f g) (by rwa [pow_one]) (f h)
  rwa [pow_one, ← map_commutatorElement] at this

end Ch

end

end ModelSetup.AB
