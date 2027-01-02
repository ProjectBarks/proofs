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

public import SuperApproximation.BoundedAffine.Seeds

/-!
# Filling the vectors

From seeds generating `V` modulo `p` at the primes of `J` we fill the vectors modulo `p`
simultaneously at these primes, fill the deeper layers by commutators with Levi elements,
and correct a cover of the Levi reduction.
-/

@[expose] public section

set_option linter.all false

namespace Expansion

open Finset SuperApproximation Shared
open Real (exp log)
open scoped commutatorElement

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

/-- A perfect central extension of bounded kernel size is quasirandom. -/
theorem quasi_central {Γ : Type} [Group Γ] (Q : FQuot Γ) {N : Subgroup Γ} {B : ℕ} {m : ℝ}
    (hc : CentralOver N Q.π.ker) (hB : Q.π.ker.relIndex N ≤ B)
    (hperf : commutator Γ ⊔ Q.π.ker = ⊤)
    (hQ : ∀ (G : Type) [Group G] [Fintype G] (φ : Γ →* G),
      Function.Surjective φ → commutator G = ⊤ →
      (N.map φ) ≤ Subgroup.center G → Nat.card (N.map φ) ≤ B → Quasirandom G m) :
    Quasirandom Q.G m := by
  refine hQ _ Q.π Q.surj ?_ ?_ (by rwa [← Subgroup.relIndex_ker])
  · have := congrArg (Subgroup.map Q.π) hperf
    rwa [Subgroup.map_sup, Subgroup.map_top_of_surjective _ Q.surj,
      (Subgroup.map_eq_bot_iff _).2 le_rfl, sup_bot_eq, commutator_def,
      Subgroup.map_commutator, Subgroup.map_top_of_surjective _ Q.surj] at this
  · rintro _ ⟨z, hz, rfl⟩
    refine Subgroup.mem_center_iff.2 fun x => ?_
    obtain ⟨h, rfl⟩ := Q.surj x
    have := hc z hz h
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at this
    exact this.symm

section Model
variable {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} (M : AffModel q₀ d Ω)

/-- Mixing in the Levi reduction modulo `p`. -/
def HMix (r p : ℕ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ Mixes (hquot M p).G K ∧ ((p ^ M.n : ℕ) : ℝ) ≤ K ^ r

theorem exists_hmix (hS : StrongC) (hFa : FactorsC) (hLa : LayersC) (hQ : QuasiC)
    (hGo : GowersC) : ∃ r p₀ : ℕ, ∀ p, p.Prime → ¬ p ∣ q₀ → p₀ < p → HMix M r p := by
  obtain ⟨C, p₁, hC⟩ := exists_hwidth_pow M hS hFa hLa 1
  obtain ⟨κ, hκ, hQ⟩ := hQ q₀ d Ω M.toModel
  obtain ⟨p₂, hQ⟩ := hQ M.B
  obtain ⟨e, r, p₃, -, hpar⟩ := mix_params hκ M.n
  refine ⟨r, M.c + p₁ + p₂ + p₃, fun p hp hq hlt => ?_⟩
  have hm := prime_mem_moduli hp hq
  have hc := not_dvd_c M (show M.c < p by omega)
  obtain ⟨hK, hr⟩ := hpar p (by omega)
  have hW := (hC p hp hq (by omega)).perf
  have hcen : CentralOver (M.ker (p ^ 1)) (M.kH (p ^ 1)) := M.central p 1 hp hq hc
  have hbd := M.bound p 1 hp hq hc
  rw [pow_one] at hW hcen hbd
  have := quasi_central (hquot M p) (N := M.ker p) (B := M.B) (m := (p : ℝ) ^ κ)
  rw [(hfam M).tower_ker hm] at this
  have hqr := this hcen hbd hW fun G _ _ φ h1 h2 h3 h4 =>
    hQ p hp hq (by omega) G φ (M.ker p) h1 h2 le_rfl h3 h4
  exact ⟨_, (Real.exp_pos _).le, mixes_of_quasirandom hGo
    (Real.rpow_pos_of_pos (Nat.cast_pos.2 hp.pos) _) hqr (Real.exp_pos _) hK, hr⟩

variable {M} {L : ℕ}

theorem Vv.blk {p t : ℕ} (G : AGood M p) (hL : 0 < L) {u : Fin t → gen Ω}
    (hu : ∀ i, u i ∈ M.kH (p ^ L)) (c : Fin t → gen Ω × gen Ω) :
    Vv M p L 0 (blk u c) (G.act.bval (fun i => vv M p (u i)) fun i =>
      ((hquot M p).π (c i).1, (hquot M p).π (c i).2)) := by
  refine Vv.ofFn_prod G hL fun i => ?_
  simp only [G.act_apply, sub_eq_add_neg, ← va_neg]
  have h := Vv.zero_layer G (hu i)
  exact (h.conj G hL _).mul G hL ((h.inv G hL).conj G hL _)

/-- The length needed to fill the vectors modulo `p`. -/
def fcost (n r t C₀ C₁ : ℕ) : ℕ := n * (6 * 13 ^ r) * (t * (C₀ + C₁ + C₀ + (C₀ + C₁ + C₀)))

theorem fcost_mono {n r t t' C₀ C₁ : ℕ} (h : t ≤ t') : fcost n r t C₀ C₁ ≤ fcost n r t' C₀ C₁ :=
  Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h)

namespace HSet
variable {C p₀ : ℕ} {I : Finset ℕ} (E : HSet M C p₀ L I) (hL : 0 < L)
  (hG : ∀ p ∈ I, AGood M p) {sec : (hlevi M I L).G → gen Ω}
  (hs : ∀ x, (hlevi M I L).π (sec x) = x) {A : Set (gen Ω)} {C₀ : ℕ}
  (hb : ∀ x, sec x ∈ ball A C₀)
include E hL hG hs hb

/-- Gluing elements of the section across primes. -/
theorem scrt {ι : Type*} (t : ℕ → ι → gen Ω) : ∃ g : ι → gen Ω, (∀ i, g i ∈ ball A C₀) ∧
    ∀ p ∈ I, ∀ i, (t p i)⁻¹ * g i ∈ M.kH (p ^ L) := by
  obtain ⟨g, hg⟩ := E.crt_pi t
  exact ⟨fun i => sec ((hlevi M I L).π (g i)), fun _ => hb _, fun p hp i =>
    inv_mul_trans (hg p hp i) (E.eq_iff.1 (hs _).symm p hp)⟩

/-- Gluing blocks across primes. -/
theorem vfill_blk {C₁ t N : ℕ} (s : VSeeds M I L A C₁ t) {J : Finset ℕ} (hJ : J ⊆ I)
    (hfill : ∀ p (hp : p ∈ J) (x : RVec p M.n), ∃ c : Fin N → Fin t →
      (hquot M p).G × (hquot M p).G,
      ∑ k, (hG p (hJ hp)).act.bval (fun i => vv M p (s.1 i)) (c k) = x) :
    VFill M J L 0 (ball A (N * (t * (C₀ + C₁ + C₀ + (C₀ + C₁ + C₀))))) := by
  intro x
  obtain ⟨c, hc⟩ := choose_on J (P := fun p (c : Fin N → Fin t → gen Ω × gen Ω) =>
    ∀ G : AGood M p, ∑ k, G.act.bval (fun i => vv M p (s.1 i))
      (fun i => ((hquot M p).π (c k i).1, (hquot M p).π (c k i).2)) = x p) fun p hp => by
    obtain ⟨c, hc⟩ := hfill p hp (x p)
    exact ⟨fun k i => (Function.surjInv (hquot M p).surj (c k i).1,
      Function.surjInv (hquot M p).surj (c k i).2), fun _ => by
        simpa only [Function.surjInv_eq] using hc⟩
  obtain ⟨g, hgb, hg⟩ := E.scrt hL hG hs hb (ι := Fin N × Fin t × Bool) fun p i =>
    cond i.2.2 (c p i.1 i.2.1).1 (c p i.1 i.2.1).2
  refine ⟨(List.ofFn fun k => blk s.1 fun i => (g (k, i, true), g (k, i, false))).prod,
    ofFn_mem_ball fun k => blk_mem_ball (fun i => (s.2 i).1) fun i => ⟨hgb _, hgb _⟩,
    fun p hp => ?_⟩
  have G := hG p (hJ hp)
  rw [← hc p hp G]
  refine Vv.ofFn_prod G hL fun k => ?_
  have e : ∀ i, (hquot M p).π (cond i.2.2 (c p i.1 i.2.1).1 (c p i.1 i.2.1).2) =
      (hquot M p).π (g i) := fun i => (hquot_eq_iff M G.mod _ _).2 (G.le_one hL (hg p (hJ hp) i))
  have e1 : ∀ i, (hquot M p).π (c p k i).1 = (hquot M p).π (g (k, i, true)) :=
    fun i => e (k, i, true)
  have e2 : ∀ i, (hquot M p).π (c p k i).2 = (hquot M p).π (g (k, i, false)) :=
    fun i => e (k, i, false)
  simp only [e1, e2]
  exact Vv.blk G hL (fun i => E.mem_kH.1 (s.2 i).2 p (hJ hp))
    fun i => (g (k, i, true), g (k, i, false))

/-- Filling the vectors modulo `p` from seeds. -/
theorem vfill_zero {C₁ t r n : ℕ} (s : VSeeds M I L A C₁ t) (hmix : ∀ p ∈ I, HMix M r p)
    (h : Fin n → gen Ω) (hh : ∀ p ∈ I, ∀ x : RVec p M.n,
      ∃ y : Fin n → RVec p M.n, ∑ k, (va M p (h k) (y k) - y k) = x) :
    VFill M (I \ vunfin M I s.1) L 0 (ball A (fcost n r t C₀ C₁)) := by
  refine E.vfill_blk hL hG hs hb s sdiff_subset fun p hp x => ?_
  have hpI := (mem_sdiff.1 hp).1
  have G := hG p hpI
  have := G.good.neZero
  obtain ⟨K, hK0, hK, hKr⟩ := hmix p hpI
  have htop : vgen M p s.1 = ⊤ := by
    by_contra hne; exact (mem_sdiff.1 hp).2 (mem_vunfin.2 ⟨hpI, hne⟩)
  rw [G.vgen_eq] at htop
  exact GAct.exists_fill (ρ := G.act) hK hK0
    (by rwa [← Nat.card_eq_fintype_card, card_rvec G.good.prime.ne_zero])
    (fun k => (hquot M p).π (h k)) (fun x => by
      simpa only [GAct.sh, G.act_apply] using hh p hpI x) htop x

/-- Filling a deeper layer by commutators with Levi elements. -/
theorem vfill_deep {C₁ j : ℕ} {J : Finset ℕ} (hJ : J ⊆ I) (hj1 : 1 ≤ j) (hj : j < L)
    (h : VFill M J L 0 (ball A C₁)) :
    VFill M J L j (ball A (M.𝔤.D * (4 * (C₀ + C₁)))) := by
  intro x
  obtain ⟨y, hy⟩ := choose_on' J (P := fun p (y : Fin M.𝔤.D → RVec p M.n) =>
    ∑ k, vf M (cv (Pi.single k 1 : ZVec M.𝔤.D)) (y k) = x p) fun p hp =>
      (hG p (hJ hp)).vf (x p)
  obtain ⟨c, hc⟩ := choose_on J (P := fun p (c : Fin M.𝔤.D → gen Ω) => ∀ k,
    c k ∈ M.kH (p ^ j) ∧ Lv M.toModel p j (c k) (cv (Pi.single k 1 : ZVec M.𝔤.D)))
    fun p hp => by
      choose c hc using fun k : Fin M.𝔤.D =>
        (hG p (hJ hp)).exists_lv hj1 (cv (Pi.single k 1 : ZVec M.𝔤.D))
      exact ⟨c, hc⟩
  obtain ⟨g, hgb, hg⟩ := E.scrt hL hG hs hb c
  choose u hu hu' using fun k => h fun p => y p k
  refine ⟨cprod g u, cprod_mem_ball (fun k => ball_le (Nat.le_add_right _ _) (hgb k))
    (fun k => ball_le (Nat.le_add_left _ _) (hu k)), fun p hp => ?_⟩
  have G := hG p (hJ hp)
  rw [← hy p hp]
  refine Vv.ofFn_prod G hj fun k => (hu' k p hp).deep G hj1 hj ?_ ?_
  · simpa using mul_mem (hc p hp k).1 (G.anti hj.le (hg p (hJ hp) k))
  · exact (hc p hp k).2.congr G.good hj1 (G.ker_le (G.anti hj (hg p (hJ hp) k)))

/-- Correcting the cover of the Levi reduction. -/
theorem kcovers_aff {C₁ : ℕ} {J : Finset ℕ} (hJ : J ⊆ I) (h : VFill M J L 0 (ball A C₁)) :
    KCovers (M.kA (∏ p ∈ J, p ^ L))
      (ball A (C₀ + L * (C₁ + M.𝔤.D * (4 * (C₀ + C₁))))) := by
  have hF : ∀ j < L, VFill M J L j (ball A (C₁ + M.𝔤.D * (4 * (C₀ + C₁)))) := fun j hj => by
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · exact h.mono (ball_le (Nat.le_add_right _ _))
    · exact (E.vfill_deep hL hG hs hb hJ hj1 hj h).mono (ball_le (Nat.le_add_left _ _))
  intro g
  obtain ⟨_, ⟨f, hf, rfl⟩, hf'⟩ := vfull_of_vfill (fun p hp => hG p (hJ hp)) hF
    fun p => sV M ((sec ((hlevi M I L).π g))⁻¹ * g)
  refine ⟨_, mul_mem_ball (hb ((hlevi M I L).π g)) (ofFn_mem_ball hf), (E.sub hJ).mem_kA.2 fun p hp => ?_⟩
  exact mem_kA_of_corr (hG p (hJ hp)) (E.eq_iff.1 (hs _) p (hJ hp)) (hf' p hp).1 (hf' p hp).2

end HSet

theorem HSet.exists_sec {C p₀ : ℕ} {I : Finset ℕ} (E : HSet M C p₀ L I) {B : Set (gen Ω)}
    (h : KCovers (M.kH (∏ p ∈ I, p ^ L)) B) :
    ∃ sec : (hlevi M I L).G → gen Ω,
      (∀ x, (hlevi M I L).π (sec x) = x) ∧ ∀ x, sec x ∈ B := by
  choose sec hsec e using fun x => h (Function.surjInv (hlevi M I L).surj x)
  exact ⟨sec, fun x => ((hquot_eq_iff M E.moduli _ _).2 (e x)).trans
    (Function.surjInv_eq _ _), hsec⟩

end Model

end

end Expansion
