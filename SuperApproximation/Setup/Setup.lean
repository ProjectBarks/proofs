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

public import SuperApproximation.Shared.SetupLie
public import SuperApproximation.Setup.Link

/-!
# The adjoint model of a group with semisimple identity component

We pass to the identity component, then to a subgroup reducing into `G⁺(F_p)`, then to a
subgroup that is deep at the finitely many small primes and has perfect joint reductions at
the others.
-/

@[expose] public section

set_option linter.all false

open SuperApproximation Shared Finset
open Calculus (Dp)
open Expansion (Dv)
open scoped commutatorElement

namespace ModelSetup

noncomputable section

/-! ### Deeper layers -/

theorem dv_pow_rem {R : Type*} [Ring R] {m : ℕ} {A : R} (h : Dv m (A - 1)) (n : ℕ) :
    Dv (m * m) (A ^ n - 1 - n • (A - 1)) := by
  induction n with
  | zero => simpa using Dv.zero
  | succ n ih =>
    have h1 : Dv m (A ^ n - 1) := by
      simpa using (ih.of_dvd (dvd_mul_right m m)).add ((Dv.nsmul n h))
    have e : A ^ (n + 1) - 1 - (n + 1) • (A - 1) =
        A ^ n - 1 - n • (A - 1) + (A ^ n - 1) * (A - 1) := by
      rw [pow_succ, succ_nsmul]; noncomm_ring
    rw [e]; exact ih.add (h1.mul h)

theorem dv_pow_succ {R : Type*} [Ring R] {p j : ℕ} (hj : 1 ≤ j) {A : R}
    (h : Dv (p ^ j) (A - 1)) : Dv (p ^ (j + 1)) (A ^ p - 1) := by
  have h1 := (dv_pow_rem h p).of_dvd (show p ^ (j + 1) ∣ p ^ j * p ^ j by
    rw [← pow_add]; exact pow_dvd_pow p (by omega))
  have h2 := Dv.smul_smul p h
  rw [← pow_succ'] at h2
  simpa using h1.add h2

theorem pow_mem_kfam {G : Type} [Group G] {q₀ D p : ℕ} (ρ : G →* GL (Fin D) ℚ)
    (h : ∀ g, InGL q₀ (ρ g)) (hp : p.Prime) (hq : ¬ p ∣ q₀) {g : G} (hg : g ∈ kfam ρ h p) (n : ℕ) :
    g ^ p ^ n ∈ kfam ρ h (p ^ n) := by
  have key : ∀ n, Dv (p ^ (n + 1)) (sRep ρ h g ^ p ^ n - 1) := fun n => by
    induction n with
    | zero => simpa using (redFam_kfam ρ h p (Expansion.prime_mem_moduli hp hq) g).1 hg
    | succ n ih => rw [pow_succ p n, pow_mul]; exact dv_pow_succ (by omega) ih
  rw [redFam_kfam ρ h _ (pow_mem_moduli hp hq n), map_pow]
  exact (key n).of_dvd (pow_dvd_pow p n.le_succ)

/-- A quotient of size less than `p` covered by elements of `p`-power order is trivial. -/
theorem sup_eq_top_of_pow {G : Type} [Group G] {C K J L : Subgroup G} [C.Normal] [K.Normal]
    [J.Normal] [L.Normal] [J.FiniteIndex] {p B n : ℕ} (hp : p.Prime) (hB : B < p)
    (hJ : J.relIndex K ≤ B) (hK : C ⊔ K = ⊤) (hL : C ⊔ L = ⊤)
    (hpow : ∀ g ∈ L, g ^ p ^ n ∈ C ⊔ J) : C ⊔ J = ⊤ := by
  have hidx : (C ⊔ J).index ≤ B := by
    have e : C ⊔ K = (C ⊔ J) ⊔ K := hK.trans (eq_top_iff.2 (hK.ge.trans (sup_le_sup_right le_sup_left _))).symm
    rw [← Subgroup.relIndex_top_right, ← hK, e, Subgroup.relIndex_sup_left]
    exact (Subgroup.relIndex_le_of_le_left le_sup_right relIndex_ne_zero').trans hJ
  have h0 : (C ⊔ J).index ≠ 0 := by
    have := Subgroup.finiteIndex_of_le (le_sup_right : J ≤ C ⊔ J)
    exact Subgroup.FiniteIndex.index_ne_zero
  have hcop : (p ^ n).Coprime (C ⊔ J).index :=
    (hp.coprime_iff_not_dvd.2 (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero h0)
      (hidx.trans_lt hB))).pow_left n
  refine eq_top_iff.2 fun g _ => ?_
  obtain ⟨c, hc, y, hy, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 (hL ▸ Subgroup.mem_top g)
  refine mul_mem (Subgroup.mem_sup_left hc) ?_
  have h1 := orderOf_dvd_of_pow_eq_one (x := (y : G ⧸ (C ⊔ J))) (n := p ^ n)
    ((QuotientGroup.eq_one_iff _).2 (hpow y hy))
  have h2 := _root_.orderOf_dvd_natCard (y : G ⧸ (C ⊔ J))
  exact (QuotientGroup.eq_one_iff _).1 (orderOf_eq_one_iff.1
    (Nat.eq_one_of_dvd_coprimes hcop h1 h2))

/-- The pullback of a family of kernels. -/
theorem fam_comap {G G' : Type} [Group G] [Group G'] {q₀ N : ℕ} {K : ℕ → Subgroup G}
    (hK : KFam (moduli q₀) K N) (f : G' →* G) :
    KFam (moduli q₀) (fun q => (K q).comap f) N where
  pos := hK.pos
  dvd_mem := hK.dvd_mem
  normal q hq := have := hK.normal q hq; inferInstance
  fin q hq := have := hK.fin q hq; inferInstance
  anti q hq r hr := Subgroup.comap_mono (hK.anti q hq r hr)
  crt q hq r hr h g hg := hK.crt q hq r hr h hg
  size q hq := by
    have := hK.fin q hq
    have := hK.normal q hq
    rw [Subgroup.index_comap]
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero)
      (Subgroup.relIndex_dvd_index_of_normal _ _)).trans (hK.size q hq)
  comm p j hp hj hf g hg g' hg' := by
    rw [Subgroup.mem_comap, map_commutatorElement]
    exact hK.comm p j hp hj hf _ hg _ hg'

/-! ### The link -/

namespace Cmp
variable {d : ℕ} {Γ : Subgroup (GL (Fin d) ℚ)} {S : AdSys Γ} {q₀ : ℕ} {G : Type} [Group G]
  (T : Cmp S q₀ G)

/-- The data of the subgroup with a link. -/
structure Choice (B p₀ l e : ℕ) (H : Subgroup G) : Prop where
  big : T.Big B p₀
  lt : B < p₀
  good : ∀ (p : ℕ) [Fact p.Prime], T.Good p l
  le : l ≤ e
  ne : e ≠ 0
  deep : H ≤ T.deepK p₀ e
  perf : ∀ p, p.Prime → ¬ p ∣ q₀ → p₀ < p → H ≤ ⁅H, H⁆ ⊔ (T.kA p ⊓ T.kO p)

variable {T} {B p₀ l e : ℕ} {H : Subgroup G} (X : T.Choice B p₀ l e H)
include X

theorem Choice.big' {p : ℕ} (hp : p.Prime) (hq : ¬ p ∣ q₀) (hc : ¬ p ∣ badC q₀ p₀ e) :
    p₀ < p := lt_of_not_dvd_badC X.ne hp hq hc

theorem Choice.small {p n : ℕ} (hp : p.Prime) (hc : p ∣ badC q₀ p₀ e) {g : G} (hg : g ∈ H)
    (h : g ∈ T.kA (p ^ n)) : g ∈ T.jt (badC q₀ p₀ e) (p ^ n) :=
  T.small_mem X.good X.le X.ne hp hc (X.deep hg) h

theorem Choice.fam {G' : Type} [Group G'] (f : G' →* G) (hf : ∀ g, f g ∈ H) :
    ∃ N, KFam (moduli q₀) (fun q => (T.jt (badC q₀ p₀ e) q).comap f) N := by
  have hc := badC_mem q₀ p₀ e
  have hA := fam_comap T.famA f
  have hO := fam_comap T.famO f
  have hm : ∀ q ∈ moduli q₀, cut (badC q₀ p₀ e) q ∈ moduli q₀ := fun q hq =>
    mem_moduli_of_dvd hq (cut_dvd _ q)
  have hcomm : KComm (moduli q₀) fun q => (T.jt (badC q₀ p₀ e) q).comap f := by
    intro p j k hp hj hk hmk g hg g' hg'
    rw [Subgroup.mem_comap, map_commutatorElement]
    have h1 := (redFam_kfam T.ρ T.ρ_int).kcomm p j k hp hj hk hmk _ hg.1 _ hg'.1
    refine ⟨h1, ?_⟩
    by_cases hpc : p ∣ badC q₀ p₀ e
    · exact (X.small hp hpc (mul_mem (mul_mem (mul_mem (hf g) (hf g')) (inv_mem (hf g)))
        (inv_mem (hf g'))) h1).2
    · simp only [jt, cut_pow_of_not_dvd hp hpc, Subgroup.mem_comap, Subgroup.mem_inf] at *
      exact (redFam_kfam T.σ T.σ_int).kcomm p j k hp hj hk hmk _ hg.2 _ hg'.2
  refine ⟨S.𝔤.D ^ 2 + d ^ 2, ⟨hA.pos, hA.dvd_mem, fun q hq => ?_, fun q hq => ?_,
    fun q hq r hr => Subgroup.comap_mono (inf_le_inf (T.famA.anti q hq r hr)
      (T.famO.anti _ (hm q hq) _ (cut_dvd_cut hc.1 hr))),
    fun q hq r hr h g hg => ⟨T.famA.crt q hq r hr h ⟨hg.1.1, hg.2.1⟩,
      T.famO.anti _ (mul_mem_moduli (hm q hq) (hm r hr)) _ (cut_mul_dvd hc.1 h)
        (T.famO.crt _ (hm q hq) _ (hm r hr)
          ((h.coprime_dvd_left (cut_dvd _ q)).coprime_dvd_right (cut_dvd _ r))
          ⟨hg.1.2, hg.2.2⟩)⟩, fun q hq => ?_, fun p j hp hj => hcomm p j _ hp hj le_rfl⟩⟩
  · have := hA.normal q hq; have := hO.normal _ (hm q hq)
    exact (inferInstance : ((T.kA q).comap f ⊓ (T.kO (cut (badC q₀ p₀ e) q)).comap f).Normal)
  · have := hA.fin q hq; have := hO.fin _ (hm q hq)
    exact (inferInstance : ((T.kA q).comap f ⊓ (T.kO (cut (badC q₀ p₀ e) q)).comap f).FiniteIndex)
  · rw [pow_add]
    exact (Subgroup.index_inf_le (H := (T.kA q).comap f)
      (K := (T.kO (cut (badC q₀ p₀ e) q)).comap f)).trans (Nat.mul_le_mul (hA.size q hq) ((hO.size _ (hm q hq)).trans
      (Nat.pow_le_pow_left (Nat.le_of_dvd hq.1 (cut_dvd _ q)) _)))

theorem Choice.bound {G' : Type} [Group G'] (f : G' →* G) {p : ℕ} [hp : Fact p.Prime]
    (hq : ¬ p ∣ q₀) (hlt : p₀ < p) (n : ℕ) :
    ((T.kA (p ^ n) ⊓ T.kO (p ^ n)).comap f).relIndex ((T.kA (p ^ n)).comap f) ≤ B := by
  have := T.famO.fin _ (pow_mem_moduli hp.out hq n)
  rw [Subgroup.comap_inf, Subgroup.inf_relIndex_left, Subgroup.relIndex_comap]
  exact (Subgroup.relIndex_le_of_le_right (Subgroup.map_comap_le _ _)
    relIndex_ne_zero').trans (X.big.relIndex_le hlt hq n)

theorem Choice.linked {Ω : Finset (GL (Fin d) ℚ)} (M : Model q₀ d Ω) (f : gen Ω →* G)
    (hf : f.range = H) (hK : ∀ q, M.ker q = (T.kA q).comap f)
    (hO : ∀ g, T.σ (f g) = g) : Linked M (badC q₀ p₀ e) B
      fun q => (T.jt (badC q₀ p₀ e) q).comap f := by
  have hc := badC_mem q₀ p₀ e
  have hmem : ∀ g, f g ∈ H := fun g => hf ▸ ⟨g, rfl⟩
  refine ⟨hc, X.fam f hmem, fun q hq g => ?_, fun p hp hpc => ⟨fun g => ?_, fun n g hg => ?_⟩,
    fun p n hp hq hpc => ?_, fun p n hp hq hpc g hg g' => ?_, fun p n hp hq hpc htop => ?_,
    fun p n hp hq hpc hn g hg => ?_⟩
  · rw [hK]
    have := mem_kfam T.σ T.σ_int (mem_moduli_of_dvd hq (cut_dvd (badC q₀ p₀ e) q)) (f g)
    rw [hO] at this
    exact and_congr Iff.rfl this
  · have hm := mem_of_dvd_badC hp hpc
    rw [hK]
    exact T.famA.anti _ (badC_mem q₀ p₀ _) _
      ((pow_dvd_pow p (Nat.le_add_left 16 e)).trans (dvd_badC hm)) (X.deep (hmem g)).1
  · rw [hK] at hg; exact X.small hp hpc (hmem g) hg
  · have := Fact.mk hp
    simp only [hK, T.jt_pow hp hpc]
    exact X.bound f hq (X.big' hp hq hpc) n
  · have := Fact.mk hp
    rw [hK] at hg
    simp only [T.jt_pow hp hpc, Subgroup.mem_comap, map_commutatorElement]
    exact X.big.comm_mem (X.big' hp hq hpc) hq hg _
  · have := Fact.mk hp
    have hlt := X.big' hp hq hpc
    simp only [hK, T.jt_pow hp hpc] at htop ⊢
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine eq_top_iff.2 (htop.ge.trans (sup_le_sup_left (fun g hg => ⟨hg, ?_⟩) _))
      exact (T.mem_kO hq 0 _).2 ((dp_pRep T.σ T.σ_int hq _).sub Dp.one)
    have hmn := pow_mem_moduli hp hq n
    have hm1 := Expansion.prime_mem_moduli hp hq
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
    have hL : commutator (gen Ω) ⊔ (T.kA p ⊓ T.kO p).comap f = ⊤ := by
      refine eq_top_iff.2 fun g _ => ?_
      have hmap : (commutator (gen Ω)).map f = ⁅H, H⁆ := by
        rw [commutator_def, Subgroup.map_commutator, ← MonoidHom.range_eq_map, hf]
      obtain ⟨_, ⟨c, hc, rfl⟩, y, hy, e'⟩ := Subgroup.mem_sup_of_normal_right.1
        (hmap ▸ X.perf p hp hq hlt (hmem g) : f g ∈ (commutator _).map f ⊔ _)
      refine Subgroup.mem_sup_of_normal_right.2 ⟨c, hc, c⁻¹ * g, ?_, mul_inv_cancel_left _ _⟩
      rw [Subgroup.mem_comap, map_mul, map_inv, ← e', inv_mul_cancel_left]; exact hy
    refine sup_eq_top_of_pow (n := n) hp (X.lt.trans hlt) (X.bound f hq hlt n) htop hL
      fun g hg => ?_
    have h2 : f (g ^ p ^ n) ∈ T.kA (p ^ n) := by
      rw [map_pow]; exact pow_mem_kfam _ _ hp hq hg.1 n
    refine Subgroup.mem_sup_right ⟨h2, X.big.agree' hlt hq ?_ h2⟩
    rw [map_pow]; exact pow_mem hg.2 _
  · have := Fact.mk hp
    simp only [hK, T.jt_pow hp hpc, Subgroup.mem_comap, Subgroup.mem_inf] at hg ⊢
    exact ⟨hg.2, X.big.agree (X.big' hp hq hpc) hq hn hg.1.2 hg.2⟩

omit X in
theorem exists_choice {Ω : Finset (GL (Fin d) ℚ)} {T : Cmp S q₀ (gen Ω)} (M : Model q₀ d Ω)
    (hK : M.ker = T.kA) : ∃ B p₀ l e H, T.Choice B p₀ l e H ∧ H.FiniteIndex := by
  obtain ⟨B, a, ha⟩ := T.exists_big
  obtain ⟨b, hb⟩ := StrongApprox.large_red M
  obtain ⟨l, hl⟩ := T.bnd_good.unif
  obtain ⟨p₀, hp₀⟩ : ∃ p₀, p₀ = a + b + B + 1 := ⟨_, rfl⟩
  have hB : T.Big B p₀ := ha.mono T (by omega)
  have hD := badC_mem q₀ p₀ (l + 1 + 16)
  have : (T.deepK p₀ (l + 1)).Normal := by
    have := T.famA.normal _ hD; have := T.famO.normal _ hD
    unfold deepK; infer_instance
  have : (T.deepK p₀ (l + 1)).FiniteIndex := by
    have := T.famA.fin _ hD; have := T.famO.fin _ hD
    unfold deepK; infer_instance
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
    fun p hp hq hlt => hH p ⟨hp, hq, hlt⟩⟩, hfin⟩

end Cmp

/-! ### The model -/

section Model
variable {d q₀ : ℕ} {Γ : Subgroup (GL (Fin d) ℚ)} {Ω Ω' : Finset (GL (Fin d) ℚ)}

/-- Generators of a finite index subgroup. -/
theorem exists_sub_gen (hT : TransferDownC) (hV : Valid q₀ Ω) (Δ : Subgroup (gen Ω))
    (hΔ : Δ.FiniteIndex) : ∃ Ω' : Finset (GL (Fin d) ℚ), Valid q₀ Ω' ∧
      ∃ hle : gen Ω' ≤ gen Ω, (Subgroup.inclusion hle).range = Δ := by
  have e : (Δ.map (gen Ω).subtype).subgroupOf (gen Ω) = Δ :=
    Subgroup.comap_map_eq_self_of_injective (gen Ω).subtype_injective Δ
  obtain ⟨Ω', hV', e'⟩ := (hT q₀ d Ω hV).1 _ (Subgroup.map_subtype_le Δ) (e.symm ▸ hΔ)
  refine ⟨Ω', hV', e' ▸ Subgroup.map_subtype_le Δ, ?_⟩
  rw [Subgroup.inclusion_range, e', e]

theorem relIndex_ne_zero_trans {A B C : Subgroup (GL (Fin d) ℚ)} (h1 : A ≤ B) (h2 : B ≤ C)
    (f1 : (A.subgroupOf B).FiniteIndex) (f2 : (B.subgroupOf C).FiniteIndex) :
    (A.subgroupOf C).FiniteIndex :=
  ⟨fun h => mul_ne_zero f1.index_ne_zero f2.index_ne_zero
    ((Subgroup.relIndex_mul_relIndex A B C h1 h2).trans h)⟩

theorem finIdx_range {Δ : Subgroup (gen Ω)} (hΔ : Δ.FiniteIndex) (hle : gen Ω' ≤ gen Ω)
    (e : (Subgroup.inclusion hle).range = Δ) : ((gen Ω').subgroupOf (gen Ω)).FiniteIndex := by
  rwa [← Subgroup.inclusion_range hle, e]

namespace AdSys
variable (S : AdSys Γ)

/-- `Δ` is a subgroup of `Γ` with the same closure. -/
structure Dense (Γ Δ : Subgroup (GL (Fin d) ℚ)) : Prop where
  le : Δ ≤ Γ
  fin : (Δ.subgroupOf Γ).FiniteIndex
  eq : zclG (bar Δ) = zclG (bar Γ)

theorem Dense.trans (S : AdSys Γ) (h : Dense Γ (gen Ω)) (hle : gen Ω' ≤ gen Ω)
    (hf : ((gen Ω').subgroupOf (gen Ω)).FiniteIndex) : Dense Γ (gen Ω') :=
  ⟨hle.trans h.le, relIndex_ne_zero_trans hle h.le hf h.fin,
    (zclG_eq_of_finiteIndex hle hf (h.eq ▸ zirr_of_connPerfect S.conn)).trans h.eq⟩

/-- The comparison for a dense subgroup. -/
def Dense.cmp (hV : Valid q₀ Ω) (h : Dense Γ (gen Ω)) : Cmp S q₀ (gen Ω) :=
  S.cmp hV.1 h.le (Expansion.gen_le hV.2.1)

/-- The reductions of `⟨Ω⟩` modulo large primes lie in `G⁺(F_p)`. -/
def Inner (q₀ : ℕ) (h : Dense Γ (gen Ω)) : Prop := ∃ p₀ : ℕ, ∀ p : ℕ, p.Prime → ¬ p ∣ q₀ → p₀ < p →
  ∀ g, red p (S.rep h.le g) ∈ S.𝔤.plusMod p

/-- The adjoint model of a dense subgroup. -/
def model (hV : Valid q₀ Ω) (h : Dense Γ (gen Ω)) (hin : S.Inner q₀ h) (K : ℕ → Subgroup (gen Ω))
    (hK : ∀ q ∈ moduli q₀, ∀ g, g ∈ K q ↔ red q (S.rep h.le g) = 1) : Model q₀ d Ω where
  𝔤 := S.𝔤
  valid := hV
  ρ := S.rep h.le
  int := (h.cmp S hV).ρ_int
  aut := S.rep_aut h.le
  conn := S.rep_conn h.le (connPerfect_of_zclG h.eq S.conn)
  span := S.span h.le (lieQ_eq_of_zclG h.eq)
  span_sub := S.span_sub h.le (lieQ_eq_of_zclG h.eq)
  inner := hin
  log_mem _ _ hq g := (h.cmp S hV).log_mem hq g
  ker := K
  mem_ker := hK

theorem exists_inner (hT : TransferDownC) (hI : InnerC) (hV : Valid q₀ Ω)
    (h : Dense Γ (gen Ω)) : ∃ Ω' : Finset (GL (Fin d) ℚ), Valid q₀ Ω' ∧
      ∃ h' : Dense Γ (gen Ω'), S.Inner q₀ h' := by
  obtain ⟨Δ, hΔ, p₀, hp⟩ := hI q₀ d Ω S.𝔤 (S.rep h.le) hV (h.cmp S hV).ρ_int (S.rep_aut h.le)
    (S.rep_conn h.le (connPerfect_of_zclG h.eq S.conn)) (S.span_sub h.le (lieQ_eq_of_zclG h.eq))
  obtain ⟨Ω', hV', hle, e⟩ := exists_sub_gen hT hV Δ hΔ
  exact ⟨Ω', hV', h.trans S hle (finIdx_range hΔ hle e), p₀, fun p h1 h2 h3 g =>
    hp p h1 h2 h3 (Subgroup.inclusion hle g) (e.le ⟨g, rfl⟩)⟩

/-- The conclusion of `SetupLieC` for given generators. -/
def SetupAt (q₀ : ℕ) (Ω' : Finset (GL (Fin d) ℚ)) : Prop :=
  ∃ (M : Model q₀ d Ω') (c B : ℕ) (J : ℕ → Subgroup (gen Ω')), Linked M c B J ∧
    ∃ ι : QMat d →ₗ[ℚ] QVec M.𝔤.D, (∀ y, ∃ x ∈ lieQ (gen Ω'), ι x = y) ∧
      ∀ x ∈ lieQ (gen Ω'), (ι x = 0 → x = 0) ∧
        (∀ y ∈ lieQ (gen Ω'), ι (x * y - y * x) = (M.𝔤.ad (ι x)).mulVec (ι y)) ∧
        ∀ g : gen Ω', ι (AdQ g x) = (glMat (M.ρ g)).mulVec (ι x)

theorem co_br {x y : QMat d} (hx : x ∈ lieQ Γ) (hy : y ∈ lieQ Γ) :
    S.co (x * y - y * x) = (S.𝔤.ad (S.co x)).mulVec (S.co y) := by
  rw [← S.co_emb ((S.𝔤.ad _).mulVec _), S.emb_ad, S.emb_co x hx, S.emb_co y hy]

theorem co_AdQ {g : GL (Fin d) ℚ} (hg : g ∈ Γ) {x : QMat d} (hx : x ∈ lieQ Γ) :
    S.co (AdQ g x) = (S.op g).mulVec (S.co x) := by
  rw [← S.co_emb ((S.op g).mulVec _), S.emb_op hg, S.emb_co x hx]

theorem exists_setup (hT : TransferDownC) (hV : Valid q₀ Ω) (h : Dense Γ (gen Ω))
    (hin : S.Inner q₀ h) : ∃ Ω' : Finset (GL (Fin d) ℚ), Valid q₀ Ω' ∧ Dense Γ (gen Ω') ∧
      SetupAt q₀ Ω' := by
  let T := h.cmp S hV
  obtain ⟨B, p₀, l, e, H, X, hH⟩ := Cmp.exists_choice (T := T)
    (S.model hV h hin T.kA fun q hq => mem_kfam _ _ hq) rfl
  obtain ⟨Ω', hV', hle, hf⟩ := exists_sub_gen hT hV H hH
  have h' := h.trans S hle (finIdx_range hH hle hf)
  obtain ⟨p₁, hp₁⟩ := hin
  let f := Subgroup.inclusion hle
  let M := S.model hV' h' ⟨p₁, fun p h1 h2 h3 g => hp₁ p h1 h2 h3 (f g)⟩
    (fun q => (T.kA q).comap f) fun q hq g => mem_kfam T.ρ T.ρ_int hq (f g)
  refine ⟨Ω', hV', h', M, _, _, _, X.linked M f hf (fun _ => rfl) fun _ => rfl, S.co, ?_⟩
  rw [lieQ_eq_of_zclG h'.eq]
  exact ⟨fun y => ⟨S.emb y, S.emb_mem y, S.co_emb y⟩, fun x hx =>
    ⟨fun h0 => (S.emb_co x hx).symm.trans ((congrArg S.emb h0).trans (map_zero _)), fun y hy => S.co_br hx hy,
      fun g => S.co_AdQ (h'.le g.2) hx⟩⟩

end AdSys
end Model

attribute [local instance 100] LieRing.ofAssociativeRing

theorem lieQ_ne_bot {d : ℕ} {Γ : Subgroup (GL (Fin d) ℚ)} (h : Infinite Γ) : lieQ Γ ≠ ⊥ := by
  intro h0
  have h1 : comp Γ ≤ ⊥ := le_of_lieG_le (zclosed_of_finite (by simp)) (zirr_comp Γ) bot_le
    (by rw [lieG_comp, h0]; exact extB_le fun z hz => by rw [(Submodule.mem_bot _).1 hz]; simp)
  have : Finite (bar Γ) := (comp0_eq_bot_iff _).1 (le_bot_iff.1 h1)
  exact not_finite_iff_infinite.2 h
    (Finite.of_equiv _ (Γ.equivMapOfInjective _ toBar_injective).symm.toEquiv)

/-- The setup with the identification of the Lie algebra. -/
theorem setupLie (hT : TransferDownC) (hI : InnerC) : SetupLieC := by
  intro q₀ d Ω hV hinf hs
  have hfin := finiteIndex_comp0Pre (gen Ω)
  have hle : comp0Pre (gen Ω) ≤ gen Ω := inf_le_left
  obtain ⟨Ω₀, hV₀, e⟩ := (hT q₀ d Ω hV).1 _ hle hfin
  have hc : ConnPerfect (comp0Pre (gen Ω)) := by
    unfold ConnPerfect; rw [zariskiGroup_eq, zclG_comp0Pre]
    exact ⟨idComp_of_zirr _ (zirr_comp _), isPerfect_of_semisimple (zclosed_comp _)
      (zirr_comp _) hs⟩
  obtain ⟨S⟩ := nonempty_adSys hc (hasTrivialRadicalQ
    (by rw [lieQ_comp0Pre]; exact lieG_comp (gen Ω)) fun _ hW hab =>
      eq_bot_of_abelian (zclosed_comp _) (zirr_comp _) hs hW hab)
    (by rw [lieQ_comp0Pre]; exact lieQ_ne_bot hinf)
  obtain ⟨Ω₁, hV₁, h₁, hin⟩ := S.exists_inner hT hI hV₀
    ⟨e.le, ⟨by rw [e, Subgroup.subgroupOf_self, Subgroup.index_top]; exact one_ne_zero⟩,
      by rw [e]⟩
  obtain ⟨Ω₂, hV₂, h₂, hS⟩ := S.exists_setup hT hV₁ h₁ hin
  exact ⟨Ω₂, hV₂, ⟨h₂.le.trans hle, relIndex_ne_zero_trans h₂.le hle h₂.fin hfin⟩, hS⟩

/-- The setup. -/
theorem setup (hT : TransferDownC) (hI : InnerC) : SetupC := fun q₀ d Ω hV hinf hs =>
  let ⟨Ω', hV', hf, M, c, B, J, hL, _⟩ := setupLie hT hI q₀ d Ω hV hinf hs
  ⟨Ω', hV', hf, M, c, B, J, hL⟩

end

end ModelSetup
