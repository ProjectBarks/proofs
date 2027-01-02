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

public import SuperApproximation.Tools.Orbit
public import SuperApproximation.Extraction.Abstract
public import SuperApproximation.Bounded.Width

/-!
# Extracting elements of the first congruence layer

Take a section of the reduction modulo a product of primes. For each prime `p` and each
proper invariant subgroup `W` of the first layer, the defects of the section lie outside
`W` for a positive proportion of pairs, since otherwise the reduction `p² → p` would split.
-/

@[expose] public section

set_option linter.all false

namespace Expansion

open Finset SuperApproximation Shared
open scoped commutatorElement

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

/-! ### Abstract form -/

section Abstract
variable {Γ Q : Type} [Group Γ] [Group Q] [Fintype Q]

/-- The defect of a section. -/
def sdef (sec : Q → Γ) (z : Q × Q) : Γ := sec z.1 * sec z.2 * (sec (z.1 * z.2))⁻¹

theorem sdef_mem_ker {π : Γ →* Q} {sec : Q → Γ} (hs : ∀ x, π (sec x) = x) (z : Q × Q) :
    sdef sec z ∈ π.ker := by
  simp [sdef, hs]

/-- Two homomorphisms agreeing on more than half of a finite group are equal. -/
theorem hom_eq_of_half {H : Type*} [Group H] (f g : Q →* H) (S : Finset Q)
    (hS : Fintype.card Q < 2 * #S) (h : ∀ x ∈ S, f x = g x) : f = g := by
  classical
  ext x
  obtain ⟨y, hy⟩ := inter_nonempty_of_card_lt_card_add_card (subset_univ S)
    (subset_univ (S.image (x * ·))) (by
      rw [card_image_of_injective _ (mul_right_injective x), card_univ]; omega)
  obtain ⟨hy, hy'⟩ := mem_inter.1 hy
  obtain ⟨z, hz, rfl⟩ := mem_image.1 hy'
  have := h _ hy
  rw [map_mul, map_mul, h z hz] at this
  exact mul_right_cancel this

theorem cprod_eq_one {G : Type*} [Group G] {n : ℕ} {a b : Fin n → G}
    (h : ∀ i, ⁅a i, b i⁆ = 1) : cprod a b = 1 := by
  simp [cprod, h]

open Classical in
/-- If no proper subgroup `N` of `K` with `K/N` abelian admits a complement modulo `N`, the
defects of a section lie outside `N` often. -/
theorem defect_freq {π : Γ →* Q} (hπ : Function.Surjective π) {sec : Q → Γ}
    (hs : ∀ x, π (sec x) = x) (K N : Subgroup Γ) [K.Normal] [N.Normal] (hNK : N ≤ K)
    (hker : π.ker ≤ K) (hab : ∀ g ∈ K, ∀ h ∈ K, ⁅g, h⁆ ∈ N)
    (hperf : ∀ g ∈ K, ∃ (n : ℕ) (a b : Fin n → Γ), (∀ i, a i ∈ K) ∧ (∀ i, b i ∈ K) ∧
      π (cprod a b) = π g)
    (hns : ∀ H : Subgroup Γ, N ≤ H → KCovers K H → K ≤ H) (hne : ¬ K ≤ N) :
    Fintype.card Q ^ 2 < 2000 * #{z : Q × Q | sdef sec z ∉ N} := by
  let σ := QuotientGroup.mk' N
  have hσ : ∀ g, σ g = 1 ↔ g ∈ N := fun g => QuotientGroup.eq_one_iff g
  have hdef : Calculus.homDefect (fun x => σ (sec x)) = #{z : Q × Q | sdef sec z ∉ N} := by
    unfold Calculus.homDefect
    congr 1; ext z
    simp only [mem_filter, mem_univ, true_and, ← hσ, sdef, map_mul, map_inv, mul_inv_eq_one]
    exact ne_comm
  rcases Calculus.almostHom_dichotomy fun x => σ (sec x) with h | ⟨f, S, hS, hf⟩
  · rwa [hdef] at h
  exfalso
  let τ : Γ ⧸ N →* Γ ⧸ K := QuotientGroup.map N K (MonoidHom.id Γ) hNK
  let ρ : Q →* Γ ⧸ K := (MonoidHom.liftOfSurjective π hπ) ⟨QuotientGroup.mk' K, by
    rwa [QuotientGroup.ker_mk']⟩
  have hρ : ∀ g, ρ (π g) = QuotientGroup.mk' K g := fun g =>
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ g
  have hτ : ∀ g, τ (σ g) = QuotientGroup.mk' K g := fun g => rfl
  have hcomp : τ.comp f = ρ := hom_eq_of_half _ _ S (by omega) fun x hx => by
    rw [MonoidHom.comp_apply, ← hf x hx, hτ, ← hρ, hs]
  -- every value of `f` is represented by an element in the right coset of `K`
  have hrep : ∀ g, ∃ u, σ u = f (π g) ∧ u⁻¹ * g ∈ K := fun g => by
    obtain ⟨u, hu⟩ := QuotientGroup.mk'_surjective N (f (π g))
    refine ⟨u, hu, QuotientGroup.eq.1 ?_⟩
    change τ (σ u) = QuotientGroup.mk' K g
    rw [hu, ← hρ, ← hcomp]; rfl
  have hrepK : ∀ g ∈ K, ∃ u ∈ K, σ u = f (π g) := fun g hg => by
    obtain ⟨u, hu, e⟩ := hrep g
    exact ⟨u, by simpa using mul_mem hg (inv_mem e), hu⟩
  have hkill : ∀ g ∈ K, f (π g) = 1 := fun g hg => by
    obtain ⟨n, a, b, ha, hb, e⟩ := hperf g hg
    rw [← e, map_cprod, map_cprod]
    refine cprod_eq_one fun i => ?_
    obtain ⟨u, hu, eu⟩ := hrepK _ (ha i)
    obtain ⟨v, hv, ev⟩ := hrepK _ (hb i)
    rw [← eu, ← ev, ← map_commutatorElement, hσ]
    exact hab u hu v hv
  apply hne
  intro g hg
  have : K ≤ f.range.comap σ := hns _ (fun g hg => by
      rw [Subgroup.mem_comap, (hσ g).2 hg]; exact one_mem _) fun g => by
    obtain ⟨u, hu, e⟩ := hrep g
    exact ⟨u, ⟨_, hu.symm⟩, e⟩
  obtain ⟨x, hx⟩ := this hg
  obtain ⟨g', rfl⟩ := hπ x
  obtain ⟨u, hu, e⟩ := hrep g'
  have hg' : g' ∈ K := by
    have : g⁻¹ * u ∈ N := QuotientGroup.eq.1 (hx.symm.trans hu.symm)
    simpa [mul_assoc] using mul_mem hg (mul_mem (hNK this) e)
  rw [← hσ, ← hx, hkill g' hg']

end Abstract

/-! ### In the model -/

section Model
variable {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} {M : Model q₀ d Ω} {p : ℕ}

theorem Good.mem_ker_one (G : Good M p) {g : gen Ω} : g ∈ M.ker (p ^ 1) ↔ g ∈ M.ker p := by
  rw [pow_one]

theorem Good.ker_two_le (G : Good M p) : M.ker (p ^ 2) ≤ M.ker p :=
  mker_anti M (G.pmod 2) (dvd_pow_self p two_ne_zero)

/-- The action of the reduction modulo `p` on `(ℤ/p)^D`. -/
def Good.act (G : Good M p) : GAct (mquot M p).G (RVec p M.𝔤.D) where
  f x := AddMonoidHom.mk' (ract M p (Function.surjInv (mquot M p).surj x)) (ract_add _)
  one v := by
    change ract M p _ v = v
    refine G.ract_of_mem ((mquot_eq_one M G.mod _).1 (Function.surjInv_eq _ _)) v
  mul x y v := by
    change ract M p _ v = ract M p _ (ract M p _ v)
    rw [← G.ract_mul]
    refine congrFun (G.ract_congr ((mquot_eq_iff M G.mod _ _).1 ?_)) v
    rw [map_mul, Function.surjInv_eq (mquot M p).surj, Function.surjInv_eq (mquot M p).surj,
      Function.surjInv_eq (mquot M p).surj]

theorem Good.act_apply (G : Good M p) (g : gen Ω) (v : RVec p M.𝔤.D) :
    G.act.f ((mquot M p).π g) v = ract M p g v :=
  congrFun (G.ract_congr ((mquot_eq_iff M G.mod _ _).1 (Function.surjInv_eq _ _))) v

/-- An invariant subgroup of `(ℤ/p)^D`. -/
def InvSub (M : Model q₀ d Ω) (p : ℕ) (W : AddSubgroup (RVec p M.𝔤.D)) : Prop :=
  ∀ g, ∀ x ∈ W, ract M p g x ∈ W

theorem Good.invSub_ospan (G : Good M p) {t : ℕ} (u : Fin t → RVec p M.𝔤.D) :
    InvSub M p (G.act.ospan u) := fun g x hx => by
  have := G.neZero
  rw [← G.act_apply]; exact GAct.ospan_inv _ hx

/-- The elements of the first layer with vector in `W`. -/
def Good.sub (G : Good M p) (W : AddSubgroup (RVec p M.𝔤.D)) : Subgroup (gen Ω) where
  carrier := {g | ∃ x ∈ W, Lv M p 1 g x}
  mul_mem' := fun ⟨x, hx, h⟩ ⟨y, hy, h'⟩ => ⟨_, add_mem hx hy, h.mul G le_rfl h'⟩
  one_mem' := ⟨0, zero_mem _, Lv.one G⟩
  inv_mem' := fun ⟨x, hx, h⟩ => ⟨_, neg_mem hx, h.inv G le_rfl⟩

theorem Good.mem_sub (G : Good M p) {W : AddSubgroup (RVec p M.𝔤.D)} {g : gen Ω}
    {x : RVec p M.𝔤.D} (h : Lv M p 1 g x) : g ∈ G.sub W ↔ x ∈ W :=
  ⟨fun ⟨_, hy, h'⟩ => h.unique G le_rfl h' ▸ hy, fun hx => ⟨x, hx, h⟩⟩

theorem Good.sub_le (G : Good M p) (W : AddSubgroup (RVec p M.𝔤.D)) : G.sub W ≤ M.ker p :=
  fun _ ⟨_, _, h⟩ => G.mem_ker_one.1 (h.mem G)

theorem Good.sub_normal (G : Good M p) {W : AddSubgroup (RVec p M.𝔤.D)} (hW : InvSub M p W) :
    (G.sub W).Normal := ⟨fun _ ⟨x, hx, h⟩ u => ⟨_, hW u x hx, h.conj G u⟩⟩

theorem Good.lv_one (G : Good M p) {g : gen Ω} (hg : g ∈ M.ker p) :
    Lv M p 1 g (lvec M p 1 g) := G.lv le_rfl (G.mem_ker_one.2 hg)

theorem Good.comm_mem_two (G : Good M p) {g h : gen Ω} (hg : g ∈ M.ker p) (hh : h ∈ M.ker p) :
    ⁅g, h⁆ ∈ M.ker (p ^ 2) := ((G.lv_one hg).comm G le_rfl le_rfl (G.lv_one hh)).mem G

variable (M)

/-- The hypotheses on a set of primes used for extraction. -/
structure ESet (C p₀ : ℕ) (I : Finset ℕ) : Prop where
  strong : Strong M p₀
  pset : PSet q₀ p₀ I
  good : ∀ p ∈ I, Good M p
  width : ∀ J ⊆ I, ∀ g : gen Ω, ∃ a b : Fin C → gen Ω,
    (cprod a b)⁻¹ * g ∈ M.ker (∏ p ∈ J, p)

variable {M} {C p₀ : ℕ} {I : Finset ℕ}

theorem PSet.pq (h : PSet q₀ p₀ I) : ∀ p ∈ I, p.Prime ∧ ¬ p ∣ q₀ :=
  fun p hp => ⟨(h p hp).1, (h p hp).2.1⟩

theorem PSet.mem_ker (h : PSet q₀ p₀ I) (g : gen Ω) :
    g ∈ M.ker (∏ p ∈ I, p) ↔ ∀ p ∈ I, g ∈ M.ker p := mem_mker_prod M h.pq g

theorem PSet.moduli (h : PSet q₀ p₀ I) : (∏ p ∈ I, p) ∈ moduli q₀ := prod_primes_moduli h.pq

namespace ESet
variable (E : ESet M C p₀ I)
include E

/-- Elements of `ker p` are products of commutators of elements of `ker p` modulo `∏ I`. -/
theorem perf (hp : p ∈ I) {g : gen Ω} (hg : g ∈ M.ker p) :
    ∃ a b : Fin C → gen Ω, (∀ i, a i ∈ M.ker p) ∧ (∀ i, b i ∈ M.ker p) ∧
      (cprod a b)⁻¹ * g ∈ M.ker (∏ p ∈ I, p) := by
  obtain ⟨a, b, e⟩ := E.width _ (erase_subset p I) g
  have glue : ∀ a : Fin C → gen Ω, ∃ a' : Fin C → gen Ω, (∀ i, a' i ∈ M.ker p) ∧
      ∀ r ∈ I.erase p, ∀ i, (a i)⁻¹ * a' i ∈ M.ker r := fun a => by
    obtain ⟨a', h⟩ := exists_mcrt_pi M E.strong E.pset 1 fun r i => if r = p then 1 else a i
    refine ⟨a', fun i => by simpa using h p hp i, fun r hr i => ?_⟩
    simpa [(mem_erase.1 hr).1] using h r (mem_of_mem_erase hr) i
  obtain ⟨a', ha, ha'⟩ := glue a
  obtain ⟨b', hb, hb'⟩ := glue b
  refine ⟨a', b', ha, hb, (E.pset.mem_ker _).2 fun r hr => ?_⟩
  by_cases hrp : r = p
  · subst hrp
    refine mul_mem (inv_mem (list_prod_mem fun c hc => ?_)) hg
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hc
    exact (E.good r hr).ker_two_le ((E.good r hr).comm_mem_two (ha i) (hb i))
  · have hr' := mem_erase.2 ⟨hrp, hr⟩
    have := mker_normal M (E.good r hr).mod
    have := mul_mem (inv_mem (cprod_congr _ (ha' r hr') (hb' r hr')))
      (((E.pset.sub (erase_subset p I)).mem_ker _).1 e r hr')
    simpa [mul_assoc] using this

open Classical in
/-- The defects of a section often leave a proper invariant subgroup of the first layer. -/
theorem freq (hp : p ∈ I) {sec : (mquot M (∏ p ∈ I, p)).G → gen Ω}
    (hs : ∀ x, (mquot M (∏ p ∈ I, p)).π (sec x) = x)
    {W : AddSubgroup (RVec p M.𝔤.D)} (hW : InvSub M p W) (hne : W ≠ ⊤) :
    Fintype.card ((mquot M (∏ p ∈ I, p)).G × (mquot M (∏ p ∈ I, p)).G) ≤
      2000 * #{z | lvec M p 1 (sdef sec z) ∉ W} := by
  have G := E.good p hp
  have hm := E.pset.moduli
  have := mker_normal M G.mod
  have := G.sub_normal hW
  have hker : (mquot M (∏ p ∈ I, p)).π.ker ≤ M.ker p := fun g hg =>
    (E.pset.mem_ker g).1 ((mquot_eq_one M hm g).1 hg) p hp
  have h := defect_freq (mquot M _).surj hs (M.ker p) (G.sub W) (G.sub_le W) hker
    (fun g hg h hh => ⟨0, zero_mem _, Lv.of_mem G (G.comm_mem_two hg hh)⟩)
    (fun g hg => let ⟨a, b, ha, hb, e⟩ := E.perf hp hg
      ⟨C, a, b, ha, hb, (mquot_eq_iff M hm _ _).2 e⟩)
    (fun H hH hcov g hg => by
      obtain ⟨a, ha, e⟩ := G.nosplit H hcov g
      have : a⁻¹ * g ∈ H := hH ⟨0, zero_mem _, Lv.of_mem G e⟩
      simpa using mul_mem ha this)
    (fun hle => hne (eq_top_iff.2 fun x _ => let ⟨g, hg⟩ := G.full 1 le_rfl x
      (G.mem_sub hg).1 (hle (G.mem_ker_one.1 (hg.mem G)))))
  rw [Fintype.card_prod, ← sq]
  refine h.le.trans (Nat.mul_le_mul_left _ (card_le_card fun z hz => ?_))
  rw [mem_filter] at hz ⊢
  exact ⟨hz.1, fun h => hz.2 ((G.mem_sub (G.lv_one (hker (sdef_mem_ker hs z)))).2 h)⟩

end ESet
end Model

end

end Expansion
