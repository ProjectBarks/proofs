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

public import SuperApproximation.BoundedAffine.Width

/-!
# Extracting vectors from a section of the Levi reduction

For each prime `p` and each proper invariant subgroup `W` of `V` modulo `p`, either the
defects of a section of the Levi reduction often leave `W`, or the section mostly agrees
with a coboundary `g ↦ (σ g - 1) w`. In the second case a primitive form detects the
elements `a` for which `v a - (σ a - 1) w ∉ W`.
-/

@[expose] public section

set_option linter.all false

namespace Expansion

open Finset SuperApproximation Shared Matrix
open scoped commutatorElement

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

/-! ### Abstract form -/

section Abstract
variable {Γ Q : Type} [Group Γ] [Group Q] [Fintype Q]

/-- The defect of `a` against a section. -/
def adef (φ : Γ →* Q) (sec : Q → Γ) (a : Γ) (x : Q) : Γ := a * (sec x * sec (x⁻¹ * φ a))⁻¹

theorem adef_mem_ker {φ : Γ →* Q} {sec : Q → Γ} (hs : ∀ x, φ (sec x) = x) (a : Γ) (x : Q) :
    adef φ sec a x ∈ φ.ker := by
  simp [adef, hs]

/-- A section of `Γ / K → Γ / N` agreeing with `sec` on most of `Q`. -/
structure NearSec (φ : Γ →* Q) (sec : Q → Γ) (K N : Subgroup Γ) (u : Γ → Γ) (S : Finset Q) :
    Prop where
  card : 977 * Fintype.card Q < 1000 * #S
  proj : ∀ g, (u g)⁻¹ * g ∈ K
  mul : ∀ g h, (u g * u h)⁻¹ * u (g * h) ∈ N
  ker : ∀ g ∈ K, u g ∈ N
  agree : ∀ g, φ g ∈ S → (sec (φ g))⁻¹ * u g ∈ N

open Classical in
/-- Either the defects of a section often leave `N`, or the section is near a section of
`Γ / K → Γ / N`. -/
theorem defect_dich {φ : Γ →* Q} (hφ : Function.Surjective φ) {sec : Q → Γ}
    (hs : ∀ x, φ (sec x) = x) (K N : Subgroup Γ) [K.Normal] [N.Normal] (hNK : N ≤ K)
    (hker : φ.ker ≤ K) (hab : ∀ g ∈ K, ∀ h ∈ K, ⁅g, h⁆ ∈ N)
    (hperf : ∀ g ∈ K, ∃ (n : ℕ) (a b : Fin n → Γ), (∀ i, a i ∈ K) ∧ (∀ i, b i ∈ K) ∧
      φ (cprod a b) = φ g) :
    Fintype.card Q ^ 2 < 2000 * #{z : Q × Q | sdef sec z ∉ N} ∨
      ∃ u S, NearSec φ sec K N u S := by
  let σ := QuotientGroup.mk' N
  have hσ : ∀ g, σ g = 1 ↔ g ∈ N := fun g => QuotientGroup.eq_one_iff g
  have hσe : ∀ g h, σ g = σ h ↔ g⁻¹ * h ∈ N := fun g h => QuotientGroup.eq
  have hdef : Calculus.homDefect (fun x => σ (sec x)) = #{z : Q × Q | sdef sec z ∉ N} := by
    unfold Calculus.homDefect
    congr 1; ext z
    simp only [mem_filter, mem_univ, true_and, ← hσ, sdef, map_mul, map_inv, mul_inv_eq_one]
    exact ne_comm
  rcases Calculus.almostHom_dichotomy fun x => σ (sec x) with h | ⟨f, S, hS, hf⟩
  · left; rwa [hdef] at h
  right
  let τ : Γ ⧸ N →* Γ ⧸ K := QuotientGroup.map N K (MonoidHom.id Γ) hNK
  let ρ : Q →* Γ ⧸ K := (MonoidHom.liftOfSurjective φ hφ) ⟨QuotientGroup.mk' K, by
    rwa [QuotientGroup.ker_mk']⟩
  have hρ : ∀ g, ρ (φ g) = QuotientGroup.mk' K g := fun g =>
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ g
  have hτ : ∀ g, τ (σ g) = QuotientGroup.mk' K g := fun g => rfl
  have hcomp : τ.comp f = ρ := hom_eq_of_half _ _ S (by omega) fun x hx => by
    rw [MonoidHom.comp_apply, ← hf x hx, hτ, ← hρ, hs]
  let u : Γ → Γ := fun g => Function.surjInv (QuotientGroup.mk'_surjective N) (f (φ g))
  have hu : ∀ g, σ (u g) = f (φ g) := fun g => Function.surjInv_eq _ _
  have hproj : ∀ g, (u g)⁻¹ * g ∈ K := fun g => by
    refine QuotientGroup.eq.1 ?_
    change τ (σ (u g)) = QuotientGroup.mk' K g
    rw [hu, ← hρ, ← hcomp]; rfl
  have hrepK : ∀ g ∈ K, u g ∈ K := fun g hg => by
    simpa using mul_mem hg (inv_mem (hproj g))
  refine ⟨u, S, hS, hproj, fun g h => ?_, fun g hg => ?_, fun g hg => ?_⟩
  · rw [← hσe, map_mul, hu, hu, hu, map_mul, map_mul]
  · obtain ⟨n, a, b, ha, hb, e⟩ := hperf g hg
    rw [← hσ, hu, ← e, map_cprod, map_cprod]
    refine cprod_eq_one fun i => ?_
    rw [← hu, ← hu, ← map_commutatorElement, hσ]
    exact hab _ (hrepK _ (ha i)) _ (hrepK _ (hb i))
  · rw [← hσe, hu, hf _ hg]

/-- The elements `x` with `x` and `x⁻¹ y` in `S`. -/
theorem card_both [DecidableEq Q] {S : Finset Q} (hS : 977 * Fintype.card Q < 1000 * #S)
    (y : Q) : Fintype.card Q ≤ 2 * #{x ∈ S | x⁻¹ * y ∈ S} := by
  have h1 := card_filter_add_card_filter_not (s := S) fun x => x⁻¹ * y ∈ S
  have h2 : #{x ∈ S | ¬ x⁻¹ * y ∈ S} ≤ #(univ \ S) :=
    card_le_card_of_injOn (fun x => x⁻¹ * y) (fun x hx => by simpa using (mem_filter.1 hx).2)
      fun x _ x' _ e => inv_injective (mul_right_cancel e)
  have h3 := card_sdiff_add_card_eq_card (subset_univ S)
  rw [card_univ] at h3
  omega

theorem NearSec.adef_mem {φ : Γ →* Q} (hφ : Function.Surjective φ) {sec : Q → Γ}
    {K N : Subgroup Γ} [N.Normal] {u : Γ → Γ} {S : Finset Q} (H : NearSec φ sec K N u S)
    {a : Γ} {x : Q} (hx : x ∈ S) (hx' : x⁻¹ * φ a ∈ S) :
    (sec x * sec (x⁻¹ * φ a))⁻¹ * u a ∈ N := by
  obtain ⟨g, rfl⟩ := hφ x
  have e : (φ g)⁻¹ * φ a = φ (g⁻¹ * a) := by simp
  rw [e] at hx' ⊢
  have h1 := H.mul g (g⁻¹ * a)
  rw [mul_inv_cancel_left] at h1
  refine inv_mul_trans ?_ h1
  rw [← QuotientGroup.eq, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
    QuotientGroup.eq.2 (H.agree g hx), QuotientGroup.eq.2 (H.agree _ hx')]

end Abstract

/-! ### Forms -/

section Form
variable {D : ℕ} {R : Type*} [CommRing R]

/-- The matrix part of the form `(y, v) ↦ l ⬝ᵥ (v - y w)`. -/
def cmat (l w : Fin D → R) : Matrix (Fin D) (Fin D) R := Matrix.of fun i j => -(l i * w j)

theorem cform_eq (l w : Fin D → R) (y : Matrix (Fin D) (Fin D) R) (v : Fin D → R) :
    (∑ i, ∑ j, cmat l w i j * y i j) + l ⬝ᵥ v = l ⬝ᵥ (v - y *ᵥ w) := by
  rw [dotProduct_sub, sub_eq_neg_add]
  congr 1
  simp only [cmat, of_apply, dotProduct, mulVec, mul_sum, ← sum_neg_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem cform_cv {q₀ : ℕ} (l w : ZVec D) (y : SMat q₀ D) (v : SVec q₀ D) :
    AffModel.form (cmat (cv l) (cv w)) (cv l) (sqm q₀ D y) (sqv v) =
      ((cv l ⬝ᵥ (v - y *ᵥ cv w) : sint q₀) : ℚ) := by
  rw [AffModel.form, mform, cform_eq, ← sqv_cv (q₀ := q₀) w, ← sqv_mulVec, ← sqv_sub]
  exact (congrArg (· ⬝ᵥ _) (sqv_cv l).symm).trans (RingHom.map_dotProduct _ _ _).symm

theorem cform_z (l w : ZVec D) (y : ZMat D) (v : ZVec D) :
    AffModel.form (cmat (cv l) (cv w)) (cv l) (zq D y) (cv v) =
      ((l ⬝ᵥ (v - y *ᵥ w) : ℤ) : ℚ) := by
  rw [AffModel.form, mform, cform_eq]
  have e : (cv (v - y *ᵥ w) : QVec D) = cv v - zq D y *ᵥ cv w := by
    rw [cv_sub]; congr 1; exact funext fun i => RingHom.map_mulVec (Int.castRingHom ℚ) y w i
  rw [← e]
  exact (RingHom.map_dotProduct (Int.castRingHom ℚ) _ _).symm

/-- A nonzero integral form vanishing modulo `p` on a proper subgroup. -/
theorem exists_zform {p : ℕ} (hp : p.Prime) {W : AddSubgroup (RVec p D)} (hW : W ≠ ⊤) :
    ∃ l : ZVec D, (∃ j, ¬ (p : ℤ) ∣ l j) ∧ ∀ x ∈ W, (cv l : RVec p D) ⬝ᵥ x = 0 := by
  have := Fact.mk hp
  obtain ⟨f, hf, hWf⟩ := Submodule.exists_le_ker_of_lt_top (AddSubgroup.toZModSubmodule p W)
    (lt_top_iff_ne_top.2 fun e => hW (eq_top_iff.2 fun x _ =>
      (e ▸ Submodule.mem_top : x ∈ AddSubgroup.toZModSubmodule p W)))
  let l : ZVec D := zlift fun j => f (Pi.single j 1)
  have hl : ∀ v : RVec p D, (cv l : RVec p D) ⬝ᵥ v = f v := fun v => by
    conv_rhs => rw [pi_eq_sum_univ' v]
    simp only [map_sum, map_smul, smul_eq_mul, dotProduct, l, cv_zlift]
    exact sum_congr rfl fun j _ => mul_comm _ _
  refine ⟨l, ?_, fun x hx => (hl x).trans (hWf hx)⟩
  by_contra h
  push Not at h
  refine hf (LinearMap.ext fun v => ?_)
  rw [← hl]
  exact sum_eq_zero fun j _ => by
    simp only [cv_apply, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (h j), zero_mul]

end Form

/-! ### In the model -/

section Model
variable {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} {M : AffModel q₀ d Ω} {p L : ℕ}

theorem primForm_cmat (hp : p.Prime) {l : ZVec M.n} (hl : ∃ j, ¬ (p : ℤ) ∣ l j)
    (w : ZVec M.n) : M.PrimForm p (cmat (cv l) (cv w)) (cv l) := by
  refine ⟨fun y _ hy v hv => ?_, fun r hr hd => ?_⟩
  · obtain ⟨y, rfl⟩ := exists_zq hy
    obtain ⟨v, rfl⟩ := exists_castV hv
    exact (den_one_iff _).2 ⟨_, (cform_z l w y v).symm⟩
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hr hp).1 hd
    obtain ⟨j, hj⟩ := hl
    refine ⟨0, zero_mem _, by simpa using intM_zq (0 : ZMat M.n), cv (Pi.single j 1),
      fun i => den_one_intCast _, ?_⟩
    have := cform_z l w 0 (Pi.single j 1)
    rw [map_zero] at this
    rwa [this, Rat.num_intCast, zero_mulVec, sub_zero, dotProduct_single, mul_one]

namespace AGood
variable (G : AGood M p)
include G

theorem mem_of_dvdS {l w : ZVec M.n} {g : gen Ω}
    (h : (cv l : RVec p M.n) ⬝ᵥ (vv M p g - (va M p g (cv w) - cv w)) = 0) :
    DvdS q₀ p (M.formG (cmat (cv l) (cv w)) (cv l) g) := by
  have e := cform_cv l w (sS M g - 1) (sV M g)
  rw [map_sub, map_one] at e
  rw [AffModel.formG, ← sqm_sS, ← sqv_sV, e, ← dv_iff_dvdS, dv_sint_iff G.mod,
    RingHom.map_dotProduct, map_cv, ← rv_eq, rv_sub G.mod.2, rv_mulVec G.mod.2, rv_cv,
    map_sub, map_one, sub_mulVec, one_mulVec]
  exact h

/-- The elements of `kH (p^L)` with vector in `W`. -/
def sub (hL : 0 < L) (W : AddSubgroup (RVec p M.n)) : Subgroup (gen Ω) :=
  { carrier := {g | g ∈ M.kH (p ^ L) ∧ vv M p g ∈ W}
    mul_mem' := fun ha hb => ⟨mul_mem ha.1 hb.1, by
      rw [vv_mul G.mod, va_of_mem G.mod (G.le_one hL ha.1)]; exact add_mem ha.2 hb.2⟩
    one_mem' := ⟨one_mem _, by rw [vv_one G.mod]; exact zero_mem _⟩
    inv_mem' := fun {a} ha => ⟨inv_mem ha.1, by
      have := vv_mul (M := M) G.mod a⁻¹ a
      rw [inv_mul_cancel, vv_one G.mod, va_of_mem G.mod (G.le_one hL (inv_mem ha.1)),
        eq_comm, add_eq_zero_iff_eq_neg] at this
      rw [this]; exact neg_mem ha.2⟩ }

variable {hL : 0 < L} {W : AddSubgroup (RVec p M.n)}

theorem mem_sub {g : gen Ω} : g ∈ G.sub hL W ↔ g ∈ M.kH (p ^ L) ∧ vv M p g ∈ W := Iff.rfl

theorem sub_of_vv {g : gen Ω} {x : RVec p M.n} (h : Vv M p L 0 g x) (hx : x ∈ W) :
    g ∈ G.sub hL W := ⟨h.1, by rw [vv, (VLay.zero_iff G.mod).1 h.2]; exact hx⟩

theorem sub_normal (hW : VInv M p W) : (G.sub hL W).Normal := ⟨fun g hg u =>
  G.sub_of_vv ((Vv.zero_layer G hg.1).conj G hL u) (hW u _ hg.2)⟩

theorem sub_comm {g h : gen Ω} (hg : g ∈ M.kH (p ^ L)) (hh : h ∈ M.kH (p ^ L)) :
    ⁅g, h⁆ ∈ G.sub hL W := by
  have := (Vv.zero_layer G hh).shift G hL g
  rw [va_of_mem G.mod (G.le_one hL hg), sub_self] at this
  exact G.sub_of_vv this (zero_mem _)

theorem sub_congr (hW : VInv M p W) {g h : gen Ω} (e : g⁻¹ * h ∈ G.sub hL W) :
    vv M p h - vv M p g ∈ W := by
  have := vv_mul (M := M) G.mod g (g⁻¹ * h)
  rw [mul_inv_cancel_left] at this
  rw [this, add_sub_cancel_left]
  exact hW g _ e.2

/-- The action of the Levi reduction modulo `p` on `V`. -/
def act : GAct (hquot M p).G (RVec p M.n) where
  f x := AddMonoidHom.mk' (va M p (Function.surjInv (hquot M p).surj x)) (va_add _)
  one v := va_of_mem G.mod ((hquot_eq_one M G.mod _).1 (Function.surjInv_eq _ _)) v
  mul x y v := by
    change va M p _ v = va M p _ (va M p _ v)
    rw [← va_mul G.mod]
    refine congrFun (va_congr G.mod ((hquot_eq_iff M G.mod _ _).1 ?_)) v
    rw [map_mul, Function.surjInv_eq (hquot M p).surj, Function.surjInv_eq (hquot M p).surj,
      Function.surjInv_eq (hquot M p).surj]

theorem act_apply (g : gen Ω) (v : RVec p M.n) :
    G.act.f ((hquot M p).π g) v = va M p g v :=
  congrFun (va_congr G.mod ((hquot_eq_iff M G.mod _ _).1 (Function.surjInv_eq _ _))) v

end AGood

/-- The Levi reduction modulo `(∏ I)^L`. -/
abbrev hlevi (M : AffModel q₀ d Ω) (I : Finset ℕ) (L : ℕ) : FQuot (gen Ω) :=
  hquot M (∏ p ∈ I, p ^ L)

namespace HSet
variable {C p₀ : ℕ} {I : Finset ℕ} (E : HSet M C p₀ L I)
include E

theorem eq_one {g : gen Ω} : (hlevi M I L).π g = 1 ↔ ∀ p ∈ I, g ∈ M.kH (p ^ L) :=
  (hquot_eq_one M E.moduli g).trans E.mem_kH

theorem eq_iff {g h : gen Ω} :
    (hlevi M I L).π g = (hlevi M I L).π h ↔ ∀ p ∈ I, g⁻¹ * h ∈ M.kH (p ^ L) :=
  (hquot_eq_iff M E.moduli g h).trans E.mem_kH

/-- Elements of `kH (p^L)` are products of commutators of such elements modulo `(∏ I)^L`. -/
theorem perf (hp : p ∈ I) {g : gen Ω} (hg : g ∈ M.kH (p ^ L)) :
    ∃ a b : Fin C → gen Ω, (∀ i, a i ∈ M.kH (p ^ L)) ∧ (∀ i, b i ∈ M.kH (p ^ L)) ∧
      (hlevi M I L).π (cprod a b) = (hlevi M I L).π g := by
  obtain ⟨ab, hab⟩ := choose_on I (P := fun r (ab : (Fin C → gen Ω) × (Fin C → gen Ω)) =>
    (cprod ab.1 ab.2)⁻¹ * g ∈ M.kH (r ^ L)) fun r hr =>
      let ⟨a, b, e⟩ := E.width r hr g; ⟨(a, b), e⟩
  obtain ⟨a, ha⟩ := E.crt_pi fun r i => if r = p then 1 else (ab r).1 i
  obtain ⟨b, hb⟩ := E.crt_pi fun r i => if r = p then 1 else (ab r).2 i
  have ha' : ∀ i, a i ∈ M.kH (p ^ L) := fun i => by simpa using ha p hp i
  have hb' : ∀ i, b i ∈ M.kH (p ^ L) := fun i => by simpa using hb p hp i
  refine ⟨a, b, ha', hb', E.eq_iff.2 fun r hr => ?_⟩
  by_cases hrp : r = p
  · subst hrp
    have := kH_normal M (E.pmod hr L)
    refine mul_mem (inv_mem (list_prod_mem fun c hc => ?_)) hg
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hc
    exact comm_mem_left (ha' i) _
  · have := kH_normal M (E.pmod hr L)
    exact inv_mul_trans (inv_mul_symm (cprod_congr _ (a := (ab r).1) (b := (ab r).2)
      (by simpa [hrp] using ha r hr) (by simpa [hrp] using hb r hr))) (hab r hr)

open Classical in
/-- The dichotomy at one prime. -/
theorem dich (hL : 0 < L) (hp : p ∈ I) (G : AGood M p) {sec : (hlevi M I L).G → gen Ω}
    (hs : ∀ x, (hlevi M I L).π (sec x) = x) {W : AddSubgroup (RVec p M.n)} (hW : VInv M p W)
    (hne : W ≠ ⊤) :
    Fintype.card ((hlevi M I L).G × (hlevi M I L).G) ≤ 2000 * #{z | vv M p (sdef sec z) ∉ W} ∨
      ∃ (l : QMat M.n) (a : QVec M.n), M.PrimForm p l a ∧ ∀ g : gen Ω,
        ¬ DvdS q₀ p (M.formG l a g) → Fintype.card (hlevi M I L).G ≤
          2 * #{x | vv M p (adef (hlevi M I L).π sec g x) ∉ W} := by
  have := kH_normal M (E.pmod hp L)
  have := G.sub_normal (hL := hL) hW
  have hker : (hlevi M I L).π.ker ≤ M.kH (p ^ L) := fun g hg => E.eq_one.1 hg p hp
  rcases defect_dich (hlevi M I L).surj hs (M.kH (p ^ L)) (G.sub hL W) (fun _ h => h.1) hker
    (fun _ hg _ hh => G.sub_comm hg hh)
    (fun g hg => let ⟨a, b, h⟩ := E.perf hp hg; ⟨C, a, b, h⟩) with h | ⟨u, S, H⟩
  · left
    rw [Fintype.card_prod, ← sq]
    refine h.le.trans (Nat.mul_le_mul_left _ (card_le_card fun z hz => ?_))
    rw [mem_filter] at hz ⊢
    exact ⟨hz.1, fun h => hz.2 ⟨hker (sdef_mem_ker hs z), h⟩⟩
  right
  have hva : ∀ g, va M p (u g) = va M p g := fun g => va_congr G.mod (G.le_one hL (H.proj g))
  obtain ⟨w, hw⟩ := G.coboundary (z := fun g => vv M p (u g)) hW (fun g h => by
    have := G.sub_congr hW (H.mul g h)
    rwa [vv_mul G.mod, hva] at this) fun g hg => (H.ker g hg).2
  obtain ⟨l, hl, hlW⟩ := exists_zform G.good.prime hne
  refine ⟨_, _, primForm_cmat G.good.prime hl (zlift w), fun g hg => ?_⟩
  refine (card_both H.card ((hlevi M I L).π g)).trans (Nat.mul_le_mul_left _ (card_le_card fun x hx => ?_))
  obtain ⟨hx, hx'⟩ := mem_filter.1 hx
  refine mem_filter.2 ⟨mem_univ _, fun hin => hg (G.mem_of_dvdS (hlW _ ?_))⟩
  rw [cv_zlift]
  have e := vv_mul (M := M) G.mod (adef (hlevi M I L).π sec g x) (sec x * sec (x⁻¹ * (hlevi M I L).π g))
  rw [va_of_mem G.mod (G.le_one hL (hker (adef_mem_ker hs g x))), adef,
    inv_mul_cancel_right] at e
  have := sub_mem (add_mem hin (hw g)) (G.sub_congr hW (H.adef_mem (hlevi M I L).surj hx hx'))
  rw [e]
  convert this using 1
  rw [adef]; abel

end HSet
end Model

end

end Expansion
