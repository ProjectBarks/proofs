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

public import SuperApproximation.Multiscale.Word
public import SuperApproximation.Nori.Inner

/-!
# The reduction of the model modulo a large prime

The reduction is the product of nonabelian simple groups, one for each place.
-/

@[expose] public section

set_option linter.all false

namespace StrongApprox

open Finset Matrix Filter
open SuperApproximation (red InGL gen)
open Shared (QMat QVec LieModel redM redV Model moduli Presents KCovers)
open ProductTheory (MGrp)
open Expansion (zred zred_comm plker mem_plker places mem_places prime_mem_moduli mker_normal)
open scoped commutatorElement

noncomputable section

/-! ### Abstract tools -/

section Abs
variable {Γ A : Type*} [Group Γ] [Monoid A]

theorem hom_mul_inv (φ : Γ →* A) (g : Γ) : φ g * φ g⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel, map_one]

theorem hom_inv_mul (φ : Γ →* A) (g : Γ) : φ g⁻¹ * φ g = 1 := by
  rw [← map_mul, inv_mul_cancel, map_one]

theorem hom_eq_iff (φ : Γ →* A) (g h : Γ) : φ g = φ h ↔ φ (g⁻¹ * h) = 1 := by
  rw [map_mul]
  constructor
  · intro e; rw [← e, hom_inv_mul]
  · intro e; rw [← mul_one (φ g), ← e, ← mul_assoc, hom_mul_inv, one_mul]

/-- The kernel of a homomorphism to a monoid. -/
def kerM (φ : Γ →* A) : Subgroup Γ := φ.toHomUnits.ker

theorem mem_kerM {φ : Γ →* A} {g : Γ} : g ∈ kerM φ ↔ φ g = 1 := by
  rw [kerM, MonoidHom.mem_ker, Units.ext_iff]; rfl

instance (φ : Γ →* A) : (kerM φ).Normal := by unfold kerM; infer_instance

/-- Descending a homomorphism along a surjection. -/
def descend {G : Type*} [Group G] {π : Γ →* G} (hπ : Function.Surjective π) (φ : Γ →* A)
    (h : ∀ g, π g = 1 → φ g = 1) : G →* A :=
  have key : ∀ g, φ (Function.surjInv hπ (π g)) = φ g := fun g =>
    (hom_eq_iff _ _ _).2 (h _ (by rw [map_mul, map_inv, Function.surjInv_eq hπ, inv_mul_cancel]))
  { toFun := fun x => φ (Function.surjInv hπ x)
    map_one' := by rw [← map_one π, key, map_one]
    map_mul' := fun x y => by
      obtain ⟨g, rfl⟩ := hπ x
      obtain ⟨h, rfl⟩ := hπ y
      rw [← map_mul, key, key, key, map_mul] }

theorem descend_apply {G : Type*} [Group G] {π : Γ →* G} (hπ : Function.Surjective π)
    (φ : Γ →* A) (h : ∀ g, π g = 1 → φ g = 1) (g : Γ) : descend hπ φ h (π g) = φ g :=
  (hom_eq_iff _ _ _).2 (h _ (by rw [map_mul, map_inv, Function.surjInv_eq hπ, inv_mul_cancel]))

theorem range_descend {G : Type*} [Group G] {π : Γ →* G} (hπ : Function.Surjective π)
    (φ : Γ →* A) (h : ∀ g, π g = 1 → φ g = 1) : Set.range (descend hπ φ h) = Set.range φ := by
  ext a
  refine ⟨?_, by rintro ⟨g, rfl⟩; exact ⟨π g, descend_apply _ _ _ _⟩⟩
  rintro ⟨x, rfl⟩
  obtain ⟨g, rfl⟩ := hπ x
  exact ⟨g, (descend_apply _ _ _ _).symm⟩

end Abs
section Abs0
variable {Γ A : Type} [Group Γ] [Monoid A]

theorem kcovers_iff {K H : Subgroup Γ} [K.Normal] : KCovers K (H : Set Γ) ↔ H ⊔ K = ⊤ := by
  constructor
  · intro h
    refine eq_top_iff.2 fun g _ => ?_
    obtain ⟨a, ha, hk⟩ := h g
    have : a * (a⁻¹ * g) ∈ H ⊔ K := mul_mem (Subgroup.mem_sup_left ha) (Subgroup.mem_sup_right hk)
    rwa [mul_inv_cancel_left] at this
  · intro h g
    obtain ⟨x, hx, y, hy, rfl⟩ := Expansion.exists_of_sup_top h g
    exact ⟨x, hx, by rwa [inv_mul_cancel_left]⟩

theorem kcovers_of_image {K H : Subgroup Γ} {φ : Γ →* A} (hK : ∀ g, g ∈ K ↔ φ g = 1)
    (h : Set.range φ ⊆ φ '' H) : KCovers K (H : Set Γ) := fun g => by
  obtain ⟨a, ha, e⟩ := h ⟨g, rfl⟩
  exact ⟨a, ha, (hK _).2 ((hom_eq_iff _ _ _).1 e)⟩

end Abs0

section Img
variable {Γ : Type*} [Group Γ] {D : ℕ} {R : Type} [Field R] (φ : Γ →* Mat D R)

theorem mgrp_image (H : Subgroup Γ) : MGrp (φ '' H) where
  one := ⟨1, H.one_mem, map_one φ⟩
  mul := by rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact ⟨a * b, mul_mem ha hb, map_mul φ a b⟩
  inv := by rintro _ ⟨a, ha, rfl⟩; exact ⟨_, ⟨a⁻¹, inv_mem ha, rfl⟩, hom_mul_inv φ a⟩

theorem normM_image (H : Subgroup Γ) [H.Normal] : NormM (Set.range φ) (φ '' H) := by
  rintro _ ⟨g, rfl⟩ g' h1 _ ⟨h, hh, rfl⟩
  rw [ProductTheory.inv_unique h1 (hom_mul_inv φ g)]
  exact ⟨g * h * g⁻¹, (inferInstance : H.Normal).conj_mem h hh g, by simp⟩

end Img

/-! ### Corners -/

section Cut
variable {A : Type*} [Ring A] {e g : A}

theorem cutM_eq (hc : g * e = e * g) : cutM e g = (g - 1) * e + 1 := by
  have : ∀ a : A, a + (1 - e) = a - e + 1 := fun a => by abel
  rw [cutM, ← hc, sub_mul g, one_mul, mul_one, this]

theorem cutM_eq_one (hc : g * e = e * g) : cutM e g = 1 ↔ (g - 1) * e = 0 := by
  rw [cutM_eq hc, add_eq_right]

theorem cutM_pow (he : e * e = e) (hc : g * e = e * g) (n : ℕ) : cutM e g ^ n = cutM e (g ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, cutM_one]
  | succ n ih => rw [pow_succ, pow_succ, ih, cutM_mul he ((Commute.pow_left hc n).eq)]

theorem cutM_cutM (he : e * e = e) (g : A) : cutM e (cutM e g) = cutM e g := by
  change e * cutM e g + _ = _
  rw [mul_cutM he]; rfl

end Cut

theorem CritM.of_span {𝔤 : LieModel} {p : ℕ} {e : Mat 𝔤.D (ZMod p)}
    {G H : Set (Mat 𝔤.D (ZMod p))} (h : CritM 𝔤 e G)
    (hH : ∀ g ∈ G, wvM 𝔤 g ∈ Submodule.span (ZMod p) (wvM 𝔤 '' H)) : CritM 𝔤 e H :=
  fun f hf hfe h0 => h f hf hfe fun g hg =>
    (Submodule.span_le.2 (by rintro _ ⟨x, hx, rfl⟩; exact h0 x hx) :
      _ ≤ LinearMap.ker f.mulVecLin) (hH g hg)

theorem CritM.cut {𝔤 : LieModel} {p : ℕ} [Fact p.Prime] (hN : NoriAt 𝔤 p)
    {e : Mat 𝔤.D (ZMod p)} (he : IdemM 𝔤 e) {H : Set (Mat 𝔤.D (ZMod p))}
    (hA : H ⊆ autM 𝔤 p) (h : CritM 𝔤 1 H) : CritM 𝔤 e (cutM e '' H) := fun f hf _ h0 =>
  h f hf (one_mul _) fun g hg => by
    have := h0 _ ⟨g, hg, rfl⟩
    rwa [(hN.cut e he g (hA hg)).2.2, mulVec_mulVec, zred_comm _ _ hf.1 _ he.1,
      ‹e * f = f›] at this

/-- The submonoid generated by the elements of order dividing `p` in `G`. -/
def genU {D p : ℕ} (G : Set (Mat D (ZMod p))) : Submonoid (Mat D (ZMod p)) :=
  Submonoid.closure (unipM G)

theorem genU_sub {D p : ℕ} [Fact p.Prime] {G H : Set (Mat D (ZMod p))} (hH : MGrp H)
    (h : unipM G ⊆ H) : (genU G : Set (Mat D (ZMod p))) ⊆ H := fun a ha => by
  induction ha using Submonoid.closure_induction with
  | mem x hx => exact h hx
  | one => exact hH.one
  | mul x y _ _ hx hy => exact hH.mul _ hx _ hy

/-- Elements of `G⁺` commute with central idempotents. -/
theorem plusMod_comm {𝔤 : LieModel} {p : ℕ} [Fact p.Prime] (hN : NoriAt 𝔤 p)
    {e : Mat 𝔤.D (ZMod p)} (he : IdemM 𝔤 e) {a : Mat 𝔤.D (ZMod p)} (ha : a ∈ 𝔤.plusMod p) :
    a * e = e * a := by
  induction ha using Submonoid.closure_induction with
  | mem x hx => exact (hN.cut e he x ⟨hx.1, IsUnit.of_pow_eq_one hx.2 (NeZero.ne p)⟩).2.1
  | one => simp
  | mul x y _ _ hx hy => exact ((Commute.mul_left hx hy)).eq

theorem cutM_mem_genU {𝔤 : LieModel} {p : ℕ} [Fact p.Prime] (hN : NoriAt 𝔤 p)
    {e : Mat 𝔤.D (ZMod p)} (he : IdemM 𝔤 e) {a : Mat 𝔤.D (ZMod p)} (ha : a ∈ 𝔤.plusMod p) :
    cutM e a ∈ genU (autEM 𝔤 e) := by
  induction ha using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨h1, h2, -⟩ := hN.cut e he x ⟨hx.1, IsUnit.of_pow_eq_one hx.2 (NeZero.ne p)⟩
    exact Submonoid.subset_closure ⟨h1, by rw [cutM_pow he.2 h2, hx.2, cutM_one]⟩
  | one => rw [cutM_one]; exact one_mem _
  | mul x y hx' _ hx hy =>
    rw [cutM_mul he.2 (plusMod_comm hN he hx')]; exact mul_mem hx hy

theorem plusMod_sub_genU {𝔤 : LieModel} {p : ℕ} [Fact p.Prime] :
    𝔤.plusMod p ≤ genU (autEM 𝔤 1) :=
  Submonoid.closure_mono fun _ hx =>
    ⟨mem_autEM_one ⟨hx.1, IsUnit.of_pow_eq_one hx.2 (NeZero.ne p)⟩, hx.2⟩

/-! ### The model -/

section Model
variable {q₀ d p : ℕ} {Ω : Finset (GL (Fin d) ℚ)} (M : Model q₀ d Ω)

/-- The reduction of the model modulo `q`. -/
abbrev rd (q : ℕ) : gen Ω →* Mat M.𝔤.D (ZMod q) := rdHom M.ρ M.int q

variable {M}

theorem rd_apply {q : ℕ} (hq : q.Coprime q₀) (g : gen Ω) : rd M q g = red q (M.ρ g) :=
  rdHom_apply _ hq g

theorem mem_ker_rd {q : ℕ} (hq : q ∈ moduli q₀) (g : gen Ω) : g ∈ M.ker q ↔ rd M q g = 1 := by
  rw [rd_apply hq.2]; exact M.mem_ker q hq g

theorem rd_eq_iff {q : ℕ} (hq : q ∈ moduli q₀) (g h : gen Ω) :
    rd M q g = rd M q h ↔ g⁻¹ * h ∈ M.ker q := by rw [hom_eq_iff, mem_ker_rd hq]

theorem kcovers_rd {q : ℕ} (hq : q ∈ moduli q₀) {H : Subgroup (gen Ω)}
    (h : Set.range (rd M q) ⊆ rd M q '' H) : KCovers (M.ker q) (H : Set (gen Ω)) :=
  kcovers_of_image (mem_ker_rd hq) h

theorem q₀_ne (M : Model q₀ d Ω) : q₀ ≠ 0 := Nat.one_le_iff_ne_zero.1 M.valid.1

/-- The structure of the reduction modulo `p`. -/
structure RedAt (M : Model q₀ d Ω) (p : ℕ) [Fact p.Prime] : Prop extends DenseAt M.𝔤 (rd M p) where
  mod : p ∈ moduli q₀
  inner : ∀ g, rd M p g ∈ M.𝔤.plusMod p

variable (M) in
theorem large_red : Large fun p => ∀ [Fact p.Prime], ¬ p ∣ q₀ → RedAt M p := by
  obtain ⟨p₀, h⟩ := M.inner
  refine ((denseRep_of M).large (q₀_ne M)).and (Large.gt p₀) |>.mono fun p hp H _ hq => ?_
  have hm := prime_mem_moduli hp hq
  exact ⟨H.1, hm, fun g => by rw [rd_apply hm.2]; exact h p hp hq H.2 g⟩

/-- Unpacking a statement about large primes not dividing `q₀`. -/
theorem large_red_elim {P : ℕ → Prop}
    (h : Large fun p => ∀ [Fact p.Prime], RedAt M p → P p) :
    ∃ p₀ : ℕ, ∀ p : ℕ, p.Prime → ¬ p ∣ q₀ → p₀ < p → P p := by
  obtain ⟨p₀, H⟩ := (large_red M).and h
  exact ⟨p₀, fun p hp hq hlt => have : Fact p.Prime := ⟨hp⟩; (H p hp hlt).2 ((H p hp hlt).1 hq)⟩

namespace RedAt
variable [hp : Fact p.Prime] (h : RedAt M p)
include h

theorem full : unipM (autEM M.𝔤 1) ⊆ Set.range (rd M p) :=
  h.nori.full 1 _ _ h.pair h.crit

theorem comm {e : Mat M.𝔤.D (ZMod p)} (he : IdemM M.𝔤 e) (g : gen Ω) :
    rd M p g * e = e * rd M p g := plusMod_comm h.nori he (h.inner g)

/-- The reduction on the factor `e`. -/
def cut {e : Mat M.𝔤.D (ZMod p)} (he : IdemM M.𝔤 e) : gen Ω →* Mat M.𝔤.D (ZMod p) :=
  cutHom (rd M p) e he.2 (h.comm he)

variable {e : Mat M.𝔤.D (ZMod p)} (he : IdemM M.𝔤 e)

theorem cut_apply (g : gen Ω) : h.cut he g = cutM e (rd M p g) := rfl

theorem range_cut : Set.range (h.cut he) = cutM e '' Set.range (rd M p) :=
  Set.range_comp (cutM e) (rd M p)

theorem cut_eq_one (g : gen Ω) : h.cut he g = 1 ↔ g ∈ plker M p e := by
  rw [mem_plker M h.mod he, cut_apply, cutM_eq_one (h.comm he g), rd_apply h.mod.2]; rfl

theorem pair_cut : PairM M.𝔤 e (Set.range (h.cut he)) (Set.range (h.cut he)) :=
  PairM.self he (mgrp_range _) (by rintro _ ⟨g, rfl⟩; exact (h.nori.cut e he _ (h.aut g)).1)
    fun x => by
      have := Submodule.mem_map_of_mem (f := LinearMap.mulLeft (ZMod p) e) (h.spans x)
      rw [Submodule.map_span, one_mul] at this
      refine Submodule.span_mono ?_ this
      rintro _ ⟨_, ⟨_, ⟨g, rfl⟩, rfl⟩, rfl⟩
      exact ⟨_, ⟨g, rfl⟩, (mul_cutM he.2 _).trans (congrArg (e * ·) (one_mul _).symm)⟩

theorem crit_cut : CritM M.𝔤 e (Set.range (h.cut he)) := by
  rw [range_cut]
  exact h.crit.cut h.nori he (by rintro _ ⟨g, rfl⟩; exact h.aut g)

theorem full_cut : unipM (autEM M.𝔤 e) ⊆ Set.range (h.cut he) :=
  h.nori.full e _ _ (h.pair_cut he) (h.crit_cut he)

theorem cut_genU (g : gen Ω) : h.cut he g ∈ genU (autEM M.𝔤 e) :=
  cutM_mem_genU h.nori he (h.inner g)

theorem sub_cut {H : Set (Mat M.𝔤.D (ZMod p))} (hH : MGrp H) (hu : unipM (autEM M.𝔤 e) ⊆ H) :
    Set.range (h.cut he) ⊆ H := by
  rintro _ ⟨g, rfl⟩; exact genU_sub hH hu (h.cut_genU he g)

/-- Independence of the factors. -/
theorem cut_mem (g : gen Ω) : h.cut he g ∈ Set.range (rd M p) :=
  genU_sub (mgrp_range _) (fun u (hu : u ∈ unipM (autEM M.𝔤 e)) => h.full ⟨mem_autEM_one hu.1.1, hu.2⟩) (h.cut_genU he g)

omit he in
theorem sub_rd {H : Set (Mat M.𝔤.D (ZMod p))} (hH : MGrp H) (hu : unipM (autEM M.𝔤 1) ⊆ H) :
    Set.range (rd M p) ⊆ H := by
  rintro _ ⟨g, rfl⟩; exact genU_sub hH hu (plusMod_sub_genU (h.inner g))

omit he in
/-- A subgroup passing the test and spanning covers the reduction. -/
theorem kcovers_of_crit {H : Subgroup (gen Ω)} (hsp : SpansM M.𝔤 1 (rd M p '' H))
    (hC : CritM M.𝔤 1 (rd M p '' H)) : KCovers (M.ker p) (H : Set (gen Ω)) :=
  kcovers_rd h.mod (h.sub_rd (mgrp_image _ H) (h.nori.full 1 _ _ (PairM.self h.pair.idem
    (mgrp_image _ H) ((Set.image_subset_range _ _).trans h.pair.sub) hsp) hC))

theorem sub_cut_of_crit {H : Set (Mat M.𝔤.D (ZMod p))} (hH : MGrp H)
    (hle : H ⊆ Set.range (h.cut he)) (hsp : SpansM M.𝔤 e H) (hC : CritM M.𝔤 e H) :
    Set.range (h.cut he) ⊆ H :=
  h.sub_cut he hH (h.nori.full e _ _ (PairM.self he hH (hle.trans (h.pair_cut he).sub) hsp) hC)

omit he

variable (hpr : Expansion.Prim (zred M.𝔤 p) e)
include hpr

/-- Simplicity at a place. -/
theorem dich (N : Subgroup (gen Ω)) [N.Normal] : N ≤ plker M p e ∨ N ⊔ plker M p e = ⊤ := by
  have hP := h.pair_cut hpr.1
  rcases h.nori.simple e _ _ ⟨hP.idem, hP.grpG, mgrp_image (h.cut hpr.1) N, hP.sub,
    Set.image_subset_range _ _, normM_image _ N, hP.spans⟩ hpr (h.crit_cut hpr.1) with H | H
  · exact Or.inr (kcovers_iff.1 (kcovers_of_image (fun g => (h.cut_eq_one hpr.1 g).symm)
      (h.sub_cut hpr.1 (mgrp_image _ N) H)))
  · exact Or.inl fun g hg => (h.cut_eq_one hpr.1 g).1 (H ⟨g, hg, rfl⟩)

theorem exists_unip : ∃ g : gen Ω, h.cut hpr.1 g ≠ 1 ∧ h.cut hpr.1 g ^ p = 1 := by
  obtain ⟨⟨_, ⟨⟨g, rfl⟩, hu⟩, hne⟩, -⟩ :=
    h.nori.big e _ (h.pair_cut hpr.1) hpr.2.1 (h.crit_cut hpr.1)
  exact ⟨g, hne, hu⟩

theorem exists_noncomm : ∃ g k : gen Ω, ⁅g, k⁆ ∉ plker M p e := by
  obtain ⟨-, _, ⟨g, rfl⟩, _, ⟨k, rfl⟩, hne⟩ :=
    h.nori.big e _ (h.pair_cut hpr.1) hpr.2.1 (h.crit_cut hpr.1)
  refine ⟨g, k, fun hc => hne ?_⟩
  have : kerM (h.cut hpr.1) = plker M p e := Subgroup.ext fun x => mem_kerM.trans (h.cut_eq_one _ _)
  rw [← this, ← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_commutatorElement,
    commutatorElement_eq_one_iff_mul_comm, ← map_mul, ← map_mul, QuotientGroup.mk'_apply,
    QuotientGroup.mk'_apply, QuotientGroup.eq, mem_kerM, ← hom_eq_iff, map_mul, map_mul] at hc
  exact hc

theorem plker_ne_top : plker M p e ≠ ⊤ := fun ht => by
  obtain ⟨g, k, hk⟩ := h.exists_noncomm hpr
  exact hk (ht ▸ Subgroup.mem_top _)

theorem comm_sup : commutator (gen Ω) ⊔ plker M p e = ⊤ :=
  (h.dich hpr _).resolve_left fun hle => by
    obtain ⟨g, k, hk⟩ := h.exists_noncomm hpr
    exact hk (hle (Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top k)))

theorem dvd_index : p ∣ (plker M p e).index := by
  obtain ⟨g, hne, hu⟩ := h.exists_unip hpr
  let x : gen Ω ⧸ plker M p e := g
  have h1 : x ^ p = 1 := by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, ← h.cut_eq_one hpr.1, map_pow, hu]
  have h2 : x ≠ 1 := fun e' => hne ((h.cut_eq_one hpr.1 g).2 ((QuotientGroup.eq_one_iff g).1 e'))
  have := orderOf_dvd_natCard x
  rwa [orderOf_eq_prime h1 h2] at this

/-- An element supported on one place. -/
theorem exists_lift (g : gen Ω) : ∃ u, u⁻¹ * g ∈ plker M p e ∧
    ∀ f, Expansion.Prim (zred M.𝔤 p) f → f ≠ e → u ∈ plker M p f := by
  obtain ⟨u, hu⟩ := h.cut_mem hpr.1 g
  refine ⟨u, ?_, fun f hf hne => ?_⟩
  · refine (h.cut_eq_one hpr.1 _).1 ((hom_eq_iff _ _ _).1 ?_)
    change cutM e (rd M p u) = cutM e (rd M p g)
    rw [hu]; exact cutM_cutM hpr.1.2 _
  have h0 : f * e = 0 := (hpr.2.2 f hf.1).resolve_right fun e1 => by
    rw [zred_comm _ _ hf.1.1 _ hpr.1.1] at e1
    rcases hf.2.2 e hpr.1 with e2 | e2
    · exact hpr.2.1 (e1.symm.trans e2)
    · exact hne (e2.symm.trans e1)
  rw [mem_plker M h.mod hf.1]
  change (red p (M.ρ u) - 1) * f = 0
  rw [← rd_apply h.mod.2, hu]
  change (cutM e (rd M p g) - 1) * f = 0
  rw [cutM_eq (h.comm hpr.1 g), add_sub_cancel_right, mul_assoc,
    zred_comm _ _ hpr.1.1 _ hf.1.1, h0, mul_zero]

omit hpr

/-- Perfectness of the reduction. -/
theorem perfect : commutator (gen Ω) ⊔ M.ker p = ⊤ := by
  classical
  have key : ∀ S : Finset (Mat M.𝔤.D (ZMod p)), (∀ x ∈ S, Expansion.Prim (zred M.𝔤 p) x) →
      ∀ g, ∃ c ∈ commutator (gen Ω), ∀ x ∈ S, c⁻¹ * g ∈ plker M p x := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact fun _ g => ⟨1, one_mem _, by simp⟩
    | insert x S hx ih =>
      intro hS g
      have hxp := hS x (mem_insert_self _ _)
      have hS' := fun y hy => hS y (mem_insert_of_mem hy)
      obtain ⟨c, hc, H⟩ := ih hS' g
      let N := commutator (gen Ω) ⊓ Expansion.meetK (plker M p) S
      have hN : N ⊔ plker M p x = ⊤ := (h.dich hxp N).resolve_left fun hle => by
        obtain ⟨a, b, hab⟩ := h.exists_noncomm hxp
        obtain ⟨v, hv, hv'⟩ := h.exists_lift hxp a
        obtain ⟨w, hw, hw'⟩ := h.exists_lift hxp b
        have hmem : ⁅v, w⁆ ∈ N := ⟨Subgroup.commutator_mem_commutator (Subgroup.mem_top v)
          (Subgroup.mem_top w), Expansion.mem_meetK.2 fun y hy => by
            have hyx : y ≠ x := fun e' => hx (e' ▸ hy)
            rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_commutatorElement,
              (MonoidHom.mem_ker (f := QuotientGroup.mk' (plker M p y))).1
                ((QuotientGroup.eq_one_iff v).2 (hv' y (hS' y hy) hyx))]
            simp⟩
        have e1 : (v : gen Ω ⧸ plker M p x) = a := QuotientGroup.eq.2 hv
        have e2 : (w : gen Ω ⧸ plker M p x) = b := QuotientGroup.eq.2 hw
        have := (QuotientGroup.eq_one_iff _).2 (hle hmem)
        rw [← QuotientGroup.eq_one_iff] at hab
        rw [← QuotientGroup.mk'_apply, map_commutatorElement] at this hab
        simp only [QuotientGroup.mk'_apply, e1, e2] at this
        exact hab this
      obtain ⟨u, hu, y, hy, e'⟩ := Expansion.exists_of_sup_top hN (c⁻¹ * g)
      refine ⟨c * u, mul_mem hc hu.1, fun z hz => ?_⟩
      rcases mem_insert.1 hz with rfl | hz
      · rwa [_root_.mul_inv_rev, mul_assoc, ← e', inv_mul_cancel_left]
      · rw [_root_.mul_inv_rev, mul_assoc]
        exact mul_mem (inv_mem (Expansion.mem_meetK.1 hu.2 z hz)) (H z hz)
  have := mker_normal M h.mod
  refine kcovers_iff.1 fun g => ?_
  obtain ⟨c, hc, H⟩ := key (places M.𝔤 p) (fun x => (mem_places M.𝔤 hp.out.ne_zero).1) g
  exact ⟨c, hc, Expansion.mem_mker_of_plker M h.mod H⟩

end RedAt

end Model

end

end StrongApprox
