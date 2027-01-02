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

public import SuperApproximation.Nori.Ultraproduct
public import SuperApproximation.Algebraic.Zariski
public import SuperApproximation.Multiplicity.Fan

/-!
# Linear algebra for the multiplicity bound

Complexification of spaces of new functions, transfer of quasirandomness to complex
representations, and fans coming from an irreducible subrepresentation.
-/

@[expose] public section

set_option linter.all false

namespace ProductTheory.Ret

open Finset Module
open Shared (Quasirandom)
open StrongApprox (Keeps KeepsG fixK Fan act_mul act_one act_inv_act act_act_inv)
open scoped commutatorElement

noncomputable section

/-! ### Complexification -/

section Cplx
variable {G : Type} [Group G] [Fintype G]

/-- The complexification of a space of real functions. -/
def cplx (E : Submodule ℝ (G → ℝ)) : Submodule ℂ (G → ℂ) where
  carrier := {f | (fun x => (f x).re) ∈ E ∧ (fun x => (f x).im) ∈ E}
  add_mem' ha hb := ⟨E.add_mem ha.1 hb.1, E.add_mem ha.2 hb.2⟩
  zero_mem' := ⟨E.zero_mem, E.zero_mem⟩
  smul_mem' c f hf := by
    constructor
    · convert E.sub_mem (E.smul_mem c.re hf.1) (E.smul_mem c.im hf.2) using 1
      ext x; simp
    · convert E.add_mem (E.smul_mem c.re hf.2) (E.smul_mem c.im hf.1) using 1
      ext x; simp

theorem cplx_ne_bot {E : Submodule ℝ (G → ℝ)} (hE : E ≠ ⊥) : cplx E ≠ ⊥ := by
  obtain ⟨f, hf, hf0⟩ := (Submodule.ne_bot_iff _).1 hE
  refine (Submodule.ne_bot_iff _).2 ⟨fun x => f x, ⟨hf, E.zero_mem⟩, fun h => hf0 ?_⟩
  ext x; simpa using congrFun h x

theorem finrank_cplx_le (E : Submodule ℝ (G → ℝ)) : finrank ℂ (cplx E) ≤ finrank ℝ E := by
  let L : cplx E →ₗ[ℝ] E × E :=
    { toFun := fun f => (⟨_, f.2.1⟩, ⟨_, f.2.2⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun c f => by
        ext x <;> simp }
  have h := LinearMap.finrank_le_finrank_of_injective (f := L) fun f g h => by
    ext x
    exact Complex.ext (congrFun (congrArg (fun z : E × E => z.1.1) h) x)
      (congrFun (congrArg (fun z : E × E => z.2.1) h) x)
  rw [finrank_real_of_complex, finrank_prod] at h
  omega

variable {E : Submodule ℝ (G → ℝ)} (hE : ∀ f ∈ E, ∀ s : G, (fun g => f (g * s)) ∈ E)

/-- Right translations on the complexification. -/
def cact : G →* End ℂ (cplx E) where
  toFun s :=
    { toFun := fun f => ⟨fun g => f.1 (g * s), hE _ f.2.1 s, hE _ f.2.2 s⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by ext f g; simp
  map_mul' s t := by ext f g; simp [mul_assoc]

/-- A function fixed by right translations under a normal subgroup `N` and averaging to zero
over left cosets of `N` vanishes. -/
theorem eq_zero_of_fixed {N : Subgroup G} [N.Normal]
    (hN : ∀ f ∈ E, ∀ x : G, ∑ᶠ s ∈ (N : Set G), f (s * x) = 0) (f : cplx E)
    (hf : ∀ s ∈ N, cact hE s f = f) : f = 0 := by
  classical
  have key : ∀ g ∈ E, (∀ s ∈ N, ∀ x, g (x * s) = g x) → ∀ x, g x = 0 := fun g hg hfix x => by
    have h := hN g hg x
    rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)] at h
    rw [sum_congr rfl (g := fun _ => g x) fun s hs => ?_, sum_const, nsmul_eq_mul] at h
    · refine (mul_eq_zero.1 h).resolve_left (Nat.cast_ne_zero.2 (card_ne_zero.2 ⟨1, ?_⟩))
      simpa using N.one_mem
    · have hs : s ∈ N := by simpa using hs
      have := hfix _ (Subgroup.Normal.conj_mem' inferInstance s hs x) x
      rwa [show x * (x⁻¹ * s * x) = s * x by group] at this
  ext x
  refine Complex.ext ?_ ?_
  · exact key _ f.2.1 (fun s hs x => congrArg (fun f : cplx E => (f.1 x).re) (hf s hs)) x
  · exact key _ f.2.2 (fun s hs x => congrArg (fun f : cplx E => (f.1 x).im) (hf s hs)) x

/-! ### Quasirandomness -/

/-- A nontrivial complex representation of a quasirandom group is large. -/
theorem quasi_le {m : ℝ} (hq : Quasirandom G m) {M : Type} [AddCommGroup M] [Module ℂ M]
    [FiniteDimensional ℂ M] (τ : G →* End ℂ M) {g₀ : G} (hg : τ g₀ ≠ 1) :
    m ≤ 2 * finrank ℂ M := by
  obtain ⟨v, hv⟩ : ∃ v, τ g₀ v ≠ v := by
    by_contra h; push Not at h; exact hg (LinearMap.ext h)
  set w := τ g₀ v - v with hw
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℂ (sub_ne_zero.2 hv : w ≠ 0)
  have hsum : ∀ (u : M) (s : G), ∑ g : G, τ (g * s) u = ∑ g : G, τ g u := fun u s =>
    Fintype.sum_equiv (Equiv.mulRight s) _ _ fun _ => rfl
  have hw0 : ∑ g : G, τ g w = 0 := by
    simp only [hw, map_sub, sum_sub_distrib, act_mul, hsum, sub_self]
  let φ : M →ₗ[ℝ] G → ℝ :=
    { toFun := fun u g => (l (τ g u)).re
      map_add' := fun _ _ => by ext; simp
      map_smul' := fun c u => by ext; simp }
  have hφ : ∀ u g, φ u g = (l (τ g u)).re := fun _ _ => rfl
  -- the zero-mean vectors
  let Z : Submodule ℝ M :=
    { carrier := {u | ∑ g : G, τ g u = 0}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq, map_add, sum_add_distrib] at *; rw [ha, hb, add_zero]
      zero_mem' := by simp
      smul_mem' := fun c u hu => by
        simp only [Set.mem_setOf_eq] at *
        rw [← Complex.coe_smul]; simp only [map_smul, ← smul_sum, hu, smul_zero] }
  have h := hq (Z.map φ) ?_ ?_ ?_
  · rw [← Nat.cast_ofNat, ← Nat.cast_mul, ← finrank_real_of_complex]
    exact h.trans (Nat.cast_le.2 ((Submodule.finrank_map_le _ _).trans (Submodule.finrank_le _)))
  · refine (Submodule.ne_bot_iff _).2 ⟨φ w, ⟨w, hw0, rfl⟩, fun h => ?_⟩
    have := congrFun h 1
    rw [hφ, act_one, hl] at this
    simp at this
  · rintro _ ⟨u, hu, rfl⟩
    have hu : ∑ g : G, τ g u = 0 := hu
    simp only [hφ, ← Complex.re_sum, ← map_sum, hu, map_zero, Complex.zero_re]
  · rintro _ ⟨u, hu, rfl⟩ s
    refine ⟨τ s u, ?_, by ext g; simp only [hφ, act_mul]⟩
    change ∑ g : G, τ g (τ s u) = 0
    simp only [act_mul, hsum]; exact hu

end Cplx

/-! ### Irreducible subspaces -/

section Irr
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (σ : G →* End ℂ V)

/-- `W` is invariant. -/
def Inv (W : Submodule ℂ V) : Prop := ∀ g, Keeps σ g W

/-- `U` is irreducible. -/
def Irr (U : Submodule ℂ V) : Prop :=
  U ≠ ⊥ ∧ Inv σ U ∧ ∀ S ≤ U, Inv σ S → S = ⊥ ∨ S = U

/-- The kernel of a representation. -/
def kerE : Subgroup G := fixK σ ⊤

/-- Intertwiners from `U` to `W`, as ambient endomorphisms. -/
def homS (U W : Submodule ℂ V) : Submodule ℂ (End ℂ V) where
  carrier := {T | ∀ u ∈ U, T u ∈ W ∧ ∀ g, T (σ g u) = σ g (T u)}
  add_mem' ha hb u hu := ⟨add_mem (ha u hu).1 (hb u hu).1, fun g => by
    simp only [LinearMap.add_apply, (ha u hu).2, (hb u hu).2, map_add]⟩
  zero_mem' u _ := ⟨zero_mem _, fun g => by simp⟩
  smul_mem' c T hT u hu := ⟨W.smul_mem c (hT u hu).1, fun g => by
    simp only [LinearMap.smul_apply, (hT u hu).2, map_smul]⟩

/-- The restriction of `σ` to an invariant subspace. -/
def sub {U : Submodule ℂ V} (hU : Inv σ U) : G →* End ℂ U where
  toFun g := (σ g).restrict (hU g)
  map_one' := by ext u; simp
  map_mul' g h := by ext u; change σ (g * h) u = σ g (σ h u); rw [act_mul]

variable {σ} {U W S : Submodule ℂ V} {T : End ℂ V} {g : G}

theorem mem_kerE : g ∈ kerE σ ↔ σ g = 1 :=
  ⟨fun h => LinearMap.ext fun v => h v trivial, fun h v _ => by rw [h]; rfl⟩

instance : (kerE σ).Normal := ⟨fun g hg h => mem_kerE.2 (by
  rw [map_mul, map_mul, mem_kerE.1 hg, mul_one, ← map_mul, mul_inv_cancel, map_one])⟩

theorem sub_apply (hU : Inv σ U) (g : G) (u : U) : (sub σ hU g u : V) = σ g u := rfl

theorem mem_homS : T ∈ homS σ U W ↔ ∀ u ∈ U, T u ∈ W ∧ ∀ g, T (σ g u) = σ g (T u) := Iff.rfl

theorem exists_irr (hW : W ≠ ⊥) (hI : Inv σ W) : ∃ U ≤ W, Irr σ U := by
  obtain ⟨U, ⟨hU, h0, h1⟩, hmin⟩ := (wellFounded_lt (α := Submodule ℂ V)).has_min
    {U | U ≤ W ∧ U ≠ ⊥ ∧ Inv σ U} ⟨W, le_rfl, hW, hI⟩
  exact ⟨U, hU, h0, h1, fun S hS hSI => or_iff_not_imp_left.2 fun h =>
    hS.eq_or_lt.resolve_right (hmin S ⟨hS.trans hU, h, hSI⟩)⟩

/-- Schur's lemma. -/
theorem Irr.schur (hU : Irr σ U) (hT : T ∈ homS σ U U) : ∃ c : ℂ, ∀ u ∈ U, T u = c • u := by
  have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.2 hU.1
  obtain ⟨c, hc⟩ := End.exists_eigenvalue (T.restrict fun u hu => (hT u hu).1)
  obtain ⟨v, hv, hv0⟩ := hc.exists_hasEigenvector
  have hv : T v = c • (v : V) := congrArg Subtype.val (End.mem_eigenspace_iff.1 hv)
  refine ⟨c, ?_⟩
  let S : Submodule ℂ V := U ⊓ LinearMap.ker (T - c • 1)
  have hS : ∀ u, u ∈ S ↔ u ∈ U ∧ T u = c • u := fun u => by simp [S, sub_eq_zero]
  rcases hU.2.2 S inf_le_left (fun g u hu => by
    obtain ⟨h1, h2⟩ := (hS u).1 hu
    exact (hS _).2 ⟨hU.2.1 g u h1, by rw [(hT u h1).2, h2, map_smul]⟩) with h | h
  · have : (v : V) ∈ S := (hS _).2 ⟨v.2, hv⟩
    rw [h, Submodule.mem_bot] at this
    exact absurd (Subtype.ext this) hv0
  · exact fun u hu => ((hS u).1 (h ▸ hu)).2

theorem Irr.eq_zero (hU : Irr σ U) (hT : T ∈ homS σ U W) {u : V} (hu : u ∈ U) (hu0 : u ≠ 0)
    (h : T u = 0) : ∀ v ∈ U, T v = 0 := by
  rcases hU.2.2 (U ⊓ LinearMap.ker T) inf_le_left (fun g v hv =>
    ⟨hU.2.1 g v hv.1, by
      change T (σ g v) = 0
      rw [(hT v hv.1).2, show T v = 0 from hv.2, map_zero]⟩) with e | e
  · have : u ∈ U ⊓ LinearMap.ker T := ⟨hu, h⟩
    rw [e] at this; exact absurd this hu0
  · intro v hv
    rw [← e] at hv; exact hv.2

/-- `σ` factors through a finite group. -/
def FinIm (σ : G →* End ℂ V) : Prop :=
  ∃ (H : Type) (_ : Group H) (_ : Fintype H) (π : G →* H) (τ : H →* End ℂ V),
    Function.Surjective π ∧ τ.comp π = σ

/-- An equivariant retraction of a nonzero intertwiner. -/
theorem Irr.retract (hF : FinIm σ) (hU : Irr σ U) (hT : T ∈ homS σ U W) {u : V} (hu : u ∈ U)
    (h : T u ≠ 0) : ∃ R : End ℂ V, (∀ v, R v ∈ U) ∧ (∀ v ∈ U, R (T v) = v) ∧
      ∀ g v, R (σ g v) = σ g (R v) := by
  have hinj : LinearMap.ker (T ∘ₗ U.subtype) = ⊥ := LinearMap.ker_eq_bot'.2 fun v hv => by
    by_contra h0
    exact h (hU.eq_zero hT v.2 (fun e => h0 (Subtype.ext e)) hv u hu)
  obtain ⟨R₀, hR₀⟩ := LinearMap.exists_leftInverse_of_injective _ hinj
  have hR₀ : ∀ v (hv : v ∈ U), (R₀ (T v) : V) = v := fun v hv =>
    congrArg Subtype.val (LinearMap.congr_fun hR₀ ⟨v, hv⟩)
  obtain ⟨H, _, _, π, τ, hπ, rfl⟩ := hF
  have hI : Inv τ U := fun g => by obtain ⟨g, rfl⟩ := hπ g; exact hU.2.1 g
  have hT' : ∀ v ∈ U, ∀ g, T (τ g v) = τ g (T v) := fun v hv g => by
    obtain ⟨g, rfl⟩ := hπ g; exact (hT v hv).2 g
  have hc : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  let R : End ℂ V := (Fintype.card H : ℂ)⁻¹ • ∑ g : H, τ g * (U.subtype ∘ₗ R₀) * τ g⁻¹
  have hR : ∀ v, R v = (Fintype.card H : ℂ)⁻¹ • ∑ g : H, τ g (R₀ (τ g⁻¹ v)) := fun v => by
    simp [R, LinearMap.sum_apply]
  refine ⟨R, fun v => ?_, fun v hv => ?_, fun g v => ?_⟩
  · rw [hR]; exact U.smul_mem _ (U.sum_mem fun g _ => hI g _ (R₀ _).2)
  · rw [hR, sum_congr rfl (g := fun _ => v) fun g _ => by
      rw [← hT' v hv, hR₀ _ (hI _ v hv), act_act_inv]]
    rw [sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ hc]
  · change R (τ (π g) v) = τ (π g) (R v)
    generalize π g = g
    rw [hR, hR, map_smul, map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ fun x => ?_
    simp only [Equiv.coe_mulLeft, act_mul, mul_inv_cancel_left, _root_.mul_inv_rev, inv_inv]

/-- The values at `u` of the intertwiners from `U` to `W`. -/
def multS (σ : G →* End ℂ V) (U W : Submodule ℂ V) (u : V) : Submodule ℂ V :=
  (homS σ U W).map (LinearMap.applyₗ u)

theorem Irr.mult_le (hF : FinIm σ) (hU : Irr σ U) {u : V} (hu : u ∈ U) (hu0 : u ≠ 0) (n : ℕ) :
    ∀ W : Submodule ℂ V, finrank ℂ W = n → Inv σ W →
      finrank ℂ U * finrank ℂ (multS σ U W u) ≤ finrank ℂ W := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro W hn hW
  subst hn
  by_cases h0 : ∀ T ∈ homS σ U W, T u = 0
  · have : multS σ U W u = ⊥ := eq_bot_iff.2 (by rintro _ ⟨T, hT, rfl⟩; exact h0 T hT)
    rw [this]; simp
  push Not at h0
  obtain ⟨T, hT, h⟩ := h0
  obtain ⟨R, hR1, hR2, hR3⟩ := hU.retract hF hT hu h
  let C := W ⊓ LinearMap.ker R
  have hC : Inv σ C := fun g v hv => ⟨hW g v hv.1, by
    change R (σ g v) = 0; rw [hR3, show R v = 0 from hv.2, map_zero]⟩
  have hdim : finrank ℂ U + finrank ℂ C = finrank ℂ W := by
    have := LinearMap.finrank_range_add_finrank_ker (R ∘ₗ W.subtype)
    have e1 : LinearMap.range (R ∘ₗ W.subtype) = U := le_antisymm
      (by rintro _ ⟨w, rfl⟩; exact hR1 w) fun v hv => ⟨⟨T v, (hT v hv).1⟩, hR2 v hv⟩
    have e2 : (LinearMap.ker (R ∘ₗ W.subtype)).map W.subtype = C := by
      rw [LinearMap.ker_comp, Submodule.map_comap_subtype]
    rwa [e1, ← Submodule.finrank_map_subtype_eq, e2] at this
  have hd : 0 < finrank ℂ U := Submodule.one_le_finrank_iff.2 hU.1
  have ih := ih _ (by omega) C rfl hC
  have hle : multS σ U W u ≤ (ℂ ∙ T u) ⊔ multS σ U C u := by
    rintro _ ⟨T', hT', rfl⟩
    obtain ⟨c, hc⟩ := hU.schur (T := R * T') fun v hv =>
      ⟨hR1 _, fun g => by simp only [End.mul_apply, (hT' v hv).2, hR3]⟩
    have hmem : T' - T * R * T' ∈ homS σ U C := fun v hv => by
      refine ⟨⟨sub_mem (hT' v hv).1 (hT _ (hR1 _)).1, ?_⟩, fun g => ?_⟩
      · change R (T' v - T (R (T' v))) = 0
        rw [map_sub, hR2 _ (hR1 _), sub_self]
      · change T' (σ g v) - T (R (T' (σ g v))) = σ g (T' v - T (R (T' v)))
        rw [(hT' v hv).2, hR3, (hT _ (hR1 _)).2, map_sub]
    refine Submodule.mem_sup.2 ⟨c • T u, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),
      _, ⟨_, hmem, rfl⟩, ?_⟩
    change c • T u + (T' u - T (R (T' u))) = T' u
    rw [← map_smul, ← hc u hu]; simp
  have h1 := Submodule.finrank_mono hle
  have h2 := Submodule.finrank_add_le_finrank_add_finrank (ℂ ∙ T u) (multS σ U C u)
  rw [finrank_span_singleton h] at h2
  rw [← hdim]
  nlinarith

/-- The multiplicity space of an irreducible subrepresentation. -/
theorem Irr.mult (hF : FinIm σ) (hU : Irr σ U) (hle : U ≤ W) (hW : Inv σ W) :
    ∃ W' ≤ W, W' ≠ ⊥ ∧ (∀ T : End ℂ V, (∀ g, Commute T (σ g)) → (∀ w ∈ W, T w ∈ W) →
      ∀ w ∈ W', T w ∈ W') ∧ finrank ℂ U * finrank ℂ W' ≤ finrank ℂ W := by
  obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).1 hU.1
  refine ⟨multS σ U W u, ?_, ?_, ?_, hU.mult_le hF hu hu0 _ W rfl hW⟩
  · rintro _ ⟨T, hT, rfl⟩; exact (hT u hu).1
  · exact (Submodule.ne_bot_iff _).2 ⟨u, ⟨1, fun v hv => ⟨hle hv, fun _ => rfl⟩, rfl⟩, hu0⟩
  · rintro S hc hk _ ⟨T, hT, rfl⟩
    exact ⟨S * T, fun v hv => ⟨hk _ (hT v hv).1, fun g => by
      rw [End.mul_apply, (hT v hv).2, ← End.mul_apply, (hc g).eq]; rfl⟩, rfl⟩

end Irr

end

end ProductTheory.Ret
