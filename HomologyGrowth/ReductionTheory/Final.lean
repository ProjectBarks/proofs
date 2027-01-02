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

public import HomologyGrowth.ReductionTheory.Det2
public import HomologyGrowth.Shared.Clamp

@[expose] public section

/-!
# Passage to reduced norm one and the main theorem
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ReductionTheory

open NumberField HomologyGrowth Module Shared FormTheory
open scoped Matrix

noncomputable section

theorem deg_facts (X : Sp) (hX : X.IsA ∨ X.IsB) : 1 ≤ X.d ∧ finrank X.E X.D = X.d ^ 2 := by
  rcases hX with ⟨-, hd, hD, -⟩ | ⟨⟨-, hd, hD, -⟩ | ⟨-, hd, hD, -⟩ | ⟨⟨-, hd, hD, -⟩, -⟩ |
    ⟨⟨-, hd, hD, -⟩, -⟩, -⟩
  · exact ⟨hd, hD⟩
  all_goals rw [hd, hD]; exact ⟨by omega, rfl⟩

variable {X : Sp}

/-- The reduced norms through all splittings. -/
def chi (H : Subgroup X.GLV) : H →* (Splitting X.E X.D X.d X.m → (AlgebraicClosure X.E)ˣ) :=
  MonoidHom.pi fun φ => (Units.map (nrd φ)).comp H.subtype

theorem chi_apply {H : Subgroup X.GLV} (g : H) (φ : Splitting X.E X.D X.d X.m) :
    (chi H g φ : AlgebraicClosure X.E) = (φ ((g : X.GLV) : Mat X.D X.m)).det := rfl

theorem mem_ker_chi {H : Subgroup X.GLV} (g : H) :
    g ∈ (chi H).ker ↔ ∀ φ : Splitting X.E X.D X.d X.m, (φ ((g : X.GLV) : Mat X.D X.m)).det = 1 := by
  rw [MonoidHom.mem_ker, funext_iff]
  exact forall_congr' fun φ => Units.ext_iff

variable [Eps X] {Z : X.Sub}

/-- The elements acting by a central scalar on `Zᗮ`. -/
def scal (H : Subgroup X.GLV) (Z : X.Sub) : Subgroup H where
  carrier := {g | ∃ z : X.Eˣ, ∀ x ∈ (fm X).perp Z, X.act g x = (z : X.E) • x}
  one_mem' := ⟨1, fun x _ => by simp [X.act_one]⟩
  mul_mem' := by
    rintro g k ⟨z, hz⟩ ⟨w, hw⟩
    refine ⟨z * w, fun x hx => ?_⟩
    rw [Subgroup.coe_mul, X.act_mul, hw x hx, hz _ (Submodule.smul_of_tower_mem _ _ hx),
      smul_smul, Units.val_mul]
  inv_mem' := by
    rintro g ⟨z, hz⟩
    refine ⟨z⁻¹, fun x hx => ?_⟩
    conv_lhs => rw [← smul_inv_smul₀ z.ne_zero x]
    rw [← hz _ (Submodule.smul_of_tower_mem _ _ hx), Subgroup.coe_inv, act_inv_act,
      Units.val_inv_eq_inv_val]

variable {S : Finset (FinPlace X.F)} {L : X.Lat} {B : Set X.Sub}

theorem act_perp_mem {g : X.GLV} (hg : g ∈ grp X S L B Z) {x : X.V}
    (hx : x ∈ (fm X).perp Z) : X.act g x ∈ (fm X).perp Z := by
  obtain ⟨hi, -, -, hZ⟩ := mem_grp.1 hg
  have hW' : Form.act (toAut g) Z = Z := (Form.act_eq_iff (g := toAut g) (W := Z)).2
    fun x hx => by change X.act g x ∈ Z; rwa [hZ x hx]
  exact Form.act_perp ((toAut_mem_isom X.h Eps.cases).2 hi) hW' ▸
    (Form.mem_act (g := toAut g)).2 hx

theorem grp_ext' (hC : IsCompl Z ((fm X).perp Z)) {g k : grp X S L B Z}
    (h : ∀ x ∈ (fm X).perp Z, X.act g x = X.act k x) : g = k := by
  refine Subtype.ext (glv_ext fun x => ?_)
  obtain ⟨u, hu, v, hv, rfl⟩ := Form.exists_split hC x
  simp only [Sp.act, Matrix.mulVec_add]
  exact congrArg₂ (· + ·) (((mem_grp.1 g.2).2.2.2 u hu).trans ((mem_grp.1 k.2).2.2.2 u hu).symm)
    (h v hv)

theorem coe_eq_split (hC : IsCompl Z ((fm X).perp Z)) {g : grp X S L B Z} {z : X.E}
    (hz : ∀ x ∈ (fm X).perp Z, X.act g x = z • x) :
    ((g : X.GLV) : Mat X.D X.m) =
      ofEnd (z • ((fm X).perp Z).projection Z hC.symm +
        (1 : X.E) • (1 - ((fm X).perp Z).projection Z hC.symm)) := by
  have hc : (Z.projection _ hC) + ((fm X).perp Z).projection Z hC.symm = 1 :=
    Submodule.projection_add_projection_eq_id hC
  rw [← eq_sub_of_add_eq hc, add_comm, ← ofEnd_toEnd ((g : X.GLV) : Mat X.D X.m)]
  congr 1
  refine LinearMap.ext fun x => ?_
  obtain ⟨u, hu, v, hv, rfl⟩ := Form.exists_split hC x
  change X.act g (u + v) = Form.splitMap X.E hC 1 z (u + v)
  rw [show X.act g (u + v) = X.act g u + X.act g v from Matrix.mulVec_add _ _ _, map_add,
    Form.splitMap_left hC _ _ hu, Form.splitMap_right hC _ _ hv, hz v hv,
    (mem_grp.1 g.2).2.2.2 u hu, one_smul]

theorem nrd_scal (hC : IsCompl Z ((fm X).perp Z)) {g : grp X S L B Z} {z : X.E}
    (hz : ∀ x ∈ (fm X).perp Z, X.act g x = z • x) (φ : Splitting X.E X.D X.d X.m) :
    (φ ((g : X.GLV) : Mat X.D X.m)).det =
      algebraMap X.E _ z ^ (X.d * finrank X.Dᵐᵒᵖ ((fm X).perp Z)) := by
  rw [coe_eq_split hC hz, det_split φ (Submodule.isIdempotentElem_projection hC.symm)]
  unfold rk
  rw [Submodule.range_projection]
  simp

/-- A scalar congruent to `1` gives an element of `grp`. -/
theorem exists_scal (hC : IsCompl Z ((fm X).perp Z)) (hB : ∀ W ∈ B, W ≤ (fm X).perp Z)
    {τ : X.E →+* X.E} (hτ : ∀ e, X.ι.toFun (algebraMap X.E X.D e) = algebraMap X.E X.D (τ e))
    {s : 𝓞 X.F} (hs : SuppIn S s) {n : ℕ} (hn : n ≠ 0)
    (hq : ∀ (e : 𝓞 X.E), ∀ x ∈ L,
      n • (oi e • ((fm X).perp Z).projection Z hC.symm x) ∈ L)
    (z : X.Eˣ) (hz : (z : X.E) * τ z = 1)
    (h1 : InLoc (algebraMap X.F X.E (oi s)) (((z : X.E) - 1) / n))
    (h2 : InLoc (algebraMap X.F X.E (oi s)) (((z : X.E)⁻¹ - 1) / n)) :
    ∃ c : grp X S L B Z, ∀ x ∈ (fm X).perp Z, X.act c x = (z : X.E) • x := by
  let g : X.GLV := ofAut (Form.splitAut hC 1 z)
  have key : ∀ c : X.E, InLoc (algebraMap X.F X.E (oi s)) ((c - 1) / n) →
      ∀ x ∈ L, InLS S L (Form.splitMap X.E hC 1 c x) := by
    intro c hc x hx
    have hpq : Z.projection _ hC x + ((fm X).perp Z).projection Z hC.symm x = x :=
      congrArg (fun f : EndV X.D X.m ↦ f x) (Submodule.projection_add_projection_eq_id hC)
    have : Form.splitMap X.E hC 1 c x =
        x + (c - 1) • ((fm X).perp Z).projection Z hC.symm x := by
      change (1 : X.E) • Z.projection _ hC x + c • ((fm X).perp Z).projection Z hC.symm x = _
      rw [sub_smul, one_smul, one_smul]
      nth_rw 3 [← hpq]
      abel
    rw [this]
    exact inLS_add (inLS_of_mem hx) (inLS_smul_of_inLoc hs hn hq hc hx)
  have hg : g ∈ grp X S L B Z := by
    refine mem_grp' ((toAut_mem_isom X.h Eps.cases).1 ?_) (fun W hW x hx => ?_)
      (fun x hx => ?_) (fun x hx => ?_) fun x hx => ?_
    · rw [toAut_ofAut]
      refine Form.splitAut_mem_isom hC ?_ (MulOpposite.unop_injective ?_)
      · rw [Units.val_one, map_one, one_mul]; exact congrArg MulOpposite.op (FormTheory.inv_one _)
      · change X.ι.toFun (algebraMap X.E X.D z) * algebraMap X.E X.D z = 1
        rw [← Algebra.commutes, hτ, ← map_mul, hz, map_one]
    · rw [act_ofAut, Form.splitAut_apply, Form.splitMap_right hC _ _ (hB W hW hx)]
      exact W.smul_of_tower_mem _ hx
    · rw [act_ofAut]; exact key _ h1 x hx
    · change InLS S L (ofEnd (Form.splitMap X.E hC ((1 : X.Eˣ)⁻¹ : X.Eˣ) (z⁻¹ : X.Eˣ)) *ᵥ x)
      rw [ofEnd_mulVec, _root_.inv_one, Units.val_one, Units.val_inv_eq_inv_val]
      exact key _ h2 x hx
    · rw [act_ofAut, Form.splitAut_apply, Form.splitMap_left hC _ _ hx, Units.val_one, one_smul]
  exact ⟨⟨g, hg⟩, fun x hx => (act_ofAut _ x).trans (Form.splitMap_right hC _ _ hx)⟩

variable [Module.Finite X.E X.D]

theorem combed_ker (ha : X.h.Aniso) (hd : 1 ≤ X.d) (hD : finrank X.E X.D = X.d ^ 2)
    (φ₀ : Splitting X.E X.D X.d X.m) (hL : X.IsLat L) (hB : ∀ W ∈ B, W ≤ (fm X).perp Z) :
    Combed (chi (grp X S L B Z)).ker := by
  have hC : IsCompl Z ((fm X).perp Z) := ((toForm_aniso X.h Eps.cases ha).nondeg Z).isCompl
  set r := finrank X.Dᵐᵒᵖ ((fm X).perp Z) with hr
  have hr0 : r = 0 → ∀ g : grp X S L B Z, g = 1 := fun h g => grp_ext' hC fun x hx => by
    rw [Submodule.finrank_eq_zero.1 h, Submodule.mem_bot] at hx
    rw [hx]; exact (Matrix.mulVec_zero _).trans (Matrix.mulVec_zero _).symm
  obtain ⟨τ, hτ⟩ := exists_conj X
  obtain ⟨s, hs⟩ := exists_isShift S
  obtain ⟨n, hn, hq⟩ := exists_nsmul_smul_map_mem (E := X.E) hL.2 hL.1
    ((((fm X).perp Z).projection Z hC.symm).restrictScalars X.F)
  refine (combed_grp ha hL B Z).ker _ (scal _ Z) ?_ ?_ ?_
  · rintro c ⟨z, hz⟩ g
    refine grp_ext' hC fun x hx => ?_
    rw [Subgroup.coe_mul, Subgroup.coe_mul, X.act_mul, X.act_mul, hz _ (act_perp_mem g.2 hx),
      hz x hx]
    exact ((toAut (g : X.GLV) : EndV X.D X.m).map_smul_of_tower (z : X.E) x).symm
  · by_cases h0 : r = 0
    · exact (Set.finite_singleton 1).subset fun c _ => hr0 h0 c
    have : NeZero (X.d * r) := ⟨mul_ne_zero (by omega) h0⟩
    classical
    let c : X.Eˣ → grp X S L B Z := fun z =>
      if h : ∃ c : grp X S L B Z, ∀ x ∈ (fm X).perp Z, X.act c x = (z : X.E) • x then h.choose
      else 1
    refine ((Set.finite_range fun z : rootsOfUnity (X.d * r) X.E => c z)).subset ?_
    rintro g ⟨⟨z, hz⟩, hg⟩
    have := (mem_ker_chi g).1 hg φ₀
    rw [nrd_scal hC hz, ← map_pow] at this
    refine ⟨⟨z, (mem_rootsOfUnity' _ _).2 ((algebraMap X.E (AlgebraicClosure X.E)).injective
        (this.trans (map_one _).symm))⟩, ?_⟩
    have h : ∃ c : grp X S L B Z, ∀ x ∈ (fm X).perp Z, X.act c x = (z : X.E) • x := ⟨g, hz⟩
    simp only [c, dite_eq_left h]
    exact grp_ext' hC fun x hx => (h.choose_spec x hx).trans (hz x hx).symm
  · intro g
    by_cases h0 : r = 0
    · exact ⟨1, one_ne_zero, by rw [hr0 h0 g, map_one, one_pow]; exact one_mem _⟩
    set δ : X.E := detE ((g : X.GLV) : Mat X.D X.m) with hδ
    have hδτ : δ * τ δ = 1 := detE_conj ha hτ (mem_grp.1 g.2).1
    have hδ0 : δ ≠ 0 := left_ne_zero_of_mul_eq_one hδτ
    have hinv : τ δ = δ⁻¹ := eq_inv_of_mul_eq_one_right hδτ
    have hδ' : detE (E := X.E) (((g⁻¹ : grp X S L B Z) : X.GLV) : Mat X.D X.m) = δ⁻¹ := by
      refine eq_inv_of_mul_eq_one_right ?_
      rw [hδ, ← map_mul, ← Units.val_mul, ← Subgroup.coe_mul, mul_inv_cancel]
      exact map_one _
    have l1 := inLoc_detE hd hD φ₀ hL hs g fun x => inLS_act g.2
    have l2 := inLoc_detE hd hD φ₀ hL hs (g⁻¹ : grp X S L B Z) fun x => inLS_act (g⁻¹).2
    rw [hδ'] at l2
    have hsi : IsIntegral ℤ (algebraMap X.F X.E (oi s)) := (isIntegral_oi s).algebraMap
    obtain ⟨k, hk, hcong⟩ := exists_pow_congr_one (algebraMap (𝓞 X.F) (𝓞 X.E) s)
      (by simpa using hs.1.1) l1 l2 hδ0 hn
    have hcong' := congr_one_pow hsi (l1.pow k) (by rw [← inv_pow]; exact l2.pow k)
      (pow_ne_zero k hδ0) hcong 1
    rw [pow_one] at hcong'
    obtain ⟨c, hc⟩ := exists_scal hC hB hτ hs.1 hn hq (Units.mk0 δ hδ0 ^ k)
      (by rw [Units.val_pow_eq_pow_val, Units.val_mk0, map_pow, ← mul_pow, hδτ, one_pow])
      hcong'.1 hcong'.2
    refine ⟨X.d * (k * (X.d * r)), mul_ne_zero (by omega) (mul_ne_zero hk.ne'
      (mul_ne_zero (by omega) h0)), c, ⟨_, hc⟩, funext fun φ => Units.ext ?_⟩
    rw [Pi.pow_apply, Units.val_pow_eq_pow_val, chi_apply, chi_apply, nrd_scal hC hc,
      pow_mul (φ _).det, ← detE_eq hd hD, ← hδ, pow_mul _ k, Units.val_pow_eq_pow_val, Units.val_mk0, map_pow]



/-! ### Assembly -/

theorem commens_bgrp {Γ K : Subgroup X.Grp} (h : Γ.Commensurable K) :
    (X.bgrp Γ B Z).Commensurable (X.bgrp K B Z) := by
  have e : ∀ Γ : Subgroup X.Grp, X.bgrp Γ B Z = Γ ⊓ X.bgrp ⊤ B Z := fun Γ => by
    ext g; exact ⟨fun ⟨a, b⟩ => ⟨a, trivial, b⟩, fun ⟨a, _, b⟩ => ⟨a, b⟩⟩
  rw [e Γ, e K]
  have := h.1; have := h.2
  constructor
  · rw [Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero]
    exact Subgroup.relIndex_inf_ne_zero (mt (Subgroup.relIndex_eq_zero_of_le_right inf_le_left)
      Subgroup.relIndex_ne_zero) (by rw [Subgroup.relIndex_eq_one.2 inf_le_right]; simp)
  · rw [Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero]
    exact Subgroup.relIndex_inf_ne_zero (mt (Subgroup.relIndex_eq_zero_of_le_right inf_le_left)
      Subgroup.relIndex_ne_zero) (by rw [Subgroup.relIndex_eq_one.2 inf_le_right]; simp)

/-- The block group of the stabilizer is the kernel of `chi`. -/
def kerIso : X.bgrp (stab (G X.E X.d X.h) S L) B Z ≃* (chi (grp X S L B Z)).ker where
  toFun g := ⟨⟨g.1.1, mem_bgrp_stab.1 g.2⟩, (mem_ker_chi _).2 ((mem_G X.h).1 g.1.2).2⟩
  invFun g := ⟨⟨g.1.1, (mem_G X.h).2
 ⟨(mem_grp.1 g.1.2).1, (mem_ker_chi _).1 g.2⟩⟩,
    mem_bgrp_stab.2 g.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem fpAnisoC (T : Theory) : FPAnisoC T := by
  rintro X hX ha S Γ ⟨L, hfg, hsp, hcomm⟩ B Z hB
  have : Eps X := ⟨eps_cases X hX⟩
  obtain ⟨hd, hD⟩ := deg_facts X hX
  obtain ⟨φ⟩ := splitC X hX
  have : Module.Finite X.E X.D := Module.finite_of_finrank_pos (by rw [hD]; positivity)
  refine fp_commens T (commens_bgrp hcomm) (T.fp_iso _ _ kerIso.symm ?_)
  exact T.fp_bar _ (combed_ker ha hd hD φ ⟨hfg, hsp⟩ fun W hW => orth_iff.1 (hB.2.1 W hW).2).barFilt

end

end ReductionTheory
