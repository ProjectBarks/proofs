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

public import QuaternionKernel.Centrality.Loc
public import QuaternionKernel.Inputs.Defs
public import QuaternionKernel.Group.Extra
public import QuaternionKernel.Detect.Adelic

/-!
# The substitute for Proposition 3.2

Near every element of the congruence kernel there is a global element `t` whose torus is
split on a given finite set of places, together with a global element `g` commuting with
`t` that approximates a fixed noncentral element of `G_v` outside `W`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

noncomputable section

namespace Centrality

open QuaternionKernel QuaternionKernel.Local QuaternionKernel.Group Filter Topology
open Classical

/-! ### The torus through an element of `SL₁` -/

section Torus

variable {R : Type} [Field R] {a b : R}

/-- The pure part `t - t⁻¹`. -/
def pure (t : SL1 a b) : Quat a b := t.val - star t.val

/-- The discriminant `tr(t)² - 4`. -/
def disc (t : SL1 a b) : R := t.tr ^ 2 - 4

theorem pure_mul_self (t : SL1 a b) : pure t * pure t = algebraMap R _ (disc t) := by
  have h := t.norm_eq
  rw [nrd] at h
  rw [QuaternionAlgebra.algebraMap_eq]
  ext <;> simp [pure, disc, SL1.tr, trd] <;> first | ring1 | linear_combination -4 * h

theorem two_smul_val (t : SL1 a b) : (2 : R) • t.val = algebraMap R _ t.tr + pure t := by
  rw [QuaternionAlgebra.algebraMap_eq]
  ext <;> simp [pure, SL1.tr, trd] <;> ring

theorem commute_pure {t : SL1 a b} {x : Quat a b} (h : Commute x t.val) :
    Commute x (pure t) := by
  have : pure t = (2 : R) • t.val - algebraMap R _ t.tr := by
    rw [two_smul_val, add_sub_cancel_left]
  rw [this]
  exact (h.smul_right _).sub_right (_root_.Algebra.commute_algebraMap_right _ _)

theorem commute_of_pure (h2 : (2 : R) ≠ 0) {t : SL1 a b} {x : Quat a b}
    (h : Commute x (pure t)) : Commute x t.val := by
  have h' : Commute x ((2 : R) • t.val) := by
    rw [two_smul_val]
    exact (_root_.Algebra.commute_algebraMap_right _ _).add_right h
  have := h'.smul_right (2 : R)⁻¹
  rwa [smul_smul, inv_mul_cancel₀ h2, one_smul] at this

theorem not_isSquare_disc (hA : Aniso a b) {t : SL1 a b} (hd : disc t ≠ 0) :
    ¬ IsSquare (disc t) := by
  rintro ⟨s, hs⟩
  have h := pure_mul_self t
  have hn : nrd (pure t) = -disc t := by
    have := t.norm_eq
    rw [nrd] at this
    simp [pure, disc, SL1.tr, trd, nrd]
    linear_combination 4 * this
  have h0 : pure t - algebraMap R _ s = 0 := hA _ (by
    rw [QuaternionAlgebra.algebraMap_eq]
    have : nrd (pure t - ⟨s, 0, 0, 0⟩) = nrd (pure t) + s * s := by
      simp [pure, nrd]; ring
    rw [this, hn, ← hs]; ring)
  rw [sub_eq_zero] at h0
  have hre : s = 0 := by
    have := congrArg QuaternionAlgebra.re h0
    simpa [pure] using this.symm
  exact hd (by rw [hs, hre, mul_zero])

end Torus

variable {Z : Setup}

theorem disc_toLoc (w : Place Z.k) (t : Z.G) :
    disc (Z.toLoc w t) = algebraMap Z.k (Kv w) (disc t) := by
  change (2 * algebraMap Z.k (Kv w) t.val.re) ^ 2 - 4 = algebraMap Z.k (Kv w) ((2 * t.val.re) ^ 2 - 4)
  simp [map_ofNat]

theorem pure_toLoc (w : Place Z.k) (t : Z.G) : pure (Z.toLoc w t) = Z.loc w (pure t) := by
  ext <;> simp [pure, Alg.toLoc, Alg.loc, SL1.map]

/-! ### Transport of the local input -/

/-- `g` is regular with split centralizer and commutes with some `b` with `b ^ N` near `α`. -/
def Spec (N n : ℕ) {w : Place Z.k} (α g : Z.Gv w) : Prop :=
  (∃ z : Kv w, z ≠ 0 ∧ z ^ 2 = disc g) ∧ ∃ b : Z.Gv w, Commute b g ∧ Z.InK w n (α⁻¹ * b ^ N)

/-- Arbitrarily deep open sets of elements satisfy `Spec`. -/
def Gen (N : ℕ) {w : Place Z.k} (α : Z.Gv w) : Prop :=
  ∀ D n : ℕ, ∃ γ, Z.InK w D γ ∧ ∃ l : ℕ, ∀ g, Z.InK w l (γ⁻¹ * g) → Spec N n α g

theorem mem_cong_model {w : Place Z.k} (M : MatModel Z w) {n : ℕ} {g : Z.Gv w} :
    M.e g ∈ cong (Kv w) n ↔ Z.InK w n g := M.mem_K n g

theorem exists_gen {N : ℕ} (hN : N ≠ 0) {w : Place Z.k} (M : MatModel Z w) :
    ∃ α, Z.InK w 0 α ∧ α * α ≠ 1 ∧ Gen N α := by
  obtain ⟨α, hK, hα, h⟩ := exists_local w hN
  refine ⟨M.e.symm α, (mem_cong_model M).1 (by simpa using hK), fun e => hα ?_, fun D n => ?_⟩
  · simpa using congrArg M.e e
  obtain ⟨γ, hγ, l, hl⟩ := h D n
  refine ⟨M.e.symm γ, (mem_cong_model M).1 (by simpa using hγ), l, fun g hg => ?_⟩
  obtain ⟨⟨z, hz, hz2⟩, b, hb, hb2⟩ := hl (M.e g) (by simpa using (mem_cong_model M).2 hg)
  refine ⟨⟨z, hz, by rw [hz2, dsc, trc_model]; rfl⟩, M.e.symm b, ?_,
    (mem_cong_model M).1 (by simpa using hb2)⟩
  apply M.e.injective
  rw [map_mul, map_mul, MulEquiv.apply_symm_apply]
  exact Subtype.ext hb.eq

theorem pow_congr {F : Type} [Field F] [LField F] {l : ℕ} {h y : G F} (hh : h ∈ K F)
    (hy : h⁻¹ * y ∈ cong F l) (m : ℕ) : (h ^ m)⁻¹ * y ^ m ∈ cong F l := by
  have hyK : y ∈ K F := by simpa using mul_mem hh (cong_le_K l hy)
  let H := (cong F l).subgroupOf (K F)
  have : (QuotientGroup.mk (⟨h, hh⟩ : K F) : K F ⧸ H) = QuotientGroup.mk ⟨y, hyK⟩ :=
    QuotientGroup.eq.2 hy
  have h2 := congrArg (· ^ m) this
  simp only [← QuotientGroup.mk_pow] at h2
  exact (QuotientGroup.eq.1 h2 : _)

/-- The local step: given a deep `t₀`, an open set of `y` with `Spec` for `t₀ y ^ m`. -/
theorem exists_step {N m : ℕ} (hm : m ≠ 0) {w : Place Z.k} (M : MatModel Z w) {α : Z.Gv w}
    (hα : Gen N α) (n : ℕ) : ∃ D : ℕ, ∀ t₀, Z.InK w D t₀ → ∃ h, Z.InK w 0 h ∧
      ∃ l : ℕ, ∀ y, Z.InK w l (h⁻¹ * y) → Spec N n α (t₀ * y ^ m) := by
  obtain ⟨m₀, a, hroot⟩ := exists_root_uniform (F := Kv w) hm
  obtain ⟨γ, hγ, l, hl⟩ := hα (m₀ + a) n
  refine ⟨m₀ + a, fun t₀ ht₀ => ?_⟩
  rw [← mem_cong_model M] at hγ ht₀
  obtain ⟨h, hh, hhm⟩ := hroot m₀ le_rfl _ (mul_mem (inv_mem ht₀) hγ)
  have hhK := cong_le_K _ hh
  refine ⟨M.e.symm h, (mem_cong_model M).1 (by simpa using hhK), l, fun y hy => hl _ ?_⟩
  rw [← mem_cong_model M] at hy ⊢
  simp only [map_mul, map_inv, map_pow, MulEquiv.apply_symm_apply] at hy ⊢
  have e : (M.e γ)⁻¹ * (M.e t₀ * M.e y ^ m) = (h ^ m)⁻¹ * M.e y ^ m := by rw [hhm]; group
  rw [e]
  exact pow_congr hhK hy m

/-! ### The global step -/

variable (X : Completion Z)

theorem exists_gamma_near {c : X.E} (hc : c ∈ X.C) {R : Subgroup X.E}
    (hR : IsOpen (R : Set X.E)) : ∃ t : Z.Gamma, c⁻¹ * X.ι t ∈ R := by
  have hcK : c ∈ ((Group.K0 X).comap X.θ : Set X.E) := by
    change X.θ c ∈ Group.K0 X
    rw [MonoidHom.mem_ker.1 hc]; exact one_mem _
  have ho : IsOpen {x : X.E | c⁻¹ * x ∈ R} := hR.preimage (continuous_const.mul continuous_id)
  obtain ⟨_, h1, t, ht, rfl⟩ := mem_closure_iff.1 (dense_gamma hcK) _ ho (by simp)
  exact ⟨⟨t, ht⟩, h1⟩

theorem exists_exponent {R : Subgroup X.E} (hR : IsOpen (R : Set X.E)) :
    ∃ m : ℕ, m ≠ 0 ∧ ∀ y ∈ Z.Gamma, X.ι (y ^ m) ∈ R := by
  have := finiteIndex_of_isOpen hR
  let H := (R.comap (X.ι.comp Z.Gamma.subtype)).normalCore
  refine ⟨H.index, Subgroup.FiniteIndex.index_ne_zero, fun y hy => ?_⟩
  have h : X.ι ((⟨y, hy⟩ ^ H.index : Z.Gamma) : Z.G) ∈ R :=
    (R.comap (X.ι.comp Z.Gamma.subtype)).normalCore_le (H.pow_index_mem ⟨y, hy⟩)
  rwa [Subgroup.coe_pow] at h

/-- The conclusion of `TorusApprox` for fixed `F`, `P0`, `V0`, `N`. -/
def TorusAt (Z : Setup) (F : Frob Z.k) (P0 V0 : Finset (Place Z.k)) (N : ℕ) : Prop :=
  ∀ (d : Z.k) (r : Z.D), ¬ IsSquare d → IsRoot Z.toAlg d r → (∀ v ∈ V0, LocSq v d) →
    ∀ (V : Finset (Place Z.k)) (n : ℕ) (t : ∀ v : Place Z.k, Z.Gv v),
      (∀ v ∈ V, (t v).val * Z.loc v r = Z.loc v r * (t v).val) →
      ∃ g : Z.G, g.val * r = r * g.val ∧
        (∀ v ∈ V, Z.InK v n ((t v ^ N)⁻¹ * Z.toLoc v g)) ∧
        ∀ v, v ∉ V → v ∉ F.places \ (P0 : Set (Place Z.k)) → Z.InK v 0 (Z.toLoc v g)

theorem inK_mul {w : Place Z.k} {n : ℕ} {g h : Z.Gv w} (hg : Z.InK w n g) (hh : Z.InK w n h) :
    Z.InK w n (g * h) := mem_Kloc.1 (mul_mem (mem_Kloc.2 hg) (mem_Kloc.2 hh))

/-- **Substitute for Proposition 3.2.** -/
theorem exists_pair (hO : OrderApi Z) (hS : StrongApprox Z) {F : Frob Z.k}
    {P0 V0 : Finset (Place Z.k)} {N : ℕ} (hN : N ≠ 0)
    (hV0 : ∀ v ∈ V0, v ∉ Z.S ∧ ¬ Z.Ram v) (hT : TorusAt Z F P0 V0 N)
    (W : Set (Place Z.k))
    (hW : ∀ w, w ∉ W → w ∉ V0 → w ∉ F.places \ (P0 : Set (Place Z.k)))
    (v : Z.Out) (hv : ¬ Z.Ram v.1) (hvW : v.1 ∉ W) :
    ∃ α : Z.Gv v.1, Z.InK v.1 0 α ∧ α * α ≠ 1 ∧
      ∀ c ∈ X.C, ∀ R : Subgroup X.E, IsOpen (R : Set X.E) → ∀ lev : Z.Lev,
        ∃ t g : Z.G, c⁻¹ * X.ι t ∈ R ∧ Commute t g ∧
          ∀ w : Z.Out, w.1 ∉ W →
            Z.InKl w.1 lev ((X.comp w (X.incl v α))⁻¹ * Z.toLoc w.1 g) := by
  let T : Finset Z.Out := insert v (V0.subtype (· ∉ Z.S))
  have hvT : v ∈ T := Finset.mem_insert_self _ _
  have hTr : ∀ w ∈ T, ¬ Z.Ram w.1 := fun w hw => by
    rcases Finset.mem_insert.1 hw with rfl | hw
    exacts [hv, (hV0 _ (Finset.mem_subtype.1 hw)).2]
  have hgen : ∀ w : Z.Out, ∃ α : Z.Gv w.1, w ∈ T → Z.InK w.1 0 α ∧ α * α ≠ 1 ∧ Gen N α := by
    intro w
    by_cases hw : w ∈ T
    · obtain ⟨α, h⟩ := exists_gen hN (hO.model _ (hTr w hw)).some
      exact ⟨α, fun _ => h⟩
    · exact ⟨1, fun h => absurd h hw⟩
  choose α hα using hgen
  refine ⟨α v, (hα v hvT).1, (hα v hvT).2.1, fun c hc R hR lev => ?_⟩
  let V : Finset Z.Out := T ∪ suppL lev
  let n : ℕ := V.sup fun w => expo w.1 lev.1
  have hn : ∀ w ∈ V, expo w.1 lev.1 ≤ n := fun w hw =>
    Finset.le_sup (f := fun w : Z.Out => expo w.1 lev.1) hw
  obtain ⟨m, hm, hmR⟩ := exists_exponent X hR
  have hstep : ∀ w : Z.Out, ∃ D : ℕ, w ∈ T → ∀ t₀, Z.InK w.1 D t₀ → ∃ h, Z.InK w.1 0 h ∧
      ∃ l : ℕ, ∀ y, Z.InK w.1 l (h⁻¹ * y) → Spec N n (α w) (t₀ * y ^ m) := by
    intro w
    by_cases hw : w ∈ T
    · obtain ⟨D, hD⟩ := exists_step hm (hO.model _ (hTr w hw)).some (hα w hw).2.2 n
      exact ⟨D, fun _ => hD⟩
    · exact ⟨0, fun h => absurd h hw⟩
  choose D hD using hstep
  obtain ⟨l1, hl1⟩ := exists_lev T D
  obtain ⟨t₀, ht₀⟩ := exists_gamma_near X hc (R := R ⊓ (Kl X l1).comap X.θ)
    (hR.inter (isOpen_Khat l1))
  have ht₀D : ∀ w ∈ T, Z.InK w.1 (D w) (Z.toLoc w.1 t₀) := fun w hw => by
    have h1 : X.θ (c⁻¹ * X.ι t₀) ∈ Kl X l1 := ht₀.2
    rw [map_mul, map_inv, MonoidHom.mem_ker.1 hc, inv_one, one_mul] at h1
    have h2 := mem_Kl.1 h1 w
    rw [X.θ_ι] at h2
    exact inK_mono (hl1 w hw) h2
  have hstep2 : ∀ w : Z.Out, ∃ (h : Z.Gv w.1) (l : ℕ), w ∈ T → Z.InK w.1 0 h ∧
      ∀ y, Z.InK w.1 l (h⁻¹ * y) → Spec N n (α w) (Z.toLoc w.1 t₀ * y ^ m) := by
    intro w
    by_cases hw : w ∈ T
    · obtain ⟨h, hh, l, hl⟩ := hD w hw _ (ht₀D w hw)
      exact ⟨h, l, fun _ => ⟨hh, hl⟩⟩
    · exact ⟨1, 0, fun h => absurd h hw⟩
  choose h l hl using hstep2
  obtain ⟨l2, hl2⟩ := exists_lev T l
  obtain ⟨y, hy1, hy2⟩ := hS T h l2
  have hyΓ : y ∈ Z.Gamma := (θ_ι_mem_K0 (X := X)).1 (mem_K0.2 fun w => by
    rw [X.θ_ι]
    by_cases hw : w ∈ T
    · simpa using inK_mul (hl w hw).1 (inK_mono (Nat.zero_le _) (hy1 w hw))
    · exact hy2 w hw)
  let t : Z.G := t₀ * y ^ m
  have ht : ∀ w ∈ T, Spec N n (α w) (Z.toLoc w.1 t) := fun w hw => by
    simp only [t, map_mul, map_pow]
    exact (hl w hw).2 _ (inK_mono (hl2 w hw) (hy1 w hw))
  have htR : c⁻¹ * X.ι t ∈ R := by
    simpa [t, mul_assoc] using mul_mem ht₀.1 (hmR y hyΓ)
  have hd : disc t ≠ 0 := by
    obtain ⟨⟨z, hz, hz2⟩, -⟩ := ht v hvT
    intro h0
    rw [disc_toLoc, h0, map_zero] at hz2
    exact pow_ne_zero 2 hz hz2
  have hsq : ∀ w ∈ V0, LocSq w (disc t) := fun w hw => by
    obtain ⟨⟨z, -, hz2⟩, -⟩ := ht ⟨w, (hV0 w hw).1⟩
      (Finset.mem_insert_of_mem (Finset.mem_subtype.2 hw))
    exact ⟨z, by rw [← disc_toLoc, ← hz2, sq]⟩
  obtain ⟨-, b, hb, hb2⟩ := ht v hvT
  let bb : ∀ w : Place Z.k, Z.Gv w := Function.update (fun _ => 1) v.1 b
  have hbb : bb v.1 = b := Function.update_self _ _ _
  have hbb' : ∀ w, w ≠ v.1 → bb w = 1 := fun w hw => Function.update_of_ne hw _ _
  obtain ⟨g, hg, hg1, hg2⟩ := hT (disc t) (pure t) (not_isSquare_disc Z.aniso hd)
    (pure_mul_self t) hsq (V.map (Function.Embedding.subtype _)) n bb fun w _ => by
      by_cases hw : w = v.1
      · subst hw
        rw [hbb, ← pure_toLoc]
        exact (commute_pure (hb.map (⟨⟨SL1.val, rfl⟩, fun _ _ => rfl⟩ : Z.Gv v.1 →* Z.Dv v.1))).eq
      · rw [hbb' w hw, SL1.val_one, one_mul, mul_one]
  refine ⟨t, g, htR, (Commute.symm (SL1.ext (commute_of_pure two_ne_zero hg).eq)), fun w hw => ?_⟩
  have hmemV : w.1 ∈ V.map (Function.Embedding.subtype _) ↔ w ∈ V :=
    Finset.mem_map' (Function.Embedding.subtype _)
  by_cases hwv : w = v
  · subst hwv
    rw [X.comp_incl]
    have h1 := hg1 w.1 (hmemV.2 (Finset.mem_union_left _ hvT))
    rw [hbb] at h1
    have := inK_mul hb2 h1
    rw [mul_assoc, mul_inv_cancel_left] at this
    exact inK_mono (hn w (Finset.mem_union_left _ hvT)) this
  rw [X.comp_incl_ne v w hwv, inv_one, one_mul]
  by_cases hwV : w ∈ V
  · have h1 := hg1 w.1 (hmemV.2 hwV)
    rw [hbb' _ fun e => hwv (Subtype.ext e), one_pow, inv_one, one_mul] at h1
    exact inK_mono (hn w hwV) h1
  · rw [inKl_of_notMem fun h => hwV (Finset.mem_union_right _ h)]
    exact hg2 w.1 (mt hmemV.1 hwV) (hW _ hw fun h => hwV (Finset.mem_union_left _
      (Finset.mem_insert_of_mem (Finset.mem_subtype.2 h))))

end Centrality

end
