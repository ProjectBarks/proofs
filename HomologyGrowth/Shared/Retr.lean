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

public import HomologyGrowth.CheapRebuilding.Perm
public import HomologyGrowth.ReductionTheory.Model
public import HomologyGrowth.Shared.Defs

@[expose] public section

/-!
# Finite type passes to retracts
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.openClassical false
set_option maxHeartbeats 400000

namespace Shared

noncomputable section
open Classical CheapRebuilding CheapRebuilding.Cx

variable {G H : Type} [Group G] [Group H]

theorem lcx_ex {α : Type} (A : Act G α) (a : α) (n : ℕ) : (lcx A).Ex n := fun r hr z hz hd => by
  obtain ⟨c, hc, e⟩ := acyc_univ a n r hr z
    (mem_chains.2 (Supp.mono hz fun _ h => ⟨trivial, h⟩)) hd
  exact ⟨c, (mem_chains.1 hc).mono fun _ h => h.2, e⟩

/-- A retract of a group of type `FP_∞` is of type `FP_∞`. -/
theorem fp_retract (i : H →* G) (r : G →* H) (hri : ∀ h, r (i h) = h) (hG : FP G) : FP H := by
  intro n
  induction n with
  | zero => exact ⟨_, res_zero⟩
  | succ m ih =>
    obtain ⟨C, hC⟩ := ih
    obtain ⟨X, hX⟩ := hG (m + 1)
    let A : Act H H := Act.of H H
    let U : Cx G := (lcx A).res r
    have hU : U.Good := (lcx_good A).res r
    obtain ⟨u, hu, ou⟩ := exists_cmp hX.good hU hX.free hX.aug (lcx_aug A) (lcx_ex A 1 (m + 1))
    obtain ⟨p, hp, fin, hw, ow⟩ := exists_fin_sub hU (lcx_aug A) hX.fin hu ou
    have hW := hp.good hU
    have aW := hp.aug (lcx_aug A)
    have finW : (hp.cx.res i).Fin' := by
      have : Finite hp.cx.A.Orb := fin
      refine Act.finite_orb _ (fun o => hp.cx.A.out o) fun b => ?_
      have e := hp.cx.A.sm_tr b
      refine ⟨hp.cx.A.orb b, r (hp.cx.A.tr b), Subtype.ext ?_⟩
      change List.map (A.sm (r (i (r (hp.cx.A.tr b))))) _ = _
      rw [hri]; exact congrArg Subtype.val e
    obtain ⟨f, hf, of⟩ := exists_cmp hC.good (hX.good.res i) hC.free hC.aug hX.aug (n := m)
      fun k hk => hX.ex k (by omega)
    obtain ⟨W, q, S⟩ := exists_repl' (hW.res i) aW finW (m + 1) fun b hb _ => by
      refine FP.congr (K := ⊥) (Eq.symm (eq_bot_iff.2 fun h hh => ?_)) fp_bot
      obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil b.1 fun e =>
        hb (by change b.1.length = 0; rw [e]; rfl)
      have := (mem_lcx_stab A b.1 (r (i h))).1 (congrArg Subtype.val hh) a ha
      rw [hri] at this
      simpa [A, Act.of] using this
    exact res_succ' hC (hW.res i) aW finW (hX.good.res i) hX.aug hf of
      (i := hp.prj ∘ₗ u) ⟨fun h => hw.eqv (i h), hw.sh, fun c hc => hw.comm c (hc.mono (by omega))⟩
      ow (fun z hz hd => by
        obtain ⟨c, hc, e⟩ := hX.ex m (by omega) z hz hd
        exact ⟨_, hw.sh.hm hc, (hw.comm_hm hc le_rfl).trans (congrArg _ e)⟩) S

/-- A group of type `FP_∞` is finitely generated. -/
theorem fp_fg (hG : FP G) : Group.FG G := by
  obtain ⟨X, hX⟩ := hG 2
  have : Finite X.A.Orb := hX.fin
  have := Fintype.ofFinite X.A.Orb
  have htr : ∀ (g : G) b, X.deg b ≠ 0 → X.A.tr (X.A.sm g b) = g * X.A.tr b := fun g b hb => by
    have e : X.A.sm ((g * X.A.tr b)⁻¹ * X.A.tr (X.A.sm g b)) (X.A.out (X.A.orb b)) =
        X.A.out (X.A.orb b) := by
      have := X.A.sm_tr (X.A.sm g b)
      rw [Act.orb_sm] at this
      rw [X.A.mul, this]
      have e2 : X.A.sm (g * X.A.tr b) (X.A.out (X.A.orb b)) = X.A.sm g b := by rw [X.A.mul, X.A.sm_tr]
      rw [← e2, Act.sm_inv']
    exact (inv_mul_eq_one.1 (hX.free _ (by rwa [hX.good.deg_out]) _ e)).symm
  obtain ⟨z, hz, tz⟩ := hX.aug.exists0 1
  obtain ⟨c, hc, rfl⟩ : ∃ c, X.Hm 1 c ∧ X.d c = z := hX.ex 0 (by omega) z hz (hX.good.cx.hm0 hz)
  let S : Finset G := c.support.image X.A.tr ∪
    Finset.univ.biUnion fun o => (X.d (bs (X.A.out o))).support.image X.A.tr
  let K := Subgroup.closure (S : Set G)
  let ψ : G → Ch X.B →ₗ[ℤ] ℤ := fun a => lin fun b => if a⁻¹ * X.A.tr b ∈ K then tot (X.d (bs b)) else 0
  have hψ : ∀ a (c : Ch X.B) (g : G), Supp (fun b => g⁻¹ * X.A.tr b ∈ K) c →
      ψ a c = if a⁻¹ * g ∈ K then tot (X.d c) else 0 := fun a c g h => by
    have : ∀ b, g⁻¹ * X.A.tr b ∈ K → (a⁻¹ * X.A.tr b ∈ K ↔ a⁻¹ * g ∈ K) := fun b hb => by
      rw [show a⁻¹ * X.A.tr b = a⁻¹ * g * (g⁻¹ * X.A.tr b) by group]; exact K.mul_mem_cancel_right hb
    split_ifs with ha
    · exact h.congr (ψ a) (tot ∘ₗ X.d) fun b hb => by simp [ψ, (this b hb).2 ha]
    · exact (h.congr (ψ a) 0 fun b hb => by simp [ψ, mt (this b hb).1 ha])
  have hL : ∀ a g (c : Ch X.B), X.Hm 1 c → ψ a (X.A.L g c) = ψ (g⁻¹ * a) c := fun a g c h =>
    h.congr (ψ a ∘ₗ X.A.L g) (ψ (g⁻¹ * a)) fun b hb => by
      rw [LinearMap.comp_apply, Act.L_single]
      simp only [ψ, lin_single, one_smul, htr g b (by omega), hX.good.eqv.bs, mul_inv_rev,
        inv_inv, mul_assoc]
      rw [Act.L, tot_push]
  have hd : ∀ a (w : Ch X.B), X.Hm 2 w → ψ a (X.d w) = 0 := fun a w h =>
    h.congr (ψ a ∘ₗ X.d) 0 fun b hb => by
      obtain ⟨o, g, rfl⟩ := exists_sm_out b
      have ho : X.deg (X.A.out o) = 2 := (hX.good.inv g _).symm.trans hb
      rw [LinearMap.comp_apply, hX.good.eqv.bs,
        hL a g _ (hX.good.cx.hm ((hm_bs X.deg _).cast ho)), hψ _ _ 1 fun v hv => ?_]
      · simp [hX.good.cx.sq]
      · simp only [inv_one, one_mul]
        exact Subgroup.subset_closure (Finset.mem_coe.2 (Finset.mem_union_right _
          (Finset.mem_biUnion.2 ⟨o, Finset.mem_univ _,
            Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.2 hv)⟩)))
  have hcK : ∀ a, ψ a c = if a⁻¹ ∈ K then 1 else 0 := fun a => by
    rw [hψ a c 1 fun v hv => ?_, tz, mul_one]
    simp only [inv_one, one_mul]
    exact Subgroup.subset_closure (Finset.mem_coe.2 (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.2 hv))))
  refine Group.fg_iff.2 ⟨S, eq_top_iff.2 fun g _ => ?_, S.finite_toSet⟩
  obtain ⟨w, hw, e⟩ := hX.ex 1 (by omega) (X.A.L g c - c) ((hX.good.hm_L g hc).sub hc)
    (by rw [map_sub, hX.good.eqv, hX.aug.fix0 hX.good hz g, sub_self])
  have := hd 1 w hw
  rw [e, map_sub, hL 1 g c hc, hcK, hcK, sub_eq_zero] at this
  by_contra hg
  have hg' : g ∉ K := hg
  simp [hg'] at this

/-- The kernel of a character inherits `FP_∞` when a central subgroup `C` meets it trivially
and its image is cotorsion. -/
theorem fp_ker {A : Type} [CommGroup A] (hG : FP G) (χ : G →* A) (C : Subgroup G)
    (hC : ∀ c ∈ C, ∀ g, c * g = g * c) (hinj : ∀ c ∈ C, χ c = 1 → c = 1)
    (hpow : ∀ g, ∃ n ≠ 0, χ g ^ n ∈ C.map χ) : FP χ.ker := by
  have := fp_fg hG
  have := ReductionTheory.finiteIndex_comap_of_pow χ (C.map χ) hpow
  let M := (C.map χ).comap χ
  have hM : FP M := hG.sub M
  have hle : χ.ker ≤ M := fun k hk => by
    change χ k ∈ C.map χ; rw [MonoidHom.mem_ker.1 hk]; exact one_mem _
  have uniq : ∀ c ∈ C, ∀ c' ∈ C, χ c = χ c' → c = c' := fun c hc c' hc' e =>
    inv_mul_eq_one.1 (hinj _ (mul_mem (inv_mem hc) hc') (by simp [e]))
  have hex : ∀ g : M, ∃ c ∈ C, χ c = χ g := fun g => g.2
  choose s hsC hs using hex
  have hmem : ∀ g : M, (g : G) * (s g)⁻¹ ∈ χ.ker := fun g => by simp [hs]
  let r : M →* χ.ker :=
    { toFun := fun g => ⟨_, hmem g⟩
      map_one' := Subtype.ext (by
        change (1 : G) * (s 1)⁻¹ = 1
        rw [hinj _ (hsC 1) (by rw [hs]; simp)]; simp)
      map_mul' := fun g h => Subtype.ext (by
        change (g : G) * h * (s (g * h))⁻¹ = g * (s g)⁻¹ * (h * (s h)⁻¹)
        rw [uniq _ (hsC (g * h)) _ (mul_mem (hsC g) (hsC h)) (by simp [hs]), mul_inv_rev,
          hC _ (inv_mem (hsC h)) (s g)⁻¹]
        simp only [mul_assoc]
        rw [
          ← mul_assoc (s g)⁻¹, hC _ (inv_mem (hsC g)) h, mul_assoc]) }
  refine fp_retract (Subgroup.inclusion hle) r (fun k => Subtype.ext ?_) hM
  change (k : G) * (s _)⁻¹ = k
  rw [hinj _ (hsC _) (by rw [hs]; exact k.2)]; simp

theorem stab_eq_stabL {α : Type} [MulAction G α] (l : List α) :
    (lcx (Act.of G α)).A.stab l = stabL G l := by
  ext g
  rw [mem_lcx_stab]
  simp [stabL, Subgroup.mem_iInf, MulAction.mem_stabilizer_iff]
  rfl

/-- `RetrC` for the concrete notion of finite type. -/
theorem retrC (T : Theory) (hT : ∀ (Γ : Type) [Group Γ], T.FP Γ ↔ FP Γ) : RetrC T where
  retract Γ Δ _ _ i r h hG := (hT Δ).2 (fp_retract i r h ((hT Γ).1 hG))
  fg Γ _ h := fp_fg ((hT Γ).1 h)
  filt Γ α _ _ C mono nil face inv fin hst kill := (hT Γ).2 <|
    fp_lfilt (Act.of Γ α) C mono (fun i => ⟨mono (Nat.zero_le i) nil, face i, inv i⟩) fin
      (fun i l hl hne => FP.congr (stab_eq_stabL l).symm ((hT _).1 (hst i l hl hne))) kill

end

end Shared
