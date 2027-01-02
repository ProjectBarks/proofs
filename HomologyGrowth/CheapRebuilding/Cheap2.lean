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

public import HomologyGrowth.CheapRebuilding.Cheap

@[expose] public section

/-!
# Cheapness of cones and common choices of parameters
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.openClassical false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option maxHeartbeats 400000

namespace CheapRebuilding

noncomputable section
open Classical Finsupp
variable {B C I J Ω : Type} {G : Type} [Group G]

/-- The splitting of `X × (I ⊕ J)`. -/
def splP (X I J : Type) : Spl (X × I) (X × J) (X × (I ⊕ J)) := ⟨(Equiv.prodSumDistrib X I J).symm⟩

theorem splP_l {X : Type} (x : X) (i : I) : (splP X I J).l (x, i) = (x, .inl i) := rfl
theorem splP_r {X : Type} (x : X) (j : J) : (splP X I J).r (x, j) = (x, .inr j) := rfl

theorem ev_inl (A : Act G Ω) (ω : Ω) (c : Ch (G × I)) :
    ev A ω ((splP G I J).inl c) = (splP Ω I J).inl (ev A ω c) := by
  unfold ev Spl.inl; rw [push_push, push_push]; rfl
theorem ev_inr (A : Act G Ω) (ω : Ω) (c : Ch (G × J)) :
    ev A ω ((splP G I J).inr c) = (splP Ω I J).inr (ev A ω c) := by
  unfold ev Spl.inr; rw [push_push, push_push]; rfl

theorem L_inl (g : G) (c : Ch (G × I)) :
    (Act.free G (I ⊕ J)).L g ((splP G I J).inl c) = (splP G I J).inl ((Act.free G I).L g c) := by
  unfold Act.L Spl.inl; rw [push_push, push_push]; rfl
theorem L_inr (g : G) (c : Ch (G × J)) :
    (Act.free G (I ⊕ J)).L g ((splP G I J).inr c) = (splP G I J).inr ((Act.free G J).L g c) := by
  unfold Act.L Spl.inr; rw [push_push, push_push]; rfl

theorem fst_L (g : G) (c : Ch (G × (I ⊕ J))) :
    (splP G I J).fst ((Act.free G _).L g c) = (Act.free G I).L g ((splP G I J).fst c) := by
  conv_lhs => rw [← (splP G I J).total c]
  rw [map_add, L_inl, L_inr]; simp
theorem snd_L (g : G) (c : Ch (G × (I ⊕ J))) :
    (splP G I J).snd ((Act.free G _).L g c) = (Act.free G J).L g ((splP G I J).snd c) := by
  conv_lhs => rw [← (splP G I J).total c]
  rw [map_add, L_inl, L_inr]; simp

theorem evM_cone (A : Act G Ω) (d : Mp (G × I) (G × I)) (d' : Mp (G × J) (G × J))
    (f : Mp (G × I) (G × J)) :
    evM A ((splP G I J).cone d d' f) = (splP Ω I J).cone (evM A d) (evM A d') (evM A f) :=
  mp_ext fun ⟨ω, x⟩ => by
    rw [evM_bs]
    rcases x with i | j
    · rw [← splP_l, ← splP_l, ← (splP G I J).total ((splP G I J).cone d d' f _),
        ← (splP Ω I J).total ((splP Ω I J).cone _ _ _ _)]
      simp [ev_inl, ev_inr, evM_bs]
    · rw [← splP_r, ← splP_r, ← (splP G I J).total ((splP G I J).cone d d' f _),
        ← (splP Ω I J).total ((splP Ω I J).cone _ _ _ _)]
      simp [ev_inl, ev_inr, evM_bs]

/-- Degree function of the cone. -/
def cdeg (deg : I → ℕ) (deg' : J → ℕ) : I ⊕ J → ℕ := Sum.elim (fun i => deg i + 1) deg'

theorem cdeg_eq {X : Type} (deg : I → ℕ) (deg' : J → ℕ) :
    (dg (cdeg deg deg') : X × (I ⊕ J) → ℕ) =
      (splP X I J).deg (fun b => dg deg b + 1) (dg deg') := by
  funext ⟨x, i⟩; cases i <;> rfl

theorem fc_cone {deg : I → ℕ} {d : Mp (G × I) (G × I)} {deg' : J → ℕ}
    {d' : Mp (G × J) (G × J)} (hI : FC G I deg d) (hJ : FC G J deg' d')
    {f : Mp (G × I) (G × J)} (ef : Eqv (Act.free G I) (Act.free G J) f)
    (sf : Sh (dg deg) (dg deg') 0 0 f) (hf : ∀ c, d' (f c) = f (d c)) :
    FC G (I ⊕ J) (cdeg deg deg') ((splP G I J).cone d d' f) := by
  refine ⟨fun g c => (splP G I J).ext (by simp [fst_L, hI.eqv g])
    (by simp [fst_L, snd_L, hJ.eqv g, ef g]), fun ⟨g, x⟩ => ?_,
    fun c => (splP G I J).ext (by simp [hI.cx.sq]) (by simp [hf, hJ.cx.sq])⟩
  rw [cdeg_eq]
  refine (splP G I J).supp_iff.2 ?_
  rcases x with i | j
  · rw [← splP_l]; simp only [Spl.fst_cone, Spl.snd_cone, Spl.fst_l, Spl.snd_l, Spl.deg_l,
      Spl.deg_r, map_zero, add_zero]
    exact ⟨((hI.cx.sh (g, i)).mono fun _ h => by omega).neg, (sf (g, i)).mono fun _ h => by omega⟩
  · rw [← splP_r]; simp only [Spl.fst_cone, Spl.snd_cone, Spl.fst_r, Spl.snd_r, Spl.deg_l,
      Spl.deg_r, map_zero, neg_zero, zero_add]
    exact ⟨Supp.zero, hJ.cx.sh (g, j)⟩

theorem CheapF.cone [Finite I] {deg : I → ℕ} {d : Mp (G × I) (G × I)} {deg' : J → ℕ}
    {d' : Mp (G × J) (G × J)} (hI : FC G I deg d) (hJ : FC G J deg' d')
    {f : Mp (G × I) (G × J)} (ef : Eqv (Act.free G I) (Act.free G J) f)
    (sf : Sh (dg deg) (dg deg') 0 0 f) (hf : ∀ c, d' (f c) = f (d c)) {K : ℕ}
    (H : CheapF deg d (K - 1)) (H' : CheapF deg' d' K) :
    CheapF (cdeg deg deg') ((splP G I J).cone d d' f) K := by
  obtain ⟨W, hW, κ, hκ, e, H⟩ := H
  obtain ⟨W', hW', κ', hκ', e', H'⟩ := H'
  obtain ⟨N, hN⟩ := exists_bd_evM f
  have p := PolyB.pow e
  have p' := PolyB.pow e'
  have q := (PolyB.const N).mul p
  refine CheapF.intro (W ∪ W') (fun γ h => (Finset.mem_union.1 h).elim (hW γ) (hW' γ)) (κ + κ')
    (by positivity) _ (((((p.add p).add p').add p').add (p'.mul (q.add (.const 1)))).add
      (p'.mul q)) fun T hT Ω _ A => ?_
  have hM := H T hT
  have hM' := H' T hT
  rw [evM_cone, cdeg_eq]
  refine (Dom.cone _ (hI.filt A) (hJ.filt A)
    (cmap_evM A hI.eqv hJ.eqv ef ⟨sf.filt, fun c _ => hf c⟩) (hN A) (hM Ω A) (hM' Ω A)).mono ?_
    le_rfl
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (beta_mono Finset.subset_union_left A T) hκ)
    (mul_le_mul_of_nonneg_left (beta_mono Finset.subset_union_right A T) hκ')

/-- Shifting degrees up by `s`. -/
theorem Dom.shift {deg : B → ℕ} {d : Mp B B} {K : ℕ} {R : ℝ} {M : ℕ} (s : ℕ)
    (H : Dom deg d K R M) : Dom (fun b => deg b + s) d (K + s) R M := by
  obtain ⟨E, _, r, hR, b1, b2, b3, b4⟩ := H
  have e : ∀ c, Low (fun b => deg b + s) (K + s) c ↔ Low deg K c := fun c =>
    ⟨fun h b hb => by have : deg b + s < K + s := h b hb; change deg b < K; omega,
     fun h b hb => by have : deg b < K := h b hb; change deg b + s < K + s; omega⟩
  exact Dom.intro { r with
    hu := fun c hc => r.hu c ((e c).1 hc)
    low := fun c => (e _).2 (r.low c)
    hh := fun c hc => r.hh c ((e c).1 hc)
    hl := fun b c hc => by have := r.hl b c hc; change deg c + s + 0 ≤ deg b + s + 1; omega } hR b1
    (fun b hb => b2 b (by omega)) b3 fun b hb => b4 b (by omega)

/-- A common choice of `W`, `κ`, `M` for finitely many cheap complexes. -/
theorem cheap_common {L : Type} [Fintype L] (P : L → Finset G → ℝ → ℕ → ℕ → Prop)
    (mono : ∀ l W W' κ κ' T M M', W ⊆ W' → κ ≤ κ' → M ≤ M' → P l W κ T M → P l W' κ' T M')
    (h : ∀ l, ∃ W : Finset G, (∀ γ ∈ W, ¬ IsOfFinOrder γ) ∧ ∃ κ : ℝ, 0 ≤ κ ∧
      ∀ T : ℕ, 1 ≤ T → ∃ M, P l W κ T M) :
    ∃ W : Finset G, (∀ γ ∈ W, ¬ IsOfFinOrder γ) ∧ ∃ κ : ℝ, 0 ≤ κ ∧
      ∀ T : ℕ, 1 ≤ T → ∃ M, ∀ l, P l W κ T M := by
  choose W hW κ hκ H using h
  refine ⟨Finset.univ.biUnion W, fun γ hγ => ?_, ∑ l, κ l,
    Finset.sum_nonneg fun l _ => hκ l, fun T hT => ?_⟩
  · obtain ⟨l, -, hl⟩ := Finset.mem_biUnion.1 hγ; exact hW l γ hl
  · choose M hM using fun l => H l T hT
    exact ⟨∑ l, M l, fun l => mono l _ _ _ _ T _ _ (Finset.subset_biUnion_of_mem W
      (Finset.mem_univ l)) (Finset.single_le_sum (fun l _ => hκ l) (Finset.mem_univ l))
      (Finset.single_le_sum (f := M) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)) (hM l)⟩

/-- The cost of a restricted action. -/
theorem beta_res {H : Type} [Group H] [Fintype Ω] (φ : H →* G) (hφ : Function.Injective φ)
    (W : Finset H) (A : Act G Ω) (T : ℕ) : beta W (A.res φ) T = beta (W.image φ) A T := by
  unfold beta
  rw [Finset.sum_image fun _ _ _ _ e => hφ e]
  congr 1
  refine Finset.sum_congr rfl fun γ _ => ?_
  have : Short (A.res φ) γ T = Short A (φ γ) T := by
    funext ω; simp [Short, Act.res]
  rw [this]

namespace Cx
variable {X Y P : Cx G}

/-- Cheapness of the cone of a map out of a presented complex. -/
theorem cheap_cone [Finite I] (hP : P.Good) (hY : Y.Good) (fY : Y.Free) (nY : Y.Fin')
    {deg : I → ℕ} {d : Mp (G × I) (G × I)} (hI : FC G I deg d) (e : G × I → P.B)
    (inj : Function.Injective e) (ee : ∀ g x, e ((Act.free G I).sm g x) = P.A.sm g (e x))
    (hdeg : ∀ x, P.deg (e x) = deg x.2) (surj : Function.Surjective e)
    (hd : ∀ c, push e (d c) = P.d (push e c))
    {f : Mp P.B Y.B} (hf : ∀ c, Y.d (f c) = f (P.d c)) (ef : Eqv P.A Y.A f)
    (sf : Sh P.deg Y.deg 0 0 f) (fP : ∀ b g, P.A.sm g b = b → g = 1) (nP : P.Fin') {K : ℕ}
    (H : CheapF deg d (K - 1)) (H' : Y.Cheap K) : (cone P Y f).Cheap K := by
  have : Finite Y.A.Orb := nY
  have e1 : Eqv (Act.free G I) P.A (push e) := eqv_push e ee
  have s1 : Sh (dg deg) P.deg 0 0 (push e) := sh_push _ fun x => by rw [hdeg]
  let F : Mp (G × I) (G × Y.Pos) := Y.co ∘ₗ f ∘ₗ push e
  have eF : Eqv (Act.free G I) (Act.free G Y.Pos) F := (co_eqv hY fY).comp (ef.comp e1)
  have sF : Sh (dg deg) (dg Pos.deg) 0 0 F := (sh_co hY fY).comp (sf.comp s1)
  have cF : ∀ c, Y.dF (F c) = F (d c) := fun c => by
    simp only [F, LinearMap.comp_apply]
    rw [dF_eq hY fY, hd, ← hf]
    generalize f (push e c) = y
    refine mp_apply_ext (f := Y.co ∘ₗ Y.d ∘ₗ Y.unco ∘ₗ Y.co) (g := Y.co ∘ₗ Y.d) (fun b => ?_) y
    simp only [LinearMap.comp_apply]
    by_cases hb : Y.deg b = 0
    · have h0 := (hm_bs Y.deg b).cast hb
      rw [co_zero hY h0, hY.cx.hm0 h0]; simp
    · rw [unco_co hY (Supp.single (p := fun b => Y.deg b ≠ 0) hb 1)]
  let E : G × (I ⊕ Y.Pos) → P.B ⊕ Y.B := fun x =>
    Sum.elim (fun i => .inl (e (x.1, i))) (fun o => .inr (Pos.cell (x.1, o))) x.2
  have El : ∀ c, push E ((splP G I Y.Pos).inl c) = push Sum.inl (push e c) := fun c => by
    unfold Spl.inl; rw [push_push, push_push]; rfl
  have Er : ∀ c, push E ((splP G I Y.Pos).inr c) = push Sum.inr (Y.unco c) := fun c => by
    unfold Spl.inr unco; rw [push_push, push_push]; rfl
  have good := cone_good hP hY ef sf hf
  refine Cheap.of_pres good (cone_free fP fY) (sum_fin nP nY) (fc_cone hI (fc hY fY) eF sF cF) E
    ?_ ?_ ?_ ?_ ?_ ?_ (CheapF.cone hI (fc hY fY) eF sF cF H H')
  · rintro ⟨g, i | i⟩ ⟨g', j | j⟩ h
    · have := inj (Sum.inl.inj h); simp_all
    · cases h
    · cases h
    · have := Pos.cell_inj fY (Sum.inr.inj h); simp_all
  · rintro g ⟨g', i | i⟩
    · exact congrArg Sum.inl (ee g (g', i))
    · exact congrArg Sum.inr (Pos.cell_sm g (g', i))
  · rintro ⟨g, i | i⟩
    · exact congrArg (· + 1) (hdeg (g, i))
    · exact Pos.cell_deg hY (g, i)
  · rintro (i | i)
    · exact Nat.succ_ne_zero _
    · exact i.2
  · rintro (b | b) hb
    · obtain ⟨⟨g, i⟩, rfl⟩ := surj b; exact ⟨(g, .inl i), rfl⟩
    · obtain ⟨⟨g, i⟩, rfl⟩ := Pos.exists_cell hY hb; exact ⟨(g, .inr i), rfl⟩
  · rintro ⟨g, x⟩
    have hE : push E (bs (g, x)) = bs (E (g, x)) := push_single ..
    rw [← hE]
    generalize bs ((g, x) : G × (I ⊕ Y.Pos)) = c
    have rhs : push E c = mk2 (push e ((splP G I Y.Pos).fst c))
        (Y.unco ((splP G I Y.Pos).snd c)) := by
      rw [mk2, ← El, ← Er, ← map_add, Spl.total]
    have uc : ∀ y, (cone P Y f).co (push Sum.inr (Y.unco (Y.co y))) =
        (cone P Y f).co (push Sum.inr y) :=
      mp_apply_ext (f := (cone P Y f).co ∘ₗ push Sum.inr ∘ₗ Y.unco ∘ₗ Y.co)
        (g := (cone P Y f).co ∘ₗ push Sum.inr) fun b => by
          simp only [LinearMap.comp_apply]
          by_cases hb : Y.deg b = 0
          · rw [co_zero hY ((hm_bs Y.deg b).cast hb),
              co_zero good (c := push Sum.inr (bs b)) (by
                rw [push_single]; exact (hm_bs (cone P Y f).deg (.inr b)).cast hb)]
            simp
          · rw [unco_co hY (Supp.single (p := fun b => Y.deg b ≠ 0) hb 1)]
    rw [rhs, ← (splP G I Y.Pos).total ((splP G I Y.Pos).cone d Y.dF F c), map_add, El, Er]
    change _ = (cone P Y f).co ((cone P Y f).d (mk2 _ _))
    rw [← sum_total ((cone P Y f).d (mk2 _ _)), fst_cone', snd_cone', fst_mk2, snd_mk2]
    simp only [Spl.fst_cone, Spl.snd_cone, map_add, map_neg, hd, F, LinearMap.comp_apply,
      dF_eq hY fY, uc]

end Cx

end
end CheapRebuilding
