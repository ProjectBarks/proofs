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
public import HomologyGrowth.CheapRebuilding.Bound

@[expose] public section

/-!
# Evaluation on finite `G`-sets and cheapness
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
variable {B C I J K' Ω : Type} {G : Type} [Group G]

/-! ### Evaluation of free based complexes on a `G`-set -/

/-- Evaluate a chain at the point `ω`. -/
def ev (A : Act G Ω) (ω : Ω) : Mp (G × I) (Ω × I) := push fun x => (A.sm x.1⁻¹ ω, x.2)

theorem ev_bs (A : Act G Ω) (ω : Ω) (g : G) (i : I) :
    ev A ω (bs (g, i)) = bs (A.sm g⁻¹ ω, i) := push_single ..

theorem ev_L (A : Act G Ω) (ω : Ω) (g : G) (c : Ch (G × I)) :
    ev A ω ((Act.free G I).L g c) = ev A (A.sm g⁻¹ ω) c := by
  unfold ev Act.L; rw [push_push]
  exact congrArg (fun F => push F c) (funext fun x => by simp [Act.free, A.mul])

/-- The evaluated map. -/
def evM (A : Act G Ω) (f : Mp (G × I) (G × J)) : Mp (Ω × I) (Ω × J) :=
  lin fun x => ev A x.1 (f (bs (1, x.2)))

theorem evM_bs (A : Act G Ω) (f : Mp (G × I) (G × J)) (ω : Ω) (i : I) :
    evM A f (bs (ω, i)) = ev A ω (f (bs (1, i))) := by simp [evM]

theorem evM_ev (A : Act G Ω) {f : Mp (G × I) (G × J)} (hf : Eqv (Act.free G I) (Act.free G J) f)
    (ω : Ω) (c : Ch (G × I)) : evM A f (ev A ω c) = ev A ω (f c) :=
  mp_apply_ext (f := evM A f ∘ₗ ev A ω) (g := ev A ω ∘ₗ f) (fun ⟨g, i⟩ => by
    have e : bs (g, i) = (Act.free G I).L g (bs (1, i)) := by simp [Act.free]
    simp only [LinearMap.comp_apply]
    rw [e, hf, ev_L, ev_L, ev_bs, evM_bs, inv_one, A.one]) c

theorem evM_ext {f f' : Mp (Ω × I) C} (A : Act G Ω)
    (h : ∀ ω i, f (ev A ω (bs (1, i))) = f' (ev A ω (bs (1, i)))) (c : Ch (Ω × I)) :
    f c = f' c := mp_apply_ext (fun ⟨ω, i⟩ => by simpa [ev_bs, A.one] using h ω i) c

theorem nrm_push_le (e : B → C) (c : Ch B) : nrm (push e c) ≤ nrm c := by
  simpa using (bd_push e).le c

theorem exists_bd_evM [Finite I] (f : Mp (G × I) (G × J)) :
    ∃ M, ∀ {Ω : Type} (A : Act G Ω), Bd M (evM A f) := by
  have := Fintype.ofFinite I
  refine ⟨Finset.univ.sup fun i => nrm (f (bs (1, i))), fun A ⟨ω, i⟩ => ?_⟩
  rw [evM_bs]
  exact (nrm_push_le _ _).trans (Finset.le_sup (f := fun i => nrm (f (bs (1, i))))
    (Finset.mem_univ i))

/-- Degree function on `X × I`. -/
abbrev dg (deg : I → ℕ) {X : Type} : X × I → ℕ := fun x => deg x.2

theorem gr_evM (A : Act G Ω) {deg : I → ℕ} {deg' : J → ℕ} {R : ℕ → ℕ → Prop}
    {f : Mp (G × I) (G × J)} (hf : Gr (dg deg) (dg deg') R f) : Gr (dg deg) (dg deg') R (evM A f) :=
  fun ⟨ω, i⟩ => by rw [evM_bs]; exact supp_push _ (hf (1, i)) fun _ h => h

theorem cmap_evM (A : Act G Ω) {deg : I → ℕ} {deg' : J → ℕ} {d : Mp (G × I) (G × I)}
    {d' : Mp (G × J) (G × J)} {f : Mp (G × I) (G × J)} {k : ℕ}
    (ed : Eqv (Act.free G I) (Act.free G I) d) (ed' : Eqv (Act.free G J) (Act.free G J) d')
    (ef : Eqv (Act.free G I) (Act.free G J) f) (hf : CMap (dg deg) d (dg deg') d' k f) :
    CMap (dg deg) (evM A d) (dg deg') (evM A d') k (evM A f) :=
  ⟨gr_evM A hf.filt, fun c hc => hc.congr (evM A d' ∘ₗ evM A f) (evM A f ∘ₗ evM A d)
    fun ⟨ω, i⟩ hi => by
      simp only [LinearMap.comp_apply]
      rw [evM_bs, evM_bs, evM_ev A ed', evM_ev A ef, hf.comm _ (low_bs (deg := dg deg) hi)]⟩

/-! ### The cost function -/

/-- The `⟨γ⟩`-orbit of `ω` has fewer than `T` elements. -/
def Short (A : Act G Ω) (γ : G) (T : ℕ) (ω : Ω) : Prop := ∃ k, 0 < k ∧ k < T ∧ A.sm (γ ^ k) ω = ω

/-- The cost `β_W(Ω, T)`. -/
def beta [Fintype Ω] (W : Finset G) (A : Act G Ω) (T : ℕ) : ℝ :=
  (Fintype.card Ω : ℝ) / T + ∑ γ ∈ W, ((Finset.univ.filter (Short A γ T)).card : ℝ)

theorem beta_nonneg [Fintype Ω] (W : Finset G) (A : Act G Ω) (T : ℕ) : 0 ≤ beta W A T := by
  unfold beta; positivity

theorem beta_mono [Fintype Ω] {W W' : Finset G} (h : W ⊆ W') (A : Act G Ω) (T : ℕ) :
    beta W A T ≤ beta W' A T := by
  unfold beta
  gcongr

/-! ### Cheapness -/

/-- `f` grows at most polynomially. -/
def PolyB (f : ℕ → ℕ) : Prop := ∃ e : ℕ, ∀ T, 1 ≤ T → f T ≤ (T + 1) ^ e

namespace PolyB
theorem pow (e : ℕ) : PolyB fun T => (T + 1) ^ e := ⟨e, fun _ _ => le_rfl⟩
theorem mono {f g : ℕ → ℕ} (hg : PolyB g) (h : ∀ T, f T ≤ g T) : PolyB f :=
  hg.imp fun _ hg T hT => (h T).trans (hg T hT)
theorem const (c : ℕ) : PolyB fun _ => c :=
  ⟨c, fun T hT => (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (by omega) _)⟩
theorem id : PolyB fun T => T := ⟨1, fun T _ => by simp⟩
theorem add {f g : ℕ → ℕ} (hf : PolyB f) (hg : PolyB g) : PolyB fun T => f T + g T := by
  obtain ⟨a, ha⟩ := hf; obtain ⟨b, hb⟩ := hg
  refine ⟨a + b + 1, fun T hT => ?_⟩
  have h1 : f T ≤ (T + 1) ^ (a + b) := (ha T hT).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h2 : g T ≤ (T + 1) ^ (a + b) := (hb T hT).trans (Nat.pow_le_pow_right (by omega) (by omega))
  rw [pow_succ]
  exact (add_le_add h1 h2).trans (by rw [← mul_two]; exact Nat.mul_le_mul_left _ (by omega))
theorem mul {f g : ℕ → ℕ} (hf : PolyB f) (hg : PolyB g) : PolyB fun T => f T * g T := by
  obtain ⟨a, ha⟩ := hf; obtain ⟨b, hb⟩ := hg
  exact ⟨a + b, fun T hT => by rw [pow_add]; exact Nat.mul_le_mul (ha T hT) (hb T hT)⟩
theorem sum {L : Type} (s : Finset L) {f : L → ℕ → ℕ} (h : ∀ l, PolyB (f l)) :
    PolyB fun T => ∑ l ∈ s, f l T := by
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | insert l s hl ih => simpa [Finset.sum_insert hl] using (h l).add ih
end PolyB

/-- The free based complex `(deg, d)` is cheap below degree `K`: it is dominated by a group of
rank `O(β_W(Ω, T))` with norms polynomial in `T`. -/
def CheapF (deg : I → ℕ) (d : Mp (G × I) (G × I)) (K : ℕ) : Prop :=
  ∃ W : Finset G, (∀ γ ∈ W, ¬ IsOfFinOrder γ) ∧ ∃ κ : ℝ, 0 ≤ κ ∧ ∃ e : ℕ, ∀ T : ℕ, 1 ≤ T →
    ∀ (Ω : Type) [Fintype Ω] (A : Act G Ω),
      Dom (dg deg) (evM A d) K (κ * beta W A T) ((T + 1) ^ e)

theorem CheapF.intro {deg : I → ℕ} {d : Mp (G × I) (G × I)} {K : ℕ} (W : Finset G)
    (hW : ∀ γ ∈ W, ¬ IsOfFinOrder γ) (κ : ℝ) (hκ : 0 ≤ κ) (M : ℕ → ℕ) (hM : PolyB M)
    (h : ∀ T : ℕ, 1 ≤ T → ∀ (Ω : Type) [Fintype Ω] (A : Act G Ω),
      Dom (dg deg) (evM A d) K (κ * beta W A T) (M T)) : CheapF deg d K := by
  obtain ⟨e, he⟩ := hM
  exact ⟨W, hW, κ, hκ, e, fun T hT Ω _ A => (h T hT Ω A).mono le_rfl (he T hT)⟩

/-- A free based complex over `G`. -/
structure FC (G I : Type) [Group G] (deg : I → ℕ) (d : Mp (G × I) (G × I)) : Prop where
  eqv : Eqv (Act.free G I) (Act.free G I) d
  cx : IsCx (dg deg) d

theorem FC.ev {deg : I → ℕ} {d : Mp (G × I) (G × I)} (h : FC G I deg d) (A : Act G Ω) :
    IsCx (dg deg) (evM A d) :=
  ⟨gr_evM A h.cx.sh, evM_ext (f := evM A d ∘ₗ evM A d) (f' := 0) A fun ω i => by
    simp only [LinearMap.comp_apply, evM_ev A h.eqv, h.cx.sq, map_zero, LinearMap.zero_apply]⟩

theorem FC.filt {deg : I → ℕ} {d : Mp (G × I) (G × I)} (h : FC G I deg d) (A : Act G Ω) :
    Filt (dg deg) (dg deg) 0 0 (evM A d) := (h.ev A).sh.filt.mono (by omega)

/-- Transfer of cheapness along a homotopy retraction. -/
theorem CheapF.transfer [Finite I] [Finite J] {deg : I → ℕ} {d : Mp (G × I) (G × I)}
    {deg' : J → ℕ} {d' : Mp (G × J) (G × J)} (hI : FC G I deg d) (hJ : FC G J deg' d') {K : ℕ}
    {f : Mp (G × I) (G × J)} {g : Mp (G × J) (G × I)} {h : Mp (G × I) (G × I)}
    (ef : Eqv (Act.free G I) (Act.free G J) f) (eg : Eqv (Act.free G J) (Act.free G I) g)
    (eh : Eqv (Act.free G I) (Act.free G I) h)
    (hf : CMap (dg deg) d (dg deg') d' K f) (hg : CMap (dg deg') d' (dg deg) d (K + 1) g)
    (hh : ∀ c, Low (dg deg) K c → d (h c) + h (d c) = c - g (f c))
    (hl : Filt (dg deg) (dg deg) 1 0 h) (H : CheapF deg' d' K) : CheapF deg d K := by
  obtain ⟨W, hW, κ, hκ, e, H⟩ := H
  obtain ⟨a, ha⟩ := exists_bd_evM f
  obtain ⟨b, hb⟩ := exists_bd_evM g
  obtain ⟨c, hc⟩ := exists_bd_evM h
  have pc := PolyB.const (a + b + c)
  have he := PolyB.pow e
  refine CheapF.intro W hW κ hκ _ ((((pc.add (pc.mul (he.mul pc))).add (he.mul pc)).add
    (pc.mul he)).add he) fun T hT Ω _ A => ?_
  have hM := H T hT
  refine Dom.transfer (N := a + b + c) (cmap_evM A hI.eqv hJ.eqv ef hf)
    (cmap_evM A hJ.eqv hI.eqv eg hg) (fun x hx => ?_) (gr_evM A hl)
    (fun x _ => (ha A x).trans (by omega)) (fun x _ => (hb A x).trans (by omega))
    (fun x _ => (hc A x).trans (by omega)) (hM Ω A)
  exact hx.congr (evM A d ∘ₗ evM A h + evM A h ∘ₗ evM A d)
    (LinearMap.id - evM A g ∘ₗ evM A f) fun ⟨ω, i⟩ hi => by
      have := congrArg (ev A ω) (hh _ (low_bs (deg := dg deg) (b := (1, i)) hi))
      simp only [map_add, map_sub, ev_bs, inv_one, A.one] at this
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.id_apply, evM_bs, evM_ev A hI.eqv, evM_ev A eh, evM_ev A eg, this]

/-- Transport along an equivariant isomorphism of bases. -/
theorem CheapF.iso [Finite I] [Finite J] {deg : I → ℕ} {d : Mp (G × I) (G × I)}
    {deg' : J → ℕ} {d' : Mp (G × J) (G × J)} (hI : FC G I deg d) (hJ : FC G J deg' d') {K : ℕ}
    (f : Mp (G × I) (G × J)) (g : Mp (G × J) (G × I))
    (ef : Eqv (Act.free G I) (Act.free G J) f) (eg : Eqv (Act.free G J) (Act.free G I) g)
    (hf : CMap (dg deg) d (dg deg') d' K f) (hg : CMap (dg deg') d' (dg deg) d (K + 1) g)
    (hgf : ∀ c, g (f c) = c) (H : CheapF deg' d' K) : CheapF deg d K :=
  H.transfer hI hJ (h := 0) ef eg eqv_zero hf hg (fun c _ => by simp [hgf]) Filt.zero

/-- Complexes with nothing below `K` are cheap. -/
theorem cheapF_empty (deg : I → ℕ) (d : Mp (G × I) (G × I)) {K : ℕ} (h : ∀ i, K ≤ deg i) :
    CheapF deg d K := CheapF.intro ∅ (by simp) 0 le_rfl (fun _ => 0) (.const 0) fun _ _ Ω _ A =>
  Dom.intro (E := Empty)
    { dE := 0, u := 0, v := 0, h := 0
      hu := fun _ _ => by simp
      hv := fun _ => by simp
      low := fun _ => Supp.zero
      hh := fun c hc => by simp [Supp.eq_zero hc fun x hx => absurd (h x.2) (by
        change ¬ K ≤ deg x.2; change deg x.2 < K at hx; omega)]
      hl := Filt.zero } (by simp) Bd.zero (fun _ _ => by simp) Bd.zero fun _ _ => by simp

/-! ### Direct sums over a decomposition -/

/-- Domination of a finite direct sum. -/
theorem Dom.dec {L : Type} [Fintype L] {E : L → Type} (D : Dec B L E) {deg : B → ℕ}
    {d : Mp B B} {dg' : ∀ l, E l → ℕ} {d' : ∀ l, Mp (E l) (E l)}
    (hdeg : ∀ l e, deg (D.emb l e) = dg' l e) (hd : ∀ l c, d (D.ι l c) = D.ι l (d' l c))
    (hcx : ∀ l, Filt (dg' l) (dg' l) 0 0 (d' l)) {K : ℕ} {R : L → ℝ} {M : L → ℕ}
    (H : ∀ l, Dom (dg' l) (d' l) K (R l) (M l)) :
    Dom deg d K (∑ l, R l) (∑ l, M l) := by
  choose F iF r hR b1 b2 b3 b4 using fun l => (H l).glob (hcx l)
  let D' : Dec (Σ l, F l) L F := ⟨Sigma.mk, Sigma.fst, fun _ _ => rfl,
    fun _ => sigma_mk_injective, fun _ => ⟨_, rfl⟩⟩
  have tot' : ∀ {B : Type} {E : L → Type} (D : Dec B L E) (c : Ch B),
      ∑ l, D.ι l (D.π l c) = c := fun D c => by
    rw [← Finset.sum_subset (Finset.subset_univ (c.support.image D.key)), D.total]
    intro l _ hl
    rw [D.ι_π]
    refine (Supp.and (supp_pr _ _) (q := (· ∈ c.support)) (Supp.restrict (q := (· ∈ c.support)) fun b hb => Finsupp.mem_support_iff.2 hb)).eq_zero ?_
    rintro b ⟨rfl, hb⟩; exact hl (Finset.mem_image_of_mem _ hb)
  let mk : ∀ {B C : Type} {E E' : L → Type}, Dec B L E → Dec C L E' →
      (∀ l, Mp (E l) (E' l)) → Mp B C := fun D D' f => ∑ l, D'.ι l ∘ₗ f l ∘ₗ D.π l
  have mk_apply : ∀ {B C : Type} {E E' : L → Type} (D : Dec B L E) (D' : Dec C L E')
      (f : ∀ l, Mp (E l) (E' l)) (c : Ch B), mk D D' f c = ∑ l, D'.ι l (f l (D.π l c)) :=
    fun D D' f c => by simp [mk]
  have mk_π : ∀ {B C : Type} {E E' : L → Type} (D : Dec B L E) (D' : Dec C L E')
      (f : ∀ l, Mp (E l) (E' l)) (c : Ch B) (l : L), D'.π l (mk D D' f c) = f l (D.π l c) :=
    fun D D' f c l => by
      rw [mk_apply, map_sum, Finset.sum_eq_single l (fun l' _ hl => D'.π_ι_ne hl _) (by simp),
        D'.π_ι]
  have ext' : ∀ {B : Type} {E : L → Type} (D : Dec B L E) {c c' : Ch B},
      (∀ l, D.π l c = D.π l c') → c = c' := fun D c c' h => by
    rw [← tot' D c, ← tot' D c']; simp only [h]
  have lowπ : ∀ l {c}, Low deg K c → Low (dg' l) K (D.π l c) := fun l c hc =>
    (supp_pull (D.inj l) hc).mono fun e h => hdeg l e ▸ h
  have lowι : ∀ l {c}, Low (dg' l) K c → Low deg K (D.ι l c) := fun l c hc =>
    supp_push _ hc fun e h => (hdeg l e).symm ▸ h
  have bπ : ∀ {B : Type} {E : L → Type} (D : Dec B L E) l, Bd 1 (D.π l) := fun D l c => by
    by_cases h : ∃ b, D.emb l b = c
    · obtain ⟨b, rfl⟩ := h; rw [Dec.π, pull_bs (D.inj l)]; simp
    · rw [Dec.π, pull_out h]; simp
  have bmk : ∀ {B C : Type} {E E' : L → Type} (D : Dec B L E) (D' : Dec C L E')
      (f : ∀ l, Mp (E l) (E' l)), (∀ l, Bd (M l) (f l)) → Bd (∑ l, M l) (mk D D' f) :=
    fun D D' f hf b => by
      rw [mk_apply]
      refine (nrm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
      simpa [Dec.ι] using (bd_push (D'.emb l)).comp ((hf l).comp (bπ D l)) b
  refine Dom.intro (E := Σ l, F l)
    { dE := mk D' D' fun l => (r l).dE
      u := mk D D' fun l => (r l).u
      v := mk D' D fun l => (r l).v
      h := mk D D fun l => (r l).h
      hu := fun c hc => ext' D' fun l => by
        rw [mk_π, mk_π, mk_π, D.π_comm d' hd, (r l).hu _ (lowπ l hc)]
      hv := fun c => ext' D fun l => by rw [D.π_comm d' hd, mk_π, mk_π, mk_π, (r l).hv]
      low := fun c => by rw [mk_apply]; exact Supp.sum _ _ fun l _ => lowι l ((r l).low _)
      hh := fun c hc => ext' D fun l => by
        rw [map_add, map_sub, D.π_comm d' hd, mk_π, mk_π, mk_π, mk_π, D.π_comm d' hd,
          (r l).hh _ (lowπ l hc)]
      hl := fun b => by
        rw [mk_apply]
        refine Supp.sum _ _ fun l _ => supp_push _ ?_ fun e h => (hdeg l e).symm ▸ h
        refine Supp.map (p := fun e => dg' l e = deg b) ?_ _ fun e h => h ▸ (r l).hl e
        exact (supp_pull (D.inj l) (Supp.single (p := (· = b)) rfl 1)).mono
          fun e h => by rw [← h, hdeg] }
    (by rw [Fintype.card_sigma, Nat.cast_sum]; exact Finset.sum_le_sum fun l _ => hR l)
    (bmk _ _ _ b1) (fun b _ => bmk _ _ _ b2 b) (bmk _ _ _ b3) fun b _ => bmk _ _ _ b4 b

end
end CheapRebuilding
