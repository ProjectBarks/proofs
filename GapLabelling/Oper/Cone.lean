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

public import GapLabelling.Oper.Amp

@[expose] public section

section
/-!
# The index of a complex compared through a mapping cone

`Cplx3 Φ` is a bounded three-term complex `s₀ → s₁ → s₂` of subspaces in `Φ.Mult`, and
`ChainMap3 C K` is a chain map `f : C → K`. The mapping cone of `f` is
`C₀ → K₀ ⊕ C₁ → K₁ ⊕ C₂ → K₂ → 0` with differential `(k, c) ↦ (d k + f c, -e c)`.

If the three spaces of `C` are trace class and the cone is algebraically exact
(`ChainMap3.ConeExact`) or has a bounded contracting homotopy in `Mult`, the folded
operator `(d₀, d₁*) : K₀ ⊕ K₂ → K₁` is Fredholm with index `tr C₀ - tr C₁ + tr C₂`.

* `ChainMap3.ind_of_coneExact`: for orthogonal `K₀`, `K₂`, about `d₀ + d₁* : K₀ + K₂ → K₁`
  inside `E`.
* `ChainMap3.ind_fold`: for arbitrary `K₀`, `K₁`, `K₂`, about `K.fold : K.even → K.odd` on
  separate copies of `E` in `Φ.amp ConeIdx`.
* `ind_of_homotopy`, `ind_fold_of_homotopy`: from a contracting homotopy given by blocks
  (`ChainMap3.ConeHomotopy`); `ind_of_contraction`, `ind_fold_of_contraction`: from a
  contracting homotopy of the total differential `coneDiff`.
* `Cplx2.ind_of_exact`: the underlying statement for two-periodic complexes.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace GapLabelling.Oper

open MeasureTheory Filter Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal ComplexConjugate

noncomputable section

namespace Frame

variable {n : ℕ} {X : Type} [MeasurableSpace X] {μ : Measure X} {ι E : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {Φ : Frame n μ ι E}
  [TopologicalSpace X] [AddAction (Lattice n) X]

variable [IsFiniteMeasure μ] [OpensMeasurableSpace X] [CompactSpace X] [Invariant n μ]
  [ContinuousVAdd (Lattice n) X]

/-! ### Exact differentials -/

/-- `d` is algebraically exact on `P`: every vector of `P` killed by `d` lies in the range
of `d`. -/
def ExactOn (P d : E →L[ℂ] E) : Prop := ∀ x, P x = x → d x = 0 → ∃ y, d y = x

theorem Mor.apply_src {p q D : E →L[ℂ] E} (h : Φ.Mor p q D) (x : E) : D (p x) = D x := by
  rw [← mul_ap, h.right]

theorem Mor.apply_tgt {p q D : E →L[ℂ] E} (h : Φ.Mor p q D) (x : E) : q (D x) = D x := by
  rw [← mul_ap, h.left]

theorem Sub.norm_apply_le {p : E →L[ℂ] E} (h : Φ.Sub p) (x : E) : ‖p x‖ ≤ ‖x‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by
    rw [norm_sq_split h.proj x]; linarith [sq_nonneg ‖(1 - p) x‖])

theorem Sub.orth_apply {p q : E →L[ℂ] E} (h : p * q = 0) (x : E) : p (q x) = 0 := by
  rw [← mul_ap, h]; rfl

/-- A contracting homotopy gives exactness. -/
theorem exactOn_of_contraction {P d H : E →L[ℂ] E} (h : d * H + H * d = P) : ExactOn P d :=
  fun x hx hd => ⟨H x, by
    have : d (H x) + H (d x) = P x := congrArg (fun T : E →L[ℂ] E => T x) h
    rwa [hd, map_zero, add_zero, hx] at this⟩

/-- Bounded preimages for an exact differential. -/
theorem Mor.exists_preimage_le {P d : E →L[ℂ] E} (hd : Φ.Mor P P d) (dd : d * d = 0)
    (hex : ExactOn P d) : ∃ C > 0, ∀ x, P x = x → d x = 0 → ∃ y, d y = x ∧ ‖y‖ ≤ C * ‖x‖ := by
  have hdd : ∀ y, d (d y) = 0 := Sub.orth_apply dd
  let T : E →L[ℂ] E := d + (1 - P)
  have hT : ∀ y, T y = d y + (y - P y) := fun _ => rfl
  have hK : ∀ y, T y ∈ LinearMap.ker (d : E →ₗ[ℂ] E) := fun y => by
    rw [LinearMap.mem_ker]
    change d (T y) = 0
    rw [hT, map_add, hdd, map_sub, hd.apply_src, sub_self, add_zero]
  have : CompleteSpace (LinearMap.ker (d : E →ₗ[ℂ] E)) := d.isClosed_ker.completeSpace_coe
  obtain ⟨C, hC, H⟩ := (T.codRestrict _ hK).exists_preimage_norm_le fun x => by
    have hx : d x = 0 := x.2
    obtain ⟨y, hy⟩ := hex (P x) (proj_apply_apply hd.src.proj _) (by rw [hd.apply_src, hx])
    refine ⟨P y + (x - P x), Subtype.ext ?_⟩
    change T _ = x
    rw [hT, map_add, map_sub, hd.apply_src, hd.apply_src, hy, hx, map_add, map_sub,
      proj_apply_apply hd.src.proj, proj_apply_apply hd.src.proj]
    abel
  refine ⟨C, hC, fun x hx hdx => ?_⟩
  obtain ⟨y, hy, hn⟩ := H ⟨x, hdx⟩
  have hy' : T y = x := congrArg Subtype.val hy
  refine ⟨P y, ?_, (hd.src.norm_apply_le y).trans hn⟩
  rw [hd.apply_src, ← hx, ← hy', hT, map_add, map_sub, hd.apply_tgt,
    proj_apply_apply hd.src.proj, sub_self, add_zero]

theorem le_of_inner_star {d : E →L[ℂ] E} {C : ℝ} (hC : 0 ≤ C) {x z : E} (hz : d z = x)
    (hn : ‖z‖ ≤ C * ‖x‖) : ‖x‖ ≤ C * ‖(star d) x‖ := by
  have h1 : ‖x‖ ^ 2 ≤ ‖(star d) x‖ * (C * ‖x‖) := by
    have e : ⟪x, x⟫_ℂ = ⟪(star d) x, z⟫_ℂ := by rw [inner_star_left, hz]
    rw [← re_inner_self, e]
    exact (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left hn (norm_nonneg _)))
  rcases (norm_nonneg x).eq_or_lt with h | h
  · rw [← h]; positivity
  · nlinarith

/-- The Laplacian of an exact differential is coercive. -/
theorem Mor.lap_coercive {P d : E →L[ℂ] E} (hd : Φ.Mor P P d) (dd : d * d = 0)
    (hex : ExactOn P d) :
    ∃ c > 0, ∀ x, c * ‖P x‖ ^ 2 ≤ ‖d x‖ ^ 2 + ‖(star d) x‖ ^ 2 := by
  obtain ⟨C, hC, H⟩ := hd.exists_preimage_le dd hex
  have hdd : ∀ y, d (d y) = 0 := Sub.orth_apply dd
  set M : ℝ := C + C * C * ‖star d‖ + C with hM
  have hM0 : 0 < M := by positivity
  refine ⟨1 / (2 * M ^ 2), by positivity, fun x => ?_⟩
  obtain ⟨y, hy, hny⟩ := H (d x) (hd.apply_tgt x) (hdd x)
  have hy' : d (P y) = d x := by rw [hd.apply_src, hy]
  have hny' : ‖P y‖ ≤ C * ‖d x‖ := (hd.src.norm_apply_le y).trans hny
  obtain ⟨z, hz, hnz⟩ := H (P x - P y)
    (by rw [map_sub, proj_apply_apply hd.src.proj, proj_apply_apply hd.src.proj])
    (by rw [map_sub, hd.apply_src, hy', sub_self])
  have h1 := le_of_inner_star hC.le hz hnz
  rw [map_sub, hd.adj.apply_src] at h1
  have h2 : ‖(star d) x - (star d) (P y)‖ ≤ ‖(star d) x‖ + ‖star d‖ * (C * ‖d x‖) :=
    (norm_sub_le _ _).trans (add_le_add le_rfl (((star d).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hny' (norm_nonneg _))))
  have h3 : ‖P x‖ ≤ ‖P y‖ + ‖P x - P y‖ := by
    simpa using norm_add_le (P y) (P x - P y)
  have h4 : ‖P x‖ ≤ M * (‖d x‖ + ‖(star d) x‖) := by
    have h5 := mul_le_mul_of_nonneg_left h2 hC.le
    have h6 : 0 ≤ C * C * ‖star d‖ * ‖(star d) x‖ := by positivity
    rw [hM]
    nlinarith [norm_nonneg (d x), norm_nonneg ((star d) x)]
  have h7 : ‖P x‖ ^ 2 ≤ (M * (‖d x‖ + ‖(star d) x‖)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h4 2
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sq_nonneg M) (sq_nonneg (‖d x‖ - ‖(star d) x‖))]

/-- An operator between subspaces that is bounded below together with its adjoint is
invertible. -/
theorem Mor.exists_inv_of_lower {p q F : E →L[ℂ] E} (hF : Φ.Mor p q F) {c : ℝ} (hc : 0 < c)
    (h0 : ∀ x, c * ‖p x‖ ^ 2 ≤ ‖F x‖ ^ 2) (h1 : ∀ x, c * ‖q x‖ ^ 2 ≤ ‖(star F) x‖ ^ 2) :
    ∃ U, Φ.Inv p q F U := by
  obtain ⟨W, hW⟩ := (hF.adj.mul hF).exists_inv_of_coercive hc fun x => by
    rw [inner_star_mul, re_inner_self]; exact h0 x
  obtain ⟨Z, hZ⟩ := (hF.mul hF.adj).exists_inv_of_coercive hc fun x => by
    have := inner_star_mul (star F) (star F) x
    rw [star_star] at this
    rw [this, re_inner_self]; exact h1 x
  refine ⟨W * star F, hF, hW.bwd.mul hF.adj, by rw [mul_assoc, hW.left_inv], ?_⟩
  have e : F * (W * star F) * (F * star F * Z) = F * (W * (star F * F)) * star F * Z := by
    simp only [mul_assoc]
  rw [hW.left_inv, hF.right, hZ.right_inv] at e
  have m := hF.mul (hW.bwd.mul hF.adj)
  rwa [m.right] at e

/-! ### Two-periodic complexes -/

variable (Φ) in
/-- A two-periodic complex: `a : p → q`, `b : q → p` with `p`, `q` orthogonal. -/
structure Cplx2 (p q a b : E →L[ℂ] E) : Prop where
  fwd : Φ.Mor p q a
  bwd : Φ.Mor q p b
  orth : p * q = 0
  ab : a * b = 0
  ba : b * a = 0

namespace Cplx2

variable {p q a b : E →L[ℂ] E}

theorem orth' (h : Φ.Cplx2 p q a b) : q * p = 0 := h.fwd.src.orth_symm h.fwd.tgt h.orth

theorem symm (h : Φ.Cplx2 p q a b) : Φ.Cplx2 q p b a := ⟨h.bwd, h.fwd, h.orth', h.ba, h.ab⟩

theorem total (h : Φ.Cplx2 p q a b) : Φ.Mor (p + q) (p + q) (a + b) := by
  have := h.fwd.osum h.bwd h.orth h.orth'
  rwa [add_comm q p] at this

theorem total_sq (h : Φ.Cplx2 p q a b) : (a + b) * (a + b) = 0 := by
  rw [add_mul, mul_add, mul_add, h.ab, h.ba, h.fwd.orth h.fwd h.orth,
    h.bwd.orth h.bwd h.orth']
  simp

/-- The folded operator `a + b* : p → q`. -/
theorem fold (h : Φ.Cplx2 p q a b) : Φ.Mor p q (a + star b) := h.fwd.add h.bwd.adj

theorem fold_symm (a b : E →L[ℂ] E) : b + star a = star (a + star b) := by
  rw [star_add, star_star, add_comm]

theorem norm_fold_sq (h : Φ.Cplx2 p q a b) (x : E) :
    ‖(a + star b) x‖ ^ 2 = ‖(a + b) (p x)‖ ^ 2 + ‖(star (a + b)) (p x)‖ ^ 2 := by
  have e1 : b (p x) = 0 := by rw [← h.bwd.right, mul_ap, Sub.orth_apply h.orth', map_zero]
  have e2 : (star a) (p x) = 0 := by
    rw [← h.fwd.adj.right, mul_ap, Sub.orth_apply h.orth', map_zero]
  have e3 : ⟪a x, (star b) x⟫_ℂ = 0 := by
    rw [inner_star_right, ← mul_ap, h.ba]; exact inner_zero_left _
  rw [star_add, add_apply, add_apply, add_apply, h.fwd.apply_src, h.bwd.adj.apply_src, e1, e2,
    add_zero, zero_add]
  have e4 : ⟪(star b) x, a x⟫_ℂ = 0 := by rw [← inner_conj_symm, e3, map_zero]
  rw [← re_inner_self (a x + (star b) x), ← re_inner_self (a x), ← re_inner_self ((star b) x),
    inner_add_left, inner_add_right, inner_add_right, e3, e4, add_zero, zero_add,
    Complex.add_re]

/-- The folded operator of an exact two-periodic complex is invertible. -/
theorem exists_inv (h : Φ.Cplx2 p q a b) (hex : ExactOn (p + q) (a + b)) :
    ∃ U, Φ.Inv p q (a + star b) U := by
  obtain ⟨c, hc, H⟩ := h.total.lap_coercive h.total_sq hex
  refine h.fold.exists_inv_of_lower hc (fun x => ?_) fun x => ?_
  · have := H (p x)
    rwa [add_apply, proj_apply_apply h.fwd.src.proj, Sub.orth_apply h.orth', add_zero,
      ← h.norm_fold_sq] at this
  · have := H (q x)
    rw [add_apply, proj_apply_apply h.fwd.tgt.proj, Sub.orth_apply h.orth, zero_add,
      add_comm a b, ← h.symm.norm_fold_sq, fold_symm] at this
    exact this

end Cplx2


/-- Removing trace class summands `p₂`, `q₂` from the source and the target of a Fredholm
operator `D : p₁ → q₁`. -/
theorem Fredholm.drop_tc {p₁ p₂ q₁ q₂ D : E →L[ℂ] E} (hD : Φ.Mor p₁ q₁ D) (hp₂ : Φ.Sub p₂)
    (hq₂ : Φ.Sub q₂) (hp : p₁ * p₂ = 0) (hq : q₁ * q₂ = 0) (tp : p₂ ∈ Φ.TC) (tq : q₂ ∈ Φ.TC)
    (h : Φ.Fredholm (p₁ + p₂) (q₁ + q₂) D) :
    Φ.Fredholm p₁ q₁ D ∧ Φ.ind p₁ q₁ D = Φ.ind (p₁ + p₂) (q₁ + q₂) D - Φ.tr p₂ + Φ.tr q₂ := by
  obtain ⟨Q, G⟩ := h.exists_good
  have e0 : p₁ * (p₁ + p₂ - Q * D) * p₁ = p₁ - p₁ * Q * q₁ * D := by
    rw [mul_sub, sub_mul, mul_add, hD.src.idem, hp, add_zero, hD.src.idem, mul_assoc _ q₁,
      hD.left]
    simp only [mul_assoc, hD.right]
  have e1 : q₁ - D * (p₁ * Q * q₁) = q₁ * (q₁ + q₂ - D * Q) * q₁ := by
    rw [mul_sub, sub_mul, mul_add, hD.tgt.idem, hq, add_zero, hD.tgt.idem]
    simp only [mul_assoc, hD.left', hD.right']
  have G' : Φ.GoodPar p₁ q₁ D (p₁ * Q * q₁) := ⟨hD, .mk' hD.tgt hD.src G.bwd.mem,
    e0 ▸ TC.rmul (TC.lmul hD.src.mem G.src) hD.src.mem,
    e1 ▸ TC.rmul (TC.lmul hD.tgt.mem G.tgt) hD.tgt.mem⟩
  have m0 : Φ.Mor p₂ q₂ 0 := .zero hp₂ hq₂
  have := G'.fredholm.ind_osum (fredholm_of_tc m0 tp tq) hp hq
  rw [add_zero, ind_of_tc m0 tp tq] at this
  exact ⟨G'.fredholm, by rw [this]; ring⟩

/-- If an exact two-periodic complex differs by trace class operators from a two-periodic
complex on summands `p₁`, `q₁` with trace class complements `p₂`, `q₂`, the folded operator
of the latter is Fredholm with index `tr q₂ - tr p₂`. -/
theorem Cplx2.ind_of_exact {p₁ p₂ q₁ q₂ a b a₁ b₁ : E →L[ℂ] E}
    (h : Φ.Cplx2 (p₁ + p₂) (q₁ + q₂) a b) (h₁ : Φ.Cplx2 p₁ q₁ a₁ b₁) (hp₂ : Φ.Sub p₂)
    (hq₂ : Φ.Sub q₂) (hp : p₁ * p₂ = 0) (hq : q₁ * q₂ = 0) (tp : p₂ ∈ Φ.TC) (tq : q₂ ∈ Φ.TC)
    (ta : a - a₁ ∈ Φ.TC) (tb : b - b₁ ∈ Φ.TC) (hex : ExactOn (p₁ + p₂ + (q₁ + q₂)) (a + b)) :
    Φ.Fredholm p₁ q₁ (a₁ + star b₁) ∧ Φ.ind p₁ q₁ (a₁ + star b₁) = Φ.tr q₂ - Φ.tr p₂ := by
  obtain ⟨U, hU⟩ := h.exists_inv hex
  have m : Φ.Mor (p₁ + p₂) (q₁ + q₂) (a₁ + star b₁) := by
    simpa using h₁.fold.osum (Mor.zero hp₂ hq₂) hp hq
  obtain ⟨f, i⟩ := hU.fredholm.of_sub_mem m (by
    have e : a₁ + star b₁ - (a + star b) = -(a - a₁ + star (b - b₁)) := by
      rw [star_sub]; abel
    rw [e]; exact neg_mem (add_mem ta (TC.adj tb)))
  obtain ⟨f', i'⟩ := f.drop_tc h₁.fold hp₂ hq₂ hp hq tp tq
  exact ⟨f', by rw [i', i, hU.ind_eq_zero]; ring⟩

/-! ### Entries of operators on an amplification -/

section Ent

variable {κ : Type} [Fintype κ]

theorem ent_mul_slot (i j k : κ) (M : HSum κ E →L[ℂ] HSum κ E) (T : E →L[ℂ] E) :
    ent i k (M * slot j k T) = ent i j M * T := by
  ext1 x; simp [ent_apply, slot_apply]

theorem diagOp_incl (f : κ → E →L[ℂ] E) (j : κ) (x : E) :
    diagOp f (incl j x) = incl j (f j x) := hsum_ext fun k => by
  by_cases hk : k = j
  · subst hk; simp
  · simp [incl_apply_ne hk]

theorem ent_diagOp_mul (i j : κ) (f : κ → E →L[ℂ] E) (M : HSum κ E →L[ℂ] HSum κ E) :
    ent i j (diagOp f * M) = f i * ent i j M := by ext1 x; simp [ent_apply]

theorem ent_mul_diagOp (i j : κ) (f : κ → E →L[ℂ] E) (M : HSum κ E →L[ℂ] HSum κ E) :
    ent i j (M * diagOp f) = ent i j M * f j := by
  ext1 x; rw [ent_apply, mul_ap, diagOp_incl]; rfl

theorem slot_mul_ent (i j k : κ) (M : HSum κ E →L[ℂ] HSum κ E) (T : E →L[ℂ] E) :
    ent i k (slot i j T * M) = T * ent j k M := by
  ext1 x; simp [ent_apply, slot_apply]

theorem star_ent (i j : κ) (M : HSum κ E →L[ℂ] HSum κ E) : star (ent i j M) = ent j i (star M) := by
  simp [ent, star_eq_adjoint, adjoint_comp, comp_assoc, adjoint_incl, adjoint_evl]

theorem amp_blk (i j : κ) (a b : ι) (M : HSum κ E →L[ℂ] HSum κ E) :
    (Φ.amp κ).blk (i, a) (j, b) M = Φ.blk a b (ent i j M) := by
  ext1 x; rw [blk_apply, blk_apply, amp_C, amp_V]; rfl

theorem ent_mem_loc (i j : κ) {M : HSum κ E →L[ℂ] HSum κ E} (hM : M ∈ (Φ.amp κ).Loc) :
    ent i j M ∈ Φ.Loc := by
  classical
  refine loc_induction (P := fun M => ent i j M ∈ Φ.Loc)
    (isClosed_loc.preimage (f := ent i j) (by unfold ent; fun_prop)) (fun F M h => ?_) hM
  have hs : (Φ.amp κ).supp * M = M := loc_supp h.loc
  have hs' : M * (Φ.amp κ).supp = M := loc_mul_supp h.loc
  refine mem_loc_of_blk (F := F.image Prod.snd) ?_ ?_ (fun a b => ?_) fun a b hab => ?_
  · rw [← ent_diagOp_mul i j (fun _ => Φ.supp), ← amp_supp, hs]
  · rw [← ent_mul_diagOp i j (fun _ => Φ.supp), ← amp_supp, hs']
  · rw [← amp_blk]; exact h.2.2 _ _
  · rw [← amp_blk]
    have hout : ∀ c : κ × ι, c.2 ∉ F.image Prod.snd → c ∉ F := fun c hc hcF =>
      hc (Finset.mem_image_of_mem _ hcF)
    rcases hab with ha | hb
    · rw [← h.1, blk_cut_mul, blk_cut_of_ne (.inr (hout (i, a) ha)), zero_mul]
    · rw [← h.2.1, blk_mul_cut, blk_cut_of_ne (.inr (hout (j, b) hb)), mul_zero]

theorem ent_mem_mult (i j : κ) {M : HSum κ E →L[ℂ] HSum κ E} (hM : M ∈ (Φ.amp κ).Mult) :
    ent i j M ∈ Φ.Mult := fun K hK => by
  constructor
  · rw [← ent_mul_slot i j j]; exact ent_mem_loc _ _ (mult_mul_loc hM (slot_mem_loc j j hK))
  · rw [← slot_mul_ent i i j]; exact ent_mem_loc _ _ (loc_mul_mult (slot_mem_loc i i hK) hM)

theorem L2.ofEnt {M : HSum κ E →L[ℂ] HSum κ E} (h : (Φ.amp κ).L2 M) (i j : κ) :
    Φ.L2 (ent i j M) := by
  refine ⟨ent_mem_loc i j h.1, ?_⟩
  have h2 : Summable fun a => ‖M ((Φ.amp κ).ev (j, a))‖ ^ 2 :=
    h.2.comp_injective (Prod.mk_right_injective j)
  exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun a => pow_le_pow_left₀ (norm_nonneg _) (le_norm_hsum _ i) 2) h2

theorem ent_mul (i k : κ) (S T : HSum κ E →L[ℂ] HSum κ E) :
    ent i k (S * T) = ∑ j, ent i j S * ent j k T := by
  ext1 x
  have := congrArg (fun y => evl i (S y)) (sum_incl (T (incl k x)))
  simp only [map_sum] at this
  rw [sum_apply]
  exact this.symm

theorem tc_ent (i j : κ) {M : HSum κ E →L[ℂ] HSum κ E} (hM : M ∈ (Φ.amp κ).TC) :
    ent i j M ∈ Φ.TC :=
  tc_induction (P := fun M => ent i j M ∈ Φ.TC) hM
    (fun S T hS hT => by
      rw [ent_mul]; exact sum_mem fun k _ => (hS.ofEnt i k).tc_mul (hT.ofEnt k j))
    (by rw [ent_zero]; exact zero_mem _)
    (fun _ _ _ _ h h' => by rw [ent_add]; exact add_mem h h')
    fun c M _ h => by
      rw [show ent i j (c • M) = c • ent i j M from rfl]; exact Submodule.smul_mem _ c h

/-- An operator that is Fredholm in a slot of an amplification is Fredholm, with the same
index. -/
theorem Fredholm.of_slot {p q D : E →L[ℂ] E} (hD : Φ.Mor p q D) (i j : κ)
    (h : (Φ.amp κ).Fredholm (slot j j p) (slot i i q) (slot i j D)) :
    Φ.Fredholm p q D ∧ Φ.ind p q D = (Φ.amp κ).ind (slot j j p) (slot i i q) (slot i j D) := by
  obtain ⟨Q, G⟩ := h.exists_good
  have e0 : p - ent j i Q * D = ent j j (slot j j p - Q * slot i j D) := by
    rw [ent_sub, ent_slot, ent_mul_slot]
  have e1 : q - D * ent j i Q = ent i i (slot i i q - slot i j D * Q) := by
    rw [ent_sub, ent_slot, slot_mul_ent]
  have G' : Φ.GoodPar p q D (ent j i Q) := ⟨hD, ⟨hD.tgt, hD.src, ent_mem_mult j i G.bwd.mem,
    by rw [← ent_mul_slot, G.bwd.right], by rw [← slot_mul_ent, G.bwd.left]⟩,
    e0 ▸ tc_ent j j G.src, e1 ▸ tc_ent i i G.tgt⟩
  exact ⟨G'.fredholm, (G'.fredholm.ind_slot i j).symm⟩

end Ent

/-! ### Three-term complexes and chain maps -/

variable (Φ) in
/-- A bounded three-term complex `s₀ → s₁ → s₂` of subspaces in `Φ.Mult`. -/
structure Cplx3 where
  s₀ : E →L[ℂ] E
  s₁ : E →L[ℂ] E
  s₂ : E →L[ℂ] E
  d₀ : E →L[ℂ] E
  d₁ : E →L[ℂ] E
  mor₀ : Φ.Mor s₀ s₁ d₀
  mor₁ : Φ.Mor s₁ s₂ d₁
  comp : d₁ * d₀ = 0

/-- A chain map `f : C → K`. -/
structure ChainMap3 (C K : Φ.Cplx3) where
  f₀ : E →L[ℂ] E
  f₁ : E →L[ℂ] E
  f₂ : E →L[ℂ] E
  mor₀ : Φ.Mor C.s₀ K.s₀ f₀
  mor₁ : Φ.Mor C.s₁ K.s₁ f₁
  mor₂ : Φ.Mor C.s₂ K.s₂ f₂
  comm₀ : K.d₀ * f₀ = f₁ * C.d₀
  comm₁ : K.d₁ * f₁ = f₂ * C.d₁

/-- The three spaces of `C` are trace class. -/
def Cplx3.IsTC (C : Φ.Cplx3) : Prop := C.s₀ ∈ Φ.TC ∧ C.s₁ ∈ Φ.TC ∧ C.s₂ ∈ Φ.TC

/-- The Euler characteristic `tr C₀ - tr C₁ + tr C₂`. -/
def Cplx3.euler (C : Φ.Cplx3) : ℝ := Φ.tr C.s₀ - Φ.tr C.s₁ + Φ.tr C.s₂

/-- Algebraic exactness of the mapping cone `0 → C₀ → K₀ ⊕ C₁ → K₁ ⊕ C₂ → K₂ → 0` with
differential `(k, c) ↦ (d k + f c, -e c)`: every cycle is a boundary. -/
structure ChainMap3.ConeExact {C K : Φ.Cplx3} (f : ChainMap3 C K) : Prop where
  ex₀ : ∀ c₀, C.s₀ c₀ = c₀ → f.f₀ c₀ = 0 → C.d₀ c₀ = 0 → c₀ = 0
  ex₁ : ∀ k₀ c₁, K.s₀ k₀ = k₀ → C.s₁ c₁ = c₁ → K.d₀ k₀ + f.f₁ c₁ = 0 → C.d₁ c₁ = 0 →
    ∃ c₀, f.f₀ c₀ = k₀ ∧ -C.d₀ c₀ = c₁
  ex₂ : ∀ k₁ c₂, K.s₁ k₁ = k₁ → C.s₂ c₂ = c₂ → K.d₁ k₁ + f.f₂ c₂ = 0 →
    ∃ k₀ c₁, K.d₀ k₀ + f.f₁ c₁ = k₁ ∧ -C.d₁ c₁ = c₂
  ex₃ : ∀ k₂, K.s₂ k₂ = k₂ → ∃ k₁ c₂, K.d₁ k₁ + f.f₂ c₂ = k₂

end Frame

/-! ### Block operators on six copies -/

/-- The index of the six copies carrying the mapping cone: `0, 1, 2` for `K₀, K₁, K₂` and
`3, 4, 5` for `C₀, C₁, C₂`. -/
abbrev ConeIdx : Type := Fin 6

section Six

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The vector with the given six components. -/
def vec6 (a b c d e g : E) : HSum ConeIdx E :=
  incl 0 a + incl 1 b + incl 2 c + incl 3 d + incl 4 e + incl 5 g

theorem hsum_add_apply (x y : HSum ConeIdx E) (i : ConeIdx) : (x + y) i = x i + y i := rfl
theorem hsum_sub_apply (x y : HSum ConeIdx E) (i : ConeIdx) : (x - y) i = x i - y i := rfl
theorem hsum_neg_apply (x : HSum ConeIdx E) (i : ConeIdx) : (-x) i = -x i := rfl
theorem hsum_zero_apply (i : ConeIdx) : (0 : HSum ConeIdx E) i = 0 := rfl

@[simp] theorem vec6_0 (a b c d e g : E) : vec6 a b c d e g 0 = a := by
  simp [vec6, hsum_add_apply, incl_apply_ne]
@[simp] theorem vec6_1 (a b c d e g : E) : vec6 a b c d e g 1 = b := by
  simp [vec6, hsum_add_apply, incl_apply_ne]
@[simp] theorem vec6_2 (a b c d e g : E) : vec6 a b c d e g 2 = c := by
  simp [vec6, hsum_add_apply, incl_apply_ne]
@[simp] theorem vec6_3 (a b c d e g : E) : vec6 a b c d e g 3 = d := by
  simp [vec6, hsum_add_apply, incl_apply_ne]
@[simp] theorem vec6_4 (a b c d e g : E) : vec6 a b c d e g 4 = e := by
  simp [vec6, hsum_add_apply, incl_apply_ne]
@[simp] theorem vec6_5 (a b c d e g : E) : vec6 a b c d e g 5 = g := by
  simp [vec6, hsum_add_apply, incl_apply_ne]

theorem vec6_eta (x : HSum ConeIdx E) : vec6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = x :=
  hsum_ext fun i => by fin_cases i <;> simp

@[simp] theorem vec6_inj {a b c d e g a' b' c' d' e' g' : E} :
    vec6 a b c d e g = vec6 a' b' c' d' e' g' ↔
      a = a' ∧ b = b' ∧ c = c' ∧ d = d' ∧ e = e' ∧ g = g' :=
  ⟨fun h => by simpa using congrArg (fun x : HSum ConeIdx E => (x 0, x 1, x 2, x 3, x 4, x 5)) h,
    by rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl⟩

@[simp] theorem vec6_add (a b c d e g a' b' c' d' e' g' : E) :
    vec6 a b c d e g + vec6 a' b' c' d' e' g' =
      vec6 (a + a') (b + b') (c + c') (d + d') (e + e') (g + g') :=
  hsum_ext fun i => by fin_cases i <;> simp [hsum_add_apply]

@[simp] theorem vec6_neg (a b c d e g : E) :
    -vec6 a b c d e g = vec6 (-a) (-b) (-c) (-d) (-e) (-g) :=
  hsum_ext fun i => by fin_cases i <;> simp [hsum_neg_apply]

theorem vec6_zero : vec6 (0 : E) 0 0 0 0 0 = 0 :=
  hsum_ext fun i => by fin_cases i <;> simp [hsum_zero_apply]

theorem vec6_eq_zero {a b c d e g : E} :
    vec6 a b c d e g = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ g = 0 := by
  rw [← vec6_zero, vec6_inj]

theorem incl6_0 (a : E) : (incl 0 a : HSum ConeIdx E) = vec6 a 0 0 0 0 0 := by simp [vec6]
theorem incl6_1 (a : E) : (incl 1 a : HSum ConeIdx E) = vec6 0 a 0 0 0 0 := by simp [vec6]
theorem incl6_2 (a : E) : (incl 2 a : HSum ConeIdx E) = vec6 0 0 a 0 0 0 := by simp [vec6]
theorem incl6_3 (a : E) : (incl 3 a : HSum ConeIdx E) = vec6 0 0 0 a 0 0 := by simp [vec6]
theorem incl6_4 (a : E) : (incl 4 a : HSum ConeIdx E) = vec6 0 0 0 0 a 0 := by simp [vec6]
theorem incl6_5 (a : E) : (incl 5 a : HSum ConeIdx E) = vec6 0 0 0 0 0 a := by simp [vec6]

@[simp] theorem diagOp_vec6 (f : ConeIdx → E →L[ℂ] E) (a b c d e g : E) :
    diagOp f (vec6 a b c d e g) = vec6 (f 0 a) (f 1 b) (f 2 c) (f 3 d) (f 4 e) (f 5 g) :=
  hsum_ext fun i => by fin_cases i <;> simp

theorem ext6 {S T : HSum ConeIdx E →L[ℂ] HSum ConeIdx E}
    (h : ∀ a b c d e g, S (vec6 a b c d e g) = T (vec6 a b c d e g)) : S = T := by
  ext1 x; rw [← vec6_eta x]; exact h _ _ _ _ _ _

end Six

namespace Frame

variable {n : ℕ} {X : Type} [MeasurableSpace X] {μ : Measure X} {ι E : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {Φ : Frame n μ ι E}
  [TopologicalSpace X] [AddAction (Lattice n) X]
  [IsFiniteMeasure μ] [OpensMeasurableSpace X] [CompactSpace X] [Invariant n μ]
  [ContinuousVAdd (Lattice n) X]

/-- Operators on the six copies carrying the mapping cone. -/
abbrev ConeOp (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] : Type :=
  HSum ConeIdx E →L[ℂ] HSum ConeIdx E

theorem Mor.tc_src {p q D : E →L[ℂ] E} (h : Φ.Mor p q D) (hp : p ∈ Φ.TC) : D ∈ Φ.TC :=
  h.right ▸ TC.lmul h.mem hp

theorem Mor.neg {p q D : E →L[ℂ] E} (h : Φ.Mor p q D) : Φ.Mor p q (-D) :=
  ⟨h.src, h.tgt, neg_mem h.mem, by rw [neg_mul, h.right], by rw [mul_neg, h.left]⟩


namespace Cplx3

variable (K : Φ.Cplx3)

/-- `K₀ ⊕ K₂` in the copies `0` and `2`. -/
def even : ConeOp E := slot 0 0 K.s₀ + slot 2 2 K.s₂
/-- `K₁` in the copy `1`. -/
def odd : ConeOp E := slot 1 1 K.s₁
/-- The folded operator `(d₀, d₁*) : K₀ ⊕ K₂ → K₁` on the copies. -/
def fold : ConeOp E := slot 1 0 K.d₀ + star (slot 2 1 K.d₁)

theorem orth02 : (slot 0 0 K.s₀ * slot 2 2 K.s₂ : ConeOp E) = 0 := slot_mul_slot_ne _ _ (by decide) _ _

theorem cplx2 : (Φ.amp ConeIdx).Cplx2 K.even K.odd (slot 1 0 K.d₀) (slot 2 1 K.d₁) := by
  have s := (K.mor₀.src.inSlot (0 : ConeIdx)).add (K.mor₁.tgt.inSlot 2) K.orth02
  refine ⟨(K.mor₀.inSlot 1 0).mono s (K.mor₀.tgt.inSlot 1) ?_ (K.mor₀.tgt.inSlot (1 : ConeIdx)).idem,
    (K.mor₁.inSlot 2 1).mono (K.mor₀.tgt.inSlot 1) s (K.mor₀.tgt.inSlot (1 : ConeIdx)).idem ?_,
    ?_, slot_mul_slot_ne _ _ (by decide) _ _, by rw [slot_mul_slot, K.comp, slot_zero]⟩
  · rw [even, mul_add, slot_mul_slot, K.mor₀.src.idem, slot_mul_slot_ne _ _ (by decide), add_zero]
  · rw [even, add_mul, slot_mul_slot, K.mor₁.tgt.idem, slot_mul_slot_ne _ _ (by decide), zero_add]
  · rw [even, odd, add_mul, slot_mul_slot_ne _ _ (by decide), slot_mul_slot_ne _ _ (by decide),
      add_zero]

/-- The folded operator `d₀ + d₁* : s₀ + s₂ → s₁` inside `E`, for orthogonal `s₀`, `s₂`. -/
theorem mor_fold (ho : K.s₀ * K.s₂ = 0) : Φ.Mor (K.s₀ + K.s₂) K.s₁ (K.d₀ + star K.d₁) := by
  have s := K.mor₀.src.add K.mor₁.tgt ho
  have ho' := K.mor₀.src.orth_symm K.mor₁.tgt ho
  exact (K.mor₀.mono s K.mor₀.tgt (by rw [mul_add, K.mor₀.src.idem, ho, add_zero])
    K.mor₀.tgt.idem).add (K.mor₁.adj.mono s K.mor₀.tgt
      (by rw [mul_add, K.mor₁.tgt.idem, ho', zero_add]) K.mor₀.tgt.idem)

/-- Transfer of the folded operator from the copies back to `E`. -/
theorem of_fold (ho : K.s₀ * K.s₂ = 0) (h : (Φ.amp ConeIdx).Fredholm K.even K.odd K.fold) :
    Φ.Fredholm (K.s₀ + K.s₂) K.s₁ (K.d₀ + star K.d₁) ∧
      Φ.ind (K.s₀ + K.s₂) K.s₁ (K.d₀ + star K.d₁) = (Φ.amp ConeIdx).ind K.even K.odd K.fold := by
  have s0 := K.mor₀.src
  have s1 := K.mor₀.tgt
  have s2 := K.mor₁.tgt
  have ho' := s0.orth_symm s2 ho
  have s := (s0.add s2 ho).inSlot (0 : ConeIdx)
  have w0 : (Φ.amp ConeIdx).Mor (slot 0 0 (K.s₀ + K.s₂)) K.even (slot 0 0 K.s₀) :=
    (s0.id.inSlot 0 0).mono s K.cplx2.fwd.src
      (by rw [slot_mul_slot, mul_add, s0.idem, ho, add_zero])
      (by rw [even, add_mul, slot_mul_slot, s0.idem, slot_mul_slot_ne _ _ (by decide), add_zero])
  have w2 : (Φ.amp ConeIdx).Mor (slot 0 0 (K.s₀ + K.s₂)) K.even (slot 2 0 K.s₂) :=
    (s2.id.inSlot 2 0).mono s K.cplx2.fwd.src
      (by rw [slot_mul_slot, mul_add, s2.idem, ho', zero_add])
      (by rw [even, add_mul, slot_mul_slot, s2.idem, slot_mul_slot_ne _ _ (by decide), zero_add])
  have hW : (Φ.amp ConeIdx).Inv (slot 0 0 (K.s₀ + K.s₂)) K.even
      (slot 0 0 K.s₀ + slot 2 0 K.s₂) (star (slot 0 0 K.s₀ + slot 2 0 K.s₂)) := by
    refine ⟨w0.add w2, (w0.add w2).adj, ?_, ?_⟩
    · have n1 : (0 : ConeIdx) ≠ 2 := by decide
      simp only [star_add, star_slot, s0.adj, s2.adj, add_mul, mul_add, slot_mul_slot, s0.idem,
        s2.idem, slot_mul_slot_ne _ _ n1, slot_mul_slot_ne _ _ n1.symm, add_zero, zero_add,
        slot_add]
    · simp only [even, star_add, star_slot, s0.adj, s2.adj, add_mul, mul_add, slot_mul_slot,
        s0.idem, s2.idem, ho, ho', slot_zero, add_zero, zero_add]
  have hV : (Φ.amp ConeIdx).Inv K.odd (slot 0 0 K.s₁) (slot 0 1 K.s₁) (slot 1 0 K.s₁) :=
    Inv.inSlot (U := K.s₁) ⟨s1.id, s1.id, s1.idem, s1.idem⟩ 0 1
  have e : slot 0 1 K.s₁ * (K.fold * (slot 0 0 K.s₀ + slot 2 0 K.s₂)) =
      (slot 0 0 (K.d₀ + star K.d₁) : ConeOp E) := by
    have n1 : (0 : ConeIdx) ≠ 2 := by decide
    simp only [fold, star_slot, add_mul, mul_add, slot_mul_slot, slot_mul_slot_ne _ _ n1,
      slot_mul_slot_ne _ _ n1.symm, K.mor₀.right, K.mor₀.left, K.mor₁.adj.right,
      K.mor₁.adj.left, add_zero, zero_add, slot_add]
  have hc := hV.fredholm.mul (h.mul hW.fredholm)
  have ic := hV.fredholm.ind_mul (h.mul hW.fredholm)
  rw [h.ind_mul hW.fredholm, hV.ind_eq_zero, hW.ind_eq_zero, zero_add, add_zero] at ic
  rw [e] at hc ic
  obtain ⟨fr, i⟩ := Fredholm.of_slot (K.mor_fold ho) 0 0 hc
  exact ⟨fr, i.trans ic⟩

end Cplx3

namespace ChainMap3

variable {C K : Φ.Cplx3} (f : ChainMap3 C K)

/-- `C₁` in the copy `4`. -/
def evenC (_ : ChainMap3 C K) : ConeOp E := slot 4 4 C.s₁
/-- `C₀ ⊕ C₂` in the copies `3` and `5`. -/
def oddC (_ : ChainMap3 C K) : ConeOp E := slot 3 3 C.s₀ + slot 5 5 C.s₂

/-- The part of the cone differential out of `C₁`. -/
def fwdC : ConeOp E := slot 1 4 f.f₁ + slot 5 4 (-C.d₁)
/-- The part of the cone differential out of `C₀` and `C₂`. -/
def bwdC : ConeOp E := slot 0 3 f.f₀ + slot 4 3 (-C.d₀) + slot 2 5 f.f₂

/-- The total space of the mapping cone. -/
def coneSupp : ConeOp E := K.even + f.evenC + (K.odd + f.oddC)
/-- The total differential of the mapping cone. -/
def coneDiff : ConeOp E := slot 1 0 K.d₀ + f.fwdC + (slot 2 1 K.d₁ + f.bwdC)

theorem coneSupp_vec6 (a b c d e g : E) : f.coneSupp (vec6 a b c d e g) =
    vec6 (K.s₀ a) (K.s₁ b) (K.s₂ c) (C.s₀ d) (C.s₁ e) (C.s₂ g) := by
  simp [coneSupp, Cplx3.even, Cplx3.odd, evenC, oddC, slot_apply, incl6_0, incl6_1, incl6_2,
    incl6_3, incl6_4, incl6_5]

theorem coneDiff_vec6 (a b c d e g : E) : f.coneDiff (vec6 a b c d e g) =
    vec6 (f.f₀ d) (K.d₀ a + f.f₁ e) (K.d₁ b + f.f₂ g) 0 (-C.d₀ d) (-C.d₁ e) := by
  simp [coneDiff, fwdC, bwdC, slot_apply, incl6_0, incl6_1, incl6_2, incl6_4, incl6_5]

theorem comp_ap {D F : E →L[ℂ] E} (h : F * D = 0) (x : E) : F (D x) = 0 := Sub.orth_apply h x

theorem comm_ap {A B D F : E →L[ℂ] E} (h : A * B = D * F) (x : E) : A (B x) = D (F x) :=
  congrArg (fun T : E →L[ℂ] E => T x) h

theorem coneDiff_sq : f.coneDiff * f.coneDiff = 0 := ext6 fun a b c d e g => by
  rw [mul_ap, coneDiff_vec6, coneDiff_vec6]
  change _ = (0 : HSum ConeIdx E)
  rw [vec6_eq_zero]
  simp [comp_ap K.comp, comp_ap C.comp, comm_ap f.comm₀, comm_ap f.comm₁]

theorem orth35 : (slot 3 3 C.s₀ * slot 5 5 C.s₂ : ConeOp E) = 0 :=
  slot_mul_slot_ne _ _ (by decide) _ _

theorem sub_evenC : (Φ.amp ConeIdx).Sub f.evenC := C.mor₀.tgt.inSlot 4
theorem sub_oddC : (Φ.amp ConeIdx).Sub f.oddC :=
  (C.mor₀.src.inSlot (3 : ConeIdx)).add (C.mor₁.tgt.inSlot 5) orth35

theorem orth_even : K.even * f.evenC = 0 := by
  rw [Cplx3.even, evenC, add_mul, slot_mul_slot_ne _ _ (by decide),
    slot_mul_slot_ne _ _ (by decide), add_zero]

theorem orth_odd : K.odd * f.oddC = 0 := by
  rw [Cplx3.odd, oddC, mul_add, slot_mul_slot_ne _ _ (by decide),
    slot_mul_slot_ne _ _ (by decide), add_zero]

theorem fwd_vec6 (a b c d e g : E) : (slot 1 0 K.d₀ + f.fwdC : ConeOp E) (vec6 a b c d e g) =
    vec6 0 (K.d₀ a + f.f₁ e) 0 0 0 (-C.d₁ e) := by
  simp [fwdC, slot_apply, incl6_1, incl6_5]

theorem bwd_vec6 (a b c d e g : E) : (slot 2 1 K.d₁ + f.bwdC : ConeOp E) (vec6 a b c d e g) =
    vec6 (f.f₀ d) 0 (K.d₁ b + f.f₂ g) 0 (-C.d₀ d) 0 := by
  simp [bwdC, slot_apply, incl6_0, incl6_2, incl6_4]

theorem even_vec6 (a b c d e g : E) : (K.even + f.evenC) (vec6 a b c d e g) =
    vec6 (K.s₀ a) 0 (K.s₂ c) 0 (C.s₁ e) 0 := by
  simp [Cplx3.even, evenC, slot_apply, incl6_0, incl6_2, incl6_4]

theorem odd_vec6 (a b c d e g : E) : (K.odd + f.oddC) (vec6 a b c d e g) =
    vec6 0 (K.s₁ b) 0 (C.s₀ d) 0 (C.s₂ g) := by
  simp [Cplx3.odd, oddC, slot_apply, incl6_1, incl6_3, incl6_5]

theorem fwdC_mem : f.fwdC ∈ (Φ.amp ConeIdx).Mult :=
  add_mem (slot_mem_mult _ _ f.mor₁.mem) (slot_mem_mult _ _ C.mor₁.neg.mem)

theorem bwdC_mem : f.bwdC ∈ (Φ.amp ConeIdx).Mult :=
  add_mem (add_mem (slot_mem_mult _ _ f.mor₀.mem) (slot_mem_mult _ _ C.mor₀.neg.mem))
    (slot_mem_mult _ _ f.mor₂.mem)

/-- The mapping cone as a two-periodic complex. -/
theorem cplx2 : (Φ.amp ConeIdx).Cplx2 (K.even + f.evenC) (K.odd + f.oddC)
    (slot 1 0 K.d₀ + f.fwdC) (slot 2 1 K.d₁ + f.bwdC) := by
  have se := K.cplx2.fwd.src.add f.sub_evenC f.orth_even
  have so := K.cplx2.fwd.tgt.add f.sub_oddC f.orth_odd
  refine ⟨⟨se, so, add_mem K.cplx2.fwd.mem f.fwdC_mem, ?_, ?_⟩,
    ⟨so, se, add_mem K.cplx2.bwd.mem f.bwdC_mem, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    refine ext6 fun a b c d e g => ?_ <;>
    simp only [mul_ap, fwd_vec6, bwd_vec6, even_vec6, odd_vec6, zero_apply, ← vec6_zero,
      vec6_inj, map_zero, map_add, map_neg, neg_zero, add_zero, zero_add, and_self,
      K.mor₀.apply_src, K.mor₀.apply_tgt, K.mor₁.apply_src, K.mor₁.apply_tgt,
      C.mor₀.apply_src, C.mor₀.apply_tgt, C.mor₁.apply_src, C.mor₁.apply_tgt,
      f.mor₀.apply_src, f.mor₀.apply_tgt, f.mor₁.apply_src, f.mor₁.apply_tgt,
      f.mor₂.apply_src, f.mor₂.apply_tgt, comp_ap K.comp, comp_ap C.comp,
      comm_ap f.comm₀, comm_ap f.comm₁, add_neg_cancel]

/-- Componentwise exactness gives exactness of the total differential. -/
theorem exactOn (h : f.ConeExact) : ExactOn f.coneSupp f.coneDiff := by
  intro x hx hd
  rw [← vec6_eta x] at hx hd ⊢
  rw [coneSupp_vec6, vec6_inj] at hx
  rw [coneDiff_vec6, vec6_eq_zero] at hd
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hx
  obtain ⟨d0, d1, d2, -, d4, d5⟩ := hd
  have z := h.ex₀ _ h3 d0 (neg_eq_zero.1 d4)
  obtain ⟨c₀, e0, e4⟩ := h.ex₁ _ _ h0 h4 d1 (neg_eq_zero.1 d5)
  obtain ⟨k₀, c₁, e1, e5⟩ := h.ex₂ _ _ h1 h5 d2
  obtain ⟨k₁, c₂, e2⟩ := h.ex₃ _ h2
  refine ⟨vec6 k₀ k₁ 0 c₀ c₁ c₂, ?_⟩
  rw [coneDiff_vec6, vec6_inj]
  exact ⟨e0, e1, e2, z.symm, e4, e5⟩

theorem ind_of_exactOn (hC : C.IsTC) (hex : ExactOn f.coneSupp f.coneDiff) :
    (Φ.amp ConeIdx).Fredholm K.even K.odd K.fold ∧
      (Φ.amp ConeIdx).ind K.even K.odd K.fold = C.euler := by
  obtain ⟨t0, t1, t2⟩ := hC
  have u0 := tc_slot (κ := ConeIdx) 3 3 t0
  have u1 := tc_slot (κ := ConeIdx) 4 4 t1
  have u2 := tc_slot (κ := ConeIdx) 5 5 t2
  obtain ⟨fr, i⟩ := f.cplx2.ind_of_exact K.cplx2 f.sub_evenC f.sub_oddC f.orth_even f.orth_odd
    u1 (add_mem u0 u2)
    (by
      rw [add_sub_cancel_left]
      exact add_mem (tc_slot _ _ (f.mor₁.tc_src t1)) (tc_slot _ _ (C.mor₁.neg.tc_src t1)))
    (by
      rw [add_sub_cancel_left]
      exact add_mem (add_mem (tc_slot _ _ (f.mor₀.tc_src t0))
        (tc_slot _ _ (C.mor₀.neg.tc_src t0))) (tc_slot _ _ (f.mor₂.tc_src t2))) hex
  refine ⟨fr, i.trans ?_⟩
  rw [oddC, evenC, TC.tr_add u0 u2, tr_slot _ t0, tr_slot _ t1, tr_slot _ t2, Cplx3.euler]
  ring

/-- **Index through a mapping cone.** If the spaces of `C` are trace class and the mapping
cone of `f : C → K` is algebraically exact, the folded operator `(d₀, d₁*) : K₀ ⊕ K₂ → K₁`,
realized on separate copies of `E`, is Fredholm with index `tr C₀ - tr C₁ + tr C₂`. -/
theorem ind_fold (hC : C.IsTC) (hex : f.ConeExact) :
    (Φ.amp ConeIdx).Fredholm K.even K.odd K.fold ∧
      (Φ.amp ConeIdx).ind K.even K.odd K.fold = C.euler :=
  f.ind_of_exactOn hC (f.exactOn hex)

/-- The same conclusion from a contracting homotopy `H` of the total differential of the
cone. -/
theorem ind_fold_of_contraction (hC : C.IsTC) {H : ConeOp E}
    (_hH : H ∈ (Φ.amp ConeIdx).Mult) (hc : f.coneDiff * H + H * f.coneDiff = f.coneSupp) :
    (Φ.amp ConeIdx).Fredholm K.even K.odd K.fold ∧
      (Φ.amp ConeIdx).ind K.even K.odd K.fold = C.euler :=
  f.ind_of_exactOn hC (exactOn_of_contraction hc)

/-- **Index through a mapping cone, inside `E`.** If `K₀` and `K₂` are orthogonal subspaces
of `E`, the spaces of `C` are trace class and the mapping cone of `f : C → K` is
algebraically exact, then `d₀ + d₁* : K₀ + K₂ → K₁` is Fredholm with index
`tr C₀ - tr C₁ + tr C₂`. -/
theorem ind_of_coneExact (hC : C.IsTC) (ho : K.s₀ * K.s₂ = 0) (hex : f.ConeExact) :
    Φ.Fredholm (K.s₀ + K.s₂) K.s₁ (K.d₀ + star K.d₁) ∧
      Φ.ind (K.s₀ + K.s₂) K.s₁ (K.d₀ + star K.d₁) = C.euler :=
  have ⟨fr, i⟩ := f.ind_fold hC hex
  have ⟨fr', i'⟩ := K.of_fold ho fr
  ⟨fr', i'.trans i⟩

/-- The same conclusion inside `E` from a contracting homotopy of the cone. -/
theorem ind_of_contraction (hC : C.IsTC) (ho : K.s₀ * K.s₂ = 0) {H : ConeOp E}
    (hH : H ∈ (Φ.amp ConeIdx).Mult) (hc : f.coneDiff * H + H * f.coneDiff = f.coneSupp) :
    Φ.Fredholm (K.s₀ + K.s₂) K.s₁ (K.d₀ + star K.d₁) ∧
      Φ.ind (K.s₀ + K.s₂) K.s₁ (K.d₀ + star K.d₁) = C.euler :=
  have ⟨fr, i⟩ := f.ind_fold_of_contraction hC hH hc
  have ⟨fr', i'⟩ := K.of_fold ho fr
  ⟨fr', i'.trans i⟩

/-- A contracting homotopy of the mapping cone `C₀ → K₀ ⊕ C₁ → K₁ ⊕ C₂ → K₂`, given by its
blocks in `Φ.Mult`. It acts by `(k₀, c₁) ↦ g₀ k₀ + t₁ c₁`,
`(k₁, c₂) ↦ (h₁ k₁ + r₂ c₂, g₁ k₁ + t₂ c₂)` and `k₂ ↦ (h₂ k₂, g₂ k₂)`. -/
structure ConeHomotopy (f : ChainMap3 C K) where
  /-- `K₀ → C₀`. -/
  g₀ : E →L[ℂ] E
  /-- `K₁ → C₁`. -/
  g₁ : E →L[ℂ] E
  /-- `K₂ → C₂`. -/
  g₂ : E →L[ℂ] E
  /-- `K₁ → K₀`. -/
  h₁ : E →L[ℂ] E
  /-- `K₂ → K₁`. -/
  h₂ : E →L[ℂ] E
  /-- `C₁ → C₀`. -/
  t₁ : E →L[ℂ] E
  /-- `C₂ → C₁`. -/
  t₂ : E →L[ℂ] E
  /-- `C₂ → K₀`. -/
  r₂ : E →L[ℂ] E
  mem : ∀ T ∈ [g₀, g₁, g₂, h₁, h₂, t₁, t₂, r₂], T ∈ Φ.Mult
  c₀c₀ : g₀ * f.f₀ - t₁ * C.d₀ = C.s₀
  k₀k₀ : f.f₀ * g₀ + h₁ * K.d₀ = K.s₀
  k₀c₁ : g₁ * K.d₀ - C.d₀ * g₀ = 0
  c₁c₁ : g₁ * f.f₁ - C.d₀ * t₁ - t₂ * C.d₁ = C.s₁
  c₁k₀ : f.f₀ * t₁ + h₁ * f.f₁ - r₂ * C.d₁ = 0
  k₁k₁ : K.d₀ * h₁ + f.f₁ * g₁ + h₂ * K.d₁ = K.s₁
  k₁c₂ : g₂ * K.d₁ - C.d₁ * g₁ = 0
  c₂c₂ : g₂ * f.f₂ - C.d₁ * t₂ = C.s₂
  c₂k₁ : K.d₀ * r₂ + f.f₁ * t₂ + h₂ * f.f₂ = 0
  k₂k₂ : K.d₁ * h₂ + f.f₂ * g₂ = K.s₂

theorem ap_eq {S T : E →L[ℂ] E} (h : S = T) (x : E) : S x = T x := by rw [h]

theorem ConeHomotopy.exact (H : f.ConeHomotopy) : f.ConeExact := by
  refine ⟨fun c₀ hc a b => ?_, fun k₀ c₁ hk hc a b => ?_, fun k₁ c₂ hk hc a => ?_,
    fun k₂ hk => ?_⟩
  · have := ap_eq H.c₀c₀ c₀
    simp only [sub_apply, mul_ap, a, b, map_zero, sub_zero, hc] at this
    exact this.symm
  · have e1 := ap_eq H.k₀k₀ k₀
    have e2 := ap_eq H.k₀c₁ k₀
    have e3 := ap_eq H.c₁c₁ c₁
    have e4 := ap_eq H.c₁k₀ c₁
    simp only [add_apply, sub_apply, mul_ap, eq_neg_of_add_eq_zero_left a, b, map_zero,
      map_neg, sub_zero, zero_apply, hk, hc, sub_eq_zero] at e1 e2 e3 e4
    refine ⟨H.g₀ k₀ + H.t₁ c₁, ?_, ?_⟩
    · rw [map_add, ← sub_eq_zero, ← e4]; nth_rw 2 [← e1]; abel
    · rw [map_add, ← e2]; refine Eq.trans ?_ e3; abel
  · have e1 := ap_eq H.k₁k₁ k₁
    have e2 := ap_eq H.k₁c₂ k₁
    have e3 := ap_eq H.c₂c₂ c₂
    have e4 := ap_eq H.c₂k₁ c₂
    simp only [add_apply, sub_apply, mul_ap, eq_neg_of_add_eq_zero_left a, map_neg, zero_apply,
      hk, hc, sub_eq_zero] at e1 e2 e3 e4
    refine ⟨H.h₁ k₁ + H.r₂ c₂, H.g₁ k₁ + H.t₂ c₂, ?_, ?_⟩
    · rw [map_add, map_add]; refine Eq.trans ?_ e1; rw [← sub_eq_zero, ← e4]; abel
    · rw [map_add, ← e2]; refine Eq.trans ?_ e3; abel
  · exact ⟨H.h₂ k₂, H.g₂ k₂, (ap_eq H.k₂k₂ k₂).trans hk⟩

/-- The index of the folded operator on the copies, from a contracting homotopy given by
blocks. -/
theorem ind_fold_of_homotopy (hC : C.IsTC) (H : f.ConeHomotopy) :
    (Φ.amp ConeIdx).Fredholm K.even K.odd K.fold ∧
      (Φ.amp ConeIdx).ind K.even K.odd K.fold = C.euler :=
  f.ind_fold hC H.exact

/-- The index of `d₀ + d₁* : K₀ + K₂ → K₁` inside `E`, from a contracting homotopy given by
blocks. -/
theorem ind_of_homotopy (hC : C.IsTC) (ho : K.s₀ * K.s₂ = 0) (H : f.ConeHomotopy) :
    Φ.Fredholm (K.s₀ + K.s₂) K.s₁ (K.d₀ + star K.d₁) ∧
      Φ.ind (K.s₀ + K.s₂) K.s₁ (K.d₀ + star K.d₁) = C.euler :=
  f.ind_of_coneExact hC ho H.exact

end ChainMap3

end Frame

end

end GapLabelling.Oper
end
