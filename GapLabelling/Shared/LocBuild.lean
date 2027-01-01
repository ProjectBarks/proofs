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

public import GapLabelling.Shared.LocSpec

@[expose] public section

section
/-!
# Existence of the canonical local operators
-/

noncomputable section

namespace GapLabelling.Shared.LS

open GapLabelling.Oper
open scoped InnerProductSpace

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {C : Type} (P : Finset C)

/-- The Hilbert space of families over `P`. -/
abbrev HP : Type := HSum P Fib

/-- Restriction to `P`. -/
def up (f : C → Fib) : HP P := ∑ c : P, incl c (f c)

open Classical in
/-- Extension by zero. -/
def dn (x : HP P) : C → Fib := fun c => if h : c ∈ P then x ⟨c, h⟩ else 0

open Classical in
/-- Blocks of an operator. -/
def blk (T : HP P →L[ℂ] HP P) : Blk C := fun x y =>
  if h : x ∈ P ∧ y ∈ P then ent ⟨x, h.1⟩ ⟨y, h.2⟩ T else 0

variable {P}

theorem evl_sum {ι : Type} (s : Finset ι) (F : ι → HP P) (c : P) :
    (∑ i ∈ s, F i) c = ∑ i ∈ s, F i c := map_sum (evl c) F s

@[simp] theorem up_ap (f : C → Fib) (c : P) : up P f c = f c := by
  rw [up, evl_sum, Finset.sum_eq_single c]
  · simp
  · intro b _ hb; exact incl_apply_ne hb.symm _
  · simp

theorem dn_ap (x : HP P) (c : P) : dn P x c = x c := dite_eq_left c.2

theorem dn_ap' (x : HP P) {c : C} (hc : c ∈ P) : dn P x c = x ⟨c, hc⟩ := dite_eq_left hc

@[simp] theorem up_dn (x : HP P) : up P (dn P x) = x := hsum_ext fun c => by rw [up_ap, dn_ap]

theorem dn_up (f : C → Fib) : On P (dn P (up P f)) f := fun c hc => by rw [dn_ap' _ hc, up_ap]

theorem sum_P {A : Type} [AddCommMonoid A] (F : C → A) : ∑ c ∈ P, F c = ∑ c : P, F c :=
  (Finset.sum_coe_sort P F).symm

theorem inner_up (x y : HP P) : ⟪x, y⟫_ℂ = ip P (dn P x) (dn P y) := by
  rw [ip, sum_P]
  simp only [dn_ap]
  exact (lp.hasSum_inner x y).unique (hasSum_fintype _)

theorem nsq_up (x : HP P) : ‖x‖ ^ 2 = ∑ c ∈ P, ‖dn P x c‖ ^ 2 := by
  rw [sum_P]; simp only [dn_ap]
  exact (hasSum_sq x).unique (hasSum_fintype _)

theorem ap_blk (T : HP P →L[ℂ] HP P) (f : C → Fib) : On P (Blk.ap P (blk P T) f) (dn P (T (up P f))) := by
  intro x hx
  rw [dn_ap' _ hx, Blk.ap, sum_P, up, map_sum, evl_sum]
  exact Finset.sum_congr rfl fun y _ => by simp [blk, hx, y.2, ent_apply]

theorem blk_supp (T : HP P →L[ℂ] HP P) {x y : C} (h : x ∉ P ∨ y ∉ P) : blk P T x y = 0 :=
  dite_eq_right (not_and_or.2 h)

theorem dn_dg (T : FOp) (x : HP P) : On P (dn P (diagOp (fun _ => T) x)) (dg T (dn P x)) :=
  fun c hc => by simp [dg, dn_ap' _ hc]

theorem dn_sub (x y : HP P) : On P (dn P (x - y)) (dn P x - dn P y) :=
  fun c hc => by simp [dn_ap' _ hc]

theorem dn_add (x y : HP P) : On P (dn P (x + y)) (dn P x + dn P y) :=
  fun c hc => by simp [dn_ap' _ hc]

theorem dn_smul (z : ℂ) (x : HP P) : On P (dn P (z • x)) (z • dn P x) :=
  fun c hc => by simp [dn_ap' _ hc]

theorem dn_zero : On P (dn P 0) 0 := fun c hc => by simp [dn_ap' _ hc]

theorem up_eq {x y : HP P} (h : On P (dn P x) (dn P y)) : x = y :=
  hsum_ext fun c => by rw [← dn_ap, ← dn_ap, h c c.2]

theorem refl' (f : C → Fib) : On P f f := fun _ _ => rfl

theorem ip_up (f : C → Fib) (x : HP P) : ⟪up P f, x⟫_ℂ = ip P f (dn P x) := by
  rw [inner_up, ip_congr (dn_up f) (refl' _)]

theorem ip_up' (f : C → Fib) (x : HP P) : ⟪x, up P f⟫_ℂ = ip P (dn P x) f := by
  rw [inner_up, ip_congr (refl' _) (dn_up f)]

variable (M : Sq) (nb : Nbr C) (P)

/-- Conforming families as a subspace. -/
def subV : Submodule ℂ (HP P) where
  carrier := {x | M.Conf nb P (dn P x)}
  add_mem' {x y} hx hy := conf_congr (fun c hc => (dn_add x y c hc).symm) fun c hc s hs => by
    simp [hx c hc s hs, hy c hc s hs]
  zero_mem' := conf_congr (fun c hc => (dn_zero c hc).symm) fun c hc s hs => by simp
  smul_mem' z x hx := conf_congr (fun c hc => (dn_smul z x c hc).symm) (conf_smul z hx)

/-- Conforming families vanishing on the boundary as a subspace. -/
def subV0 : Submodule ℂ (HP P) where
  carrier := {x | M.Conf0 nb P (dn P x)}
  add_mem' {x y} hx hy := ⟨(subV P M nb).add_mem hx.1 hy.1, fun c hc s hs => by
    rw [dn_add x y c hc]; simp [hx.2 c hc s hs, hy.2 c hc s hs]⟩
  zero_mem' := ⟨(subV P M nb).zero_mem, fun c hc s hs => by rw [dn_zero c hc]; simp⟩
  smul_mem' z x hx := ⟨(subV P M nb).smul_mem z hx.1, fun c hc s hs => by
    rw [dn_smul z x c hc]; simp [hx.2 c hc s hs]⟩

variable {M nb P}

theorem cont_dn (c : C) : Continuous fun x : HP P => dn P x c := by
  by_cases hc : c ∈ P
  · simp only [dn_ap' _ hc]; exact (evl (⟨c, hc⟩ : P)).continuous
  · simp only [dn, dite_eq_right hc]; exact continuous_const

theorem closed_V : IsClosed (subV P M nb : Set (HP P)) := by
  have : (subV P M nb : Set (HP P)) = ⋂ c ∈ P, ⋂ s, ⋂ (_ : (nb c s).1 ∈ P),
      {x | M.tr s (dn P x c) = M.tr (nb c s).2 (dn P x (nb c s).1)} := by
    ext x; simp [subV, Sq.Conf]
  rw [this]
  exact isClosed_biInter fun c _ => isClosed_iInter fun s => isClosed_iInter fun _ =>
    isClosed_eq ((M.tr s).continuous.comp (cont_dn c)) ((M.tr _).continuous.comp (cont_dn _))

theorem closed_V0 : IsClosed (subV0 P M nb : Set (HP P)) := by
  have : (subV0 P M nb : Set (HP P)) = (subV P M nb : Set (HP P)) ∩ ⋂ c ∈ P, ⋂ s,
      ⋂ (_ : (nb c s).1 ∉ P), {x | M.tr s (dn P x c) = 0} := by
    ext x; simp [subV, subV0, Sq.Conf0]
  rw [this]
  exact closed_V.inter (isClosed_biInter fun c _ => isClosed_iInter fun s =>
    isClosed_iInter fun _ => isClosed_eq ((M.tr s).continuous.comp (cont_dn c)) continuous_const)

/-- Diagonal operator on `HP P`. -/
def D (T : FOp) : HP P →L[ℂ] HP P := diagOp fun _ => T

theorem wedge_up (w g : HP P) :
    ⟪D M.grad g, D M.J w⟫_ℂ = M.wedge P (dn P w) (dn P g) := by
  rw [inner_up]
  exact ip_congr (dn_dg _ _) (dn_dg _ _)

theorem norm_starJ (hM : M.Valid) (x : HP P) : ‖(star (D (P := P) M.J)) x‖ = ‖x‖ := by
  have h1 : D (P := P) M.J * star (D M.J) = 1 := by
    rw [D, star_diagOp, diagOp_mul, hM.J_star, ← diagOp_one]
    congr 1; funext; rw [mul_neg, hM.J_sq, neg_neg]
  have h2 : ⟪(star (D (P := P) M.J)) x, (star (D (P := P) M.J)) x⟫_ℂ = ⟪x, x⟫_ℂ := by
    rw [inner_star_left, ← mul_ap, h1]; rfl
  have h3 := congrArg Complex.re h2
  rw [re_inner_self, re_inner_self] at h3
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h3

theorem green_up (hE : M.Exact nb P) {f g : HP P} (hf : M.Conf nb P (dn P f))
    (hg : M.Conf0 nb P (dn P g)) : ⟪D M.grad g, D M.J (D M.grad f)⟫_ℂ = 0 := by
  rw [wedge_up, ← ip_B, D, ip_congr (refl' _) (dn_dg M.grad f), ip_B]
  exact hE.green _ _ hf hg

theorem const_up (hE : M.Exact nb P) {f : HP P} (hf : M.Conf nb P (dn P f))
    (h0 : D M.grad f = 0) : ∃ z : ℂ, f = z • up P (one M) := by
  obtain ⟨z, hz⟩ := hE.const _ hf fun c hc => by
    have := dn_dg M.grad f c hc
    rw [show diagOp (fun _ => M.grad) f = 0 from h0, dn_zero c hc] at this
    exact this.symm
  exact ⟨z, up_eq fun c hc => by rw [hz c hc, dn_smul _ _ c hc]; simp [dn_up _ c hc, one]⟩

theorem poinc_up (hE : M.Exact nb P) (w : HP P)
    (hw : ∀ g, M.Conf0 nb P (dn P g) → ⟪D M.grad g, D M.J w⟫_ℂ = 0) :
    ∃ f, M.Conf nb P (dn P f) ∧ D M.grad f = w := by
  obtain ⟨f, hf, hfw⟩ := hE.poinc (dn P w) fun g hg => by
    have := hw (up P g) (conf0_congr (fun c hc => (dn_up _ c hc).symm) hg)
    rw [wedge_up, ← ip_B, ip_congr (dg_congr _ (dn_up g)) (refl' _), ip_B] at this
    exact this
  exact ⟨up P f, conf_congr (fun c hc => (dn_up _ c hc).symm) hf, up_eq fun c hc => by
    rw [D, dn_dg _ _ c hc, dg, dn_up _ c hc, hfw c hc]⟩

theorem dirich_up (hE : M.Exact nb P) :
    ∃ K : ℝ, ∀ g, M.Conf0 nb P (dn P g) → ‖g‖ ^ 2 ≤ K * ‖D M.grad g‖ ^ 2 := by
  obtain ⟨K, hK⟩ := hE.dirich
  refine ⟨K, fun g hg => ?_⟩
  rw [nsq_up, nsq_up]
  refine (hK _ hg).trans_eq (congrArg _ (Finset.sum_congr rfl fun c hc => ?_))
  rw [D, dn_dg _ _ c hc]; rfl

theorem one_up_ne (hM : M.Valid) (hP : P.Nonempty) : up P (one M) ≠ 0 := fun h => by
  have h1 : ⟪up P (one M), up P (one M)⟫_ℂ = 0 := by rw [h, inner_zero_left]
  rw [ip_up, ip_congr (refl' _) (dn_up _)] at h1
  exact ip_one hM hP h1

theorem grad_one_up (hM : M.Valid) : D M.grad (up P (one M)) = 0 := up_eq fun c hc => by
  rw [D, dn_dg _ _ c hc, dn_zero c hc]; simp [dg, dn_up _ c hc, one, hM.grad_one]

/-- The abstract complex of a patch. -/
def abs' (hM : M.Valid) (hP : P.Nonempty) (hE : M.Exact nb P) : Abs (HP P) where
  V := subV P M nb
  V0 := subV0 P M nb
  G := D M.grad
  J := D M.J
  o := up P (one M)
  cV := closed_V
  cV0 := closed_V0
  oV := conf_congr (fun c hc => (dn_up _ c hc).symm) (conf_one hM)
  o0 := one_up_ne hM hP
  Go := grad_one_up hM
  nJ := norm_starJ hM
  green _ hf _ hg := green_up hE hf hg
  const _ hf h0 := const_up hE hf h0
  poinc := poinc_up hE
  dirich := dirich_up hE

theorem B_up (x : HP P) :
    On P (dn P ((star (D M.J) * D M.grad : HP P →L[ℂ] HP P) x)) (dg (Bm M) (dn P x)) := by
  rw [D, D, star_diagOp, diagOp_mul]; exact dn_dg (Bm M) x

theorem sol_dn {K : (C → Fib) → Prop} {K' : HP P → Prop} (hK : ∀ x, K' x ↔ K (dn P x))
    (hc : ∀ f g, On P f g → K f → K g) (T : FOp) {T' : HP P → HP P}
    (hT : ∀ x, On P (dn P (T' x)) (dg T (dn P x))) {L : HP P →L[ℂ] HP P}
    (hL : ∀ w, Lsq K' T' w (L w)) (f : C → Fib) :
    Sol P K (dg T) f (Blk.ap P (blk P L) f) := by
  have e := ap_blk L f
  have e' : On P (dn P (L (up P f))) (Blk.ap P (blk P L) f) := fun c h => (e c h).symm
  refine ⟨hc _ _ e' ((hK _).1 (hL _).1), fun x hx => ?_⟩
  have := (hL (up P f)).2 (up P x) ((hK _).2 (hc _ _ (fun c h => (dn_up x c h).symm) hx))
  rw [inner_up] at this
  rw [← this]
  refine ip_congr (fun c h => ?_) fun c h => ?_
  · rw [dn_sub _ _ c h]; simp [dn_up f c h, hT _ c h, dg_congr T e c h]
  · rw [hT _ c h, dg_congr T (dn_up x) c h]

theorem exists_spec (hM : M.Valid) (hP : P.Nonempty) (hE : M.Exact nb P) :
    ∃ L, Spec M nb P L := by
  obtain ⟨p, r, h0, h1, hp, -, hr, -, hh0, hh1⟩ := (abs' hM hP hE).exists_ops
  have hB : ∀ x : HP P, On P (dn P ((abs' hM hP hE).B x)) (dg (Bm M) (dn P x)) := B_up
  refine ⟨⟨blk P p, blk P r, av M P, blk P h0, blk P h1⟩, fun x y h => by simp [blk_supp _ h],
    rfl, sol_dn (fun _ => Iff.rfl) (fun _ _ => conf_congr) 1 (fun x => refl' _) hp,
    sol_dn (fun _ => Iff.rfl) (fun _ _ => conf0_congr) 1 (fun x => refl' _) hr,
    sol_dn (K' := (· ∈ (abs' hM hP hE).K)) (fun x => ?_) (fun f g h hf => ?_) M.grad
      (dn_dg _) hh0, fun g => ?_⟩
  · change (_ ∧ ⟪up P (one M), x⟫_ℂ = 0) ↔ _
    rw [ip_up]; rfl
  · exact ⟨conf_congr h hf.1, by rw [← ip_congr (refl' _) h]; exact hf.2⟩
  · obtain ⟨⟨v, hv, hve⟩, h2⟩ := hh1 (up P g)
    refine ⟨⟨dn P v, hv, fun c hc => ?_⟩, fun x hx => ?_⟩
    · change Blk.ap P (blk P h1) g c = _
      rw [ap_blk h1 g c hc, hve, hB v c hc]
    · have hx' : On P (dn P (up P x)) x := dn_up x
      have := h2 (up P x) (conf0_congr (fun c h => (hx' c h).symm) hx)
      rw [inner_up, inner_up] at this
      change ip P _ (Blk.ap P (blk P h1) g) = _
      rw [ip_congr (fun c h => (dg_congr _ hx' c h).symm.trans (hB _ c h).symm) (ap_blk h1 g),
        this, ip_congr hx' (dn_up g)]

end GapLabelling.Shared.LS
end
end
