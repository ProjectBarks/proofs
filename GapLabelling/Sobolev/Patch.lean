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

public import GapLabelling.Sobolev.H1

@[expose] public section

section
/-!
# Constancy, the Friedrichs inequality and the Poincaré lemma on a good patch
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

namespace GapLabelling.Sobolev

open GapLabelling.Oper GapLabelling.Shared MeasureTheory Set Filter Topology ContinuousLinearMap Prof
open scoped InnerProductSpace ENNReal ComplexConjugate

noncomputable section

/-! ### Hats -/

/-- The ramp rising towards the end `e`. -/
def ramp (e : Bool) : Prof := if e then lin else rlin

@[simp] theorem ev_ramp (e e' : Bool) : ev e (ramp e') = if e = e' then 1 else 0 := by
  cases e <;> cases e' <;> simp [ev, ramp]

theorem ramp_d (e : Bool) (x : ℝ) : (ramp e).d x = if e then 1 else -1 := by
  cases e <;> rfl

theorem ramp_sum (x : ℝ) : (ramp false).v x + (ramp true).v x = 1 := by
  simp [ramp, rlin_v]

/-- The corner coordinates as booleans. -/
def bx (a : Fin 4) : Bool := corX a = 1
def by' (a : Fin 4) : Bool := corY a = 1

/-- The hat of corner `a`. -/
def hatT (a : Fin 4) : H1 := H1.ten (ramp (bx a)) (ramp (by' a))

/-- A tensor given in the frame of side `s`. -/
def sten (s : Fin 4) (n t : Prof) : H1 := H1.ten (across s n t) (along s n t)

theorem tr_sten (s t : Fin 4) (n l : Prof) (d : Bf) :
    H1.tr t (sten s n l) d =
      ((wt t (across s n l) (along s n l) * (d * (along t (across s n l) (along s n l)).v).I :
        ℝ) : ℂ) := H1.tr_ten _ _ _ _

theorem ev_Z {l : Prof} (hl : l.Z) (e : Bool) : ev e l = 0 := by
  cases e <;> simp [ev, hl.1, hl.2]

/-- A half hat on side `s`. -/
def half (s : Fin 4) (l : Prof) : H1 := sten s (ramp (high s)) l

theorem tr_half {l : Prof} (hl : l.Z) (s t : Fin 4) (d : Bf) :
    H1.tr t (half s l) d = if t = s then ((d * l.v).I : ℂ) else 0 := by
  rw [half, tr_sten]
  rcases fin4 s with rfl | rfl | rfl | rfl <;> rcases fin4 t with rfl | rfl | rfl | rfl <;>
    simp [wt, along, across, vert, high, ev_Z hl]

theorem stokes_half {l : Prof} (hl : l.Z) (s : Fin 4) (f : H1) :
    wdg f.p f.q (half s l) = sgn s * f.tr s l.d := by
  rw [half, sten, stokes, Fin.sum_univ_four]
  rcases fin4 s with rfl | rfl | rfl | rfl <;>
    simp [wt, along, across, vert, high, ev_Z hl]

theorem I_mul_ramp_d (e : Bool) (a : Bf) : (a * (ramp e).d).I = (if e then 1 else -1) * a.I := by
  rw [← Bf.I_smul]; exact Bf.I_congr fun x _ => by rw [Bf.mul_apply, ramp_d]; simp [mul_comm]

theorem tr_ramp_d (s : Fin 4) (f : H1) (e : Bool) :
    f.tr s (ramp e).d = (if e then 1 else -1) * f.tr s o1 := by
  rw [H1.tr, H1.tr, tx_congr _ _ _ (b' := o1.smul (if e then 1 else -1))
    (fun x _ => by rw [ramp_d]; simp), tx_smul_left]
  split_ifs <;> simp

/-- The bilinear function with corner values `v`. -/
def bil (v : Fin 4 → ℂ) : H1 := ∑ a, v a • hatT a

theorem tr_bil (v : Fin 4 → ℂ) (s : Fin 4) (d : Bf) :
    H1.tr s (bil v) d = v (sideLo s) * (d * rlin.v).I + v (sideHi s) * (d * lin.v).I := by
  rw [bil, H1.tr_sum, Fin.sum_univ_four]
  simp only [H1.tr_smul, hatT, H1.tr_ten]
  rcases fin4 s with rfl | rfl | rfl | rfl <;>
    simp [wt, along, across, vert, high, bx, by', corX, corY, sideLo, sideHi] <;>
    simp [ramp] <;> ring

theorem stokes_bil (v : Fin 4 → ℂ) (f : H1) :
    wdg f.p f.q (bil fun a => conj (v a)) =
      ∑ s, sgn s * f.tr s o1 * (v (sideHi s) - v (sideLo s)) := by
  rw [bil, wdg_sum_right]
  simp only [wdg_smul_right, Complex.conj_conj, hatT, stokes, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fin.sum_univ_four]
  rcases fin4 s with rfl | rfl | rfl | rfl <;>
    simp [wt, along, across, vert, high, bx, by', corX, corY, sideLo, sideHi, tr_ramp_d] <;> ring

theorem sgn_neg {s t : Fin 4} (h : s.1 < 2 ↔ ¬ t.1 < 2) : sgn t = -sgn s := by
  unfold sgn; split_ifs <;> simp_all

/-! ### Patches -/

section
variable {C : Type} (nb : Nbr C) (P : Finset C)

/-- Conformity. -/
def Cf (f : C → H1) : Prop :=
  ∀ c ∈ P, ∀ s, (nb c s).1 ∈ P → ∀ b, (f c).tr s b = (f (nb c s).1).tr (nb c s).2 b

/-- Conformity with zero boundary values. -/
def Cf0 (f : C → H1) : Prop :=
  Cf nb P f ∧ ∀ c ∈ P, ∀ s, (nb c s).1 ∉ P → ∀ b, (f c).tr s b = 0

/-- The wedge form on `P`. -/
def W (p q : C → L2s) (g : C → H1) : ℂ := ∑ c ∈ P, wdg (p c) (q c) (g c)

variable {nb P}

open Classical in
/-- Reindexing a sum over interior sides. -/
theorem sum_nb (hG : Good nb P) (X : C → Fin 4 → ℂ) :
    ∑ c ∈ P, ∑ s, (if (nb c s).1 ∈ P then X (nb c s).1 (nb c s).2 else 0) =
      ∑ c ∈ P, ∑ s, (if (nb c s).1 ∈ P then X c s else 0) := by
  rw [← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun x => nb x.1 x.2) (fun x => nb x.1 x.2) ?_ ?_ ?_ ?_ fun _ _ => rfl
  all_goals
    rintro ⟨c, s⟩ h
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at h ⊢
    simp [hG.inv c h.1 s h.2, h]

open Classical in
/-- Cancellation of matching side terms. -/
theorem sum_cancel (hG : Good nb P) (X : C → Fin 4 → ℂ)
    (h1 : ∀ c ∈ P, ∀ s, (nb c s).1 ∈ P → X (nb c s).1 (nb c s).2 = X c s)
    (h0 : ∀ c ∈ P, ∀ s, (nb c s).1 ∉ P → X c s = 0) :
    ∑ c ∈ P, ∑ s, sgn s * X c s = 0 := by
  have e : ∑ c ∈ P, ∑ s, sgn s * X c s =
      ∑ c ∈ P, ∑ s, (if (nb c s).1 ∈ P then sgn s * X c s else 0) :=
    Finset.sum_congr rfl fun c hc => Finset.sum_congr rfl fun s _ => by
      split_ifs with h
      · rfl
      · rw [h0 c hc s h, mul_zero]
  have e2 : ∑ c ∈ P, ∑ s, (if (nb c s).1 ∈ P then sgn (nb c s).2 * X (nb c s).1 (nb c s).2
      else 0) = ∑ c ∈ P, ∑ s, -(if (nb c s).1 ∈ P then sgn s * X c s else 0) :=
    Finset.sum_congr rfl fun c hc => Finset.sum_congr rfl fun s _ => by
      split_ifs with h
      · rw [h1 c hc s h, sgn_neg (hG.orient c hc s h)]; ring
      · simp
  have := sum_nb hG fun c s => sgn s * X c s
  simp only [Finset.sum_neg_distrib] at e2
  rw [e]
  linear_combination (e2 - this) / 2

/-! ### Constancy -/

theorem const_patch (hG : Good nb P) (f : C → H1) (hf : Cf nb P f)
    (h0 : ∀ c ∈ P, (f c).p = 0 ∧ (f c).q = 0) : ∃ z : ℂ, ∀ c ∈ P, f c = z • H1.one := by
  have hc : ∀ c ∈ P, f c = mean (f c).u • H1.one := fun c hc =>
    H1.eq_of_grad_zero (h0 c hc).1 (h0 c hc).2
  have ht : ∀ c ∈ P, ∀ s, (f c).tr s o1 = mean (f c).u := fun c h s => by
    conv_lhs => rw [hc c h]
    simp [H1.tr_smul, H1.tr_one]
  rcases P.eq_empty_or_nonempty with rfl | ⟨c0, hc0⟩
  · exact ⟨0, by simp⟩
  refine ⟨mean (f c0).u, fun c h => ?_⟩
  rw [hc c h, hG.conn (fun c => mean (f c).u) (fun c h s hs => by
    rw [← ht c h s, ← ht _ hs (nb c s).2, hf c h s hs]) c h c0 hc0]

/-! ### Friedrichs -/

/-- The size of the gradient. -/
def gn (f : H1) : ℝ := ‖f.p‖ + ‖f.q‖

theorem gn_nonneg (f : H1) : 0 ≤ gn f := by unfold gn; positivity

theorem gn_le {g : C → H1} {c : C} (hc : c ∈ P) : gn (g c) ≤ ∑ c ∈ P, gn (g c) :=
  Finset.single_le_sum (f := fun c => gn (g c)) (fun c _ => gn_nonneg _) hc

theorem mean_le_of_bdry (hG : Good nb P) : ∀ c ∈ P, ∃ K : ℝ, 0 ≤ K ∧ ∀ g, Cf0 nb P g →
    ‖mean (g c).u‖ ≤ K * ∑ c ∈ P, gn (g c) := by
  refine hG.bdry _ (fun c hc s hs => ⟨1, zero_le_one, fun g hg => ?_⟩)
    (fun c hc s hs ⟨K, hK, h⟩ => ⟨K + 2, by positivity, fun g hg => ?_⟩)
  · have := (g c).norm_tr_sub_le s
    rw [hg.2 c hc s hs, zero_sub, norm_neg] at this
    rw [one_mul]; exact this.trans (gn_le hc)
  · have h1 := (g c).norm_tr_sub_le s
    have h2 := (g (nb c s).1).norm_tr_sub_le (nb c s).2
    rw [← hg.1 c hc s hs] at h2
    have h3 := h g hg
    have h4 := gn_le (g := g) hc
    have h5 := gn_le (g := g) hs
    have h6 := norm_sub_le_norm_sub_add_norm_sub (mean (g (nb c s).1).u) ((g c).tr s o1)
      (mean (g c).u)
    have h7 := norm_le_norm_sub_add (mean (g (nb c s).1).u) (mean (g c).u)
    rw [norm_sub_rev] at h2
    unfold gn at h4 h5 ⊢
    unfold gn at h3
    linarith

theorem dirich_patch (hG : Good nb P) : ∃ K : ℝ, ∀ g, Cf0 nb P g →
    ∑ c ∈ P, ‖g c‖ ^ 2 ≤ K * ∑ c ∈ P, (‖(g c).p‖ ^ 2 + ‖(g c).q‖ ^ 2) := by
  classical
  choose! K hK h using mean_le_of_bdry hG
  refine ⟨(∑ c ∈ P, (K c + 2) ^ 2) * (2 * P.card), fun g hg => ?_⟩
  set G := ∑ c ∈ P, gn (g c)
  have hG2 : G ^ 2 ≤ 2 * P.card * ∑ c ∈ P, (‖(g c).p‖ ^ 2 + ‖(g c).q‖ ^ 2) := by
    refine sq_sum_le_card_mul_sum_sq.trans ?_
    rw [mul_comm 2, mul_assoc, Finset.mul_sum _ _ 2]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ?_) (by positivity)
    unfold gn; nlinarith [sq_nonneg (‖(g c).p‖ - ‖(g c).q‖)]
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hG2 (by positivity))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun c hc => ?_
  rw [← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  have h1 := wirtinger (g c).dx (g c).dy
  have h2 := norm_le_norm_sub_add (g c).u (mean (g c).u • tp o1 o1)
  rw [norm_smul, norm_tp_one, mul_one] at h2
  have h3 := h c hc g hg
  have h4 := gn_le (g := g) hc
  have h5 : ‖g c‖ ≤ ‖(g c).u‖ + ‖(g c).p‖ + ‖(g c).q‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), H1.norm_sq]
    nlinarith [norm_nonneg (g c).u, norm_nonneg (g c).p, norm_nonneg (g c).q]
  change _ ≤ K c * G at h3
  change _ ≤ G at h4
  unfold gn at h4
  linarith

/-! ### Poincaré -/

open Classical in
/-- A family supported on one square. -/
def sgl (c : C) (x : H1) : C → H1 := fun c' => if c' = c then x else 0

theorem W_sgl {c : C} (hc : c ∈ P) (p q : C → L2s) (x : H1) :
    W P p q (sgl c x) = wdg (p c) (q c) x := by
  rw [W, Finset.sum_eq_single c (fun c' _ h => by simp [sgl, h, wdg]) (fun h => absurd hc h)]
  simp [sgl]

theorem W_add (p q : C → L2s) (g g' : C → H1) : W P p q (g + g') = W P p q g + W P p q g' := by
  simp only [W, Pi.add_apply, wdg_add_right, Finset.sum_add_distrib]

theorem tr_ten_Z {a b : Prof} (ha : a.Z) (hb : b.Z) (s : Fin 4) (d : Bf) :
    H1.tr s (H1.ten a b) d = 0 := by
  rw [H1.tr_ten]; unfold wt along across; split_ifs <;> simp [ev_Z ha, ev_Z hb]

theorem tr_sgl_zero {c : C} {x : H1} (c' : C) (s : Fin 4) (b : Bf)
    (h : c' = c → x.tr s b = 0) : H1.tr s (sgl c x c') b = 0 := by
  unfold sgl; split_ifs with e
  · exact h e
  · exact H1.tr_zero _ _

theorem cf0_sgl {a b : Prof} (ha : a.Z) (hb : b.Z) (c : C) : Cf0 nb P (sgl c (H1.ten a b)) := by
  have := fun c' s b => tr_sgl_zero (c := c) c' s b fun _ => tr_ten_Z ha hb s b
  exact ⟨fun _ _ _ _ _ => by rw [this, this], fun _ _ _ _ _ => this _ _ _⟩

open Classical in
theorem tr_sgl_half {l : Prof} (hl : l.Z) (c c' : C) (s t : Fin 4) (b : Bf) :
    H1.tr t (sgl c (half s l) c') b = if (c', t) = (c, s) then ((b * l.v).I : ℂ) else 0 := by
  unfold sgl
  by_cases e : c' = c
  · simp [e, tr_half hl]
  · simp [e, H1.tr_zero]

theorem cf0_half (hG : Good nb P) {c : C} (hc : c ∈ P) {s : Fin 4} (hs : (nb c s).1 ∈ P)
    {l : Prof} (hl : l.Z) :
    Cf0 nb P (sgl c (half s l) + sgl (nb c s).1 (half (nb c s).2 l)) := by
  classical
  simp only [Cf0, Cf, Pi.add_apply, H1.tr_add, tr_sgl_half hl, Prod.mk.eta]
  have inv := hG.inv c hc s hs
  refine ⟨fun c' hc' t ht b => ?_, fun c' _ t ht b => ?_⟩
  · have e1 : nb c' t = (c, s) ↔ (c', t) = nb c s :=
      ⟨fun h => (hG.inv c' hc' t ht).symm.trans (congrArg (fun x : C × Fin 4 => nb x.1 x.2) h),
        fun h => by obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact inv⟩
    have e2 : nb c' t = nb c s ↔ (c', t) = (c, s) :=
      ⟨fun h => by rw [← inv, ← h]; exact (hG.inv c' hc' t ht).symm,
        fun h => by obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rfl⟩
    simp only [e1, e2, add_comm]
  · rw [ite_eq_right, ite_eq_right, add_zero]
    · rintro h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rw [inv] at ht; exact ht hc
    · rintro ⟨⟩; exact ht hs

theorem cf0_bil {v : C → Fin 4 → ℂ} (hv : VMatch0 nb P v) :
    Cf0 nb P fun c => bil fun a => conj (v c a) := by
  refine ⟨fun c hc s hs b => ?_, fun c hc s hs b => ?_⟩
  · simp only [tr_bil, (hv.1 c hc s hs).1, (hv.1 c hc s hs).2]
  · simp [tr_bil, (hv.2 c hc s hs).1, (hv.2 c hc s hs).2]

theorem tr_anti_d (s : Fin 4) (f : H1) (b : Bf) :
    f.tr s (anti b).d = f.tr s b - b.I * f.tr s o1 := by
  rw [anti_d, H1.tr, tx_sub_left, tx_const]; rfl

open Classical in
theorem poinc_patch (hG : Good nb P) (p q : C → L2s)
    (hW : ∀ g, Cf0 nb P g → W P p q g = 0) :
    ∃ f : C → H1, Cf nb P f ∧ ∀ c ∈ P, (f c).p = p c ∧ (f c).q = q c := by
  have loc : ∀ c ∈ P, ∃ f : H1, f.p = p c ∧ f.q = q c := fun c hc => by
    obtain ⟨u, hu, hu'⟩ := poinc1 (p := p c) (q := q c) fun a b ha hb => by
      have := hW _ (cf0_sgl ha hb c)
      rwa [W_sgl hc, wdg_ten, sub_eq_zero] at this
    exact ⟨H1.mk u _ _ hu hu', by simp⟩
  choose! f hf using loc
  have hW' : ∀ g, Cf0 nb P g → W P (fun c => (f c).p) (fun c => (f c).q) g = 0 := fun g hg => by
    rw [← hW g hg]
    exact Finset.sum_congr rfl fun c hc => by simp only [(hf c hc).1, (hf c hc).2]
  set κ : C → Fin 4 → ℂ := fun c s => (f c).tr s o1 - (f (nb c s).1).tr (nb c s).2 o1 with hκ
  have jump : ∀ c ∈ P, ∀ s, (nb c s).1 ∈ P → ∀ b,
      (f c).tr s b - (f (nb c s).1).tr (nb c s).2 b = b.I * κ c s := fun c hc s hs b => by
    have := hW' _ (cf0_half hG hc hs (anti_Z b))
    rw [W_add, W_sgl hc, W_sgl hs, stokes_half (anti_Z b), stokes_half (anti_Z b),
      sgn_neg (hG.orient c hc s hs), tr_anti_d, tr_anti_d] at this
    have hne : sgn s ≠ 0 := by unfold sgn; split_ifs <;> simp
    apply mul_left_cancel₀ hne
    simp only [hκ]
    linear_combination this
  obtain ⟨z, hz⟩ := hG.flat κ (fun c hc s hs => by simp only [hκ, hG.inv c hc s hs]; ring)
    fun v hv => by
      have := hW' _ (cf0_bil hv)
      simp only [W, stokes_bil] at this
      set X : C → Fin 4 → ℂ := fun c s => (f c).tr s o1 * (v c (sideHi s) - v c (sideLo s))
      have h0 : ∀ c ∈ P, ∀ s, (nb c s).1 ∉ P → v c (sideHi s) - v c (sideLo s) = 0 :=
        fun c hc s hs => by rw [(hv.2 c hc s hs).1, (hv.2 c hc s hs).2, sub_zero]
      have e1 : ∑ c ∈ P, ∑ s, sgn s * (f c).tr s o1 * (v c (sideHi s) - v c (sideLo s)) =
          ∑ c ∈ P, ∑ s, (if (nb c s).1 ∈ P then sgn s * X c s else 0) :=
        Finset.sum_congr rfl fun c hc => Finset.sum_congr rfl fun s _ => by
          split_ifs with h
          · simp only [X]; ring
          · rw [h0 c hc s h, mul_zero]
      have e2 : circ P κ v = ∑ c ∈ P, ∑ s, ((if (nb c s).1 ∈ P then sgn s * X c s else 0) +
          if (nb c s).1 ∈ P then sgn (nb c s).2 * X (nb c s).1 (nb c s).2 else 0) :=
        Finset.sum_congr rfl fun c hc => Finset.sum_congr rfl fun s _ => by
          split_ifs with h
          · simp only [X, hκ, sgn_neg (hG.orient c hc s h), (hv.1 c hc s h).1,
              (hv.1 c hc s h).2]; ring
          · rw [h0 c hc s h]; simp
      simp only [Finset.sum_add_distrib] at e2
      have e3 := sum_nb hG fun c s => sgn s * X c s
      rw [e1] at this
      linear_combination e2 + e3 + 2 * this
  refine ⟨fun c => f c - z c • H1.one, fun c hc s hs b => ?_, fun c hc => by simp [hf c hc]⟩
  simp only [H1.tr_sub, H1.tr_smul, H1.tr_one]
  have := jump c hc s hs b
  rw [hz c hc s hs] at this
  linear_combination this

end
end
end GapLabelling.Sobolev
end
