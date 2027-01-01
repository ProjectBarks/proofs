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

public import GapLabelling.Sobolev.Nodes
public import GapLabelling.Sobolev.Conv
public import GapLabelling.Sobolev.Trans

@[expose] public section

section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace GapLabelling.Sobolev

open GapLabelling.Oper GapLabelling.Shared MeasureTheory Set Filter Topology ContinuousLinearMap Prof Finset
open scoped InnerProductSpace ENNReal ComplexConjugate

noncomputable section

/-! ### Shared corner values -/

open Classical in
theorem exists_merge {Z : Type} (x : Z → ℂ) {B : ℝ} (hB : 0 ≤ B) (E : Finset (Z × Z))
    (hE : ∀ e ∈ E, ‖x e.1 - x e.2‖ ≤ B) :
    ∃ γ : Z → ℂ, (∀ e ∈ E, γ e.1 = γ e.2) ∧ ∀ z, ‖γ z - x z‖ ≤ 4 ^ E.card * B := by
  induction E using Finset.induction_on with
  | empty => exact ⟨x, by simp, fun z => by simpa using hB⟩
  | insert e E he ih =>
    obtain ⟨γ, hγ, hd⟩ := ih fun e he => hE e (mem_insert_of_mem he)
    rw [card_insert_of_notMem he, pow_succ]
    have h1 : B ≤ 4 ^ E.card * B := le_mul_of_one_le_left hB (one_le_pow₀ (by norm_num))
    refine ⟨fun z => if γ z = γ e.2 then γ e.1 else γ z, fun e' he' => ?_, fun z => ?_⟩
    · rcases mem_insert.1 he' with rfl | he'
      · simp
      · simp only [hγ e' he']
    · dsimp only
      split_ifs with h
      · have a1 := hd e.1
        have a2 := hE e (mem_insert_self _ _)
        have a3 := hd e.2
        have a4 := hd z
        rw [norm_sub_rev] at a3
        rw [h] at a4
        have := norm_sub_le_norm_sub_add_norm_sub (γ e.1) (x e.1) (x z)
        have := norm_sub_le_norm_sub_add_norm_sub (x e.1) (x e.2) (x z)
        have := norm_sub_le_norm_sub_add_norm_sub (x e.2) (γ e.2) (x z)
        linarith
      · linarith [hd z]

/-! ### Weak convergence of interpolants -/

theorem gx_tendsto {u p : L2s} (h : Dx u p) (n : ℕ → ℕ → ℕ → ℂ) {K : ℝ}
    (hK : ∀ m, Qd (NN m) u (n m) ≤ K) (w : L2s) :
    Tendsto (fun m => ⟪w, gx (NN m) (n m) - p⟫_ℂ) atTop (𝓝 0) := by
  refine weak_tendsto (M := 4 * (8 * K + ‖p‖ ^ 2)) (K := 8 * (K + ‖p‖ ^ 2)) (fun m => ?_)
    (fun m k l hk hl => (gx_sub_le h (n m) hk hl).trans ?_) w
  · have h1 := norm_gx_le (N := NN m) u (n m)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (gx (NN m) (n m)) p) 2
    have := hK m
    nlinarith [sq_nonneg (‖gx (NN m) (n m)‖ - ‖p‖), sq_nonneg ‖p‖,
      sq_nonneg ‖gx (NN m) (n m)‖]
  · have := hK m; gcongr

theorem wdg_swap (f g : H1) : wdg f.p f.q g = -conj (wdg g.p g.q f) := by
  simp only [wdg, map_sub, inner_conj_symm]; ring

theorem wdg_tendsto (f g : H1) (n : ℕ → ℕ → ℕ → ℂ) {K : ℝ}
    (hK : ∀ m, Qd (NN m) f.u (n m) ≤ K) :
    Tendsto (fun m => wdg (itp (NN m) (n m)).p (itp (NN m) (n m)).q g - wdg f.p f.q g) atTop
      (𝓝 0) := by
  have h1 := gx_tendsto f.dx n hK g.q
  have h2 := gx_tendsto ((dy_iff _ _).1 f.dy) (fun m i j => n m j i)
    (fun m => (Qd_swp _ _).trans_le (hK m)) (swp g.p)
  have := h1.sub h2
  rw [sub_zero] at this
  refine this.congr fun m => ?_
  have e : ⟪swp g.p, (gx (NN m) fun i j => n m j i)⟫_ℂ = ⟪g.p, (itp (NN m) (n m)).q⟫_ℂ := by
    rw [← inner_swp g.p, itp_flip, swp_swp]
  rw [inner_sub_right, inner_sub_right, inner_swp, e, wdg, wdg, p_itp]; ring

/-! ### Patches -/

section
variable {C : Type} {nb : Nbr C} {P : Finset C}

/-- Total size of the gradient. -/
def GP (P : Finset C) (f : C → H1) : ℝ := ∑ c ∈ P, (‖(f c).p‖ ^ 2 + ‖(f c).q‖ ^ 2)

theorem GP_nonneg (f : C → H1) : 0 ≤ GP P f := sum_nonneg fun _ _ => by positivity

theorem le_GP (f : C → H1) {c : C} (hc : c ∈ P) : ‖(f c).p‖ ^ 2 + ‖(f c).q‖ ^ 2 ≤ GP P f :=
  single_le_sum (f := fun c => ‖(f c).p‖ ^ 2 + ‖(f c).q‖ ^ 2) (fun _ _ => by positivity) hc

open Classical in
/-- Pairs of identified corners. -/
def cedges (nb : Nbr C) (P : Finset C) : Finset ((C × Fin 4) × C × Fin 4) :=
  ((P ×ˢ (univ : Finset (Fin 4 × Bool))).filter fun x => (nb x.1 x.2.1).1 ∈ P).image fun x =>
    ((x.1, scor x.2.1 x.2.2), ((nb x.1 x.2.1).1, scor (nb x.1 x.2.1).2 x.2.2))

theorem mem_cedges {c : C} (hc : c ∈ P) {s : Fin 4} (hs : (nb c s).1 ∈ P) (e : Bool) :
    ((c, scor s e), ((nb c s).1, scor (nb c s).2 e)) ∈ cedges nb P := by
  classical
  exact mem_image.2 ⟨(c, s, e), by simp [hc, hs], rfl⟩

theorem exists_corners (N : ℕ) [NeZero N] {f : C → H1} (hf : Cf nb P f) :
    ∃ γ : C → Fin 4 → ℂ, VMatch nb P γ ∧ ∀ c ∈ P, ∀ a,
      ‖γ c a - cav N (f c) a‖ ^ 2 ≤ (4 ^ (cedges nb P).card * (2 * (GP P f + 1))) ^ 2 := by
  classical
  have hG := GP_nonneg (P := P) f
  have one : ∀ c ∈ P, ∀ s e, ‖ctr N (f c) s e - cav N (f c) (scor s e)‖ ≤ GP P f + 1 :=
    fun c hc s e => by
      nlinarith [ctr_sub_cav (N := N) (f c) s e, le_GP f hc,
        sq_nonneg (‖ctr N (f c) s e - cav N (f c) (scor s e)‖ - 1)]
  obtain ⟨γ, hγ, hd⟩ := exists_merge (fun z : C × Fin 4 => cav N (f z.1) z.2)
    (B := 2 * (GP P f + 1)) (by positivity) (cedges nb P) fun e he => by
      obtain ⟨⟨c, s, e⟩, hx, rfl⟩ := mem_image.1 he
      obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
      have hx := And.intro (mem_product.1 hx1).1 hx2
      dsimp only
      have h1 := one c hx.1 s e
      have h2 := one _ hx.2 (nb c s).2 e
      rw [norm_sub_rev] at h1
      rw [ctr, ← hf c hx.1 s hx.2] at h2
      have := norm_sub_le_norm_sub_add_norm_sub (cav N (f c) (scor s e)) (ctr N (f c) s e)
        (cav N (f (nb c s).1) (scor (nb c s).2 e))
      unfold ctr at this h1
      linarith
  exact ⟨fun c a => γ (c, a), fun c hc s hs => ⟨hγ _ (mem_cedges hc hs false),
    hγ _ (mem_cedges hc hs true)⟩, fun c _ a => pow_le_pow_left₀ (norm_nonneg _) (hd _) 2⟩

theorem W_itp (hG : Good nb P) {N : ℕ} [NeZero N] {f g : C → H1} (hf : Cf nb P f)
    (hg : Cf0 nb P g) {γ : C → Fin 4 → ℂ} (hγ : VMatch nb P γ) :
    ∑ c ∈ P, wdg (itp N (nd N (f c) (γ c))).p (itp N (nd N (f c) (γ c))).q (g c) = 0 := by
  simp only [fun c => wdg_swap (itp N (nd N (f c) (γ c))) (g c), sum_neg_distrib, ← map_sum,
    wdg_itp]
  rw [sum_cancel hG _ (fun c hc s hs => sum_congr rfl fun k _ => ?_)
    fun c hc s hs => sum_eq_zero fun k _ => by rw [hg.2 c hc s hs, mul_zero]]
  · simp
  · simp only [sd_nd, (hγ c hc s hs).1, (hγ c hc s hs).2, hf c hc s hs, hg.1 c hc s hs]

/-- Uniform bound on the discrepancy. -/
def KP (nb : Nbr C) (P : Finset C) (f : C → H1) : ℝ :=
  64 * GP P f + 16 * (4 ^ (cedges nb P).card * (2 * (GP P f + 1))) ^ 2

theorem exists_nodes {f : C → H1} (hf : Cf nb P f) (m : ℕ) :
    ∃ γ : C → Fin 4 → ℂ, VMatch nb P γ ∧
      ∀ c ∈ P, Qd (NN m) (f c).u (nd (NN m) (f c) (γ c)) ≤ KP nb P f := by
  obtain ⟨γ, hγ, hd⟩ := exists_corners (NN m) hf
  refine ⟨γ, hγ, fun c hc => (Qd_nd_le (two_le_NN m) (f c) (γ c) (sq_nonneg _) (hd c hc)).trans ?_⟩
  have := le_GP f hc
  unfold KP; linarith

/-- Green's identity on a good patch. -/
theorem green_patch (hG : Good nb P) (f g : C → H1) (hf : Cf nb P f) (hg : Cf0 nb P g) :
    W P (fun c => (f c).p) (fun c => (f c).q) g = 0 := by
  choose γ hγ hK using exists_nodes hf
  have h : Tendsto (fun m => ∑ c ∈ P,
      (wdg (itp (NN m) (nd (NN m) (f c) (γ m c))).p (itp (NN m) (nd (NN m) (f c) (γ m c))).q (g c) -
        wdg (f c).p (f c).q (g c))) atTop (𝓝 (∑ c ∈ P, (0 : ℂ))) :=
    tendsto_finsetSum P fun c hc =>
      wdg_tendsto (f c) (g c) (fun m => nd (NN m) (f c) (γ m c)) fun m => hK m c hc
  simp only [sum_sub_distrib, W_itp hG hf hg (hγ _), sum_const_zero, zero_sub] at h
  exact neg_eq_zero.1 (tendsto_nhds_unique (tendsto_const_nhds (x := -W P (fun c => (f c).p) (fun c => (f c).q) g)) h)

end

theorem modelExists_of (h : PatchesGood) : ModelExists :=
  ⟨⟨sqM, sqM_valid, fun D R k d P hP => exact_of (h D R k d P hP) (green_patch (h D R k d P hP))⟩⟩

end
end GapLabelling.Sobolev
end
