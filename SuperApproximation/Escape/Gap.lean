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

public import SuperApproximation.Escape.Furstenberg
public import SuperApproximation.Expansion.Expectation

/-!
# Spectral gap on a discrete orbit space

If a compact metrizable `G`-space carries no invariant probability measure, then the
transition probabilities of the random walk driven by a symmetric generating set decay
exponentially, uniformly in the endpoints. Applied to projective space under the hypotheses
of Furstenberg's lemma, this gives exponential escape on lines.
-/

@[expose] public section

set_option linter.all false

namespace Calculus.Esc

open Finset Filter MeasureTheory Expansion
open scoped Topology ENNReal BoundedContinuousFunction

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.openClassical false

noncomputable section

open Classical

/-- A left action of `G` on `X`. -/
structure Act (G X : Type*) [Group G] where
  toFun : G → X → X
  one : ∀ x, toFun 1 x = x
  mul : ∀ g h x, toFun (g * h) x = toFun g (toFun h x)

/-- `f` vanishes outside `A`. -/
def Supp {X : Type*} (A : Finset X) (f : X → ℝ) : Prop := ∀ x, x ∉ A → f x = 0

/-- The sum of a finitely supported function. -/
def tot {X : Type*} (f : X → ℝ) : ℝ := ∑ᶠ x, f x

/-- The `ℓ²` inner product. -/
def dot {X : Type*} (f g : X → ℝ) : ℝ := tot fun x => f x * g x

theorem Supp.mono {X : Type*} {A B : Finset X} {f : X → ℝ} (h : Supp A f) (hAB : A ⊆ B) :
    Supp B f := fun x hx => h x fun h' => hx (hAB h')

theorem Supp.tot_eq {X : Type*} {A : Finset X} {f : X → ℝ} (h : Supp A f) :
    tot f = ∑ x ∈ A, f x :=
  finsum_eq_sum_of_support_subset f fun x hx => by
    by_contra h'; exact hx (h x h')

theorem Supp.dot_eq {X : Type*} {A : Finset X} {f : X → ℝ} (h : Supp A f) (g : X → ℝ) :
    dot f g = ∑ x ∈ A, f x * g x :=
  Supp.tot_eq fun x hx => by rw [h x hx, zero_mul]

theorem dot_comm {X : Type*} (f g : X → ℝ) : dot f g = dot g f := by
  simp only [dot, mul_comm]

namespace Act
variable {G X : Type*} [Group G] (a : Act G X)

theorem inv_apply (g : G) (x : X) : a.toFun g⁻¹ (a.toFun g x) = x := by
  rw [← a.mul, inv_mul_cancel, a.one]

theorem apply_inv (g : G) (x : X) : a.toFun g (a.toFun g⁻¹ x) = x := by
  rw [← a.mul, mul_inv_cancel, a.one]

theorem eq_inv_iff (g : G) (x y : X) : a.toFun g x = y ↔ x = a.toFun g⁻¹ y := by
  constructor
  · rintro rfl; exact (a.inv_apply g x).symm
  · rintro rfl; exact a.apply_inv g y

/-- The translate of a function. -/
def sh (g : G) (f : X → ℝ) : X → ℝ := fun x => f (a.toFun g⁻¹ x)

theorem Supp.sh {A : Finset X} {f : X → ℝ} (h : Supp A f) (g : G) :
    Supp (A.image (a.toFun g)) (a.sh g f) := fun x hx =>
  h _ fun h' => hx (mem_image.2 ⟨_, h', a.apply_inv g x⟩)

theorem tot_sh (g : G) (f : X → ℝ) : tot (a.sh g f) = tot f :=
  finsum_comp_equiv (⟨a.toFun g⁻¹, a.toFun g, a.apply_inv g, a.inv_apply g⟩ : X ≃ X) (f := f)

theorem dot_sh (g : G) (f k : X → ℝ) : dot (a.sh g f) k = dot f (a.sh g⁻¹ k) := by
  unfold dot
  rw [← a.tot_sh g⁻¹ fun x => a.sh g f x * k x]
  simp only [tot, sh, inv_inv, a.inv_apply]

/-- The averaging operator of the walk. -/
def avg (Ω : Finset G) (f : X → ℝ) : X → ℝ := fun x => (∑ s ∈ Ω, a.sh s f x) / #Ω

/-- The one-step neighbourhood of `A`, including `A`. -/
def nb (Ω : Finset G) (A : Finset X) : Finset X := A ∪ Ω.biUnion fun s => A.image (a.toFun s)

theorem subset_nb (Ω : Finset G) (A : Finset X) : A ⊆ a.nb Ω A := subset_union_left

theorem supp_sh_nb {Ω : Finset G} {A : Finset X} {f : X → ℝ} (h : Supp A f) {s : G}
    (hs : s ∈ Ω) : Supp (a.nb Ω A) (a.sh s f) :=
  (Supp.sh a h s).mono fun x hx => mem_union_right _ (mem_biUnion.2 ⟨s, hs, hx⟩)

theorem supp_avg {Ω : Finset G} {A : Finset X} {f : X → ℝ} (h : Supp A f) :
    Supp (a.nb Ω A) (a.avg Ω f) := fun x hx => by
  rw [avg, sum_eq_zero fun s hs => a.supp_sh_nb h hs x hx, zero_div]

theorem dot_avg {Ω : Finset G} {A : Finset X} {k : X → ℝ} (h : Supp A k) (f : X → ℝ) :
    dot (a.avg Ω f) k = (∑ s ∈ Ω, dot (a.sh s f) k) / #Ω := by
  rw [dot_comm, h.dot_eq]
  simp only [fun s => (dot_comm (a.sh s f) k).trans (h.dot_eq _)]
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [avg, mul_div_assoc', mul_sum]

theorem dot_avg_symm {Ω : Finset G} (hs : ∀ g ∈ Ω, g⁻¹ ∈ Ω) {A B : Finset X} {f k : X → ℝ}
    (hf : Supp A f) (hk : Supp B k) : dot (a.avg Ω f) k = dot (a.avg Ω k) f := by
  rw [a.dot_avg hk, a.dot_avg hf]
  congr 1
  refine sum_nbij' (·⁻¹) (·⁻¹) hs hs (fun _ _ => inv_inv _) (fun _ _ => inv_inv _)
    fun s _ => ?_
  rw [a.dot_sh, dot_comm]

theorem avg_le_abs (Ω : Finset G) (f : X → ℝ) (x : X) :
    |a.avg Ω f x| ≤ a.avg Ω (fun y => |f y|) x := by
  rw [avg, avg, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

/-- The quadratic form of the averaging operator is bounded by `θ`. -/
def FormGap (Ω : Finset G) (θ : ℝ) : Prop :=
  ∀ (A : Finset X) (f : X → ℝ), Supp A f → dot (a.avg Ω f) f ≤ θ * dot f f

/-- From a bound on the quadratic form to a bound on the operator. -/
theorem FormGap.sq_le {Ω : Finset G} (hs : ∀ g ∈ Ω, g⁻¹ ∈ Ω) {θ : ℝ} (hθ : 0 ≤ θ)
    (hθ1 : θ ≤ 1) (H : a.FormGap Ω θ) {A : Finset X} {f : X → ℝ} (hf : Supp A f) :
    dot (a.avg Ω f) (a.avg Ω f) ≤ θ * dot f f := by
  set W := a.nb Ω A
  have hF : Supp W f := hf.mono (a.subset_nb Ω A)
  set k := a.avg Ω f with hk
  have hK : Supp W k := a.supp_avg hf
  have habs : ∀ u : X → ℝ, Supp W u →
      |∑ x ∈ W, a.avg Ω u x * u x| ≤ θ * ∑ x ∈ W, u x * u x := fun u hu => by
    have hu' : Supp W fun y => |u y| := fun x hx => by simp [hu x hx]
    have := H W _ hu'
    rw [dot_comm, hu'.dot_eq, hu'.dot_eq] at this
    simp only [abs_mul_abs_self] at this
    refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum fun x _ => ?_) this)
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (a.avg_le_abs Ω u x) (abs_nonneg _)
  have hlin : ∀ c x, a.avg Ω (fun y => f y + c * k y) x = k x + c * a.avg Ω k x := fun c x => by
    simp only [hk, avg, sh, sum_add_distrib, ← mul_sum]; ring
  have h1 := (abs_le.1 (habs (fun y => f y + 1 * k y) fun x hx => by
    simp [hF x hx, hK x hx])).2
  have h2 := (abs_le.1 (habs (fun y => f y + (-1) * k y) fun x hx => by
    simp [hF x hx, hK x hx])).1
  simp only [hlin] at h1 h2
  have e1 : ∑ x ∈ W, (k x + 1 * a.avg Ω k x) * (f x + 1 * k x) -
      ∑ x ∈ W, (k x + (-1) * a.avg Ω k x) * (f x + (-1) * k x) =
      2 * (∑ x ∈ W, k x * k x) + 2 * ∑ x ∈ W, a.avg Ω k x * f x := by
    rw [← sum_sub_distrib, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  have e2 : ∑ x ∈ W, (f x + 1 * k x) * (f x + 1 * k x) +
      ∑ x ∈ W, (f x + (-1) * k x) * (f x + (-1) * k x) =
      2 * (∑ x ∈ W, f x * f x) + 2 * ∑ x ∈ W, k x * k x := by
    rw [← sum_add_distrib, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  have e3 : ∑ x ∈ W, a.avg Ω k x * f x = ∑ x ∈ W, k x * k x := by
    rw [← hK.dot_eq, show k = a.avg Ω f from rfl, a.dot_avg_symm hs hf hK, dot_comm, hF.dot_eq]
    exact sum_congr rfl fun x _ => mul_comm _ _
  have hkk : 0 ≤ ∑ x ∈ W, k x * k x := sum_nonneg fun x _ => mul_self_nonneg _
  rw [hK.dot_eq, hF.dot_eq]
  rw [e3] at e1
  have e4 := congrArg (θ * ·) e2
  nlinarith

/-! ### Decay of transition probabilities -/

/-- The law of the walk started at `x` after `n` steps. -/
def law (Ω : Finset G) (n : ℕ) (x y : X) : ℝ := pr Ω n fun g => a.toFun g x = y

theorem wex_succ (Ω : Finset G) (n : ℕ) (f : G → ℝ) :
    wex Ω (n + 1) f = (∑ s ∈ Ω, wex Ω n fun g => f (s * g)) / #Ω := by
  unfold wex
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => (Ω : Type _)).sum_comp, Fintype.sum_prod_type,
    ← sum_coe_sort Ω]
  simp [Fin.consEquiv, wprod_cons, sum_div, div_div, pow_succ]

theorem law_succ (Ω : Finset G) (n : ℕ) (x : X) : a.law Ω (n + 1) x = a.avg Ω (a.law Ω n x) := by
  funext y
  rw [law, pr, wex_succ, avg]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  unfold sh law pr; exact wex_congr fun g _ => bit_congr (by rw [a.mul, a.eq_inv_iff])

theorem law_zero (Ω : Finset G) (x y : X) : a.law Ω 0 x y = bit (x = y) := by
  simp [law, pr, wex, wprod, a.one]

theorem supp_law (Ω : Finset G) (n : ℕ) (x : X) :
    Supp ((walkSupp Ω n).image fun g => a.toFun g x) (a.law Ω n x) := fun y hy =>
  pr_eq_zero fun g hg e => hy (mem_image.2 ⟨g, hg, e⟩)

theorem law_le {Ω : Finset G} (hs : ∀ g ∈ Ω, g⁻¹ ∈ Ω) {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (H : a.FormGap Ω θ) (n : ℕ) (x y : X) : a.law Ω n x y ^ 2 ≤ θ ^ n := by
  have key : ∀ n, dot (a.law Ω n x) (a.law Ω n x) ≤ θ ^ n := fun n => by
    induction n with
    | zero =>
      have : Supp {x} (a.law Ω 0 x) := fun z hz => by
        rw [law_zero, bit_neg fun e => hz (by rw [e]; simp)]
      rw [this.dot_eq]; simp [law_zero, bit]
    | succ n ih =>
      rw [law_succ, pow_succ']
      exact (H.sq_le a hs hθ hθ1 (a.supp_law Ω n x)).trans (mul_le_mul_of_nonneg_left ih hθ)
  refine le_trans ?_ (key n)
  rw [(Supp.mono (a.supp_law Ω n x) (subset_insert y _)).dot_eq, sq]
  exact single_le_sum (f := fun z => a.law Ω n x z * a.law Ω n x z)
    (fun z _ => mul_self_nonneg _) (mem_insert_self _ _)

/-! ### From almost invariant vectors to an invariant measure -/

/-- The displacement energy of `f` under `s`. -/
def disp (s : G) (f : X → ℝ) : ℝ := tot fun x => (a.sh s f x - f x) ^ 2

theorem disp_eq {A : Finset X} {f : X → ℝ} (hf : Supp A f) (s : G) :
    a.disp s f = 2 * (dot f f - dot (a.sh s f) f) := by
  set W := A ∪ A.image (a.toFun s)
  have h1 : Supp W f := hf.mono subset_union_left
  have h2 : Supp W (a.sh s f) := (Supp.sh a hf s).mono subset_union_right
  have h3 : dot (a.sh s f) (a.sh s f) = dot f f := a.tot_sh s fun x => f x * f x
  rw [h2.dot_eq, h1.dot_eq] at h3
  rw [disp, Supp.tot_eq (A := W) fun x hx => by simp [h1 x hx, h2 x hx], h1.dot_eq, h2.dot_eq]
  have : ∑ x ∈ W, (a.sh s f x - f x) ^ 2 = ∑ x ∈ W, a.sh s f x * a.sh s f x +
      ∑ x ∈ W, f x * f x - 2 * ∑ x ∈ W, a.sh s f x * f x := by
    rw [← sum_add_distrib, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by ring
  rw [this, h3]; ring

theorem disp_nonneg (s : G) (f : X → ℝ) : 0 ≤ a.disp s f := finsum_nonneg fun _ => sq_nonneg _

theorem abs_sq_sub_le {u v l : ℝ} (hl : 0 < l) :
    |u ^ 2 - v ^ 2| ≤ l * (u ^ 2 + v ^ 2) + (u - v) ^ 2 / (2 * l) := by
  have h : |u - v| * |u + v| ≤ l * (u + v) ^ 2 / 2 + (u - v) ^ 2 / (2 * l) := by
    have : 0 ≤ (l * |u + v| - |u - v|) ^ 2 / (2 * l) := by positivity
    have e : (l * |u + v| - |u - v|) ^ 2 / (2 * l) =
        l * |u + v| ^ 2 / 2 + |u - v| ^ 2 / (2 * l) - |u - v| * |u + v| := by
      field_simp; ring
    rw [e, sq_abs, sq_abs] at this; linarith
  rw [show u ^ 2 - v ^ 2 = (u - v) * (u + v) by ring, abs_mul]
  nlinarith [mul_nonneg hl.le (sq_nonneg (u - v))]

/-- The weighted mean of `u` under the weights `f²`. -/
def wmean (f u : X → ℝ) : ℝ := tot fun x => f x ^ 2 * u x

theorem wmean_sub_le {A : Finset X} {f : X → ℝ} (hf : Supp A f) (s : G) {u : X → ℝ} {M l : ℝ}
    (hM : ∀ x, |u x| ≤ M) (hl : 0 < l) :
    |wmean f (fun x => u (a.toFun s x)) - wmean f u| ≤
      M * (2 * l * dot f f + a.disp s f / (2 * l)) := by
  set W := A ∪ A.image (a.toFun s)
  have h1 : Supp W f := hf.mono subset_union_left
  have h2 : Supp W (a.sh s f) := (Supp.sh a hf s).mono subset_union_right
  have e0 : wmean f (fun x => u (a.toFun s x)) = wmean (a.sh s f) u := by
    rw [wmean, ← a.tot_sh s]; unfold wmean sh; simp only [a.apply_inv]
  have e1 : wmean (a.sh s f) u = ∑ x ∈ W, a.sh s f x ^ 2 * u x :=
    Supp.tot_eq fun x hx => by simp [h2 x hx]
  have e2 : wmean f u = ∑ x ∈ W, f x ^ 2 * u x := Supp.tot_eq fun x hx => by simp [h1 x hx]
  have e3 : ∑ x ∈ W, a.sh s f x ^ 2 = dot f f := by
    rw [show dot f f = dot (a.sh s f) (a.sh s f) from (a.tot_sh s fun x => f x * f x).symm,
      h2.dot_eq]
    simp only [sq]
  have e4 : dot f f = ∑ x ∈ W, f x ^ 2 := by rw [h1.dot_eq]; simp only [sq]
  have e5 : a.disp s f = ∑ x ∈ W, (a.sh s f x - f x) ^ 2 :=
    Supp.tot_eq fun x hx => by simp [h1 x hx, h2 x hx]
  rw [e0, e1, e2, ← sum_sub_distrib]
  calc _ ≤ ∑ x ∈ W, M * (l * (a.sh s f x ^ 2 + f x ^ 2) + (a.sh s f x - f x) ^ 2 / (2 * l)) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
        rw [← sub_mul, abs_mul, mul_comm]
        exact mul_le_mul (hM x) (abs_sq_sub_le hl) (abs_nonneg _) ((abs_nonneg _).trans (hM x))
    _ = _ := by
        rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_add_distrib, ← sum_div, e3, ← e4, ← e5]
        ring

theorem exists_formGap_or {Ω : Finset G} (hΩ : Ω.Nonempty) :
    (∃ θ, 0 ≤ θ ∧ θ < 1 ∧ a.FormGap Ω θ) ∨ ∀ ε : ℝ, 0 < ε → ∃ (A : Finset X) (f : X → ℝ),
      Supp A f ∧ 0 < dot f f ∧ ∀ s ∈ Ω, a.disp s f ≤ ε * dot f f := by
  by_cases h : ∃ θ, 0 ≤ θ ∧ θ < 1 ∧ a.FormGap Ω θ
  · exact Or.inl h
  right
  intro ε hε
  have hc : (0 : ℝ) < #Ω := Nat.cast_pos.2 hΩ.card_pos
  have hc1 : (1 : ℝ) ≤ #Ω := by exact_mod_cast hΩ.card_pos
  set δ := min ε 1 / (2 * #Ω) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ * (2 * #Ω) ≤ ε := by
    rw [hδ, div_mul_cancel₀ _ (by positivity)]; exact min_le_left _ _
  have hδ2 : δ ≤ 1 := by
    rw [hδ, div_le_one (by positivity)]; linarith [min_le_right ε 1]
  have hng : ¬ a.FormGap Ω (1 - δ) := fun H => h ⟨1 - δ, by linarith, by linarith, H⟩
  unfold FormGap at hng
  push Not at hng
  obtain ⟨A, f, hf, hlt⟩ := hng
  have hsum : ∑ s ∈ Ω, a.disp s f = 2 * #Ω * (dot f f - dot (a.avg Ω f) f) := by
    simp only [a.disp_eq hf, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, a.dot_avg hf]
    field_simp
  have hpos : 0 < dot f f := by
    have h0 : 0 ≤ ∑ s ∈ Ω, a.disp s f := sum_nonneg fun s _ => a.disp_nonneg s f
    have : 0 < 2 * #Ω * (dot f f - dot (a.avg Ω f) f) + 2 * #Ω * (δ * dot f f) := by
      have : 0 < dot (a.avg Ω f) f - (1 - δ) * dot f f := by linarith
      have := mul_pos (show (0:ℝ) < 2 * #Ω by positivity) this
      linarith
    by_contra hn
    have : δ * dot f f ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hδ0.le (not_lt.1 hn)
    nlinarith
  refine ⟨A, f, hf, hpos, fun s hs => ?_⟩
  refine (single_le_sum (fun s _ => a.disp_nonneg s f) hs).trans ?_
  rw [hsum]
  have : 2 * #Ω * (dot f f - dot (a.avg Ω f) f) ≤ 2 * #Ω * (δ * dot f f) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  nlinarith

end Act

/-! ### Atomic measures -/

section Measure
variable {G X : Type*} [Group G] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [T2Space X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]

/-- The atomic measure with weights `w x`. -/
def atomic (A : Finset X) (w : X → ℝ) : Measure X :=
  ∑ x ∈ A, ENNReal.ofReal (w x) • Measure.dirac x

theorem integral_atomic (A : Finset X) {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (u : X → ℝ) :
    ∫ x, u x ∂atomic A w = ∑ x ∈ A, w x * u x := by
  rw [atomic, integral_finsetSum_measure fun x _ =>
    (integrable_dirac (by simp)).smul_measure (by simp)]
  refine sum_congr rfl fun x _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw x), smul_eq_mul]

theorem atomic_univ (A : Finset X) {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) :
    atomic A w Set.univ = ENNReal.ofReal (∑ x ∈ A, w x) := by
  rw [atomic, ENNReal.ofReal_sum_of_nonneg fun x _ => hw x]
  simp

/-- The probability measure with weights proportional to `f²`. -/
def sqMeasure {A : Finset X} {f : X → ℝ} (hf : Supp A f) (hpos : 0 < dot f f) :
    ProbabilityMeasure X :=
  ⟨atomic A fun x => f x ^ 2 / dot f f, ⟨by
    rw [atomic_univ A fun x => by positivity, ← sum_div]
    have : ∑ x ∈ A, f x ^ 2 = dot f f := by rw [hf.dot_eq]; simp only [sq]
    rw [this, div_self hpos.ne', ENNReal.ofReal_one]⟩⟩

theorem integral_sqMeasure {A : Finset X} {f : X → ℝ} (hf : Supp A f) (hpos : 0 < dot f f)
    (u : X → ℝ) : ∫ x, u x ∂(sqMeasure hf hpos : Measure X) = Act.wmean f u / dot f f := by
  change ∫ x, u x ∂atomic A _ = _
  rw [integral_atomic A fun x => by positivity, Act.wmean,
    Supp.tot_eq (A := A) fun x hx => by simp [hf x hx], sum_div]
  exact sum_congr rfl fun x _ => by ring

/-- If the quadratic form has no gap, there is an invariant probability measure. -/
theorem Act.formGap_of_no_measure (a : Act G X) (hcont : ∀ g, Continuous (a.toFun g))
    {Ω : Finset G} (hΩ : Ω.Nonempty) (hgen : Subgroup.closure (Ω : Set G) = ⊤)
    (hno : ∀ μ : Measure X, IsProbabilityMeasure μ →
      (∀ g, Measure.map (a.toFun g) μ = μ) → False) :
    ∃ θ, 0 ≤ θ ∧ θ < 1 ∧ a.FormGap Ω θ := by
  rcases a.exists_formGap_or hΩ with h | h
  · exact h
  exfalso
  let ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hε : ∀ k, 0 < ε k := fun k => by positivity
  choose A f hf hpos hd using fun k => h (ε k ^ 2) (pow_pos (hε k) 2)
  let ν : ℕ → ProbabilityMeasure X := fun k => sqMeasure (hf k) (hpos k)
  obtain ⟨μ, -, φ, hφ, hlim⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set (ProbabilityMeasure X))).tendsto_subseq
      (x := ν) fun _ => Set.mem_univ _
  let Inv : G → Prop := fun g => ∀ u : X →ᵇ ℝ,
    ∫ x, u (a.toFun g x) ∂(μ : Measure X) = ∫ x, u x ∂(μ : Measure X)
  have hgenI : ∀ s ∈ Ω, Inv s := fun s hs u => by
    let us : X →ᵇ ℝ := u.compContinuous ⟨a.toFun s, hcont s⟩
    have hb : ∀ k, |∫ x, us x ∂(ν k : Measure X) - ∫ x, u x ∂(ν k : Measure X)| ≤
        3 * ‖u‖ * ε k := fun k => by
      simp only [ν, integral_sqMeasure]
      rw [← sub_div, abs_div, abs_of_pos (hpos k), div_le_iff₀ (hpos k)]
      refine (a.wmean_sub_le (hf k) s (M := ‖u‖) (fun x => u.norm_coe_le_norm x)
        (hε k)).trans ?_
      have h1 : a.disp s (f k) / (2 * ε k) ≤ ε k * dot (f k) (f k) := by
        rw [div_le_iff₀ (by have := hε k; positivity)]
        nlinarith [hd k s hs, mul_pos (pow_pos (hε k) 2) (hpos k)]
      have := mul_le_mul_of_nonneg_left h1 (norm_nonneg u)
      nlinarith
    have hz : Tendsto (fun k => ∫ x, us x ∂(ν (φ k) : Measure X) -
        ∫ x, u x ∂(ν (φ k) : Measure X)) atTop (𝓝 0) :=
      squeeze_zero_norm (fun k => hb (φ k)) (by
        have := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          hφ.tendsto_atTop).const_mul (3 * ‖u‖)
        rwa [mul_zero] at this)
    have h1 := ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction us).tendsto
      μ).comp hlim
    have h2 := ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction u).tendsto
      μ).comp hlim
    exact sub_eq_zero.1 (tendsto_nhds_unique (h1.sub h2) hz)
  have hall : ∀ g, Inv g := fun g => by
    have hg : g ∈ Subgroup.closure (Ω : Set G) := hgen ▸ Subgroup.mem_top g
    induction hg using Subgroup.closure_induction with
    | mem s hs => exact hgenI s hs
    | one => intro u; simp only [a.one]
    | mul g h _ _ ihg ihh =>
      intro u
      simp only [a.mul]
      exact (ihh (u.compContinuous ⟨a.toFun g, hcont g⟩)).trans (ihg u)
    | inv g _ ih =>
      intro u
      have := ih (u.compContinuous ⟨a.toFun g⁻¹, hcont g⁻¹⟩)
      simp only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk,
        a.inv_apply] at this
      exact this.symm
  refine hno μ inferInstance fun g => ?_
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun u => ?_
  rw [integral_map (hcont g).measurable.aemeasurable u.continuous.aestronglyMeasurable]
  exact hall g u

end Measure

/-! ### Exponential decay -/

/-- Every event in the family `E` has probability at most `e^{-c n}` after `n ≥ 1` steps. -/
def Escapes {G : Type*} [Group G] (Ω : Finset G) (c : ℝ) (E : G → Prop) : Prop :=
  ∀ n, 1 ≤ n → pr Ω n E ≤ Real.exp (-c * n)

theorem Escapes.mono {G : Type*} [Group G] {Ω : Finset G} {c c' : ℝ} {E E' : G → Prop}
    (h : Escapes Ω c E) (hc : c' ≤ c) (hE : ∀ g, E' g → E g) : Escapes Ω c' E' := fun n hn =>
  (pr_mono fun g _ => hE g).trans ((h n hn).trans (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_right (neg_le_neg hc) (Nat.cast_nonneg n))))

theorem exists_rate {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (p : ℝ), p ^ 2 ≤ θ ^ n → p ≤ Real.exp (-c * n) := by
  set t := max θ (1 / 2)
  have ht0 : 0 < t := lt_max_of_lt_right (by norm_num)
  have ht1 : t < 1 := max_lt hθ1 (by norm_num)
  refine ⟨-Real.log t / 2, by linarith [Real.log_neg ht0 ht1], fun n p hp => ?_⟩
  refine (abs_le_of_sq_le_sq' (hp.trans ?_) (Real.exp_pos _).le).2
  rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (-(-Real.log t / 2) * n) = n * Real.log t by
    push_cast; ring, Real.exp_nat_mul, Real.exp_log ht0]
  exact pow_le_pow_left₀ hθ (le_max_left _ _) n

/-- **Gap on lines.** Under the hypotheses of Furstenberg's lemma, the walk escapes
exponentially from every line, uniformly. -/
theorem FurstHyp.escapes {G K V : Type*} [Group G] [NontriviallyNormedField K]
    [NormedAddCommGroup V] [NormedSpace K V] [ProperSpace K] [FiniteDimensional K V]
    {τ : G →* Module.End K V} {N : Submodule K V} (h : FurstHyp τ N)
    {Ω : Finset G} (hΩ : Ω.Nonempty) (hs : ∀ g ∈ Ω, g⁻¹ ∈ Ω)
    (hgen : Subgroup.closure (Ω : Set G) = ⊤) :
    ∃ c : ℝ, 0 < c ∧ ∀ v w : V, v ≠ 0 → Escapes Ω c fun g => ∃ b : K, τ g v = b • w := by
  let a : Act G (Proj.Space K V) := ⟨Proj.act τ, Proj.act_one τ, Proj.act_mul τ⟩
  obtain ⟨θ, hθ, hθ1, H⟩ := a.formGap_of_no_measure (Proj.continuous_act τ) hΩ hgen
    fun μ _ hμ => Proj.no_invariant_measure τ h μ hμ
  obtain ⟨c, hc, H'⟩ := exists_rate hθ hθ1
  refine ⟨c, hc, fun v w hv n hn => ?_⟩
  by_cases hw : w = 0
  · rw [pr_eq_zero fun g _ ⟨b, hb⟩ => rep_ne_zero τ g hv (by rw [hb, hw, smul_zero])]
    exact (Real.exp_pos _).le
  refine le_trans (pr_mono fun g _ ⟨b, hb⟩ => ?_) (H' n _ (a.law_le hs hθ hθ1.le H n
    (Proj.point K V ⟨v, hv⟩) (Proj.point K V ⟨w, hw⟩)))
  exact (Proj.point_eq_iff _ _).2 ⟨b, hb.symm⟩

end

end Calculus.Esc
