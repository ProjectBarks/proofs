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

public import SparseCorners.Basic

/-!
# Induction on the number of factors and reduction to standard systems
-/

@[expose] public section

section
/-! Joint Cauchy sequences and the induction on the number of factors. -/

namespace SparseCorners.Core

open MeasureTheory Filter Finset

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

variable {S : Sys}

/-- `A` and `B` are Cauchy in `L²` with the same limit. -/
def Joint (S : Sys) (A B : ℕ → S.X → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ N' ≥ N₀, nsq S (fun x => A N x - B N' x) ≤ ε

theorem nsq_sub_comm (f g : S.X → ℝ) : nsq S (fun x => f x - g x) = nsq S (fun x => g x - f x) := by
  unfold nsq; congr 1; funext x; ring

theorem nsq_tri {f g h : S.X → ℝ} (hf : Bdd f) (hg : Bdd g) (hh : Bdd h) :
    nsq S (fun x => f x - h x) ≤ 2 * nsq S (fun x => f x - g x) + 2 * nsq S (fun x => g x - h x) := by
  have := nsq_add_le (hf.sub hg) (hg.sub hh)
  simpa only [sub_add_sub_cancel] using this

theorem Joint.of_approx {A B : ℕ → S.X → ℝ} (hA : ∀ N, Bdd (A N)) (hB : ∀ N, Bdd (B N))
    (H : ∀ ε : ℝ, 0 < ε → ∃ A' B' : ℕ → S.X → ℝ, (∀ N, Bdd (A' N)) ∧ (∀ N, Bdd (B' N)) ∧
      Joint S A' B' ∧ (∀ᶠ N in atTop, nsq S (fun x => A N x - A' N x) ≤ ε) ∧
      ∀ᶠ N in atTop, nsq S (fun x => B N x - B' N x) ≤ ε) : Joint S A B := by
  intro ε hε
  obtain ⟨A', B', hA', hB', hJ, h1, h2⟩ := H (ε / 16) (by positivity)
  obtain ⟨N₀, hN₀⟩ := hJ (ε / 16) (by positivity)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (h1.and h2)
  refine ⟨max N₀ N₁, fun N hN N' hN' => ?_⟩
  have a1 := (hN₁ N (le_of_max_le_right hN)).1
  have a2 := (hN₁ N' (le_of_max_le_right hN')).2
  have a3 := hN₀ N (le_of_max_le_left hN) N' (le_of_max_le_left hN')
  have t1 := nsq_tri (hA N) (hA' N) (hB N')
  have t2 := nsq_tri (hA' N) (hB' N') (hB N')
  rw [nsq_sub_comm (B' N')] at t2
  linarith

theorem Joint.zero : Joint S (fun _ _ => 0) (fun _ _ => 0) :=
  fun ε hε => ⟨0, fun _ _ _ _ => by simpa [nsq] using hε.le⟩

theorem Joint.const (u : S.X → ℝ) : Joint S (fun _ => u) (fun _ => u) :=
  fun ε hε => ⟨0, fun _ _ _ _ => by simpa [nsq] using hε.le⟩

theorem Joint.add {A B C D : ℕ → S.X → ℝ} (h1 : Joint S A B) (h2 : Joint S C D)
    (hA : ∀ N, Bdd (A N)) (hB : ∀ N, Bdd (B N)) (hC : ∀ N, Bdd (C N)) (hD : ∀ N, Bdd (D N)) :
    Joint S (fun N x => A N x + C N x) (fun N x => B N x + D N x) := by
  intro ε hε
  obtain ⟨N₀, h₀⟩ := h1 (ε / 4) (by positivity)
  obtain ⟨N₁, h₁⟩ := h2 (ε / 4) (by positivity)
  refine ⟨max N₀ N₁, fun N hN N' hN' => ?_⟩
  have := nsq_add_le ((hA N).sub (hB N')) ((hC N).sub (hD N'))
  have e : (fun x => A N x + C N x - (B N' x + D N' x)) =
      fun x => A N x - B N' x + (C N x - D N' x) := by funext x; ring
  simp only [e]
  linarith [h₀ N (le_of_max_le_left hN) N' (le_of_max_le_left hN'),
    h₁ N (le_of_max_le_right hN) N' (le_of_max_le_right hN')]

theorem nsq_mul_le {u f : S.X → ℝ} {C : ℝ} (hu : Bdd u) (hf : Bdd f) (hC : ∀ x, |u x| ≤ C) :
    nsq S (fun x => u x * f x) ≤ C ^ 2 * nsq S f := by
  rw [← nsq_cmul]
  refine nsq_mono (hu.mul hf) (hf.cmul C) fun x => ?_
  rw [abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right ((hC x).trans (le_abs_self C)) (abs_nonneg _)

theorem Joint.mul_left {A B : ℕ → S.X → ℝ} (h : Joint S A B) {u : S.X → ℝ} (hu : Bdd u)
    (hA : ∀ N, Bdd (A N)) (hB : ∀ N, Bdd (B N)) :
    Joint S (fun N x => u x * A N x) (fun N x => u x * B N x) := by
  intro ε hε
  obtain ⟨C, hC⟩ := hu.2
  obtain ⟨N₀, h₀⟩ := h (ε / (C ^ 2 + 1)) (by positivity)
  refine ⟨N₀, fun N hN N' hN' => ?_⟩
  simp only [← mul_sub]
  refine (nsq_mul_le hu ((hA N).sub (hB N')) hC).trans ?_
  have h1 := h₀ N hN N' hN'
  rw [le_div_iff₀ (by positivity)] at h1
  nlinarith [nsq_nonneg (S := S) fun x => A N x - B N' x]

theorem Joint.congr {A B C D : ℕ → S.X → ℝ} (h : Joint S A B)
    (h1 : ∀ N ≥ 1, A N =ᵐ[S.μ] C N) (h2 : ∀ N ≥ 1, B N =ᵐ[S.μ] D N) : Joint S C D := by
  intro ε hε
  obtain ⟨N₀, h₀⟩ := h ε hε
  refine ⟨max N₀ 1, fun N hN N' hN' => ?_⟩
  rw [← nsq_congr (f := fun x => A N x - B N' x)]
  · exact h₀ N (le_of_max_le_left hN) N' (le_of_max_le_left hN')
  · filter_upwards [h1 N (le_of_max_le_right hN), h2 N' (le_of_max_le_right hN')] with x a b
    rw [a, b]

/-! ### Algebra of terms -/

theorem avg_add (rest : Fac S) (t : G) (f g : S.X → ℝ) (a : ℕ → ℤ) (N : ℕ) :
    avg S rest t (fun x => f x + g x) a N =
      fun x => avg S rest t f a N x + avg S rest t g a N x := by
  funext x; simp [avg, term, mul_add, sum_add_distrib]

theorem avg_sub (rest : Fac S) (t : G) (f g : S.X → ℝ) (a : ℕ → ℤ) (N : ℕ) :
    avg S rest t (fun x => f x - g x) a N =
      fun x => avg S rest t f a N x - avg S rest t g a N x := by
  funext x; simp [avg, term, mul_sub, sum_sub_distrib]

theorem avg_cmul (rest : Fac S) (t : G) (c : ℝ) (f : S.X → ℝ) (a : ℕ → ℤ) (N : ℕ) :
    avg S rest t (fun x => c * f x) a N = fun x => c * avg S rest t f a N x := by
  funext x; simp only [avg, term, mul_left_comm _ c, ← mul_sum]

theorem avg_congr (rest : Fac S) (t : G) (f g : S.X → ℝ) (a b : ℕ → ℤ) (N : ℕ)
    (h : ∀ n ∈ Icc 1 N, term S rest t f (a n) =ᵐ[S.μ] term S rest t g (b n)) :
    avg S rest t f a N =ᵐ[S.μ] avg S rest t g b N := by
  filter_upwards [(eventually_all_finset _).2 h] with x hx
  simp only [avg]; rw [sum_congr rfl hx]

theorem exists_bound (rest : Fac S) (hr : ∀ p ∈ rest, Bdd p.2) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p ∈ rest, ∀ x, |p.2 x| ≤ C := by
  induction rest with
  | nil => exact ⟨1, le_rfl, by simp⟩
  | cons p rest ih =>
    obtain ⟨C, hC, h⟩ := ih fun q hq => hr q (List.mem_cons_of_mem _ hq)
    obtain ⟨D, hD⟩ := (hr p (List.mem_cons_self ..)).2
    refine ⟨max C D, le_max_of_le_left hC, fun q hq x => ?_⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · exact le_max_of_le_right (hD x)
    · exact le_max_of_le_left (h q hq x)

theorem abs_prod_le (rest : Fac S) {C : ℝ} (hC : 0 ≤ C) (h : ∀ p ∈ rest, ∀ x, |p.2 x| ≤ C)
    (m : ℤ) (x : S.X) : |(rest.map fun p => p.2 (S.act (m • p.1) x)).prod| ≤ C ^ rest.length := by
  induction rest with
  | nil => simp
  | cons p rest ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ', abs_mul]
    exact mul_le_mul (h p (List.mem_cons_self ..) _) (ih fun q hq => h q (List.mem_cons_of_mem _ hq))
      (abs_nonneg _) hC

theorem nsq_avg_le {rest : Fac S} (t : G) {f : S.X → ℝ} (hr : ∀ p ∈ rest, Bdd p.2) (hf : Bdd f)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ p ∈ rest, ∀ x, |p.2 x| ≤ C) (a : ℕ → ℤ) (N : ℕ) :
    nsq S (avg S rest t f a N) ≤ (C ^ rest.length) ^ 2 * nsq S f := by
  rw [avg_eq_win]
  refine (nsq_avgF_le N fun i => bdd_term t hr hf _).trans ?_
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [avgR, range_zero, sum_empty, mul_zero]
    exact mul_nonneg (sq_nonneg _) (nsq_nonneg _)
  refine avgR_le hN fun i _ => ?_
  rw [← nsq_sh (a (i + 1) • t) hf]
  exact nsq_mul_le (Bdd.listProd rest (F := fun p => sh S ((a (i + 1)) • p.1) p.2)
    fun p hp => (hr p hp).sh _) (hf.sh _) (abs_prod_le rest hC h _)

/-! ### Control for general bounded functions -/

theorem term_scale (rest : Fac S) (t : G) (c : ℝ) (f : S.X → ℝ) (m : ℤ) (x : S.X) :
    term S (rest.map fun p => (p.1, fun x => c * p.2 x)) t (fun x => c * f x) m x =
      c ^ (rest.length + 1) * term S rest t f m x := by
  induction rest with
  | nil => simp [term]
  | cons p rest ih =>
    rw [List.map_cons, term_cons, term_cons]
    simp only [ih, sh, List.length_cons]; ring

theorem bdd1_scale {f : S.X → ℝ} (hf : Bdd f) {C : ℝ} (hC : 0 < C) (h : ∀ x, |f x| ≤ C) :
    Bdd1 fun x => C⁻¹ * f x :=
  ⟨(hf.cmul _).1, fun x => by
    rw [abs_mul, abs_of_pos (inv_pos.2 hC), inv_mul_le_iff₀ hC, mul_one]; exact h x⟩

theorem control_bdd {a : ℕ → ℤ} (H : ControlC a) {rest : Fac S} (t : G) {f : S.X → ℝ}
    (hr : ∀ p ∈ rest, Bdd p.2) (hf : Bdd f) (hs : Small S (dirs (rest.map Prod.fst) t) f)
    {η : ℝ} (hη : 0 < η) : ∀ᶠ N in atTop, nsq S (avg S rest t f a N) ≤ η := by
  obtain ⟨C, hC, h⟩ := exists_bound ((t, f) :: rest) (List.forall_mem_cons.2 ⟨hf, hr⟩)
  have hC0 : 0 < C := by linarith
  set K : ℝ := (C⁻¹ ^ (rest.length + 1)) ^ 2 with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨δ, hδ, H⟩ := H rest.length (K * η) (by positivity)
  set K' : ℝ := (C⁻¹) ^ 2 ^ (rest.length + 1) with hK'
  have hK'0 : 0 < K' := by positivity
  obtain ⟨Ms, hMs, hbox⟩ := hs (δ / K') (by positivity)
  have e : (rest.map fun p => (p.1, fun x => C⁻¹ * p.2 x)).map Prod.fst = rest.map Prod.fst := by
    simp [Function.comp_def]
  have := H S (rest.map fun p => (p.1, fun x => C⁻¹ * p.2 x)) t (fun x => C⁻¹ * f x) Ms (by simp)
    (List.forall_mem_map.2 fun p hp => bdd1_scale (hr p hp) hC0 (h p (List.mem_cons_of_mem _ hp)))
    (bdd1_scale hf hC0 (h _ (List.mem_cons_self ..))) (by rwa [e]) (by
      rw [e, box_cmul, List.length_zip, hMs.1, min_self, length_dirs, List.length_map]
      rwa [mul_comm, ← lt_div_iff₀ hK'0])
  filter_upwards [this] with N hN
  have e2 : avg S (rest.map fun p => (p.1, fun x => C⁻¹ * p.2 x)) t (fun x => C⁻¹ * f x) a N =
      fun x => C⁻¹ ^ (rest.length + 1) * avg S rest t f a N x := by
    funext x; simp only [avg, term_scale, ← mul_sum]; ring
  rw [e2, nsq_cmul] at hN
  exact le_of_mul_le_mul_left hN hK0

theorem joint_of_small {a b : ℕ → ℤ} (Ha : ControlC a) (Hb : ControlC b) {rest : Fac S} (t : G)
    {f : S.X → ℝ} (hr : ∀ p ∈ rest, Bdd p.2) (hf : Bdd f)
    (hs : Small S (dirs (rest.map Prod.fst) t) f) :
    Joint S (avg S rest t f a) (avg S rest t f b) := by
  intro ε hε
  obtain ⟨N₀, h₀⟩ := eventually_atTop.1 ((control_bdd Ha t hr hf hs (show 0 < ε / 4 by positivity)).and
    (control_bdd Hb t hr hf hs (show 0 < ε / 4 by positivity)))
  refine ⟨N₀, fun N hN N' hN' => ?_⟩
  have := nsq_sub_le (bdd_avg t hr hf a N) (bdd_avg t hr hf b N')
  linarith [(h₀ N hN).1, (h₀ N' hN').2]

end
end SparseCorners.Core
end


section
/-! Induction on the number of factors. -/

namespace SparseCorners.Core

open MeasureTheory Filter Finset

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

/-- The `i`-th basis vector. -/
def bas (i : ℕ) : G := Finsupp.single i 1

theorem bas_apply (i j : ℕ) : bas i j = if i = j then 1 else 0 := by
  simp [bas, Finsupp.single_apply, eq_comm]

theorem dirs_eq (ss : List G) (t : G) : dirs ss t = t :: ss.map (t - ·) := by
  cases ss <;> rfl

/-- Sum of the coordinates in `l`. -/
def coordSum (l : List ℕ) : G →+ ℤ where
  toFun g := (l.map fun i => g i).sum
  map_zero' := by simp
  map_add' g h := by simp [List.sum_map_add]

theorem coordSum_apply (l : List ℕ) (g : G) : coordSum l g = (l.map fun i => g i).sum := rfl

theorem coordSum_bas (l : List ℕ) (hl : l.Nodup) (j : ℕ) :
    coordSum l (bas j) = if j ∈ l then 1 else 0 := by
  rw [coordSum_apply]
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.sum_cons, ih hl.2, bas_apply]
    by_cases h : i = j
    · subst h; simp [hl.1]
    · simp [h, Ne.symm h]

theorem free_dirs (is : List ℕ) (k : ℕ) (hnd : (k :: is).Nodup) :
    Free (dirs (is.map bas) (bas k)) := by
  have hnd' := List.nodup_cons.1 hnd
  rw [dirs_eq, List.map_map]
  have hne : ∀ i ∈ is, k ≠ i := fun i hi h => hnd'.1 (h ▸ hi)
  have inj : ∀ i ∈ is, ∀ j ∈ is, bas k - bas i = bas k - bas j → i = j := by
    intro i _ j _ h
    by_contra hij
    have := congrArg (fun g : G => g i) (sub_right_injective h)
    simp [bas_apply, Ne.symm hij] at this
  have inj0 : ∀ i ∈ is, bas k ≠ bas k - bas i := by
    intro i hi h
    have := congrArg (fun g : G => g i) h
    simp [bas_apply, hne i hi] at this
  refine ⟨List.nodup_cons.2 ⟨?_, hnd'.2.map_on inj⟩, fun a ha => ?_⟩
  · simp only [List.mem_map, Function.comp_apply, not_exists, not_and]
    exact fun i hi h => inj0 i hi h.symm
  simp only [List.forall_mem_cons, List.forall_mem_map, Function.comp_apply]
  rcases List.mem_cons.1 ha with rfl | ha
  · refine ⟨coordSum (k :: is), by simp [coordSum_bas _ hnd], ?_, fun i hi _ => ?_⟩
    · exact fun h => absurd rfl h
    · simp [coordSum_bas _ hnd, hi]
  · simp only [List.mem_map, Function.comp_apply] at ha
    obtain ⟨i, hi, rfl⟩ := ha
    refine ⟨-coordSum [i], ?_, fun _ => ?_, fun j hj hji => ?_⟩
    · simp [coordSum_bas, hne i hi]
    · simp [coordSum_bas, hne i hi]
    · have : j ≠ i := fun h => hji (h ▸ rfl)
      simp [coordSum_bas, hne i hi, this]

variable {S : Sys}

theorem Inv.zsmul {a : G} {u : S.X → ℝ} (h : Inv S a u) (m : ℤ) : Inv S (m • a) u := by
  have add : ∀ a b, Inv S a u → Inv S b u → Inv S (a + b) u := fun a b ha hb => by
    filter_upwards [(S.mp b).quasiMeasurePreserving.ae ha, hb] with x h1 h2
    rw [S.act_add, h1, h2]
  have nat : ∀ n : ℕ, Inv S ((n : ℤ) • a) u := fun n => by
    induction n with
    | zero => exact Eventually.of_forall fun x => by simp [S.act_zero]
    | succ n ih => rw [Nat.cast_succ, add_smul, one_smul]; exact add _ _ ih h
  obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg
  · exact nat n
  · filter_upwards [(S.mp (-(n : ℤ) • a)).quasiMeasurePreserving.ae (nat n)] with x h1
    rw [act_act, ← add_smul, add_neg_cancel, zero_smul, S.act_zero] at h1
    exact h1.symm

/-- Indexed factors. -/
abbrev IFac (S : Sys) := List (ℕ × (S.X → ℝ))

def fac (l : IFac S) : Fac S := l.map fun p => (bas p.1, p.2)

theorem bdd_fac {l : IFac S} (h : ∀ p ∈ l, Bdd p.2) : ∀ p ∈ fac l, Bdd p.2 :=
  List.forall_mem_map.2 h

theorem fst_fac (l : IFac S) : (fac l).map Prod.fst = (l.map Prod.fst).map bas := by
  simp [fac, Function.comp_def]

/-- Product of the shifted factors. -/
def prodF (l : IFac S) (m : ℤ) (x : S.X) : ℝ := (l.map fun p => p.2 (S.act (m • bas p.1) x)).prod

theorem term_fac (l : IFac S) (k : ℕ) (f : S.X → ℝ) (m : ℤ) (x : S.X) :
    term S (fac l) (bas k) f m x = prodF l m x * f (S.act (m • bas k) x) := by
  simp [term, fac, prodF, Function.comp_def]

/-- Absorbing invariant factors. -/
theorem absorb (k : ℕ) (l : IFac S) (hl : ∀ p ∈ l, Bdd p.2) {v : S.X → ℝ}
    (hv : InvProd S (l.map fun p => bas k - bas p.1) v) :
    ∃ l' : IFac S, l'.map Prod.fst = l.map Prod.fst ∧ (∀ p ∈ l', Bdd p.2) ∧
      ∀ m : ℤ, ∀ᵐ x ∂S.μ, prodF l m x * v (S.act (m • bas k) x) = prodF l' m x := by
  induction l generalizing v with
  | nil =>
    obtain rfl : v = fun _ => 1 := hv
    exact ⟨[], rfl, by simp, fun m => Eventually.of_forall fun x => by simp [prodF]⟩
  | cons p l ih =>
    obtain ⟨u, w, hu, hinv, hw, rfl⟩ := hv
    obtain ⟨hp, hl⟩ := List.forall_mem_cons.1 hl
    obtain ⟨l', e, hl', h⟩ := ih hl hw
    refine ⟨(p.1, fun x => p.2 x * u x) :: l', by simp [e],
      List.forall_mem_cons.2 ⟨hp.mul hu, hl'⟩, fun m => ?_⟩
    filter_upwards [h m, (S.mp (m • bas p.1)).quasiMeasurePreserving.ae (hinv.zsmul m)] with x h1 h2
    rw [act_act, ← smul_add, sub_add_cancel] at h2
    simp only [prodF, List.map_cons, List.prod_cons] at h1 ⊢
    rw [← h1, ← h2]; ring

/-- The conclusion for the indexed factors `l` and `(k, f)`. -/
def Conv (a b : ℕ → ℤ) (l : IFac S) (k : ℕ) (f : S.X → ℝ) : Prop :=
  Joint S (avg S (fac l) (bas k) f a) (avg S (fac l) (bas k) f b)

theorem bdd_invProd {ds : List G} {h : S.X → ℝ} (hh : InvProd S ds h) : Bdd h := by
  induction ds generalizing h with
  | nil => obtain rfl : h = fun _ => 1 := hh; exact Bdd.const 1
  | cons d ds ih => obtain ⟨u, v, hu, _, hv, rfl⟩ := hh; exact hu.mul (ih hv)

theorem bdd_structured {ds : List G} {h : S.X → ℝ} (hh : h ∈ structured S ds) : Bdd h := by
  induction hh using Submodule.span_induction with
  | mem h hh => exact bdd_invProd hh
  | zero => exact Bdd.const 0
  | add f g _ _ hf hg => exact hf.add hg
  | smul c f _ hf => exact hf.cmul c

variable {a b : ℕ → ℤ}

theorem Conv.add {l : IFac S} {k : ℕ} {f g : S.X → ℝ} (hl : ∀ p ∈ l, Bdd p.2) (hf : Bdd f)
    (hg : Bdd g) (h1 : Conv a b l k f) (h2 : Conv a b l k g) : Conv a b l k fun x => f x + g x := by
  unfold Conv
  rw [show avg S (fac l) (bas k) (fun x => f x + g x) a = _ from funext (avg_add _ _ f g a),
    show avg S (fac l) (bas k) (fun x => f x + g x) b = _ from funext (avg_add _ _ f g b)]
  exact Joint.add h1 h2 (bdd_avg _ (bdd_fac hl) hf a) (bdd_avg _ (bdd_fac hl) hf b)
    (bdd_avg _ (bdd_fac hl) hg a) (bdd_avg _ (bdd_fac hl) hg b)

theorem avg_of_mul {l l' : IFac S} {k k' : ℕ} {f g u : S.X → ℝ}
    (h : ∀ m, ∀ᵐ x ∂S.μ, term S (fac l) (bas k) f m x = u x * term S (fac l') (bas k') g m x)
    (a : ℕ → ℤ) (N : ℕ) :
    (fun x => u x * avg S (fac l') (bas k') g a N x) =ᵐ[S.μ] avg S (fac l) (bas k) f a N := by
  filter_upwards [(eventually_all_finset (Icc 1 N)).2 fun n _ => h (a n)] with x hx
  simp only [avg]; rw [sum_congr rfl hx, ← mul_sum]; ring

theorem conv_invProd {l : IFac S} {k : ℕ} {h : S.X → ℝ} (hl : ∀ p ∈ l, Bdd p.2)
    (ih : ∀ (l' : IFac S) (k' : ℕ) (g : S.X → ℝ), k' :: l'.map Prod.fst = l.map Prod.fst →
      (∀ p ∈ l', Bdd p.2) → Bdd g → Conv a b l' k' g)
    (hh : InvProd S (dirs ((fac l).map Prod.fst) (bas k)) h) : Conv a b l k h := by
  rw [dirs_eq, fst_fac, List.map_map, List.map_map] at hh
  obtain ⟨u, v, hu, hinv, hv, rfl⟩ := hh
  obtain ⟨l', e, hl', habs⟩ := absorb k l hl hv
  have key : ∀ m, ∀ᵐ x ∂S.μ, term S (fac l) (bas k) (fun x => u x * v x) m x = u x * prodF l' m x := by
    intro m
    filter_upwards [habs m, hinv.zsmul m] with x h1 h2
    rw [term_fac, ← h1, h2]; ring
  cases l' with
  | nil =>
    have c : ∀ (a : ℕ → ℤ), ∀ N ≥ 1, u =ᵐ[S.μ] avg S (fac l) (bas k) (fun x => u x * v x) a N := by
      intro a N hN
      filter_upwards [(eventually_all_finset (Icc 1 N)).2 fun n _ => key (a n)] with x hx
      have : (N : ℝ) ≠ 0 := by positivity
      simp only [avg]; rw [sum_congr rfl hx]; simp [prodF]; field_simp
    exact (Joint.const u).congr (c a) (c b)
  | cons p l' =>
    obtain ⟨hp, hl''⟩ := List.forall_mem_cons.1 hl'
    have := ih l' p.1 p.2 e hl'' hp
    have key' : ∀ m, ∀ᵐ x ∂S.μ, term S (fac l) (bas k) (fun x => u x * v x) m x =
        u x * term S (fac l') (bas p.1) p.2 m x := fun m => by
      filter_upwards [key m] with x hx
      rw [hx, term_fac]; simp only [prodF, List.map_cons, List.prod_cons]; ring
    exact (Joint.mul_left this hu (bdd_avg _ (bdd_fac hl'') hp a)
      (bdd_avg _ (bdd_fac hl'') hp b)).congr (fun N _ => avg_of_mul key' a N)
      (fun N _ => avg_of_mul key' b N)

theorem conv_structured {l : IFac S} {k : ℕ} {h : S.X → ℝ} (hl : ∀ p ∈ l, Bdd p.2)
    (ih : ∀ (l' : IFac S) (k' : ℕ) (g : S.X → ℝ), k' :: l'.map Prod.fst = l.map Prod.fst →
      (∀ p ∈ l', Bdd p.2) → Bdd g → Conv a b l' k' g)
    (hh : h ∈ structured S (dirs ((fac l).map Prod.fst) (bas k))) : Conv a b l k h := by
  induction hh using Submodule.span_induction with
  | mem h hh => exact conv_invProd hl ih hh
  | zero =>
    have : ∀ a, avg S (fac l) (bas k) 0 a = fun _ _ => 0 := fun a => by
      funext N x; simp [avg, term]
    unfold Conv; rw [this, this]; exact Joint.zero
  | add f g hf hg h1 h2 => exact Conv.add hl (bdd_structured hf) (bdd_structured hg) h1 h2
  | smul c f hf h1 =>
    have hf := bdd_structured hf
    change Joint S (avg S (fac l) (bas k) (fun x => c * f x) a)
      (avg S (fac l) (bas k) (fun x => c * f x) b)
    rw [show avg S (fac l) (bas k) (fun x => c * f x) a = _ from funext (avg_cmul _ _ c f a),
      show avg S (fac l) (bas k) (fun x => c * f x) b = _ from funext (avg_cmul _ _ c f b)]
    exact Joint.mul_left h1 (Bdd.const c) (bdd_avg _ (bdd_fac hl) hf a)
      (bdd_avg _ (bdd_fac hl) hf b)

/-! ### Pullback along a factor map -/

def pull {Y : Sys} (π : Y.X → S.X) (l : IFac S) : IFac Y := l.map fun p => (p.1, fun y => p.2 (π y))

theorem avg_pull {Y : Sys} {π : Y.X → S.X} (hπ : Factor Y S π) (l : IFac S) (k : ℕ)
    (f : S.X → ℝ) (a : ℕ → ℤ) (N : ℕ) :
    avg Y (fac (pull π l)) (bas k) (fun y => f (π y)) a N =
      fun y => avg S (fac l) (bas k) f a N (π y) := by
  funext y; simp [avg, term_fac, prodF, pull, Function.comp_def, hπ.2]

theorem nsq_pull {Y : Sys} {π : Y.X → S.X} (hπ : Factor Y S π) {f : S.X → ℝ} (hf : Bdd f) :
    nsq Y (fun y => f (π y)) = nsq S f :=
  integral_act_mp hπ.1 (f := fun x => f x ^ 2) hf.sq.1

theorem fst_pull {Y : Sys} (π : Y.X → S.X) (l : IFac S) :
    (pull π l).map Prod.fst = l.map Prod.fst := by simp [pull, Function.comp_def]

theorem bdd_pull {Y : Sys} {π : Y.X → S.X} (hπ : Factor Y S π) {l : IFac S}
    (hl : ∀ p ∈ l, Bdd p.2) : ∀ p ∈ pull π l, Bdd p.2 :=
  List.forall_mem_map.2 fun p hp => (hl p hp).comp hπ.1.measurable

theorem nsq_sub_pull {Y : Sys} {π : Y.X → S.X} (hπ : Factor Y S π) {f g : S.X → ℝ}
    {f' g' : Y.X → ℝ} (hf : Bdd f) (hg : Bdd g) (e1 : f' = fun y => f (π y))
    (e2 : g' = fun y => g (π y)) :
    nsq Y (fun y => f' y - g' y) = nsq S (fun x => f x - g x) := by
  subst e1 e2
  exact nsq_pull hπ (hf.sub hg)

theorem nsq_avg_pull {Y : Sys} {π : Y.X → S.X} (hπ : Factor Y S π) {l : IFac S} {k : ℕ}
    {f : S.X → ℝ} (hl : ∀ p ∈ l, Bdd p.2) (hf : Bdd f) (a b : ℕ → ℤ) (N N' : ℕ) :
    nsq Y (fun y => avg Y (fac (pull π l)) (bas k) (fun y => f (π y)) a N y -
      avg Y (fac (pull π l)) (bas k) (fun y => f (π y)) b N' y) =
      nsq S (fun x => avg S (fac l) (bas k) f a N x - avg S (fac l) (bas k) f b N' x) :=
  nsq_sub_pull hπ (bdd_avg (bas k) (bdd_fac hl) hf a N)
    (bdd_avg (bas k) (bdd_fac hl) hf b N') (avg_pull hπ l k f a N) (avg_pull hπ l k f b N')

theorem conv_pull_iff {Y : Sys} {π : Y.X → S.X} (hπ : Factor Y S π) {l : IFac S} {k : ℕ}
    {f : S.X → ℝ} (hl : ∀ p ∈ l, Bdd p.2) (hf : Bdd f) :
    Conv a b (pull π l) k (fun y => f (π y)) ↔ Conv a b l k f := by
  unfold Conv Joint
  simp only [nsq_avg_pull hπ hl hf]

theorem conv_approx {l : IFac S} {k : ℕ} {f g : S.X → ℝ} (hl : ∀ p ∈ l, Bdd p.2) (hf : Bdd f)
    (hg : Bdd g) (hc : Conv a b l k g) {C ε : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ p ∈ fac l, ∀ x, |p.2 x| ≤ C) (hε : 0 < ε)
    (herr : (C ^ (fac l).length) ^ 2 * nsq S (fun x => f x - g x) ≤ ε / 16) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ N' ≥ N₀, nsq S (fun x =>
      avg S (fac l) (bas k) f a N x - avg S (fac l) (bas k) f b N' x) ≤ ε := by
  obtain ⟨N₀, h₀⟩ := hc (ε / 16) (by positivity)
  have close : ∀ (a : ℕ → ℤ) N, nsq S (fun x =>
      avg S (fac l) (bas k) f a N x - avg S (fac l) (bas k) g a N x) ≤ ε / 16 := by
    intro a N
    have := nsq_avg_le (bas k) (bdd_fac hl) (hf.sub hg) hC hbd a N
    rw [avg_sub] at this
    exact this.trans herr
  refine ⟨N₀, fun N hN N' hN' => ?_⟩
  have A := bdd_avg (bas k) (bdd_fac hl) hf a N
  have A' := bdd_avg (bas k) (bdd_fac hl) hg a N
  have B := bdd_avg (bas k) (bdd_fac hl) hf b N'
  have B' := bdd_avg (bas k) (bdd_fac hl) hg b N'
  have t1 := nsq_tri A A' B
  have t2 := nsq_tri A' B' B
  rw [nsq_sub_comm (avg S (fac l) (bas k) g b N')] at t2
  linarith [h₀ N hN N' hN', close a N, close b N']

/-- The main induction. -/
theorem conv_all (Ha : ControlC a) (Hb : ControlC b) (HE : ExtC) (d : ℕ) :
    ∀ (S : Sys) (l : IFac S) (k : ℕ) (f : S.X → ℝ), l.length = d →
      (k :: l.map Prod.fst).Nodup → (∀ p ∈ l, Bdd p.2) → Bdd f → Conv a b l k f := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro S l k f hd hnd hl hf ε hε
  obtain ⟨C, hC, hbd⟩ := exists_bound (fac l) (bdd_fac hl)
  have hC0 : 0 ≤ C := by linarith
  have hK0 : 0 ≤ (C ^ (fac l).length) ^ 2 := sq_nonneg _
  have hfree : Free (dirs ((fac l).map Prod.fst) (bas k)) := by
    rw [fst_fac]; exact free_dirs _ _ hnd
  obtain ⟨Y, π, f₀, h, hπ, hf₀, hs, hh, herr⟩ :=
    HE S _ f (dirs_ne_nil _ _) hfree hf (ε / 16 / ((C ^ (fac l).length) ^ 2 + 1)) (by positivity)
  have hlY := bdd_pull hπ hl
  have hfY : Bdd fun y => f (π y) := hf.comp hπ.1.measurable
  have hf₀Y : Bdd fun y => f₀ (π y) := hf₀.comp hπ.1.measurable
  have hhY := bdd_structured hh
  have c0 : Conv a b (pull π l) k fun y => f₀ (π y) :=
    (conv_pull_iff hπ hl hf₀).2 (joint_of_small Ha Hb _ (bdd_fac hl) hf₀ hs)
  have c1 : Conv a b (pull π l) k h := by
    refine conv_structured hlY (fun l' k' g e hl' hg => ?_) (by rwa [fst_fac, fst_pull, ← fst_fac])
    rw [fst_pull] at e
    have hlen := congrArg List.length e
    simp only [List.length_cons, List.length_map] at hlen
    exact ih l'.length (by omega) Y l' k' g rfl (e ▸ (List.nodup_cons.1 hnd).2) hl' hg
  have hbdY : ∀ p ∈ fac (pull π l), ∀ y, |p.2 y| ≤ C := by
    simp only [fac, pull, List.forall_mem_map] at hbd ⊢
    exact fun p hp y => hbd p hp _
  have hlen : (fac (pull π l)).length = (fac l).length := by simp [fac, pull]
  have e : (fun y => f (π y) - f₀ (π y) - h y) = fun y => f (π y) - (f₀ (π y) + h y) := by
    funext y; ring
  rw [e, lt_div_iff₀ (by positivity)] at herr
  have := conv_approx hlY hfY (hf₀Y.add hhY) (Conv.add hlY hf₀Y hhY c0 c1) hC0 hbdY hε (by
    rw [hlen]
    linarith [nsq_nonneg (S := Y) fun y => f (π y) - (f₀ (π y) + h y)])
  simpa only [nsq_avg_pull hπ hl hf] using this

end
end SparseCorners.Core
end


section
/-! The action generated by commuting invertible measure-preserving maps. -/

namespace SparseCorners.Core

open MeasureTheory Filter Finset

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

variable {X : Type*} [MeasurableSpace X]

/-- Measure-preserving permutations with measure-preserving inverse. -/
def mpSub (μ : Measure X) : Subgroup (Equiv.Perm X) where
  carrier := {e | MeasurePreserving e μ μ ∧ MeasurePreserving (e⁻¹ : Equiv.Perm X) μ μ}
  mul_mem' ha hb := ⟨ha.1.comp hb.1, by
    rw [mul_inv_rev]; exact hb.2.comp ha.2⟩
  one_mem' := ⟨MeasurePreserving.id μ, MeasurePreserving.id μ⟩
  inv_mem' h := ⟨h.2, by simpa using h.1⟩

variable {μ : Measure X} {l : ℕ} (T : Fin l → X ≃ᵐ X) (hT : ∀ i, MeasurePreserving (T i) μ μ)
  (hc : ∀ i j, Function.Commute (T i) (T j))

def gen (i : Fin l) : mpSub μ := ⟨(T i).toEquiv, hT i, (hT i).symm _⟩

include hc in
theorem commute_gen (i j : Fin l) : Commute (gen T hT i) (gen T hT j) :=
  Subtype.ext (Equiv.ext (hc i j))

def restr (l : ℕ) : Multiplicative G →* (Fin l → Multiplicative ℤ) where
  toFun g i := Multiplicative.ofAdd (g.toAdd i)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem restr_apply (g : G) (i : Fin l) :
    restr l (Multiplicative.ofAdd g) i = Multiplicative.ofAdd (g i) := rfl

/-- The action of `G` on `X`; coordinates `≥ l` act trivially. -/
def zact : Multiplicative G →* mpSub μ :=
  (MonoidHom.noncommPiCoprod (fun i : Fin l => zpowersHom _ (gen T hT i))
    fun i j _ _ _ => (commute_gen T hT hc i j).zpow_zpow _ _).comp (restr l)

def actX (g : G) : X → X := (zact T hT hc (Multiplicative.ofAdd g)).1

theorem actX_zero (x : X) : actX T hT hc 0 x = x := by
  simp [actX]

theorem actX_add (g h : G) (x : X) : actX T hT hc (g + h) x = actX T hT hc g (actX T hT hc h x) := by
  simp [actX]

theorem actX_mp (g : G) : MeasurePreserving (actX T hT hc g) μ μ :=
  (zact T hT hc (Multiplicative.ofAdd g)).2.1

theorem actX_bas (i : Fin l) (n : ℕ) : actX T hT hc ((n : ℤ) • bas i) = (⇑(T i))^[n] := by
  have : restr l (Multiplicative.ofAdd ((n : ℤ) • bas i)) =
      Pi.mulSingle i (Multiplicative.ofAdd (n : ℤ)) := by
    funext j
    rw [restr_apply]
    by_cases h : i = j
    · subst h; simp [bas]
    · have : (i : ℕ) ≠ j := fun e => h (Fin.ext e)
      simp [bas, Finsupp.single_apply, this, Ne.symm h]
  have e : zact T hT hc (Multiplicative.ofAdd ((n : ℤ) • bas i)) = gen T hT i ^ n := by
    unfold zact
    rw [MonoidHom.comp_apply, this]
    exact (MonoidHom.noncommPiCoprod_mulSingle _ i _).trans (zpow_natCast (gen T hT i) n)
  unfold actX
  rw [e, SubgroupClass.coe_pow, Equiv.Perm.coe_pow]
  rfl

end
end SparseCorners.Core
end


section
/-! Common limits of two sequences in `L²`. -/

namespace SparseCorners.Core

open MeasureTheory Filter Finset Topology

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

/-- `A` and `B` converge to a common limit. -/
def Same {E : Type*} [TopologicalSpace E] (A B : ℕ → E) : Prop :=
  ∃ g, Tendsto A atTop (𝓝 g) ∧ Tendsto B atTop (𝓝 g)

theorem Same.map {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] {A B : ℕ → E}
    (h : Same A B) {φ : E → F} (hφ : Continuous φ) : Same (fun N => φ (A N)) fun N => φ (B N) := by
  obtain ⟨g, h1, h2⟩ := h
  exact ⟨φ g, (hφ.tendsto g).comp h1, (hφ.tendsto g).comp h2⟩

theorem Same.sum {E ι : Type*} [NormedAddCommGroup E] (s : Finset ι) {A B : ι → ℕ → E}
    (h : ∀ i ∈ s, Same (A i) (B i)) :
    Same (fun N => ∑ i ∈ s, A i N) fun N => ∑ i ∈ s, B i N := by
  choose! g hg using h
  exact ⟨∑ i ∈ s, g i, tendsto_finsetSum s fun i hi => (hg i hi).1,
    tendsto_finsetSum s fun i hi => (hg i hi).2⟩

theorem Same.of_close {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {A B : ℕ → E}
    (h : ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ N' ≥ N₀, dist (A N) (B N') ≤ ε) : Same A B := by
  have hC : CauchySeq A := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, h₀⟩ := h (ε / 3) (by positivity)
    refine ⟨(N₀, N₀), fun p hp => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
    have := dist_triangle_right (A p.1) (A p.2) (B N₀)
    linarith [h₀ p.1 hp.1 N₀ le_rfl, h₀ p.2 hp.2 N₀ le_rfl]
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨g, hg, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨N₀, h₀⟩ := h (ε / 3) (by positivity)
  obtain ⟨N₁, h₁⟩ := Metric.tendsto_atTop.1 hg (ε / 3) (by positivity)
  refine ⟨N₀, fun N hN => ?_⟩
  have a1 := h₀ (max N₀ N₁) (le_max_left _ _) N hN
  have a2 := h₁ (max N₀ N₁) (le_max_right _ _)
  rw [dist_comm] at a1
  linarith [dist_triangle (B N) (A (max N₀ N₁)) g]

theorem dist_toLp {S : Sys} {f g : S.X → ℝ} (hf : Bdd f) (hg : Bdd g) :
    dist ((hf.memLp (μ := S.μ)).toLp f) ((hg.memLp (μ := S.μ)).toLp g) =
      Real.sqrt (nsq S fun x => f x - g x) := by
  rw [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp, toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal (f := f - g) (by norm_num) (by norm_num) (hf.sub hg).1.aestronglyMeasurable,
    Real.sqrt_eq_rpow]
  simp [nsq]

theorem Joint.same {S : Sys} {A B : ℕ → S.X → ℝ} (h : Joint S A B) (hA : ∀ N, Bdd (A N))
    (hB : ∀ N, Bdd (B N)) :
    Same (fun N => ((hA N).memLp (μ := S.μ)).toLp (A N))
      fun N => ((hB N).memLp (μ := S.μ)).toLp (B N) := by
  refine Same.of_close fun ε hε => ?_
  obtain ⟨N₀, h₀⟩ := h (ε ^ 2) (by positivity)
  exact ⟨N₀, fun N hN N' hN' => by
    rw [dist_toLp (hA N) (hB N')]; exact Real.sqrt_le_iff.2 ⟨hε.le, h₀ N hN N' hN'⟩⟩

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- `F` and `H` are represented by sequences in `L²` with a common limit. -/
def SameL2 (μ : Measure X) (F H : ℕ → X → ℂ) : Prop :=
  ∃ A B : ℕ → Lp ℂ 2 μ, (∀ N, ⇑(A N) =ᵐ[μ] F N) ∧ (∀ N, ⇑(B N) =ᵐ[μ] H N) ∧ Same A B

theorem SameL2.sum {ι : Type*} (s : Finset ι) (c : ι → ℂ) {F H : ι → ℕ → X → ℂ}
    (h : ∀ i ∈ s, SameL2 μ (F i) (H i)) :
    SameL2 μ (fun N x => ∑ i ∈ s, c i * F i N x) fun N x => ∑ i ∈ s, c i * H i N x := by
  choose! A B hA hB hS using h
  have key : ∀ (A : ι → Lp ℂ 2 μ) (F : ι → X → ℂ), (∀ i ∈ s, ⇑(A i) =ᵐ[μ] F i) →
      ⇑(∑ i ∈ s, c i • A i) =ᵐ[μ] fun x => ∑ i ∈ s, c i * F i x := by
    intro A F hA
    have : ∀ i ∈ s, ⇑(c i • A i) =ᵐ[μ] fun x => c i * F i x := fun i hi => by
      filter_upwards [Lp.coeFn_smul (c i) (A i), hA i hi] with x h1 h2
      rw [h1, Pi.smul_apply, h2, smul_eq_mul]
    filter_upwards [Lp.coeFn_fun_finsetSum s fun i => c i • A i,
      (eventually_all_finset s).2 this] with x h1 h2
    rw [h1]; exact sum_congr rfl h2
  exact ⟨_, _, fun N => key _ _ fun i hi => hA i hi N, fun N => key _ _ fun i hi => hB i hi N,
    Same.sum s fun i hi => (hS i hi).map (continuous_const_smul (c i))⟩

theorem SameL2.congr {F H F' H' : ℕ → X → ℂ} (h : SameL2 μ F H) (h1 : ∀ N, F N =ᵐ[μ] F' N)
    (h2 : ∀ N, H N =ᵐ[μ] H' N) : SameL2 μ F' H' := by
  obtain ⟨A, B, hA, hB, hS⟩ := h
  exact ⟨A, B, fun N => (hA N).trans (h1 N), fun N => (hB N).trans (h2 N), hS⟩

theorem SameL2.limit {F H : ℕ → X → ℂ} (h : SameL2 μ F H) :
    ∃ g : X → ℂ, MemLp g 2 μ ∧ Tendsto (fun N : ℕ => eLpNorm (F N - g) 2 μ) atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ => eLpNorm (H N - g) 2 μ) atTop (𝓝 0) := by
  obtain ⟨A, B, hA, hB, g, h1, h2⟩ := h
  refine ⟨g, Lp.memLp g, ?_, ?_⟩
  · exact ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' A g).1 h1).congr fun N =>
      eLpNorm_congr_ae ((hA N).sub EventuallyEq.rfl)
  · exact ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' B g).1 h2).congr fun N =>
      eLpNorm_congr_ae ((hB N).sub EventuallyEq.rfl)

/-- Pull back real sequences along a measure-preserving map and view them as complex. -/
theorem sameL2_pull {S : Sys} {π : X → S.X} (hπ : MeasurePreserving π μ S.μ)
    {A B : ℕ → S.X → ℝ} (h : Joint S A B) (hA : ∀ N, Bdd (A N)) (hB : ∀ N, Bdd (B N)) :
    SameL2 μ (fun N x => (A N (π x) : ℂ)) fun N x => (B N (π x) : ℂ) := by
  let φ : Lp ℝ 2 S.μ → Lp ℂ 2 μ := fun u =>
    Complex.ofRealCLM.compLpL 2 μ (Lp.compMeasurePreserving π hπ u)
  have hφ : Continuous φ := (ContinuousLinearMap.continuous _).comp
    (Lp.isometry_compMeasurePreserving hπ).continuous
  have key : ∀ (f : S.X → ℝ) (hf : Bdd f),
      ⇑(φ ((hf.memLp (μ := S.μ)).toLp f)) =ᵐ[μ] fun x => (f (π x) : ℂ) := by
    intro f hf
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL
        (Lp.compMeasurePreserving π hπ ((hf.memLp (μ := S.μ)).toLp f)),
      Lp.coeFn_compMeasurePreserving ((hf.memLp (μ := S.μ)).toLp f) hπ,
      hπ.quasiMeasurePreserving.ae_eq_comp (hf.memLp (μ := S.μ)).coeFn_toLp] with x h1 h2 h3
    simp only [φ]
    rw [h1, h2, h3]; rfl
  exact ⟨_, _, fun N => key _ (hA N), fun N => key _ (hB N), (h.same hA hB).map hφ⟩

end
end SparseCorners.Core
end


section
/-! Reduction of the main statement to the induction on standard systems. -/

namespace SparseCorners.Core

open MeasureTheory Filter Finset Topology

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

/-- The shift model. -/
abbrev Model (l : ℕ) := G → Fin l → ℝ

def shift {l : ℕ} (g : G) (y : Model l) : Model l := fun h => y (h + g)

theorem measurable_shift {l : ℕ} (g : G) : Measurable (shift (l := l) g) :=
  Measurable.of_eval fun h => measurable_pi_apply _

def clamp (C r : ℝ) : ℝ := max (-C) (min C r)

theorem clamp_eq {C r : ℝ} (h : |r| ≤ C) : clamp C r = r := by
  rw [abs_le] at h; simp [clamp, h.1, h.2]

theorem bdd_clamp {Y : Type} [MeasurableSpace Y] {C : ℝ} (hC : 0 ≤ C) {f : Y → ℝ}
    (hf : Measurable f) : Bdd fun y => clamp C (f y) :=
  ⟨measurable_const.max (measurable_const.min hf), C, fun y =>
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩⟩

def ev {l : ℕ} (C : ℝ) (i : Fin l) (y : Model l) : ℝ := clamp C (y 0 i)

theorem bdd_ev {l : ℕ} {C : ℝ} (hC : 0 ≤ C) (i : Fin l) : Bdd (ev C i) :=
  bdd_clamp hC ((measurable_pi_apply i).comp (measurable_pi_apply (0 : G)))

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {l : ℕ}
  (T : Fin l → X ≃ᵐ X) (hT : ∀ i, MeasurePreserving (T i) μ μ)
  (hc : ∀ i j, Function.Commute (T i) (T j))

def orbit (f : Fin l → X → ℝ) (x : X) : Model l := fun g i => f i (actX T hT hc g x)

theorem measurable_orbit {f : Fin l → X → ℝ} (hf : ∀ i, Measurable (f i)) :
    Measurable (orbit T hT hc f) :=
  Measurable.of_eval fun g => Measurable.of_eval fun i =>
    (hf i).comp (actX_mp T hT hc g).measurable

theorem shift_orbit (f : Fin l → X → ℝ) (g : G) (x : X) :
    shift g (orbit T hT hc f x) = orbit T hT hc f (actX T hT hc g x) := by
  funext h i; simp only [shift, orbit, actX_add]

abbrev model {f : Fin l → X → ℝ} (hf : ∀ i, Measurable (f i)) : Sys where
  X := Model l
  μ := μ.map (orbit T hT hc f)
  act := shift
  act_zero x := by funext h; simp [shift]
  act_add g h x := by funext k; simp [shift, add_assoc, add_comm g]
  mp g := ⟨measurable_shift g, by
    have hm := measurable_orbit T hT hc hf
    rw [Measure.map_map (measurable_shift g) hm]
    have : shift g ∘ orbit T hT hc f = orbit T hT hc f ∘ actX T hT hc g :=
      funext (shift_orbit T hT hc f g)
    rw [this, ← Measure.map_map hm (actX_mp T hT hc g).measurable, (actX_mp T hT hc g).map_eq]⟩

/-- The real multiple average. -/
def ravg (f : Fin l → X → ℝ) (a : ℕ → ℕ) (N : ℕ) (x : X) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n ∈ Icc 1 N, ∏ i, f i ((⇑(T i))^[a n] x)

/-- The factors `1, …, l` on the model. -/
def restF {m : ℕ} (S : Sys) (e : Fin (m + 1) → S.X → ℝ) : IFac S :=
  (List.finRange m).map fun i => ((i.succ : ℕ), e i.succ)

theorem term_restF {m : ℕ} (S : Sys) (e : Fin (m + 1) → S.X → ℝ) (n : ℤ) (y : S.X) :
    term S (fac (restF S e)) (bas 0) (e 0) n y = ∏ i : Fin (m + 1), e i (S.act (n • bas i) y) := by
  rw [term_fac, Fin.prod_univ_succ, mul_comm]
  simp [prodF, restF, Function.comp_def, Fin.prod_univ_def]

include hT hc in
theorem sameL2_real {a b : ℕ → ℕ} (Ha : ControlC fun n => a n) (Hb : ControlC fun n => b n)
    (HE : ExtC) (hl : 1 ≤ l) {f : Fin l → X → ℝ} (hf : ∀ i, Measurable (f i)) {C : ℝ}
    (hC : 0 ≤ C) (hbd : ∀ i x, |f i x| ≤ C) :
    SameL2 μ (fun N x => (ravg T f a N x : ℂ)) fun N x => (ravg T f b N x : ℂ) := by
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  let S := model T hT hc hf
  let e : Fin (m + 1) → S.X → ℝ := ev C
  have hr : ∀ p ∈ restF S e, Bdd p.2 := List.forall_mem_map.2 fun i _ => bdd_ev hC _
  have h0 : Bdd (e 0) := bdd_ev hC _
  have hnd : (0 :: (restF S e).map Prod.fst).Nodup := by
    simp only [restF, List.map_map, Function.comp_def, List.nodup_cons, List.mem_map]
    exact ⟨by simp, (List.nodup_finRange m).map fun i j h => by simpa [Fin.ext_iff] using h⟩
  have hJ := conv_all Ha Hb HE _ S (restF S e) 0 (e 0) rfl hnd hr h0
  have hπ : MeasurePreserving (orbit T hT hc f) μ S.μ := ⟨measurable_orbit T hT hc hf, rfl⟩
  have eq : ∀ (a : ℕ → ℕ), (fun N x => (avg S (fac (restF S e)) (bas 0) (e 0) (fun n => a n) N
      (orbit T hT hc f x) : ℂ)) = fun N x => (ravg T f a N x : ℂ) := by
    intro a
    funext N x
    simp only [avg, ravg, term_restF]
    congr 2
    refine sum_congr rfl fun n _ => prod_congr rfl fun i _ => ?_
    change clamp C (f i (actX T hT hc (0 + (a n : ℤ) • bas i) x)) = _
    rw [zero_add, actX_bas, clamp_eq (hbd _ _)]
  have := sameL2_pull hπ hJ (bdd_avg _ (bdd_fac hr) h0 _) (bdd_avg _ (bdd_fac hr) h0 _)
  rwa [eq, eq] at this

/-- Real or imaginary part according to membership in `t`. -/
def part (t : Finset (Fin l)) (z : Fin l → ℂ) (i : Fin l) : ℝ := if i ∈ t then (z i).re else (z i).im

def coef (t : Finset (Fin l)) : ℂ := Complex.I ^ (univ \ t).card

theorem prod_expand (z : Fin l → ℂ) :
    ∏ i, z i = ∑ t : Finset (Fin l), coef t * ((∏ i, part t z i : ℝ) : ℂ) := by
  have : ∏ i, z i = ∏ i, (((z i).re : ℂ) + (z i).im * Complex.I) :=
    prod_congr rfl fun i _ => (Complex.re_add_im _).symm
  rw [this, prod_add, powerset_univ]
  refine sum_congr rfl fun t _ => ?_
  rw [prod_mul_distrib, prod_const, coef]
  simp only [part, prod_ite, Complex.ofReal_mul, Complex.ofReal_prod]
  rw [filter_mem_eq_inter, univ_inter, ← sdiff_eq_filter]
  ring

theorem avg_expand (f : Fin l → X → ℂ) (a : ℕ → ℕ) (N : ℕ) (x : X) :
    SparseCorners.multipleAverage T f a N x = ∑ t : Finset (Fin l),
      coef t * (ravg T (fun i x => part t (fun j => f j x) i) a N x : ℂ) := by
  simp only [SparseCorners.multipleAverage, ravg, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
    Complex.ofReal_sum, mul_left_comm (coef _), ← mul_sum]
  congr 1
  simp only [mul_sum]; rw [sum_comm]
  exact sum_congr rfl fun n _ => prod_expand _

theorem abs_part_le (t : Finset (Fin l)) (z : Fin l → ℂ) (i : Fin l) : |part t z i| ≤ ‖z i‖ := by
  unfold part; split_ifs
  exacts [Complex.abs_re_le_norm _, Complex.abs_im_le_norm _]

theorem measurable_part (t : Finset (Fin l)) {f : Fin l → X → ℂ} (hf : ∀ i, Measurable (f i))
    (i : Fin l) : Measurable fun x => part t (fun j => f j x) i := by
  unfold part; split_ifs
  exacts [Complex.measurable_re.comp (hf i), Complex.measurable_im.comp (hf i)]

theorem exists_rep {f : X → ℂ} (hf : MemLp f ⊤ μ) :
    ∃ g : X → ℂ, Measurable g ∧ (∀ x, ‖g x‖ ≤ max 0 (lpNorm f ⊤ μ)) ∧ f =ᵐ[μ] g := by
  have hm := hf.aestronglyMeasurable
  refine ⟨fun x => if ‖hm.mk f x‖ ≤ max 0 (lpNorm f ⊤ μ) then hm.mk f x else 0, ?_, fun x => ?_, ?_⟩
  · exact Measurable.ite (measurableSet_le hm.measurable_mk.norm measurable_const)
      hm.measurable_mk measurable_const
  · dsimp only; split_ifs with h
    exacts [h, by simp]
  · filter_upwards [hm.ae_eq_mk, ae_le_lpNorm_exponent_top hf] with x h1 h2
    rw [h1] at h2 ⊢
    rw [ite_eq_left (le_max_of_le_right h2)]

include hT in
theorem avg_ae_eq {f g : Fin l → X → ℂ} (h : ∀ i, f i =ᵐ[μ] g i) (a : ℕ → ℕ) (N : ℕ) :
    SparseCorners.multipleAverage T f a N =ᵐ[μ] SparseCorners.multipleAverage T g a N := by
  have : ∀ n ∈ Icc 1 N, ∀ᵐ x ∂μ, ∀ i, f i ((⇑(T i))^[a n] x) = g i ((⇑(T i))^[a n] x) :=
    fun n _ => ae_all_iff.2 fun i => ((hT i).iterate (a n)).quasiMeasurePreserving.ae (h i)
  filter_upwards [(eventually_all_finset _).2 this] with x hx
  simp only [SparseCorners.multipleAverage]
  congr 1
  exact sum_congr rfl fun n hn => prod_congr rfl fun i _ => hx n hn i

include hT hc in
theorem sameL2_complex {a b : ℕ → ℕ} (Ha : ControlC fun n => a n) (Hb : ControlC fun n => b n)
    (HE : ExtC) (hl : 1 ≤ l) {f : Fin l → X → ℂ} (hf : ∀ i, MemLp (f i) ⊤ μ) :
    SameL2 μ (SparseCorners.multipleAverage T f a) (SparseCorners.multipleAverage T f b) := by
  choose g hg hbd hae using fun i => exists_rep (hf i)
  have hC : ∀ i x, ‖g i x‖ ≤ ∑ j, max 0 (lpNorm (f j) ⊤ μ) := fun i x =>
    (hbd i x).trans (single_le_sum (f := fun j => max 0 (lpNorm (f j) ⊤ μ))
      (fun _ _ => le_max_left _ _) (mem_univ i))
  have := SameL2.sum univ coef fun t _ => sameL2_real T hT hc Ha Hb HE hl
    (measurable_part t hg) (sum_nonneg fun _ _ => le_max_left _ _)
    fun i x => (abs_part_le t (fun j => g j x) i).trans (hC i x)
  refine this.congr (fun N => ?_) (fun N => ?_) <;>
    exact (EventuallyEq.of_eq (funext fun x => (avg_expand T g _ N x).symm)).trans
      (avg_ae_eq T hT hae _ N).symm

theorem fl_eq (c : ℝ) : (fun n : ℕ => ((⌊(n : ℝ) ^ c⌋₊ : ℕ) : ℤ)) = fl c :=
  funext fun n => Int.natCast_floor_eq_floor (Real.rpow_nonneg n.cast_nonneg c)

universe u

theorem main (HS : SparseC) (HL : LinearC) (HE : ExtC) :
    (∀ c : ℝ, 1 < c → c < 2 → ∀ l : ℕ, 1 ≤ l →
    ∀ (X : Type u) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
      (T : Fin l → X ≃ᵐ X), (∀ i, MeasurePreserving (T i) μ μ) →
      (∀ i j, Function.Commute (T i) (T j)) →
    ∀ f : Fin l → X → ℂ, (∀ i, MemLp (f i) ⊤ μ) →
    ∃ g : X → ℂ, MemLp g 2 μ ∧
      Tendsto (fun N : ℕ => eLpNorm (multipleAverage T f (fun n => ⌊(n : ℝ) ^ c⌋₊) N - g) 2 μ)
        atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ => eLpNorm (multipleAverage T f id N - g) 2 μ) atTop (𝓝 0)) := by
  intro c h1 h2 l hl X _ μ _ T hT hc f hf
  exact (sameL2_complex T hT hc (a := fun n => ⌊(n : ℝ) ^ c⌋₊) (b := id)
    (by rw [fl_eq]; exact HS c h1 h2) HL HE hl hf).limit

end
end SparseCorners.Core
end

end
