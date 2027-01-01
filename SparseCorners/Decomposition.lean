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

public import SparseCorners.Joining

/-!
# Decomposition through Host's box extension
-/

@[expose] public section

section
/-! Actions, Fejér averages and the algebra of structured functions. -/

namespace SparseCorners.Decomp

open MeasureTheory Filter Topology Finset
open SparseCorners.Core (G Sys Inv InvProd structured fejer box Widths dif)

noncomputable section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

/-- A measure-preserving action of `G`. -/
structure Act {X : Type} [MeasurableSpace X] (μ : Measure X) where
  act : G → X → X
  zero : ∀ x, act 0 x = x
  add : ∀ g h x, act (g + h) x = act g (act h x)
  mp : ∀ g, MeasurePreserving (act g) μ μ

abbrev actOf (S : Sys) : Act S.μ := ⟨S.act, S.act_zero, S.act_add, S.mp⟩

namespace Act
variable {X : Type} [MeasurableSpace X] {μ : Measure X} (A : Act μ)

theorem comm (g h : G) (x : X) : A.act g (A.act h x) = A.act h (A.act g x) := by
  rw [← A.add, ← A.add, add_comm]

theorem neg_cancel (g : G) (x : X) : A.act g (A.act (-g) x) = x := by rw [← A.add]; simp [A.zero]

theorem neg_cancel' (g : G) (x : X) : A.act (-g) (A.act g x) = x := by rw [← A.add]; simp [A.zero]

theorem iterate_eq (a : G) (n : ℕ) (x : X) : (A.act a)^[n] x = A.act ((n : ℤ) • a) x := by
  induction n with
  | zero => simp [A.zero]
  | succ n ih => rw [Function.iterate_succ_apply', ih, ← A.add]; congr 2; push_cast; rw [add_smul, one_smul, add_comm]

/-- Koopman operator of `g`. -/
def op (g : G) : L2 μ →L[ℝ] L2 μ := K (A.mp g)

/-- Ergodic projection of `a`. -/
def pr (a : G) : L2 μ →L[ℝ] L2 μ := P (A.mp a)

theorem op_op (g h : G) (u : L2 μ) : A.op g (A.op h u) = A.op (h + g) u := by
  unfold op; rw [K_K]; exact K_congr _ _ (fun x => (A.add h g x).symm) u

theorem op_zero (u : L2 μ) : A.op 0 u = u :=
  (K_congr _ (MeasurePreserving.id μ) A.zero u).trans (K_id u)

theorem op_iterate (a : G) (n : ℕ) (u : L2 μ) : (K (A.mp a))^[(n : ℕ)] u = A.op ((n : ℤ) • a) u := by
  rw [K_iterate]; exact K_congr _ _ (A.iterate_eq a n) u

theorem pr_op_nat (a : G) (n : ℕ) (u : L2 μ) : A.pr a (A.op ((n : ℤ) • a) u) = A.pr a u := by
  rw [← op_iterate]; exact P_iterate _ n u

theorem pr_op (a : G) (k : ℤ) (u : L2 μ) : A.pr a (A.op (k • a) u) = A.pr a u := by
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · exact A.pr_op_nat a n u
  · rw [← A.pr_op_nat a n (A.op _ u), op_op, ← add_smul]; simp [op_zero]

theorem op_pr (a g : G) (u : L2 μ) : A.op g (A.pr a u) = A.pr a (A.op g u) :=
  intertwine_P _ _ _ (fun w => by
    change A.op g (A.op a w) = A.op a (A.op g w); rw [op_op, op_op, add_comm]) u

theorem ip_op (g : G) (u v : L2 μ) : ip (A.op g u) (A.op g v) = ip u v := ip_K _ u v

theorem ip_op_sub (a : G) (i j : ℤ) (u : L2 μ) :
    ip u (A.op ((i - j) • a) u) = ip (A.op (j • a) u) (A.op (i • a) u) := by
  rw [← A.ip_op (j • a) u, op_op, ← add_smul, sub_add_cancel]

theorem fejer_eq (a : G) (M : ℕ) (u : L2 μ) :
    fejer M (fun k => ip u (A.op (k • a) u)) = ‖ces (K (A.mp a)) M u‖ ^ 2 := by
  rw [norm_sq]
  unfold ip ces fejer
  rw [real_inner_smul_left, real_inner_smul_right, inner_sum, ← mul_assoc, ← sq, inv_pow]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [sum_inner]
  refine sum_congr rfl fun j _ => ?_
  rw [op_iterate, op_iterate]
  exact A.ip_op_sub a i j u

theorem tendsto_fejer (a : G) (u : L2 μ) :
    Tendsto (fun M => fejer M fun k => ip u (A.op (k • a) u)) atTop (𝓝 (ip u (A.pr a u))) := by
  simp only [fejer_eq]
  have : ip u (A.pr a u) = ‖A.pr a u‖ ^ 2 := by
    rw [norm_sq]; unfold pr; rw [ip_P, P_P]
  rw [this]; exact (tendsto_P (A.mp a) u).norm.pow 2

end Act

theorem abs_fejer_sub_le {M : ℕ} (hM : 1 ≤ M) {F H : ℤ → ℝ} {δ : ℝ}
    (h : ∀ i < M, ∀ j < M, |F ((i : ℤ) - j) - H ((i : ℤ) - j)| ≤ δ) :
    |fejer M F - fejer M H| ≤ δ := by
  have e : fejer M F - fejer M H = fejer M fun k => F k - H k := by
    simp [fejer, sum_sub_distrib, mul_sub]
  rw [e, abs_le]
  constructor
  · have : fejer M (fun _ => -δ) ≤ fejer M fun k => F k - H k := by
      unfold fejer; gcongr with i hi j hj
      exact (abs_le.1 (h i (mem_range.1 hi) j (mem_range.1 hj))).1
    rwa [SparseCorners.Core.fejer_const hM] at this
  · have : (fejer M fun k => F k - H k) ≤ fejer M (fun _ => δ) := by
      unfold fejer; gcongr with i hi j hj
      exact (abs_le.1 (h i (mem_range.1 hi) j (mem_range.1 hj))).2
    rwa [SparseCorners.Core.fejer_const hM] at this

theorem fejer_congr {M : ℕ} {F H : ℤ → ℝ} (h : ∀ k, F k = H k) : fejer M F = fejer M H := by
  rw [funext h]

/-! ### Structured functions -/

section
variable {S : Sys}

theorem inv_const (a : G) (c : ℝ) : Inv S a fun _ => c := Eventually.of_forall fun _ => rfl

theorem inv_mul {a : G} {f g : S.X → ℝ} (hf : Inv S a f) (hg : Inv S a g) :
    Inv S a fun x => f x * g x := by
  filter_upwards [hf, hg] with x h1 h2; rw [h1, h2]

theorem invProd_bdd {ds : List G} {h : S.X → ℝ} (H : InvProd S ds h) : Bdd h := by
  induction ds generalizing h with
  | nil => rw [H]; exact Bdd.const 1
  | cons a ds ih => obtain ⟨u, v, hu, _, hv, rfl⟩ := H; exact Bdd.mul hu (ih hv)

theorem invProd_one (ds : List G) : InvProd S ds fun _ => 1 := by
  induction ds with
  | nil => rfl
  | cons a ds ih => exact ⟨_, _, Bdd.const 1, inv_const a 1, ih, by simp⟩

theorem invProd_mul {ds : List G} {h h' : S.X → ℝ} (H : InvProd S ds h) (H' : InvProd S ds h') :
    InvProd S ds fun x => h x * h' x := by
  induction ds generalizing h h' with
  | nil => rw [H, H']; simp [InvProd]
  | cons a ds ih =>
    obtain ⟨u, v, hu, iu, hv, rfl⟩ := H
    obtain ⟨u', v', hu', iu', hv', rfl⟩ := H'
    exact ⟨_, _, Bdd.mul hu hu', inv_mul iu iu', ih hv hv', by funext x; ring⟩

theorem invProd_comp {Y : Sys} {φ : Y.X → S.X} (hφ : MeasurePreserving φ Y.μ S.μ) {ds : List G}
    (hc : ∀ b ∈ ds, ∀ y, φ (Y.act b y) = S.act b (φ y)) {h : S.X → ℝ} (H : InvProd S ds h) :
    InvProd Y ds fun y => h (φ y) := by
  induction ds generalizing h with
  | nil => rw [H]; rfl
  | cons a ds ih =>
    obtain ⟨u, v, hu, iu, hv, rfl⟩ := H
    refine ⟨_, _, Bdd.comp hu hφ.measurable, ?_, ih (fun b hb => hc b (by simp [hb])) hv, rfl⟩
    filter_upwards [hφ.quasiMeasurePreserving.ae iu] with y hy
    rw [hc a (by simp), hy]

theorem structured_bdd {ds : List G} {h : S.X → ℝ} (H : h ∈ structured S ds) : Bdd h := by
  induction H using Submodule.span_induction with
  | mem x hx => exact invProd_bdd hx
  | zero => exact Bdd.const 0
  | add x y _ _ hx hy => exact hx.add hy
  | smul c x _ hx => exact hx.smul c

theorem structured_mul_left {ds : List G} {f g : S.X → ℝ} (hf : InvProd S ds f)
    (hg : g ∈ structured S ds) : (fun x => f x * g x) ∈ structured S ds := by
  induction hg using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (invProd_mul hf hx)
  | zero => convert (structured S ds).zero_mem using 1; funext x; simp
  | add x y _ _ hx hy => convert (structured S ds).add_mem hx hy using 1; funext x; simp [mul_add]
  | smul c x _ hx =>
    convert (structured S ds).smul_mem c hx using 1; funext x; simp; ring

theorem structured_alg (ds : List G) : Alg (structured S ds) where
  bdd _ h := structured_bdd h
  one := Submodule.subset_span (invProd_one ds)
  mul f hf g hg := by
    induction hf using Submodule.span_induction with
    | mem x hx => exact structured_mul_left hx hg
    | zero => convert (structured S ds).zero_mem using 1; funext x; simp
    | add x y _ _ hx hy =>
      convert (structured S ds).add_mem hx hy using 1; funext x; simp [add_mul]
    | smul c x _ hx =>
      convert (structured S ds).smul_mem c hx using 1; funext x; simp; ring

theorem structured_comp {Y : Sys} {φ : Y.X → S.X} (hφ : MeasurePreserving φ Y.μ S.μ)
    {ds : List G} (hc : ∀ b ∈ ds, ∀ y, φ (Y.act b y) = S.act b (φ y)) {h : S.X → ℝ}
    (H : h ∈ structured S ds) : (fun y => h (φ y)) ∈ structured Y ds := by
  induction H using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (invProd_comp hφ hc hx)
  | zero => exact (structured Y ds).zero_mem
  | add x y _ _ hx hy => exact (structured Y ds).add_mem hx hy
  | smul c x _ hx => exact (structured Y ds).smul_mem c hx

end

end

end SparseCorners.Decomp
end


section
/-! Host's box system, built recursively from the innermost direction. -/

namespace SparseCorners.Decomp

open MeasureTheory Filter Topology Finset
open SparseCorners.Core (G Sys Inv InvProd structured fejer box Widths dif Free)

noncomputable section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

/-- The box system over `S` for the directions `ds`. The directions in `outer` act
diagonally. -/
structure Cube (S : Sys) (ds outer : List G) where
  Y : Sys
  π : Y.X → S.X
  mp : MeasurePreserving π Y.μ S.μ
  π_act : ∀ g y, π (Y.act g y) = S.act g (π y)
  /-- Product over all vertices but the root. -/
  R : (S.X → ℝ) → Y.X → ℝ
  R_prod : ∀ f, Bdd f → InvProd Y ds (R f)
  R_dif : ∀ b ∈ outer, ∀ (k : ℤ) f y, R (dif S (k • b) f) y = R f y * R f (Y.act (k • b) y)
  /-- The complementary transformations. -/
  c : G → Y.X → Y.X
  c_mp : ∀ b, MeasurePreserving (c b) Y.μ Y.μ
  c_π : ∀ b y, π (c b y) = π y
  c_act : ∀ b g y, c b (Y.act g y) = Y.act g (c b y)
  c_c : ∀ b b' y, c b (c b' y) = c b' (c b y)
  root : ∀ u : L2 Y.μ, (∀ b ∈ ds, K (c_mp b) u = u) → ∃ w, K mp w = u
  approx : ∀ {ι : Type} (I : Finset ι) (F : ι → S.X → ℝ), (∀ i ∈ I, Bdd (F i)) →
    ∀ δ : ℝ, 0 < δ → ∃ Ms, Widths ds Ms ∧
      ∀ i ∈ I, |box S (ds.zip Ms) (F i) - ∫ y, F i (π y) * R (F i) y ∂Y.μ| < δ

variable {S : Sys}

theorem bdd_dif (g : G) {f : S.X → ℝ} (hf : Bdd f) : Bdd (dif S g f) :=
  hf.mul (hf.comp (S.mp g).measurable)

def cube0 (S : Sys) (outer : List G) : Cube S [] outer where
  Y := S
  π := id
  mp := MeasurePreserving.id _
  π_act _ _ := rfl
  R _ _ := 1
  R_prod _ _ := rfl
  R_dif _ _ _ _ _ := by simp
  c _ := id
  c_mp _ := MeasurePreserving.id _
  c_π _ _ := rfl
  c_act _ _ _ := rfl
  c_c _ _ _ := rfl
  root u _ := ⟨u, K_id u⟩
  approx I F _ δ hδ := ⟨[], ⟨rfl, by simp⟩, fun i _ => by simpa [SparseCorners.Core.box.eq_1] using hδ⟩

namespace Cube
variable {ds outer : List G}

/-- Product over all vertices. -/
def T (C : Cube S ds outer) (f : S.X → ℝ) : C.Y.X → ℝ := fun y => f (C.π y) * C.R f y

theorem bdd_R (C : Cube S ds outer) {f : S.X → ℝ} (hf : Bdd f) : Bdd (C.R f) :=
  invProd_bdd (C.R_prod f hf)

theorem bdd_T (C : Cube S ds outer) {f : S.X → ℝ} (hf : Bdd f) : Bdd (C.T f) :=
  (hf.comp C.mp.measurable).mul (C.bdd_R hf)

theorem integral_T_dif (C : Cube S ds outer) {b : G} (hb : b ∈ outer) (k : ℤ) {f : S.X → ℝ}
    (hf : Bdd f) : ∫ y, C.T (dif S (k • b) f) y ∂C.Y.μ =
      ip (L C.Y.μ (C.T f)) ((actOf C.Y).op (k • b) (L C.Y.μ (C.T f))) := by
  unfold Act.op
  rw [K_L _ (C.bdd_T hf), ip_L (C.bdd_T hf) ((C.bdd_T hf).comp (C.Y.mp _).measurable)]
  congr 1; funext y
  simp only [T, C.R_dif b hb, C.π_act, dif]; ring

end Cube

/-! ### One doubling step -/

section step
variable {ds outer : List G} {a : G} (C : Cube S ds (a :: outer)) (φ : G →+ ℤ)

/-- The part of `g` acting on the second half. -/
def rest (a : G) (φ : G →+ ℤ) (g : G) : G := g - φ g • a

theorem rest_add (g h : G) : rest a φ (g + h) = rest a φ g + rest a φ h := by
  simp only [rest, map_add, add_smul]; abel

theorem mp_step (g : G) : MeasurePreserving (Prod.map (C.Y.act g) (C.Y.act (rest a φ g)))
    (join C.Y.μ (C.Y.act a)) (join C.Y.μ (C.Y.act a)) := by
  refine mp_join_right (C.Y.mp a) (C.Y.mp g) (C.Y.mp _) ((actOf C.Y).comm g a) fun v => ?_
  change (actOf C.Y).pr a ((actOf C.Y).op (rest a φ g) v) = (actOf C.Y).pr a ((actOf C.Y).op g v)
  rw [rest, sub_eq_add_neg, ← neg_smul, ← Act.op_op, Act.pr_op]

def stepSys : Sys where
  X := C.Y.X × C.Y.X
  μ := join C.Y.μ (C.Y.act a)
  act g := Prod.map (C.Y.act g) (C.Y.act (rest a φ g))
  act_zero z := Prod.ext (C.Y.act_zero _) (by simp [rest, C.Y.act_zero])
  act_add g h z := Prod.ext (C.Y.act_add _ _ _) (by simp [rest_add, C.Y.act_add])
  mp := mp_step C φ

theorem mp_right : MeasurePreserving (Prod.map id (C.Y.act a))
    (join C.Y.μ (C.Y.act a)) (join C.Y.μ (C.Y.act a)) :=
  mp_join_right (C.Y.mp a) (MeasurePreserving.id _) (C.Y.mp a) (fun _ => rfl) fun v => by
    rw [P_K, K_id]

theorem mp_cdiag (b : G) : MeasurePreserving (Prod.map (C.c b) (C.c b))
    (join C.Y.μ (C.Y.act a)) (join C.Y.μ (C.Y.act a)) :=
  mp_join_diag (C.Y.mp a) (C.c_mp b) (C.c_act b a)

open Classical in
def stepC (b : G) : C.Y.X × C.Y.X → C.Y.X × C.Y.X :=
  if b = a then Prod.map id (C.Y.act a) else Prod.map (C.c b) (C.c b)

theorem stepC_self : stepC C a = Prod.map id (C.Y.act a) := ite_eq_left rfl

theorem stepC_ne {b : G} (hb : b ≠ a) : stepC C b = Prod.map (C.c b) (C.c b) := ite_eq_right hb

theorem mp_stepC (b : G) : MeasurePreserving (stepC C b)
    (join C.Y.μ (C.Y.act a)) (join C.Y.μ (C.Y.act a)) := by
  by_cases hb : b = a
  · rw [hb, stepC_self]; exact mp_right C
  · rw [stepC_ne C hb]; exact mp_cdiag C b

def stepR (f : S.X → ℝ) : C.Y.X × C.Y.X → ℝ := fun z => C.T f z.2 * C.R f z.1

theorem integral_stepT {f : S.X → ℝ} (hf : Bdd f) :
    ∫ z, f (C.π z.1) * stepR C f z ∂join C.Y.μ (C.Y.act a) =
      ip (L C.Y.μ (C.T f)) ((actOf C.Y).pr a (L C.Y.μ (C.T f))) := by
  unfold Act.pr
  rw [← integral_join (C.Y.mp a) (C.bdd_T hf) (C.bdd_T hf)]
  congr 1; funext z; simp only [stepR, Cube.T]; ring

theorem step_approx {ι : Type} (I : Finset ι) (F : ι → S.X → ℝ) (hF : ∀ i ∈ I, Bdd (F i))
    (δ : ℝ) (hδ : 0 < δ) : ∃ Ms, Widths (a :: ds) Ms ∧
      ∀ i ∈ I, |box S ((a :: ds).zip Ms) (F i) -
        ∫ z, F i (C.π z.1) * stepR C (F i) z ∂join C.Y.μ (C.Y.act a)| < δ := by
  let H : ι → ℤ → ℝ := fun i k => ∫ y, C.T (dif S (k • a) (F i)) y ∂C.Y.μ
  have hH : ∀ i ∈ I, H i = fun k =>
      ip (L C.Y.μ (C.T (F i))) ((actOf C.Y).op (k • a) (L C.Y.μ (C.T (F i)))) := fun i hi =>
    funext fun k => C.integral_T_dif (by simp) k (hF i hi)
  have hev : ∀ᶠ M in atTop, ∀ i ∈ I, |fejer M (H i) -
      ∫ z, F i (C.π z.1) * stepR C (F i) z ∂join C.Y.μ (C.Y.act a)| < δ / 2 := by
    rw [eventually_all_finset]; intro i hi
    rw [hH i hi, integral_stepT C (hF i hi)]
    have := (Metric.tendsto_nhds.1 ((actOf C.Y).tendsto_fejer a (L C.Y.μ (C.T (F i))))) (δ / 2)
      (by positivity)
    simpa [Real.dist_eq] using this
  obtain ⟨M, hM, hM1⟩ := (hev.and (eventually_ge_atTop 1)).exists
  obtain ⟨Ms, hW, hMs⟩ := C.approx (I ×ˢ (range M ×ˢ range M))
    (fun p => dif S (((p.2.1 : ℤ) - p.2.2) • a) (F p.1))
    (fun p hp => bdd_dif _ (hF _ (mem_product.1 hp).1)) (δ / 2) (by positivity)
  refine ⟨M :: Ms, ⟨by simp [hW.1], by simpa using ⟨hM1, hW.2⟩⟩, fun i hi => ?_⟩
  have h1 := abs_fejer_sub_le hM1 (F := fun k => box S (ds.zip Ms) (dif S (k • a) (F i)))
    (H := H i) (δ := δ / 2) fun m hm n hn => (hMs (i, m, n) (by simp [hi, hm, hn])).le
  have h2 := hM i hi
  change |fejer M (fun k => box S (ds.zip Ms) (dif S (k • a) (F i))) - _| < δ
  exact (abs_sub_le _ _ _).trans_lt (by linarith)

theorem step_root (ha : a ∉ ds) (u : L2 (join C.Y.μ (C.Y.act a)))
    (hu : ∀ b ∈ a :: ds, K (mp_stepC C b) u = u) :
    ∃ w, K (C.mp.comp (mp_fst (C.Y.mp a))) w = u := by
  obtain ⟨v, rfl⟩ := exists_fst (C.Y.mp a) (mp_right C)
    ((K_congr _ _ (fun z => by rw [stepC_self]) u).trans (hu a (by simp)))
  obtain ⟨w, rfl⟩ := C.root v fun b hb => by
    have hne : b ≠ a := fun h => ha (h ▸ hb)
    apply K_inj (mp_fst (C.Y.mp a))
    rw [← hu b (by simp [hb]), K_K, K_K]
    exact K_congr _ _ (fun z => by simp [stepC_ne C hne]) v
  exact ⟨w, (K_K _ _ w).symm⟩

variable {φ}

theorem rest_of_zero {b : G} (hb : φ b = 0) (k : ℤ) : rest a φ (k • b) = k • b := by
  simp [rest, hb]

theorem rest_self (ha : φ a = 1) : rest a φ a = 0 := by simp [rest, ha]

def step (ha : φ a = 1) (hds : ∀ b ∈ ds, φ b = 0) (hout : ∀ b ∈ outer, φ b = 0) :
    Cube S (a :: ds) outer where
  Y := stepSys C φ
  π z := C.π z.1
  mp := C.mp.comp (mp_fst (C.Y.mp a))
  π_act g z := C.π_act g z.1
  R := stepR C
  R_prod f hf := by
    refine ⟨fun z : C.Y.X × C.Y.X => C.T f z.2, fun z : C.Y.X × C.Y.X => C.R f z.1,
      (C.bdd_T hf).comp measurable_snd, Eventually.of_forall fun z => ?_, ?_, rfl⟩
    · change C.T f (C.Y.act (rest a φ a) z.2) = _
      rw [rest_self ha, C.Y.act_zero]
    · exact invProd_comp (Y := stepSys C φ) (mp_fst (C.Y.mp a)) (fun _ _ _ => rfl) (C.R_prod f hf)
  R_dif b hb k f z := by
    change C.T _ z.2 * C.R _ z.1 = C.T f z.2 * C.R f z.1 *
      (C.T f (C.Y.act (rest a φ (k • b)) z.2) * C.R f (C.Y.act (k • b) z.1))
    rw [rest_of_zero (hout b hb)]
    simp only [Cube.T, C.R_dif b (by simp [hb]), C.π_act, dif]; ring
  c := stepC C
  c_mp := mp_stepC C
  c_π b z := by
    by_cases hb : b = a
    · subst hb; rw [stepC_self]; rfl
    · rw [stepC_ne C hb]; exact C.c_π b _
  c_act b g z := by
    change stepC C b (Prod.map (C.Y.act g) (C.Y.act (rest a φ g)) z) =
      Prod.map (C.Y.act g) (C.Y.act (rest a φ g)) (stepC C b z)
    by_cases hb : b = a
    · subst hb; rw [stepC_self]
      exact Prod.ext rfl ((actOf C.Y).comm _ _ _)
    · rw [stepC_ne C hb]
      exact Prod.ext (C.c_act _ _ _) (C.c_act _ _ _)
  c_c b b' z := by
    change stepC C b (stepC C b' z) = stepC C b' (stepC C b z)
    by_cases hb : b = a <;> by_cases hb' : b' = a
    · rw [hb, hb']
    · rw [hb, stepC_self, stepC_ne C hb']; exact Prod.ext rfl (C.c_act _ _ _).symm
    · rw [hb', stepC_self, stepC_ne C hb]; exact Prod.ext rfl (C.c_act _ _ _)
    · rw [stepC_ne C hb, stepC_ne C hb']; exact Prod.ext (C.c_c _ _ _) (C.c_c _ _ _)
  root := step_root C fun h => by simpa [ha] using hds a h
  approx := step_approx C

end step

theorem nonempty_cube (S : Sys) (ds : List G) : ∀ outer : List G, Free (ds ++ outer) →
    Nonempty (Cube S ds outer) := by
  induction ds with
  | nil => exact fun outer _ => ⟨cube0 S outer⟩
  | cons a ds ih =>
    intro outer hF
    have hperm : (ds ++ a :: outer).Perm (a :: ds ++ outer) := List.perm_middle
    obtain ⟨C⟩ := ih (a :: outer) ⟨hperm.nodup_iff.2 hF.1, fun b hb => by
      obtain ⟨φ, h1, h2⟩ := hF.2 b (hperm.subset hb)
      exact ⟨φ, h1, fun b' h => h2 b' (hperm.subset h)⟩⟩
    obtain ⟨φ, h1, h2⟩ := hF.2 a (by simp)
    have hnd : a ∉ ds ++ outer := (List.nodup_cons.1 hF.1).1
    have key : ∀ b ∈ ds ++ outer, φ b = 0 := fun b hb =>
      h2 b (List.mem_cons_of_mem _ hb) fun e => hnd (e ▸ hb)
    exact ⟨step C h1 (fun b hb => key b (by simp [hb])) (fun b hb => key b (by simp [hb]))⟩

end

end SparseCorners.Decomp
end


section
/-! The decomposition through Host's box extension. -/

namespace SparseCorners.Decomp

open MeasureTheory Filter Topology Finset
open SparseCorners.Core (G Sys Inv InvProd structured fejer box Widths dif Free Small)

noncomputable section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

variable {S : Sys} {ds outer : List G}

namespace Cube
variable (C : Cube S ds outer)

/-- Iterated projection onto the functions fixed by the complementary transformations. -/
def Q : List G → L2 C.Y.μ → L2 C.Y.μ
  | [], u => u
  | b :: l, u => P (C.c_mp b) (Q l u)

theorem Q_comm (b : G) (l : List G) (u : L2 C.Y.μ) :
    K (C.c_mp b) (C.Q l u) = C.Q l (K (C.c_mp b) u) := by
  induction l with
  | nil => rfl
  | cons b' l ih =>
    simp only [Q]
    rw [← ih]
    exact intertwine_P _ _ _ (fun w => by rw [K_K, K_K]; exact K_congr _ _ (C.c_c b' b) w) _

theorem Q_fix (l : List G) (u : L2 C.Y.μ) {b : G} (hb : b ∈ l) :
    K (C.c_mp b) (C.Q l u) = C.Q l u := by
  induction l with
  | nil => simp at hb
  | cons b' l ih =>
    rcases List.mem_cons.1 hb with rfl | hb
    · exact K_P _ _
    · simp only [Q]
      have := C.Q_comm b [b'] (C.Q l u)
      simp only [Q] at this
      rw [this, ih hb]

theorem ip_Q (l : List G) {w : L2 C.Y.μ} (hw : ∀ b, K (C.c_mp b) w = w) (u : L2 C.Y.μ) :
    ip w (C.Q l u) = ip w u := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [Q]; rw [ip_P_left _ (hw b), ih]

theorem c_K (b : G) (w : L2 S.μ) : K (C.c_mp b) (K C.mp w) = K C.mp w := by
  rw [K_K]; exact K_congr _ _ (C.c_π b) w

/-- Closure of the structured functions. -/
def A : Submodule ℝ (L2 C.Y.μ) := cl C.Y.μ (structured_alg ds)

theorem isClosed_A : IsClosed (C.A : Set (L2 C.Y.μ)) := isClosed_cl _

theorem c_mem_A (b : G) {u : L2 C.Y.μ} (hu : u ∈ C.A) : K (C.c_mp b) u ∈ C.A := by
  refine cl_induction (structured_alg ds) (p := fun u => K (C.c_mp b) u ∈ C.A)
    (C.isClosed_A.preimage (K (C.c_mp b)).continuous) (fun f hf => ?_) hu
  rw [K_L _ (structured_bdd hf)]
  exact L_mem_cl _ (structured_comp (C.c_mp b) (fun g _ y => C.c_act b g y) hf)

theorem Q_mem_A (l : List G) {u : L2 C.Y.μ} (hu : u ∈ C.A) : C.Q l u ∈ C.A := by
  induction l with
  | nil => exact hu
  | cons b l ih => exact P_mem _ C.isClosed_A (fun _ h => C.c_mem_A b h) ih

/-- Functions on `S` that are limits of structured functions on the extension. -/
def W : Submodule ℝ (L2 S.μ) := C.A.comap (K C.mp).toLinearMap

theorem isClosed_W : IsClosed (C.W : Set (L2 S.μ)) := C.isClosed_A.preimage (K C.mp).continuous

theorem small_of_orth {f : S.X → ℝ} (hf : Bdd f) (h : ∀ w ∈ C.W, ip (L S.μ f) w = 0) :
    Small S ds f := by
  intro δ hδ
  obtain ⟨w, hw⟩ := C.root (C.Q ds (L C.Y.μ (C.R f))) fun b hb => C.Q_fix ds _ hb
  have h0 : ∫ y, f (C.π y) * C.R f y ∂C.Y.μ = 0 := by
    rw [← ip_L (hf.comp C.mp.measurable) (C.bdd_R hf), ← K_L C.mp hf,
      ← C.ip_Q ds (fun b => C.c_K b _), ← hw, ip_K]
    apply h
    change K C.mp w ∈ C.A
    rw [hw]; exact C.Q_mem_A ds (L_mem_cl _ (Submodule.subset_span (C.R_prod f hf)))
  obtain ⟨Ms, hMs, hlt⟩ := C.approx ({()} : Finset Unit) (fun _ => f) (fun _ _ => hf) δ hδ
  refine ⟨Ms, hMs, ?_⟩
  have := hlt () (by simp)
  rw [h0, sub_zero] at this
  exact (le_abs_self _).trans_lt this

end Cube

theorem ext : SparseCorners.Core.ExtC := by
  intro S ds f _ hF hf ε hε
  have hf : Bdd f := hf
  obtain ⟨C⟩ := nonempty_cube S ds [] (by simpa using hF)
  obtain ⟨M, hM⟩ := hf.2
  obtain ⟨g, hg, hgW⟩ := exists_bdd_pr (μ := S.μ) (W := C.W) (abs_nonneg M)
    (fun u hu => by
      rw [C.isClosed_W.submodule_topologicalClosure_eq] at hu
      change K C.mp _ ∈ C.A
      rw [K_clampL]; exact clampL_mem_cl _ _ hu) hf fun x => (hM x).trans (le_abs_self M)
  have hgA : K C.mp (L S.μ g) ∈ C.A := by rw [hgW]; exact pr_mem' C.isClosed_W _
  obtain ⟨h, hh, hlt⟩ := exists_near (structured_alg ds) hgA (Real.sqrt_pos.2 hε)
  refine ⟨C.Y, C.π, fun x => f x - g x, h, ⟨C.mp, C.π_act⟩, hf.sub hg, ?_, hh, ?_⟩
  · refine C.small_of_orth (hf.sub hg) fun w hw => ?_
    rw [L_sub hf hg, hgW]; exact ip_sub_pr _ hw
  · have hb := (hg.comp C.mp.measurable).sub (structured_bdd hh)
    have e : SparseCorners.Core.nsq C.Y (fun y => f (C.π y) - (f (C.π y) - g (C.π y)) - h y) =
        ‖K C.mp (L S.μ g) - L C.Y.μ h‖ ^ 2 := by
      rw [K_L _ hg, ← L_sub (hg.comp C.mp.measurable) (structured_bdd hh), norm_sq_L hb]
      unfold SparseCorners.Core.nsq; congr 1; funext y; ring
    rw [e]
    exact (Real.lt_sqrt (norm_nonneg _)).1 hlt

end

end SparseCorners.Decomp
end

end
