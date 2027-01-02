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

public import Mathlib

@[expose] public section

set_option linter.all false

/-!
# Gauges and spectral projections

A `Gauge A V` is a norm on a vector space over a field with an absolute value `A`. It covers
both the Hermitian norms of Lemma 5.4 of the written proof and the norms attached to lattices
in Lemma 5.2. For an operator acting diagonally in a basis, the projections onto its
eigenspaces have norm bounded in terms of the operator, its eigenvalues and their differences.
-/

set_option linter.unusedSectionVars false

namespace OrbitGeom

open Finset

/-- A norm on `V` compatible with the absolute value `A`. -/
structure Gauge {E : Type*} [Field E] (A : AbsoluteValue E ℝ) (V : Type*) [AddCommGroup V]
    [Module E V] where
  toFun : V → ℝ
  nonneg : ∀ u, 0 ≤ toFun u
  eq_zero : ∀ u, toFun u = 0 → u = 0
  smul : ∀ (c : E) (u : V), toFun (c • u) = A c * toFun u
  add_le : ∀ u v, toFun (u + v) ≤ toFun u + toFun v

namespace Gauge

variable {E V : Type*} [Field E] {A : AbsoluteValue E ℝ} [AddCommGroup V] [Module E V]
  (N : Gauge A V)

instance : CoeFun (Gauge A V) fun _ => V → ℝ := ⟨Gauge.toFun⟩

@[simp] theorem zero : N 0 = 0 := by simpa using N.smul 0 0

theorem pos {u : V} (hu : u ≠ 0) : 0 < N u :=
  (N.nonneg u).lt_of_ne fun h => hu (N.eq_zero u h.symm)

@[simp] theorem neg (u : V) : N (-u) = N u := by
  simpa using N.smul (-1) u

theorem sub_le (u v : V) : N (u - v) ≤ N u + N v := by
  simpa [sub_eq_add_neg] using N.add_le u (-v)

theorem sum_le {κ : Type*} (s : Finset κ) (f : κ → V) : N (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (N.add_le _ _).trans (by linarith)

theorem sum_le_card_mul {κ : Type*} (s : Finset κ) (f : κ → V) {M : ℝ}
    (h : ∀ i ∈ s, N (f i) ≤ M) : N (∑ i ∈ s, f i) ≤ s.card * M :=
  (N.sum_le s f).trans (by simpa using sum_le_sum h)

/-- Pull back a gauge along an injective linear map. -/
def comap {W : Type*} [AddCommGroup W] [Module E W] (f : W →ₗ[E] V)
    (hf : Function.Injective f) : Gauge A W where
  toFun w := N (f w)
  nonneg w := N.nonneg _
  eq_zero w h := hf (by simpa using N.eq_zero _ h)
  smul c w := by simp [N.smul]
  add_le u v := by simpa using N.add_le (f u) (f v)

@[simp] theorem comap_apply {W : Type*} [AddCommGroup W] [Module E W] (f : W →ₗ[E] V)
    (hf : Function.Injective f) (w : W) : N.comap f hf w = N (f w) := rfl

end Gauge

/-! ### Coordinate projections -/

section Proj

variable {E κ W : Type*} [Field E] [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W]

/-- The operator acting by `ev (wt k)` on the `k`-th coordinate. -/
def diagOp (wt : κ → W) (ev : W → E) (u : κ → E) : κ → E := fun k => ev (wt k) * u k

/-- The projection onto the coordinates of weight `w`. -/
def proj (wt : κ → W) (w : W) (u : κ → E) : κ → E := fun k => if wt k = w then u k else 0

theorem sum_proj (wt : κ → W) (u : κ → E) : ∑ w, proj wt w u = u := by
  ext k; simp [proj, Finset.sum_apply]

/-- One elimination step `(T - ev m) / (ev w - ev m)`. -/
def elim (wt : κ → W) (ev : W → E) (w m : W) (u : κ → E) : κ → E :=
  (ev w - ev m)⁻¹ • (diagOp wt ev u - ev m • u)

theorem elim_apply (wt : κ → W) (ev : W → E) (w m : W) (u : κ → E) (k : κ) :
    elim wt ev w m u k = (ev (wt k) - ev m) / (ev w - ev m) * u k := by
  simp only [elim, diagOp, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring

/-- Eliminate all weights in `s`. -/
def elimAll (wt : κ → W) (ev : W → E) (w : W) (s : Finset W) (u : κ → E) : κ → E :=
  fun k => (∏ m ∈ s, (ev (wt k) - ev m) / (ev w - ev m)) * u k

theorem elimAll_insert (wt : κ → W) (ev : W → E) (w : W) {m : W} {s : Finset W} (hm : m ∉ s)
    (u : κ → E) : elimAll wt ev w (insert m s) u = elim wt ev w m (elimAll wt ev w s u) := by
  ext k; simp only [elimAll, elim_apply, prod_insert hm]; ring

theorem elimAll_erase (wt : κ → W) {ev : W → E} (hev : Function.Injective ev) (w : W)
    (u : κ → E) : elimAll wt ev w (univ.erase w) u = proj wt w u := by
  ext k
  simp only [elimAll, proj]
  split_ifs with h
  · rw [h, prod_eq_one, one_mul]
    intro m hm
    exact div_self (sub_ne_zero.2 fun e => (mem_erase.1 hm).1 (hev e).symm)
  · rw [prod_eq_zero (i := wt k) (mem_erase.2 ⟨h, mem_univ _⟩) (by simp), zero_mul]

variable {A : AbsoluteValue E ℝ}

theorem gauge_elim_le (N : Gauge A (κ → E)) (wt : κ → W) (ev : W → E) (w m : W) {M D : ℝ}
    (hT : ∀ u, N (diagOp wt ev u) ≤ M * N u) (hm : A (ev m) ≤ M)
    (hD : 1 ≤ D * A (ev w - ev m)) (u : κ → E) :
    N (elim wt ev w m u) ≤ 2 * M * D * N u := by
  have hpos : 0 < A (ev w - ev m) := by
    refine (A.nonneg _).lt_of_ne fun h => ?_
    rw [← h, mul_zero] at hD; linarith
  have hinv : (A (ev w - ev m))⁻¹ ≤ D := by
    rw [inv_le_iff_one_le_mul₀ hpos]; exact hD
  have h1 : N (diagOp wt ev u - ev m • u) ≤ 2 * M * N u := by
    refine (N.sub_le _ _).trans ?_
    rw [N.smul]
    have := hT u
    have := mul_le_mul_of_nonneg_right hm (N.nonneg u)
    linarith
  have h0 : 0 ≤ 2 * M * N u := (N.nonneg _).trans h1
  rw [elim, N.smul, map_inv₀]
  calc (A (ev w - ev m))⁻¹ * N (diagOp wt ev u - ev m • u)
      ≤ D * (2 * M * N u) := mul_le_mul hinv h1 (N.nonneg _) ((inv_nonneg.2 hpos.le).trans hinv)
    _ = 2 * M * D * N u := by ring

theorem gauge_elimAll_le (N : Gauge A (κ → E)) (wt : κ → W) (ev : W → E) (w : W) {M D : ℝ}
    (hMD : 0 ≤ 2 * M * D) (hT : ∀ u, N (diagOp wt ev u) ≤ M * N u) (s : Finset W)
    (hm : ∀ m ∈ s, A (ev m) ≤ M) (hD : ∀ m ∈ s, 1 ≤ D * A (ev w - ev m)) (u : κ → E) :
    N (elimAll wt ev w s u) ≤ (2 * M * D) ^ s.card * N u := by
  induction s using Finset.induction_on with
  | empty =>
    have : elimAll wt ev w ∅ u = u := by ext k; simp [elimAll]
    simp [this]
  | insert m s hms ih =>
    rw [elimAll_insert wt ev w hms, card_insert_of_notMem hms, pow_succ']
    refine (gauge_elim_le N wt ev w m hT (hm m (mem_insert_self _ _))
      (hD m (mem_insert_self _ _)) _).trans ?_
    rw [mul_assoc (2 * M * D)]
    exact mul_le_mul_of_nonneg_left (ih (fun m h => hm m (mem_insert_of_mem h))
      (fun m h => hD m (mem_insert_of_mem h))) hMD

/-- The projection bound of Lemmas 5.2 and 5.4: if the diagonal operator and its eigenvalues
are bounded by `M` and the differences of distinct eigenvalues are at least `1 / D`, then every
spectral projection is bounded by `(2 M D) ^ |W|`. -/
theorem gauge_proj_le (N : Gauge A (κ → E)) (wt : κ → W) {ev : W → E}
    (hev : Function.Injective ev) {M D : ℝ} (hM : 1 ≤ M) (hD1 : 1 ≤ D)
    (hT : ∀ u, N (diagOp wt ev u) ≤ M * N u) (hm : ∀ m, A (ev m) ≤ M)
    (hD : ∀ w m, w ≠ m → 1 ≤ D * A (ev w - ev m)) (w : W) (u : κ → E) :
    N (proj wt w u) ≤ (2 * M * D) ^ Fintype.card W * N u := by
  have h1 : 1 ≤ 2 * M * D := by nlinarith
  rw [← elimAll_erase wt hev]
  refine (gauge_elimAll_le N wt ev w (by linarith) hT _ (fun m _ => hm m)
    (fun m h => hD w m (mem_erase.1 h).1.symm) u).trans ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 (card_le_univ _)) (N.nonneg u)

/-- Eigenvalues of a bounded diagonal operator are bounded. -/
theorem abs_ev_le (N : Gauge A (κ → E)) (wt : κ → W) (ev : W → E) {M : ℝ}
    (hT : ∀ u, N (diagOp wt ev u) ≤ M * N u) (k : κ) : A (ev (wt k)) ≤ M := by
  have e : diagOp wt ev (Pi.single k 1) = ev (wt k) • (Pi.single k 1 : κ → E) := by
    ext j; by_cases h : j = k <;> simp [diagOp, h]
  have hne : (Pi.single k 1 : κ → E) ≠ 0 := by
    intro h; simpa using congrFun h k
  have := hT (Pi.single k 1)
  rw [e, N.smul] at this
  exact le_of_mul_le_mul_right this (N.pos hne)

end Proj

end OrbitGeom
