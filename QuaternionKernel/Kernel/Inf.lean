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

public import QuaternionKernel.Kernel.Models
public import QuaternionKernel.Kernel.Product
public import QuaternionKernel.Hyperbolic.Product

/-!
# The walk kernel on the product `HInf A` of hyperbolic spaces
-/

@[expose] public section

namespace QuaternionKernel.Kernel

open QuaternionKernel.Hyperbolic MeasureTheory Real Finset

noncomputable section

/-! ## The operator form -/

/-- One application of a real kernel to a function. -/
def appR {X : Type} [MeasurableSpace X] (μ : Measure X) (k : X → X → ℝ) (f : X → ℝ) (x : X) :
    ℝ := ∫ y, k x y * f y ∂μ

theorem iterate_appR {X : Type} [MeasurableSpace X] (μ : Measure X) {k : X → X → ℝ}
    (hs : ∀ x y, k x y = k y x) (b : X) (t : ℕ) :
    (appR μ k)^[t] (k b) = iterR μ k t b := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    funext x
    exact integral_congr_ae (ae_of_all _ fun y => by
      show k x y * iterR μ k t b y = iterR μ k t b y * k y x
      rw [hs x y, mul_comm])

/-- Reading the `T`-fold iterate of `k b` against `k b'` gives the `(T+2)`-th power. -/
theorem read_iterate_appR {X : Type} [MeasurableSpace X] (μ : Measure X) {k : X → X → ℝ}
    (hs : ∀ x y, k x y = k y x) (b b' : X) (T : ℕ) :
    ∫ x, k b x * (appR μ k)^[T] (k b') x ∂μ = iterR μ k (T + 1) b' b := by
  rw [iterate_appR μ hs]
  exact integral_congr_ae (ae_of_all _ fun y => by
    show k b y * iterR μ k T b' y = iterR μ k T b' y * k y b
    rw [hs b y, mul_comm])

variable {ι : Type} [Fintype ι] (A : ι → Bool)

/-- The one-step kernel on the product. -/
def kInf (r : ℝ) : HInf A → HInf A → ℝ := prodK fun w => (hypSpace (ArchF (A w))).bkR r

/-- The walk kernel `K_T = kInf r ^ (T+2)` on the product. -/
def walkInf (r : ℝ) (T : ℕ) : HInf A → HInf A → ℝ :=
  prodK fun w => (hypSpace (ArchF (A w))).walkR r T

/-- The radii `R_w(T)`. -/
def radInf (r W : ℝ) (w : ι) : ℕ → ℕ := (hypSpace (ArchF (A w))).rad r W

/-- `om_T = ∏ w, exp (-e_w R_w T) / T`. -/
def omInf (r W : ℝ) (T : ℕ) : ℝ := om (fun w => growth (ArchF (A w))) (radInf A r W) T

/-- The value of `kInf r` on its support. -/
def densInf (r : ℝ) : ℝ := ∏ w, ((hypSpace (ArchF (A w))).dens r).toReal

variable {A} {r : ℝ}

theorem kInf_nonneg (x y : HInf A) : 0 ≤ kInf A r x y := prod_nonneg fun _ _ => toR_nonneg _ _ _
theorem walkInf_nonneg (T : ℕ) (x y : HInf A) : 0 ≤ walkInf A r T x y :=
  prod_nonneg fun _ _ => toR_nonneg _ _ _

theorem measurable_kInf : Measurable (Function.uncurry (kInf A r)) :=
  measurable_prodK fun w => ((hypSpace (ArchF (A w))).kmeas_bk r).toR

theorem measurable_walkInf (T : ℕ) : Measurable (Function.uncurry (walkInf A r T)) :=
  measurable_prodK fun w => ((hypSpace (ArchF (A w))).kmeas_walk (r := r) T).toR

theorem kInf_symm (x y : HInf A) : kInf A r x y = kInf A r y x :=
  prod_congr rfl fun w _ => (hypSpace (ArchF (A w))).bkR_symm _ _

theorem walkInf_symm (T : ℕ) (x y : HInf A) : walkInf A r T x y = walkInf A r T y x :=
  prod_congr rfl fun w _ => (hypSpace (ArchF (A w))).walkR_symm _ _ _

theorem kInf_smul (g : GInf A) (x y : HInf A) : kInf A r (g • x) (g • y) = kInf A r x y :=
  prod_congr rfl fun w _ => congrArg ENNReal.toReal ((hypSpace (ArchF (A w))).inv_bk r (g w) _ _)

theorem walkInf_smul (T : ℕ) (g : GInf A) (x y : HInf A) :
    walkInf A r T (g • x) (g • y) = walkInf A r T x y :=
  prod_congr rfl fun w _ =>
    congrArg ENNReal.toReal ((hypSpace (ArchF (A w))).inv_walk (r := r) T (g w) _ _)

theorem integral_kInf (hr : 0 < r) (x : HInf A) : ∫ y, kInf A r x y ∂HInf.vol A = 1 := by
  rw [kInf, HInf.vol, integral_prodK]
  exact prod_eq_one fun w _ => (hypSpace (ArchF (A w))).integral_bkR hr _

theorem integral_walkInf (hr : 0 < r) (T : ℕ) (x : HInf A) :
    ∫ y, walkInf A r T x y ∂HInf.vol A = 1 := by
  rw [walkInf, HInf.vol, integral_prodK]
  exact prod_eq_one fun w _ => (hypSpace (ArchF (A w))).integral_walkR hr T _

theorem integrable_kInf (hr : 0 < r) (x : HInf A) : Integrable (kInf A r x) (HInf.vol A) :=
  Integrable.of_integral_ne_zero (by rw [integral_kInf hr]; exact one_ne_zero)

theorem integrable_walkInf (hr : 0 < r) (T : ℕ) (x : HInf A) :
    Integrable (walkInf A r T x) (HInf.vol A) :=
  Integrable.of_integral_ne_zero (by rw [integral_walkInf hr]; exact one_ne_zero)

theorem d_le_of_kInf_ne_zero {x y : HInf A} (h : kInf A r x y ≠ 0) (w : ι) :
    HInf.d x y w ≤ r :=
  (hypSpace (ArchF (A w))).bkR_range (prod_ne_zero_iff.1 h w (mem_univ w))

theorem dist_le_of_kInf_ne_zero (hr : 0 ≤ r) {x y : HInf A} (h : kInf A r x y ≠ 0) :
    dist x y ≤ r := (HInf.dist_eq_le_iff hr).2 (d_le_of_kInf_ne_zero h)

theorem d_le_of_walkInf_ne_zero {T : ℕ} {x y : HInf A} (h : walkInf A r T x y ≠ 0) (w : ι) :
    HInf.d x y w ≤ (T + 2) * r :=
  (hypSpace (ArchF (A w))).walkR_range T (prod_ne_zero_iff.1 h w (mem_univ w))

theorem densInf_pos (hr : 0 < r) : 0 < densInf A r :=
  prod_pos fun w _ => (hypSpace (ArchF (A w))).dens_toReal_pos hr

theorem kInf_of_le {x y : HInf A} (h : ∀ w, HInf.d x y w ≤ r) : kInf A r x y = densInf A r :=
  prod_congr rfl fun w _ => (hypSpace (ArchF (A w))).bkR_of_le (h w)

theorem kInf_of_dist_le {x y : HInf A} (h : dist x y ≤ r) : kInf A r x y = densInf A r :=
  kInf_of_le fun w => (dist_le_pi_dist x y w).trans h

theorem kInf_le (hr : 0 < r) (x y : HInf A) : kInf A r x y ≤ densInf A r :=
  prod_le_prod₀ (fun _ _ => toR_nonneg _ _ _) fun w _ => (hypSpace (ArchF (A w))).bkR_le hr _ _

theorem walkInf_le (hr : 0 < r) (T : ℕ) (x y : HInf A) : walkInf A r T x y ≤ densInf A r :=
  prod_le_prod₀ (fun _ _ => toR_nonneg _ _ _) fun w _ =>
    (hypSpace (ArchF (A w))).walkR_le hr T _ _

theorem walkInf_eq_iterR (hr : 0 < r) (T : ℕ) :
    walkInf A r T = iterR (HInf.vol A) (kInf A r) (T + 1) := by
  rw [kInf, HInf.vol, iterR_prodK, walkInf]
  congr 1; funext w; exact (hypSpace (ArchF (A w))).walkR_eq_iterR hr T

/-- The operator form of the walk kernel. -/
theorem read_kInf (hr : 0 < r) (b b' : HInf A) (T : ℕ) :
    ∫ x, kInf A r b x * (appR (HInf.vol A) (kInf A r))^[T] (kInf A r b') x ∂HInf.vol A =
      walkInf A r T b b' := by
  rw [read_iterate_appR _ kInf_symm, walkInf_symm, walkInf_eq_iterR hr]

variable (A)

/-- **Lemma 12** on the product. -/
theorem windowBound_inf {W : ℝ} (hW : 0 ≤ W) (hr : 9 + W ≤ r) :
    ∃ c₂ c₃ C : ℝ, ∃ T₀ : ℕ, 0 < c₂ ∧ 0 < c₃ ∧ ∀ T, T₀ ≤ T →
      (∀ w, c₂ * T ≤ radInf A r W w T ∧ radInf A r W w T ≤ C * T) ∧
        ∀ x y : HInf A, (∀ w, radInf A r W w T ≤ HInf.d x y w ∧
          HInf.d x y w ≤ radInf A r W w T + W) → c₃ * omInf A r W T ≤ walkInf A r T x y :=
  exists_prod_windowBound (E := fun w => Hyp (ArchF (A w))) (d := fun _ => dist)
    (K := fun w => (hypSpace (ArchF (A w))).walkR r) (W := fun _ => W)
    fun w => (hypSpace (ArchF (A w))).windowBound_walkR hW hr

/-- The lower bound near a flat, for `orbital`: with window width `2ρ + 1`. -/
theorem le_walkInf_near_flat {ρ : ℝ} (hρ : 0 ≤ ρ) (hr : 10 + 2 * ρ ≤ r) :
    ∃ c₃ : ℝ, ∃ T₀ : ℕ, 0 < c₃ ∧ ∀ T, T₀ ≤ T → ∀ h g : GInf A, HInf.InFlatTorus h g →
      (∀ w, radInf A r (2 * ρ + 1) w T ≤ |HInf.lg h g w| ∧
        |HInf.lg h g w| ≤ radInf A r (2 * ρ + 1) w T + 1) →
      ∀ (x : HInf A) (p : ι → ℝ), (∀ w, HInf.d x (HInf.flat h p) w ≤ ρ) →
        c₃ * omInf A r (2 * ρ + 1) T ≤ walkInf A r T x (g • x) := by
  obtain ⟨_, c₃, _, T₀, _, h3, hK⟩ := windowBound_inf A (r := r) (W := 2 * ρ + 1)
    (by positivity) (by linarith)
  refine ⟨c₃, T₀, h3, fun T hT h g hg hl x p hx => (hK T hT).2 _ _ fun w => ?_⟩
  have := HInf.d_smul_near_flat hg hx w
  have := hl w
  constructor <;> linarith

end

end QuaternionKernel.Kernel
