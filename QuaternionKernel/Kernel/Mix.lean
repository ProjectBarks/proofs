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

public import QuaternionKernel.Kernel.Inf

/-!
# The product of the hyperbolic kernel with a discrete semigroup

`Disc V` is a symmetric Markov semigroup of finite support on a countable set, such as the
walk on one parity class of a product of trees. On `HInf A × V` the `(n+1)`-st power of
`kInf r ⊗ W t` is `powInf r n ⊗ W (t (n+1))`.
-/

@[expose] public section

namespace QuaternionKernel.Kernel

open QuaternionKernel.Hyperbolic MeasureTheory Real Finset

noncomputable section

set_option linter.unusedSectionVars false

/-! ## Integration against counting measure -/

section Count

variable {V : Type} [MeasurableSpace V] [MeasurableSingletonClass V]

theorem integrableOn_count (f : V → ℝ) (S : Finset V) : IntegrableOn f S Measure.count := by
  have : (S : Set V) = ⋃ v ∈ S, {v} := by ext; simp
  rw [this, integrableOn_finset_iUnion]
  exact fun v _ => integrableOn_singleton (hx := by simp)

theorem integral_count_eq {f : V → ℝ} (S : Finset V) (hS : ∀ v ∉ S, f v = 0) :
    ∫ v, f v ∂Measure.count = ∑ v ∈ S, f v := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S) hS,
    setIntegral_finset S (integrableOn_count f S)]
  simp

end Count

/-- A symmetric Markov semigroup of finite support on a discrete space. -/
structure Disc (V : Type) where
  W : ℕ → V → V → ℝ
  nonneg : ∀ t x y, 0 ≤ W t x y
  symm : ∀ t x y, W t x y = W t y x
  supp : ℕ → V → Finset V
  supp_spec : ∀ t x y, W t x y ≠ 0 → y ∈ supp t x
  sum : ∀ t x, ∑ y ∈ supp t x, W t x y = 1
  add : ∀ s t x z, W (s + t) x z = ∑ y ∈ supp s x, W s x y * W t y z

namespace Disc

variable {V : Type} (D : Disc V)

theorem eq_zero {t : ℕ} {x y : V} (h : y ∉ D.supp t x) : D.W t x y = 0 :=
  by_contra fun h' => h (D.supp_spec t x y h')

theorem le_one (t : ℕ) (x y : V) : D.W t x y ≤ 1 := by
  by_cases h : y ∈ D.supp t x
  · rw [← D.sum t x]; exact single_le_sum (fun z _ => D.nonneg t x z) h
  · rw [D.eq_zero h]; exact zero_le_one

variable [MeasurableSpace V] [MeasurableSingletonClass V]

theorem integrable (t : ℕ) (x : V) : Integrable (D.W t x) Measure.count :=
  (integrableOn_count _ (D.supp t x)).integrable_of_forall_notMem_eq_zero fun _ => D.eq_zero

theorem integral_W (t : ℕ) (x : V) : ∫ y, D.W t x y ∂Measure.count = 1 := by
  rw [integral_count_eq _ fun _ => D.eq_zero, D.sum]

theorem compR_W (s t : ℕ) : compR Measure.count (D.W s) (D.W t) = D.W (s + t) := by
  funext x z
  rw [compR, D.add, integral_count_eq (D.supp s x) fun y hy => by rw [D.eq_zero hy, zero_mul]]

end Disc

/-! ## Powers of `kInf` -/

variable {ι : Type} [Fintype ι] (A : ι → Bool)

/-- The `(n+1)`-st power of `kInf r`. -/
def powInf (r : ℝ) (n : ℕ) : HInf A → HInf A → ℝ :=
  prodK fun w => toR (iter (hypSpace (ArchF (A w))).μ ((hypSpace (ArchF (A w))).bk r) n)

variable {A} {r : ℝ}

theorem powInf_zero : powInf A r 0 = kInf A r := rfl

theorem powInf_succ (T : ℕ) : powInf A r (T + 1) = walkInf A r T := rfl

theorem compR_powInf (hr : 0 < r) (n : ℕ) :
    compR (HInf.vol A) (powInf A r n) (powInf A r 0) = powInf A r (n + 1) := by
  rw [powInf, powInf, HInf.vol, compR_prodK, powInf]
  congr 1; funext w; exact ((hypSpace (ArchF (A w))).toR_iter_succ hr n).symm

theorem powInf_nonneg (n : ℕ) (x y : HInf A) : 0 ≤ powInf A r n x y :=
  prod_nonneg fun _ _ => toR_nonneg _ _ _

theorem powInf_symm (n : ℕ) (x y : HInf A) : powInf A r n x y = powInf A r n y x :=
  prod_congr rfl fun w _ => congrArg ENNReal.toReal
    (iter_symm ((hypSpace (ArchF (A w))).kmeas_bk r) ((hypSpace (ArchF (A w))).bk_symm r) n _ _)

theorem powInf_smul (n : ℕ) (g : GInf A) (x y : HInf A) :
    powInf A r n (g • x) (g • y) = powInf A r n x y :=
  prod_congr rfl fun w _ =>
    congrArg ENNReal.toReal (((hypSpace (ArchF (A w))).inv_bk r).iter n (g w) _ _)

/-! ## The product -/

variable {V : Type} [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V]
  (D : Disc V)

variable (A) in
/-- The `(n+1)`-st power of `kInf r ⊗ W t`. -/
def powMix (r : ℝ) (t n : ℕ) : HInf A × V → HInf A × V → ℝ :=
  prodK₂ (powInf A r n) (D.W (t * (n + 1)))

variable {D} {t : ℕ}

theorem powMix_apply (n : ℕ) (x y : HInf A × V) :
    powMix A D r t n x y = powInf A r n x.1 y.1 * D.W (t * (n + 1)) x.2 y.2 := rfl

theorem powMix_zero (x y : HInf A × V) :
    powMix A D r t 0 x y = kInf A r x.1 y.1 * D.W t x.2 y.2 := by
  rw [powMix_apply, powInf_zero, zero_add, mul_one]

theorem powMix_succ (hr : 0 < r) (n : ℕ) (x z : HInf A × V) :
    powMix A D r t (n + 1) x z =
      ∫ y, powMix A D r t n x y * powMix A D r t 0 y z ∂(HInf.vol A).prod Measure.count := by
  change _ = compR _ (powMix A D r t n) (powMix A D r t 0) x z
  rw [powMix, powMix, powMix, compR_prodK₂, compR_powInf hr, D.compR_W, zero_add,
    ← Nat.mul_add]

theorem measurable_prodK₂ {k : HInf A → HInf A → ℝ} (hk : Measurable (Function.uncurry k))
    (l : V → V → ℝ) : Measurable (Function.uncurry (prodK₂ k l)) := by
  have h : Measurable fun p : (HInf A × HInf A) × (V × V) => k p.1.1 p.1.2 * l p.2.1 p.2.2 :=
    measurable_from_prod_countable_left fun v => hk.mul_const (l v.1 v.2)
  have g : Measurable fun p : (HInf A × V) × (HInf A × V) =>
      ((p.1.1, p.2.1), (p.1.2, p.2.2)) := by fun_prop
  exact h.comp g

theorem measurable_powMix_zero : Measurable (Function.uncurry (powMix A D r t 0)) :=
  measurable_prodK₂ (k := kInf A r) measurable_kInf _

theorem powMix_nonneg (n : ℕ) (x y : HInf A × V) : 0 ≤ powMix A D r t n x y :=
  mul_nonneg (powInf_nonneg _ _ _) (D.nonneg _ _ _)

theorem powMix_symm (n : ℕ) (x y : HInf A × V) : powMix A D r t n x y = powMix A D r t n y x := by
  rw [powMix_apply, powMix_apply, powInf_symm, D.symm]

theorem powMix_map (n : ℕ) (g : GInf A) {e : V → V}
    (he : ∀ s x y, D.W s (e x) (e y) = D.W s x y) (x y : HInf A × V) :
    powMix A D r t n (g • x.1, e x.2) (g • y.1, e y.2) = powMix A D r t n x y := by
  simp only [powMix_apply, powInf_smul, he]

theorem integrable_powMix_zero (hr : 0 < r) (x : HInf A × V) :
    Integrable (powMix A D r t 0 x) ((HInf.vol A).prod Measure.count) :=
  (integrable_kInf hr x.1).mul_prod (D.integrable _ x.2)

theorem integral_powMix_zero (hr : 0 < r) (x : HInf A × V) :
    ∫ y, powMix A D r t 0 x y ∂(HInf.vol A).prod Measure.count = 1 := by
  rw [powMix, integral_prodK₂, powInf_zero, integral_kInf hr, D.integral_W, one_mul]

theorem powMix_zero_le (hr : 0 < r) (x y : HInf A × V) : powMix A D r t 0 x y ≤ densInf A r :=
  (mul_le_of_le_one_right (kInf_nonneg _ _) (D.le_one _ _ _)).trans (kInf_le hr _ _)

end

end QuaternionKernel.Kernel
