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

public import SparseCorners.Defs

/-!
# Systems, box quantities and multiple averages

Shared definitions of the proof. Numbered lemmas and equations refer to `PROOF.md`.
-/

@[expose] public section

section
/-! Shared definitions and the three main intermediate statements. -/

namespace SparseCorners.Core

open MeasureTheory Filter Finset

noncomputable section

/-- The ambient abelian group acting on every system. -/
abbrev G := ℕ →₀ ℤ

/-- A measure-preserving action of `G` on a standard Borel probability space. -/
structure Sys where
  X : Type
  [ms : MeasurableSpace X]
  [sb : StandardBorelSpace X]
  μ : Measure X
  [prob : IsProbabilityMeasure μ]
  act : G → X → X
  act_zero : ∀ x, act 0 x = x
  act_add : ∀ g h x, act (g + h) x = act g (act h x)
  mp : ∀ g, MeasurePreserving (act g) μ μ

attribute [instance] Sys.ms Sys.sb Sys.prob

/-- Bounded measurable real function. -/
def Bdd {X : Type} [MeasurableSpace X] (f : X → ℝ) : Prop :=
  Measurable f ∧ ∃ C : ℝ, ∀ x, |f x| ≤ C

/-- Measurable real function bounded by one. -/
def Bdd1 {X : Type} [MeasurableSpace X] (f : X → ℝ) : Prop :=
  Measurable f ∧ ∀ x, |f x| ≤ 1

variable (S : Sys)

/-- `(T^g f)(x) = f(T^g x)`. -/
def sh (g : G) (f : S.X → ℝ) : S.X → ℝ := fun x => f (S.act g x)

/-- `f · T^g f`. -/
def dif (g : G) (f : S.X → ℝ) : S.X → ℝ := fun x => f x * f (S.act g x)

/-- `L²` inner product. -/
def ip (f g : S.X → ℝ) : ℝ := ∫ x, f x * g x ∂S.μ

/-- Squared `L²` norm. -/
def nsq (f : S.X → ℝ) : ℝ := ∫ x, f x ^ 2 ∂S.μ

/-- Fejér average: the mean of `F (i - j)` over `0 ≤ i, j < M`. -/
def fejer (M : ℕ) (F : ℤ → ℝ) : ℝ :=
  ((M : ℝ) ^ 2)⁻¹ * ∑ i ∈ range M, ∑ j ∈ range M, F ((i : ℤ) - j)

/-- Finite Fejér-weighted box quantity (`Γ₀` in `PROOF.md`). The head of the list is
the outermost difference, i.e. `A₁` in `PROOF.md` and the last transformation in
Host's order. -/
def box : List (G × ℕ) → (S.X → ℝ) → ℝ
  | [], f => ∫ x, f x ∂S.μ
  | (a, M) :: rest, f => fejer M fun h => box rest (dif S (h • a) f)

/-- Admissible widths for a list of directions. -/
def Widths (ds : List G) (Ms : List ℕ) : Prop := Ms.length = ds.length ∧ ∀ M ∈ Ms, 1 ≤ M

/-- The box quantity of `f` can be made arbitrarily small. -/
def Small (ds : List G) (f : S.X → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ Ms : List ℕ, Widths ds Ms ∧ box S (ds.zip Ms) f < δ

/-- `h` is invariant under `a`. -/
def Inv (a : G) (h : S.X → ℝ) : Prop := ∀ᵐ x ∂S.μ, h (S.act a x) = h x

/-- `h` is a product of bounded functions, one invariant under each direction. -/
def InvProd : List G → (S.X → ℝ) → Prop
  | [], h => h = fun _ => 1
  | a :: ds, h => ∃ u v : S.X → ℝ, Bdd u ∧ Inv S a u ∧ InvProd ds v ∧ h = fun x => u x * v x

/-- Finite linear combinations of such products. -/
def structured (ds : List G) : Submodule ℝ (S.X → ℝ) := Submodule.span ℝ {h | InvProd S ds h}

/-- `π` is a factor map from `Y` to `S`. -/
def Factor (Y S : Sys) (π : Y.X → S.X) : Prop :=
  MeasurePreserving π Y.μ S.μ ∧ ∀ g y, π (Y.act g y) = S.act g (π y)

/-- `∏_{(s,g) ∈ rest} T_s^m g · T_t^m f`. -/
def term (rest : List (G × (S.X → ℝ))) (t : G) (f : S.X → ℝ) (m : ℤ) : S.X → ℝ :=
  fun x => (rest.map fun p => p.2 (S.act (m • p.1) x)).prod * f (S.act (m • t) x)

/-- `(1/N) ∑_{n=1}^N term (a n)`. -/
def avg (rest : List (G × (S.X → ℝ))) (t : G) (f : S.X → ℝ) (a : ℕ → ℤ) (N : ℕ) : S.X → ℝ :=
  fun x => (N : ℝ)⁻¹ * ∑ n ∈ Icc 1 N, term S rest t f (a n) x

/-- The directions controlling `f`: `t`, `t - s₁`, `t - s₂`, … -/
def dirs : List G → G → List G
  | [], t => [t]
  | s :: ss, t => t :: (t - s) :: ss.map (t - ·)

/-- `⌊n ^ c⌋`. -/
def fl (c : ℝ) (n : ℕ) : ℤ := ⌊(n : ℝ) ^ c⌋

/-- The directions are part of a basis of `G`: each has a dual coordinate. -/
def Free (ds : List G) : Prop :=
  ds.Nodup ∧ ∀ a ∈ ds, ∃ φ : G →+ ℤ, φ a = 1 ∧ ∀ b ∈ ds, b ≠ a → φ b = 0

/-- Decomposition through an extension: `f ≈ f₀ + h`, where `f₀` lives on `S` and has small
box quantity, and `h` is a combination of products of invariant functions on an extension. -/
def ExtC : Prop :=
  ∀ (S : Sys) (ds : List G) (f : S.X → ℝ), ds ≠ [] → Free ds → Bdd f → ∀ ε : ℝ, 0 < ε →
    ∃ (Y : Sys) (π : Y.X → S.X) (f₀ : S.X → ℝ) (h : Y.X → ℝ),
      Factor Y S π ∧ Bdd f₀ ∧ Small S ds f₀ ∧ h ∈ structured Y ds ∧
      nsq Y (fun y => f (π y) - f₀ (π y) - h y) < ε

/-- Control of the averages along `a` by the finite box quantity, for any fixed widths. -/
def ControlC (a : ℕ → ℤ) : Prop :=
  ∀ (d : ℕ) (η : ℝ), 0 < η → ∃ δ : ℝ, 0 < δ ∧
    ∀ (S : Sys) (rest : List (G × (S.X → ℝ))) (t : G) (f : S.X → ℝ) (Ms : List ℕ),
      rest.length = d → (∀ p ∈ rest, Bdd1 p.2) → Bdd1 f →
      Widths (dirs (rest.map Prod.fst) t) Ms →
      box S ((dirs (rest.map Prod.fst) t).zip Ms) f < δ →
      ∀ᶠ N in atTop, nsq S (avg S rest t f a N) ≤ η

/-- Proposition 5.3 and Lemma 5.2 in quantitative finite form. -/
def SparseC : Prop := ∀ c : ℝ, 1 < c → c < 2 → ControlC (fl c)

/-- Host's Proposition 1 in quantitative finite form. -/
def LinearC : Prop := ControlC fun n => n

end
end SparseCorners.Core
end


section
/-! Elementary facts about bounded functions, shifts, inner products and the box quantity. -/

namespace SparseCorners.Core

open MeasureTheory Filter Finset

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

section Bdd
variable {X : Type} [MeasurableSpace X] {f g : X → ℝ}

theorem Bdd1.bdd (h : Bdd1 f) : Bdd f := ⟨h.1, 1, h.2⟩

theorem Bdd.const (c : ℝ) : Bdd (fun _ : X => c) := ⟨measurable_const, |c|, fun _ => le_rfl⟩
theorem Bdd1.one : Bdd1 (fun _ : X => (1 : ℝ)) := ⟨measurable_const, fun _ => by simp⟩
theorem Bdd1.zero : Bdd1 (fun _ : X => (0 : ℝ)) := ⟨measurable_const, fun _ => by simp⟩

theorem Bdd.add (hf : Bdd f) (hg : Bdd g) : Bdd fun x => f x + g x := by
  obtain ⟨mf, C, hC⟩ := hf; obtain ⟨mg, D, hD⟩ := hg
  exact ⟨mf.add mg, C + D, fun x => (abs_add_le _ _).trans (add_le_add (hC x) (hD x))⟩

theorem Bdd.sub (hf : Bdd f) (hg : Bdd g) : Bdd fun x => f x - g x := by
  obtain ⟨mf, C, hC⟩ := hf; obtain ⟨mg, D, hD⟩ := hg
  exact ⟨mf.sub mg, C + D, fun x => (abs_sub _ _).trans (add_le_add (hC x) (hD x))⟩

theorem Bdd.mul (hf : Bdd f) (hg : Bdd g) : Bdd fun x => f x * g x := by
  obtain ⟨mf, C, hC⟩ := hf; obtain ⟨mg, D, hD⟩ := hg
  exact ⟨mf.mul mg, C * D, fun x => by
    rw [abs_mul]; exact mul_le_mul (hC x) (hD x) (abs_nonneg _) ((abs_nonneg _).trans (hC x))⟩

theorem Bdd1.mul (hf : Bdd1 f) (hg : Bdd1 g) : Bdd1 fun x => f x * g x :=
  ⟨hf.1.mul hg.1, fun x => by
    rw [abs_mul]; exact (mul_le_mul (hf.2 x) (hg.2 x) (abs_nonneg _) zero_le_one).trans (by simp)⟩

theorem Bdd.cmul (c : ℝ) (hf : Bdd f) : Bdd fun x => c * f x := (Bdd.const c).mul hf

theorem Bdd.sq (hf : Bdd f) : Bdd fun x => f x ^ 2 := by simp only [pow_two]; exact hf.mul hf

theorem Bdd.sum {ι : Type*} (s : Finset ι) {F : ι → X → ℝ} (h : ∀ i ∈ s, Bdd (F i)) :
    Bdd fun x => ∑ i ∈ s, F i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Bdd.const (X := X) 0
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Bdd.listProd {ι : Type*} (l : List ι) {F : ι → X → ℝ} (h : ∀ i ∈ l, Bdd (F i)) :
    Bdd fun x => (l.map fun i => F i x).prod := by
  induction l with
  | nil => simpa using Bdd.const (X := X) 1
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))

theorem Bdd1.listProd {ι : Type*} (l : List ι) {F : ι → X → ℝ} (h : ∀ i ∈ l, Bdd1 (F i)) :
    Bdd1 fun x => (l.map fun i => F i x).prod := by
  induction l with
  | nil => simpa using Bdd1.one (X := X)
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))

theorem Bdd.comp {Y : Type} [MeasurableSpace Y] (hf : Bdd f) {π : Y → X} (hπ : Measurable π) :
    Bdd fun y => f (π y) := ⟨hf.1.comp hπ, hf.2.imp fun _ h _ => h _⟩

theorem Bdd.integrable {μ : Measure X} [IsFiniteMeasure μ] (hf : Bdd f) : Integrable f μ := by
  obtain ⟨mf, C, hC⟩ := hf
  exact Integrable.of_bound mf.aestronglyMeasurable C (Eventually.of_forall hC)

theorem Bdd.memLp {μ : Measure X} [IsFiniteMeasure μ] (hf : Bdd f) : MemLp f 2 μ := by
  obtain ⟨mf, C, hC⟩ := hf
  exact MemLp.of_bound mf.aestronglyMeasurable C (Eventually.of_forall hC)

end Bdd

theorem integral_act_mp {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
    {ν : Measure Y} {π : X → Y} (hπ : MeasurePreserving π μ ν) {f : Y → ℝ} (hf : Measurable f) :
    ∫ x, f (π x) ∂μ = ∫ y, f y ∂ν := by
  rw [← hπ.map_eq, integral_map hπ.measurable.aemeasurable hf.aestronglyMeasurable]

variable {S : Sys} {f g : S.X → ℝ}

theorem Bdd.sh (a : G) (hf : Bdd f) : Bdd (sh S a f) := hf.comp (S.mp a).measurable
theorem Bdd1.sh (a : G) (hf : Bdd1 f) : Bdd1 (sh S a f) :=
  ⟨hf.1.comp (S.mp a).measurable, fun _ => hf.2 _⟩
theorem Bdd.dif (a : G) (hf : Bdd f) : Bdd (dif S a f) := hf.mul (hf.sh a)
theorem Bdd1.dif (a : G) (hf : Bdd1 f) : Bdd1 (dif S a f) := hf.mul (hf.sh a)

theorem integral_sh (a : G) (hf : Measurable f) : ∫ x, f (S.act a x) ∂S.μ = ∫ x, f x ∂S.μ :=
  integral_act_mp (S.mp a) hf

theorem act_act (a b : G) (x : S.X) : S.act a (S.act b x) = S.act (a + b) x :=
  (S.act_add a b x).symm

theorem sh_sh (a b : G) (f : S.X → ℝ) : sh S a (sh S b f) = sh S (b + a) f := by
  funext x; simp [sh, act_act]

theorem sh_zero (f : S.X → ℝ) : sh S 0 f = f := by funext x; simp [sh, S.act_zero]

theorem ip_comm (f g : S.X → ℝ) : ip S f g = ip S g f := by simp only [ip, mul_comm]

theorem nsq_eq_ip (f : S.X → ℝ) : nsq S f = ip S f f := by simp only [nsq, ip, sq]

theorem nsq_nonneg (f : S.X → ℝ) : 0 ≤ nsq S f := integral_nonneg fun _ => sq_nonneg _

theorem ip_sh (a : G) (hf : Bdd f) (hg : Bdd g) : ip S (sh S a f) (sh S a g) = ip S f g :=
  integral_sh a (f := fun x => f x * g x) (hf.mul hg).1

theorem nsq_sh (a : G) (hf : Bdd f) : nsq S (sh S a f) = nsq S f :=
  integral_sh a (f := fun x => f x ^ 2) hf.sq.1

theorem ip_sh_left (a : G) (hf : Bdd f) (hg : Bdd g) : ip S (sh S a f) g = ip S f (sh S (-a) g) := by
  rw [← ip_sh (-a) (hf.sh a) hg, sh_sh]; simp [sh_zero]

theorem ip_add_left {h : S.X → ℝ} (hf : Bdd f) (hg : Bdd g) (hh : Bdd h) :
    ip S (fun x => f x + g x) h = ip S f h + ip S g h := by
  simp only [ip, add_mul]; exact integral_add (hf.mul hh).integrable (hg.mul hh).integrable

theorem ip_add_right {h : S.X → ℝ} (hf : Bdd f) (hg : Bdd g) (hh : Bdd h) :
    ip S f (fun x => g x + h x) = ip S f g + ip S f h := by
  rw [ip_comm, ip_add_left hg hh hf, ip_comm g, ip_comm h]

theorem ip_sub_left {h : S.X → ℝ} (hf : Bdd f) (hg : Bdd g) (hh : Bdd h) :
    ip S (fun x => f x - g x) h = ip S f h - ip S g h := by
  simp only [ip, sub_mul]; exact integral_sub (hf.mul hh).integrable (hg.mul hh).integrable

theorem ip_sub_right {h : S.X → ℝ} (hf : Bdd f) (hg : Bdd g) (hh : Bdd h) :
    ip S f (fun x => g x - h x) = ip S f g - ip S f h := by
  rw [ip_comm, ip_sub_left hg hh hf, ip_comm g, ip_comm h]

theorem ip_cmul_left (c : ℝ) (f g : S.X → ℝ) : ip S (fun x => c * f x) g = c * ip S f g := by
  simp only [ip, mul_assoc, integral_const_mul]

theorem ip_cmul_right (c : ℝ) (f g : S.X → ℝ) : ip S f (fun x => c * g x) = c * ip S f g := by
  rw [ip_comm, ip_cmul_left, ip_comm]

theorem nsq_cmul (c : ℝ) (f : S.X → ℝ) : nsq S (fun x => c * f x) = c ^ 2 * nsq S f := by
  simp only [nsq, mul_pow, integral_const_mul]

theorem ip_sum_left {ι : Type*} (s : Finset ι) {F : ι → S.X → ℝ} (hF : ∀ i ∈ s, Bdd (F i))
    (hg : Bdd g) : ip S (fun x => ∑ i ∈ s, F i x) g = ∑ i ∈ s, ip S (F i) g := by
  simp only [ip, sum_mul]
  exact integral_finsetSum _ fun i hi => ((hF i hi).mul hg).integrable

theorem ip_sum_right {ι : Type*} (s : Finset ι) {F : ι → S.X → ℝ} (hf : Bdd f)
    (hF : ∀ i ∈ s, Bdd (F i)) : ip S f (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, ip S f (F i) := by
  simp only [ip, mul_sum]
  exact integral_finsetSum _ fun i hi => (hf.mul (hF i hi)).integrable

theorem nsq_sum {ι : Type*} (s : Finset ι) {F : ι → S.X → ℝ} (hF : ∀ i ∈ s, Bdd (F i)) :
    nsq S (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, ∑ j ∈ s, ip S (F i) (F j) := by
  rw [nsq_eq_ip, ip_sum_left s hF (Bdd.sum s hF)]
  exact sum_congr rfl fun i hi => ip_sum_right s (hF i hi) hF

theorem nsq_add (hf : Bdd f) (hg : Bdd g) :
    nsq S (fun x => f x + g x) = nsq S f + 2 * ip S f g + nsq S g := by
  simp only [nsq_eq_ip]
  rw [ip_add_left hf hg (hf.add hg), ip_add_right hf hf hg, ip_add_right hg hf hg, ip_comm g f]
  ring

theorem nsq_sub (hf : Bdd f) (hg : Bdd g) :
    nsq S (fun x => f x - g x) = nsq S f - 2 * ip S f g + nsq S g := by
  simp only [nsq_eq_ip]
  rw [ip_sub_left hf hg (hf.sub hg), ip_sub_right hf hf hg, ip_sub_right hg hf hg, ip_comm g f]
  ring

theorem nsq_add_le (hf : Bdd f) (hg : Bdd g) :
    nsq S (fun x => f x + g x) ≤ 2 * nsq S f + 2 * nsq S g := by
  have := nsq_nonneg (S := S) (fun x => f x - g x)
  rw [nsq_sub hf hg] at this; rw [nsq_add hf hg]; linarith

theorem nsq_sub_le (hf : Bdd f) (hg : Bdd g) :
    nsq S (fun x => f x - g x) ≤ 2 * nsq S f + 2 * nsq S g := by
  have := nsq_nonneg (S := S) (fun x => f x + g x)
  rw [nsq_add hf hg] at this; rw [nsq_sub hf hg]; linarith

/-- Young form of Cauchy–Schwarz. -/
theorem ip_le_young (hf : Bdd f) (hg : Bdd g) {u : ℝ} (hu : 0 < u) :
    ip S f g ≤ (u * nsq S f + nsq S g / u) / 2 := by
  have h := nsq_nonneg (S := S) (fun x => u * f x - g x)
  rw [nsq_sub (hf.cmul u) hg, nsq_cmul, ip_cmul_left] at h
  rw [le_div_iff₀ two_pos, ← sub_nonneg]
  have : u * nsq S f + nsq S g / u - ip S f g * 2 = (u ^ 2 * nsq S f - 2 * (u * ip S f g) + nsq S g) / u := by
    field_simp; ring
  rw [this]; exact div_nonneg h hu.le

theorem ip_sq_le (hf : Bdd f) (hg : Bdd g) : ip S f g ^ 2 ≤ nsq S f * nsq S g := by
  have key : ∀ t : ℝ, 0 ≤ nsq S f * (t * t) + 2 * ip S f g * t + nsq S g := fun t => by
    have h := nsq_nonneg (S := S) (fun x => t * f x + g x)
    rw [nsq_add (hf.cmul t) hg, nsq_cmul, ip_cmul_left] at h; linarith
  have := discrim_le_zero key
  unfold discrim at this; nlinarith

theorem nsq_le_one (hf : Bdd1 f) : nsq S f ≤ 1 := by
  have : nsq S f ≤ ∫ _, (1 : ℝ) ∂S.μ :=
    integral_mono hf.bdd.sq.integrable (integrable_const _) fun x =>
      (sq_le_one_iff_abs_le_one _).2 (hf.2 x)
  simpa using this

theorem ip_sq_le_of_bdd1 (hf : Bdd1 f) (hg : Bdd g) : ip S f g ^ 2 ≤ nsq S g :=
  (ip_sq_le hf.bdd hg).trans (mul_le_of_le_one_left (nsq_nonneg g) (nsq_le_one hf))

theorem nsq_mono (hf : Bdd f) (hg : Bdd g) (h : ∀ x, |f x| ≤ |g x|) : nsq S f ≤ nsq S g :=
  integral_mono hf.sq.integrable hg.sq.integrable fun x => sq_le_sq.2 (h x)

theorem nsq_congr (h : f =ᵐ[S.μ] g) : nsq S f = nsq S g :=
  integral_congr_ae (h.mono fun x hx => by simp [hx])

theorem nsq_sum_le {ι : Type*} (s : Finset ι) {F : ι → S.X → ℝ} (hF : ∀ i ∈ s, Bdd (F i)) :
    nsq S (fun x => ∑ i ∈ s, F i x) ≤ s.card * ∑ i ∈ s, nsq S (F i) := by
  have h2 : Bdd fun x => ∑ i ∈ s, F i x ^ 2 := Bdd.sum s fun i hi => (hF i hi).sq
  calc nsq S (fun x => ∑ i ∈ s, F i x) ≤ ∫ x, s.card * ∑ i ∈ s, F i x ^ 2 ∂S.μ :=
        integral_mono (Bdd.sum s hF).sq.integrable (h2.cmul _).integrable fun x =>
          sq_sum_le_card_mul_sum_sq
    _ = _ := by
        rw [integral_const_mul, integral_finsetSum _ fun i hi => (hF i hi).sq.integrable]; rfl

/-! ### Fejér averages and the box quantity -/

theorem fejer_mono (M : ℕ) {F H : ℤ → ℝ} (h : ∀ k, F k ≤ H k) : fejer M F ≤ fejer M H := by
  unfold fejer; gcongr with i _ j _; exact h _

theorem fejer_const {M : ℕ} (hM : 1 ≤ M) (c : ℝ) : fejer M (fun _ => c) = c := by
  have : (M : ℝ) ≠ 0 := by positivity
  simp [fejer]; field_simp

theorem fejer_add (M : ℕ) (F H : ℤ → ℝ) : fejer M (fun k => F k + H k) = fejer M F + fejer M H := by
  simp [fejer, sum_add_distrib, mul_add]

theorem fejer_cmul (M : ℕ) (c : ℝ) (F : ℤ → ℝ) : fejer M (fun k => c * F k) = c * fejer M F := by
  simp only [fejer, ← mul_sum]; ring

theorem fejer_nonneg (M : ℕ) {F : ℤ → ℝ} (h : ∀ k, 0 ≤ F k) : 0 ≤ fejer M F := by
  unfold fejer; exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => h _)

theorem fejer_sum {ι : Type*} (M : ℕ) (s : Finset ι) (F : ι → ℤ → ℝ) :
    fejer M (fun k => ∑ i ∈ s, F i k) = ∑ i ∈ s, fejer M (F i) := by
  simp only [fejer, ← mul_sum]
  congr 1
  rw [sum_comm (s := s)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem sq_fejer_le {M : ℕ} (hM : 1 ≤ M) (F : ℤ → ℝ) : fejer M F ^ 2 ≤ fejer M fun k => F k ^ 2 := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have := sum_mul_sq_le_sq_mul_sq (range M ×ˢ range M) (fun _ => (1 : ℝ))
    (fun p => F ((p.1 : ℤ) - p.2))
  simp only [one_mul, one_pow, sum_const, card_product, card_range, nsmul_eq_mul, mul_one,
    sum_product] at this
  push_cast at this
  unfold fejer
  rw [mul_pow, inv_pow, ← div_eq_inv_mul, ← div_eq_inv_mul, div_le_div_iff₀ (by positivity) (by positivity)]
  have h4 : (0:ℝ) < (M:ℝ)^2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_right this h4.le]

/-- The mean of `T^{ia} f` over `i < M`. -/
def mean (S : Sys) (a : G) (M : ℕ) (f : S.X → ℝ) : S.X → ℝ :=
  fun x => (M : ℝ)⁻¹ * ∑ i ∈ range M, sh S ((i : ℤ) • a) f x

theorem Bdd.mean (a : G) (M : ℕ) (hf : Bdd f) : Bdd (mean S a M f) :=
  (Bdd.sum _ fun _ _ => hf.sh _).cmul _

theorem ip_sh_sh (a : G) (i j : ℤ) (hf : Bdd f) (hg : Bdd g) :
    ip S (sh S (j • a) f) (sh S (i • a) g) = ip S f (sh S ((i - j) • a) g) := by
  rw [ip_sh_left _ hf (hg.sh _), sh_sh, ← sub_eq_add_neg, ← sub_smul]

theorem fejer_ip (a : G) (M : ℕ) (hf : Bdd f) (hg : Bdd g) :
    fejer M (fun k => ip S f (sh S (k • a) g)) = ip S (mean S a M f) (mean S a M g) := by
  unfold mean
  have h1 : ∀ i ∈ range M, Bdd (sh S ((i : ℤ) • a) f) := fun _ _ => hf.sh _
  have h2 : ∀ i ∈ range M, Bdd (sh S ((i : ℤ) • a) g) := fun _ _ => hg.sh _
  rw [ip_cmul_left, ip_cmul_right, ip_sum_right _ (Bdd.sum _ h1) h2, fejer, ← mul_assoc, ← sq, inv_pow]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [ip_sum_left _ h1 (hg.sh _)]
  exact sum_congr rfl fun j _ => (ip_sh_sh a i j hf hg).symm

theorem box_single (a : G) (M : ℕ) (hf : Bdd f) : box S [(a, M)] f = nsq S (mean S a M f) := by
  rw [nsq_eq_ip, ← fejer_ip a M hf hf]; rfl

theorem box_nonneg {l : List (G × ℕ)} (hl : l ≠ []) (hf : Bdd f) : 0 ≤ box S l f := by
  induction l generalizing f with
  | nil => exact absurd rfl hl
  | cons p l ih =>
    obtain ⟨a, M⟩ := p
    cases l with
    | nil => rw [box_single a M hf]; exact nsq_nonneg _
    | cons q l => exact fejer_nonneg M fun k => ih (by simp) (hf.dif _)

theorem box_cmul (l : List (G × ℕ)) (c : ℝ) (f : S.X → ℝ) :
    box S l (fun x => c * f x) = c ^ 2 ^ l.length * box S l f := by
  induction l generalizing f c with
  | nil => simp [box, integral_const_mul]
  | cons p l ih =>
    obtain ⟨a, M⟩ := p
    simp only [box, List.length_cons]
    rw [← fejer_cmul]
    congr 1; funext k
    have : dif S (k • a) (fun x => c * f x) = fun x => c ^ 2 * dif S (k • a) f x := by
      funext x; simp only [dif]; ring
    rw [this, ih, ← pow_mul, pow_succ']

theorem box_sh (l : List (G × ℕ)) (b : G) (hf : Bdd f) : box S l (sh S b f) = box S l f := by
  induction l generalizing f with
  | nil => exact integral_sh b hf.1
  | cons p l ih =>
    obtain ⟨a, M⟩ := p
    simp only [box]
    congr 1; funext k
    have : dif S (k • a) (sh S b f) = sh S b (dif S (k • a) f) := by
      funext x; simp only [dif, sh, act_act, add_comm]
    rw [this, ih (hf.dif _)]

theorem abs_box_le_one (l : List (G × ℕ)) (hl : ∀ p ∈ l, 1 ≤ p.2) (hf : Bdd1 f) :
    |box S l f| ≤ 1 := by
  induction l generalizing f with
  | nil =>
    have := norm_integral_le_of_norm_le_const (μ := S.μ) (f := f) (C := 1)
      (Eventually.of_forall hf.2)
    simpa [box] using this
  | cons p l ih =>
    obtain ⟨a, M⟩ := p
    have hM : 1 ≤ M := hl (a, M) (by simp)
    have h := fun k : ℤ => abs_le.1 (ih (fun q hq => hl q (by simp [hq])) (hf.dif (k • a)))
    rw [abs_le]
    exact ⟨(fejer_const hM (-1)).symm.le.trans (fejer_mono M fun k => (h k).1),
      (fejer_mono M fun k => (h k).2).trans (fejer_const hM 1).le⟩

end
end SparseCorners.Core
end


section
/-! Terms of multiple averages, the differencing identity, and window averages. -/

namespace SparseCorners.Core

open MeasureTheory Filter Finset

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

variable {S : Sys}

/-- A list of factors. -/
abbrev Fac (S : Sys) := List (G × (S.X → ℝ))

theorem dirs_cons (s t : G) (ss : List G) : dirs (s :: ss) t = t :: dirs (ss.map (· - s)) (t - s) := by
  cases ss with
  | nil => rfl
  | cons s' ss => simp [dirs, Function.comp_def]

theorem dirs_ne_nil (ss : List G) (t : G) : dirs ss t ≠ [] := by cases ss <;> simp [dirs]

theorem length_dirs (ss : List G) (t : G) : (dirs ss t).length = ss.length + 1 := by
  cases ss <;> simp [dirs]

theorem term_nil (t : G) (f : S.X → ℝ) (m : ℤ) : term S [] t f m = sh S (m • t) f := by
  funext x; simp [term, sh]

theorem term_cons (p : G × (S.X → ℝ)) (rest : Fac S) (t : G) (f : S.X → ℝ) (m : ℤ) :
    term S (p :: rest) t f m = fun x => sh S (m • p.1) p.2 x * term S rest t f m x := by
  funext x; simp [term, sh, mul_assoc]

theorem bdd_term {rest : Fac S} (t : G) {f : S.X → ℝ} (hr : ∀ p ∈ rest, Bdd p.2) (hf : Bdd f)
    (m : ℤ) : Bdd (term S rest t f m) :=
  (Bdd.listProd rest (F := fun p => sh S (m • p.1) p.2) fun p hp => (hr p hp).sh _).mul (hf.sh _)

theorem bdd1_term {rest : Fac S} (t : G) {f : S.X → ℝ} (hr : ∀ p ∈ rest, Bdd1 p.2) (hf : Bdd1 f)
    (m : ℤ) : Bdd1 (term S rest t f m) :=
  (Bdd1.listProd rest (F := fun p => sh S (m • p.1) p.2) fun p hp => (hr p hp).sh _).mul (hf.sh _)

theorem bdd_avg {rest : Fac S} (t : G) {f : S.X → ℝ} (hr : ∀ p ∈ rest, Bdd p.2) (hf : Bdd f)
    (a : ℕ → ℤ) (N : ℕ) : Bdd (avg S rest t f a N) :=
  (Bdd.sum _ fun n _ => bdd_term t hr hf (a n)).cmul _

/-- The factors after eliminating the direction `s` with lag `k`. -/
def next (S : Sys) (s : G) (k : ℤ) (rest : Fac S) : Fac S :=
  rest.map fun p => (p.1 - s, dif S (k • p.1) p.2)

theorem next_fst (s : G) (k : ℤ) (rest : Fac S) :
    (next S s k rest).map Prod.fst = (rest.map Prod.fst).map (· - s) := by
  simp [next, Function.comp_def]

theorem bdd1_next (s : G) (k : ℤ) {rest : Fac S} (hr : ∀ p ∈ rest, Bdd1 p.2) :
    ∀ p ∈ next S s k rest, Bdd1 p.2 := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  exact (hr q hq).dif _

theorem term_mul_term (rest : Fac S) (s t : G) (f : S.X → ℝ) (m k : ℤ) (x : S.X) :
    term S rest t f m x * term S rest t f (m + k) x =
      term S (next S s k rest) (t - s) (dif S (k • t) f) m (S.act (m • s) x) := by
  have key : ∀ (a : G) (g : S.X → ℝ), g (S.act (m • a) x) * g (S.act ((m + k) • a) x) =
      dif S (k • a) g (S.act (m • (a - s)) (S.act (m • s) x)) := by
    intro a g
    simp only [dif, act_act]
    rw [show m • (a - s) + m • s = m • a by rw [← smul_add, sub_add_cancel],
      show k • a + m • a = (m + k) • a by rw [← add_smul, add_comm]]
  simp only [term, next, List.map_map, Function.comp_def]
  rw [← key, mul_mul_mul_comm, ← List.prod_map_mul]
  simp only [← key]

/-- The differencing identity (5.4). -/
theorem ip_term (s t : G) {g f : S.X → ℝ} {rest : Fac S} (hg : Bdd g) (hr : ∀ p ∈ rest, Bdd p.2)
    (hf : Bdd f) (m k : ℤ) :
    ip S (term S ((s, g) :: rest) t f m) (term S ((s, g) :: rest) t f (m + k)) =
      ip S (dif S (k • s) g) (term S (next S s k rest) (t - s) (dif S (k • t) f) m) := by
  have hn : ∀ p ∈ next S s k rest, Bdd p.2 := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact (hr q hq).dif _
  rw [← ip_sh (m • s) (hg.dif _) (bdd_term _ hn (hf.dif _) m)]
  unfold ip
  congr 1; funext x
  simp only [term_cons, sh]
  rw [← term_mul_term, mul_mul_mul_comm]
  simp only [dif, act_act, add_smul, add_comm (k • s)]

/-! ### Window averages -/

/-- Mean of `F i` over `i < N`. -/
def avgR (N : ℕ) (F : ℕ → ℝ) : ℝ := (N : ℝ)⁻¹ * ∑ i ∈ range N, F i

/-- Mean of the functions `F i` over `i < N`. -/
def avgF {X : Type} (N : ℕ) (F : ℕ → X → ℝ) : X → ℝ := fun x => (N : ℝ)⁻¹ * ∑ i ∈ range N, F i x

theorem avgR_mono (N : ℕ) {F H : ℕ → ℝ} (h : ∀ i < N, F i ≤ H i) : avgR N F ≤ avgR N H := by
  unfold avgR; gcongr with i hi; exact h i (mem_range.1 hi)

theorem avgR_const {N : ℕ} (hN : 1 ≤ N) (c : ℝ) : avgR N (fun _ => c) = c := by
  have : (N : ℝ) ≠ 0 := by positivity
  simp [avgR]; field_simp

theorem avgR_add (N : ℕ) (F H : ℕ → ℝ) : avgR N (fun i => F i + H i) = avgR N F + avgR N H := by
  simp [avgR, sum_add_distrib, mul_add]

theorem avgR_cmul (N : ℕ) (c : ℝ) (F : ℕ → ℝ) : avgR N (fun i => c * F i) = c * avgR N F := by
  simp only [avgR, ← mul_sum]; ring

theorem avgR_comm (N M : ℕ) (F : ℕ → ℕ → ℝ) :
    avgR N (fun i => avgR M (F i)) = avgR M (fun j => avgR N fun i => F i j) := by
  simp only [avgR, ← mul_sum]; rw [sum_comm]; ring

theorem avgR_le {N : ℕ} (hN : 1 ≤ N) {F : ℕ → ℝ} {c : ℝ} (h : ∀ i < N, F i ≤ c) : avgR N F ≤ c :=
  (avgR_mono N h).trans (avgR_const hN c).le

theorem sq_avgR_le (N : ℕ) (F : ℕ → ℝ) : avgR N F ^ 2 ≤ avgR N fun i => F i ^ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [avgR]
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have := sq_sum_le_card_mul_sum_sq (s := range N) (f := F)
  rw [card_range] at this
  unfold avgR
  rw [mul_pow, inv_pow, inv_mul_eq_div, inv_mul_eq_div, div_le_div_iff₀ (by positivity) hN']
  nlinarith

theorem bdd_avgF {X : Type} [MeasurableSpace X] (N : ℕ) {F : ℕ → X → ℝ} (h : ∀ i, Bdd (F i)) :
    Bdd (avgF N F) := (Bdd.sum _ fun i _ => h i).cmul _

theorem ip_avgF_left (N : ℕ) {F : ℕ → S.X → ℝ} {g : S.X → ℝ} (h : ∀ i, Bdd (F i)) (hg : Bdd g) :
    ip S (avgF N F) g = avgR N fun i => ip S (F i) g := by
  unfold avgF avgR; rw [ip_cmul_left, ip_sum_left _ (fun i _ => h i) hg]

theorem ip_avgF_right (N : ℕ) {F : ℕ → S.X → ℝ} {g : S.X → ℝ} (hg : Bdd g) (h : ∀ i, Bdd (F i)) :
    ip S g (avgF N F) = avgR N fun i => ip S g (F i) := by
  unfold avgF avgR; rw [ip_cmul_right, ip_sum_right _ hg (fun i _ => h i)]

theorem nsq_avgF (N : ℕ) {F : ℕ → S.X → ℝ} (h : ∀ i, Bdd (F i)) :
    nsq S (avgF N F) = avgR N fun i => avgR N fun j => ip S (F i) (F j) := by
  rw [nsq_eq_ip, ip_avgF_left N h (bdd_avgF N h)]
  simp only [ip_avgF_right N (h _) h]

theorem nsq_avgF_le (N : ℕ) {F : ℕ → S.X → ℝ} (h : ∀ i, Bdd (F i)) :
    nsq S (avgF N F) ≤ avgR N fun i => nsq S (F i) := by
  unfold avgF avgR
  rw [nsq_cmul]
  have := nsq_sum_le (range N) (F := F) fun i _ => h i
  rw [card_range] at this
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  calc (N : ℝ)⁻¹ ^ 2 * _ ≤ (N : ℝ)⁻¹ ^ 2 * (N * ∑ i ∈ range N, nsq S (F i)) := by gcongr
    _ = _ := by field_simp

/-- Window average `E_{i<N} w (m + i)`. -/
def win {X : Type} (w : ℤ → X → ℝ) (N : ℕ) (m : ℤ) : X → ℝ := avgF N fun i => w (m + i)

theorem avg_eq_win (rest : Fac S) (t : G) (f : S.X → ℝ) (a : ℕ → ℤ) (N : ℕ) :
    avg S rest t f a N = avgF N fun i => term S rest t f (a (i + 1)) := by
  funext x
  simp only [avg, avgF]
  congr 1
  induction N with
  | zero => simp
  | succ N ih => rw [sum_Icc_succ_top (by omega), sum_range_succ, ih]

theorem abs_sum_shift_le (u : ℕ → ℝ) (hu : ∀ i, |u i| ≤ 1) (N r : ℕ) :
    |∑ i ∈ range N, u i - ∑ i ∈ range N, u (i + r)| ≤ 2 * r := by
  have h1 := sum_range_add u N r
  have h2 := sum_range_add u r N
  rw [add_comm r N] at h2
  have b : ∀ v : ℕ → ℝ, (∀ i, |v i| ≤ 1) → |∑ i ∈ range r, v i| ≤ r := fun v hv =>
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => hv i).trans (by simp))
  have e : ∑ i ∈ range N, u (i + r) = ∑ i ∈ range N, u (r + i) := by simp only [add_comm]
  have b1 := abs_le.1 (b u hu)
  have b2 := abs_le.1 (b (fun i => u (N + i)) fun i => hu _)
  rw [e, abs_le]; constructor <;> linarith

/-- Smoothing a window average by `M` shifts costs at most `(2M/N)²`. -/
theorem nsq_win_sub_le {w : ℤ → S.X → ℝ} (hw : ∀ m, Bdd1 (w m)) {N M : ℕ} (hM : 1 ≤ M) (m : ℤ) :
    nsq S (fun x => win w N m x - avgF N (fun i => avgF M fun r => w (m + i + r)) x) ≤
      (2 * M / N) ^ 2 := by
  have hb : Bdd fun x => win w N m x - avgF N (fun i => avgF M fun r => w (m + i + r)) x :=
    (bdd_avgF N fun i => (hw _).bdd).sub (bdd_avgF N fun i => bdd_avgF M fun r => (hw _).bdd)
  have hM' : (M : ℝ) ≠ 0 := by positivity
  have pt : ∀ x, |win w N m x - avgF N (fun i => avgF M fun r => w (m + i + r)) x| ≤ 2 * M / N := by
    intro x
    have e : win w N m x - avgF N (fun i => avgF M fun r => w (m + i + r)) x =
        avgR M fun r => (N : ℝ)⁻¹ * (∑ i ∈ range N, w (m + i) x -
          ∑ i ∈ range N, w (m + (i + r : ℕ)) x) := by
      have : win w N m x = avgR M fun _ => win w N m x := (avgR_const hM _).symm
      rw [this]
      change _ - avgR N (fun i => avgR M fun r => w (m + i + r) x) = _
      rw [avgR_comm]
      simp only [avgR, win, avgF, mul_sub, sum_sub_distrib]
      push_cast; simp only [add_assoc]
    rw [e]
    have : ∀ r ∈ range M, |(N : ℝ)⁻¹ * (∑ i ∈ range N, w (m + i) x -
          ∑ i ∈ range N, w (m + (i + r : ℕ)) x)| ≤ 2 * M / N := by
      intro r hr
      have hr' : (r : ℝ) ≤ M := by exact_mod_cast (mem_range.1 hr).le
      rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (N:ℝ)⁻¹), div_eq_inv_mul]
      gcongr
      exact (abs_sum_shift_le (fun i => w (m + i) x) (fun i => (hw _).2 x) N r).trans (by linarith)
    unfold avgR
    rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (M:ℝ)⁻¹)]
    calc _ ≤ (M : ℝ)⁻¹ * ∑ r ∈ range M, (2 * M / N : ℝ) := by
          gcongr; exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum this)
      _ = _ := by simp; field_simp
  calc _ ≤ ∫ _, (2 * M / N : ℝ) ^ 2 ∂S.μ :=
        integral_mono hb.sq.integrable (integrable_const _) fun x =>
          sq_le_sq.2 ((pt x).trans (le_abs_self _))
    _ = _ := by simp

/-- Smoothed van der Corput bound for window averages. -/
theorem nsq_win_le {w : ℤ → S.X → ℝ} (hw : ∀ m, Bdd1 (w m)) {N M : ℕ} (hM : 1 ≤ M) (m : ℤ) :
    nsq S (win w N m) ≤ 2 * (2 * M / N) ^ 2 + 2 * avgR M fun r => avgR M fun r' =>
      avgR N fun i => ip S (w (m + r + i)) (w (m + r + i + ((r' : ℤ) - r))) := by
  have hb : ∀ i r : ℕ, Bdd (w (m + i + r)) := fun _ _ => (hw _).bdd
  have h1 : Bdd (win w N m) := bdd_avgF N fun i => (hw _).bdd
  have h2 := bdd_avgF N fun i => bdd_avgF M (hb i)
  have h3 := nsq_add_le (h1.sub h2) h2
  simp only [sub_add_cancel] at h3
  have h4 := nsq_win_sub_le hw (N := N) hM m
  have h5 := nsq_avgF_le N fun i => bdd_avgF M (hb i)
  have e : (avgR N fun i => nsq S (avgF M fun r => w (m + i + r))) = avgR M fun r => avgR M fun r' =>
      avgR N fun i => ip S (w (m + r + i)) (w (m + r + i + ((r' : ℤ) - r))) := by
    simp only [nsq_avgF M (hb _)]
    rw [avgR_comm]
    congr 1; funext r
    rw [avgR_comm]
    congr 1; funext r'
    congr 1; funext i
    rw [add_right_comm m i r]; congr 2; ring
  rw [e] at h5
  linarith

end
end SparseCorners.Core
end

end
