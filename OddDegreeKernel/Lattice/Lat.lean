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

public import OddDegreeKernel.Lattice.Quot
import all OddDegreeKernel.Lattice.Quot

/-! # Periodization and the integral on the quotient -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace DirectPart.K

noncomputable section

open MeasureTheory Filter Topology Finset LayerPart.Sh
variable {n : ℕ}

/-- A marker for the lattice `SLₙ(ℤ)`. -/
structure Lt (n : ℕ) where
  mk' ::

/-- `SLₙ(ℤ)`. -/
def lat : Lt n := ⟨⟩

/-- Bounded continuous functions. -/
structure Gd (f : (GR n) → ℝ) : Prop where
  cont : Continuous f
  bdd : ∃ M, ∀ x, |f x| ≤ M

theorem Gd.add {f g : (GR n) → ℝ} (hf : Gd f) (hg : Gd g) : Gd fun x ↦ f x + g x :=
  ⟨hf.cont.add hg.cont, hf.bdd.elim fun M hM ↦ hg.bdd.elim fun N hN ↦ ⟨_, fun x ↦
    (abs_add_le _ _).trans (add_le_add (hM x) (hN x))⟩⟩

theorem Gd.sub {f g : (GR n) → ℝ} (hf : Gd f) (hg : Gd g) : Gd fun x ↦ f x - g x :=
  ⟨hf.cont.sub hg.cont, hf.bdd.elim fun M hM ↦ hg.bdd.elim fun N hN ↦ ⟨_, fun x ↦
    (abs_sub _ _).trans (add_le_add (hM x) (hN x))⟩⟩

theorem Gd.mul {f g : (GR n) → ℝ} (hf : Gd f) (hg : Gd g) : Gd fun x ↦ f x * g x :=
  ⟨hf.cont.mul hg.cont, hf.bdd.elim fun M hM ↦ hg.bdd.elim fun N hN ↦ ⟨_, fun x ↦ abs_mul_le' (hM x) (hN x)⟩⟩

theorem gd_const (c : ℝ) : Gd fun _ : GR n ↦ c := ⟨continuous_const, |c|, fun _ ↦ le_rfl⟩

theorem Gd.cmul {f : (GR n) → ℝ} (c : ℝ) (hf : Gd f) : Gd fun x ↦ c * f x := (gd_const c).mul hf

theorem Gd.shiftR {f : (GR n) → ℝ} (hf : Gd f) (g : (GR n)) : Gd fun x ↦ f (x * g) :=
  ⟨hf.cont.comp (continuous_mul_const g), hf.bdd.imp fun M hM x ↦ hM _⟩

theorem gd_sum {ι : Type*} (s : Finset ι) {f : ι → (GR n) → ℝ} (h : ∀ i, Gd (f i)) :
    Gd fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using gd_const 0
  | insert i s hi ih => simp only [sum_insert hi]; exact (h i).add ih

theorem Gd.int {f : (GR n) → ℝ} (hf : Gd f) : Integrable f mu0 :=
  hf.bdd.elim fun M hM ↦ Integrable.of_bound hf.cont.aestronglyMeasurable M
    (ae_of_all _ fun x ↦ hM x)

namespace Lt

variable (Λ : Lt n)

/-- The inclusion. -/
def ι (_ : Lt n) : (GZ n) →* (GR n) := inc

theorem fin (r : ℝ) : {γ | Λ.ι γ ∈ ball r}.Finite := finite_ball r

/-- The lattice points in a ball. -/
def pts (r : ℝ) : Finset (GZ n) := (Λ.fin r).toFinset

theorem mem_pts {r : ℝ} {γ : (GZ n)} : γ ∈ Λ.pts r ↔ Λ.ι γ ∈ ball r := Set.Finite.mem_toFinset _

/-- Periodization. -/
def per (f : (GR n) → ℝ) (x : (GR n)) : ℝ := ∑ᶠ γ, f ((Λ.ι γ)⁻¹ * x)

theorem per_inv (f : (GR n) → ℝ) (δ : (GZ n)) (x : (GR n)) : Λ.per f (Λ.ι δ * x) = Λ.per f x := by
  unfold per
  rw [← finsum_comp_equiv (Equiv.mulLeft δ)]
  simp [mul_assoc]

/-- Uniformly finite support of the periodization on a ball. -/
theorem exists_fin {f : (GR n) → ℝ} (hf : Cc f) (s : ℝ) :
    ∃ T : Finset (GZ n), ∀ x ∈ ball s, ∀ γ, f ((Λ.ι γ)⁻¹ * x) ≠ 0 → γ ∈ T := by
  obtain ⟨r, hr⟩ := hf.supp
  obtain ⟨r', hr'⟩ := exists_ball_inv (G := GR n) r
  obtain ⟨t, ht⟩ := exists_ball_mul (G := GR n) s r'
  exact ⟨Λ.pts t, fun x hx γ h ↦ Λ.mem_pts.2 (by simpa using ht x hx _ (hr' _ (hr _ h)))⟩

theorem per_eq {f : (GR n) → ℝ} {x : (GR n)} {T : Finset (GZ n)} (h : ∀ γ, f ((Λ.ι γ)⁻¹ * x) ≠ 0 → γ ∈ T) :
    Λ.per f x = ∑ γ ∈ T, f ((Λ.ι γ)⁻¹ * x) :=
  finsum_eq_sum_of_support_subset _ fun γ hγ ↦ h γ hγ

theorem cont_per {f : (GR n) → ℝ} (hf : Cc f) : Continuous (Λ.per f) := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  obtain ⟨T, hT⟩ := Λ.exists_fin hf (nrm x + 1)
  have : Continuous fun y ↦ ∑ γ ∈ T, f ((Λ.ι γ)⁻¹ * y) :=
    continuous_finsetSum _ fun γ _ ↦ (hf.shiftL _).cont
  refine this.continuousAt.congr ?_
  filter_upwards [(isOpen_lt cont_nrm continuous_const).mem_nhds
    (show nrm x < nrm x + 1 by linarith)] with y hy
  exact (Λ.per_eq (hT y (le_of_lt (α := ℝ) hy))).symm

theorem per_nonneg {f : (GR n) → ℝ} (hf : ∀ x, 0 ≤ f x) (x : (GR n)) : 0 ≤ Λ.per f x :=
  finsum_nonneg fun _ ↦ hf _

/-- The integral over the quotient. -/
def I (_ : Lt n) (f : (GR n) → ℝ) : ℝ := ∫ x, f x ∂mu0

/-- Invariance under the lattice. -/
def Inv (f : (GR n) → ℝ) : Prop := ∀ γ x, f (Λ.ι γ * x) = f x

theorem finsum_tsum {f : (GR n) → ℝ} (hf : Cc f) (x : (GR n)) :
    Λ.per f x = ∑' γ : (GZ n), f (inc γ⁻¹ * x) := by
  obtain ⟨T, hT⟩ := Λ.exists_fin hf (nrm x)
  have hT := hT x (le_refl (nrm x))
  rw [Λ.per_eq hT, tsum_eq_sum (s := T) fun γ hγ ↦ by
    by_contra h; exact hγ (hT γ (by rwa [ι, ← map_inv]))]
  simp [ι]

/-- Unfolding. -/
theorem I_per {f : (GR n) → ℝ} (hf : Cc f) : Λ.I (Λ.per f) = ∫ x, f x ∂haar := by
  rw [← unfold_tsum hf.int, I, mu0]
  simp only [Λ.finsum_tsum hf]

theorem I_right {f : (GR n) → ℝ} (hi : Λ.Inv f) (g : (GR n)) : Λ.I (fun x ↦ f (x * g)) = Λ.I f := by
  unfold I mu0
  rw [← setInt_dom_eq hi g⁻¹, ← (measurePreserving_mul_right haar g).setIntegral_preimage_emb
    (MeasurableEquiv.mulRight g).measurableEmbedding f]
  congr 2; ext x; simp

theorem I_add {f g : (GR n) → ℝ} (hf : Gd f) (hg : Gd g) :
    Λ.I (fun x ↦ f x + g x) = Λ.I f + Λ.I g := integral_add hf.int hg.int

theorem I_sub {f g : (GR n) → ℝ} (hf : Gd f) (hg : Gd g) :
    Λ.I (fun x ↦ f x - g x) = Λ.I f - Λ.I g := integral_sub hf.int hg.int

theorem I_cmul (c : ℝ) (f : (GR n) → ℝ) : Λ.I (fun x ↦ c * f x) = c * Λ.I f := integral_const_mul _ _

theorem I_const (c : ℝ) : Λ.I (fun _ ↦ c) = c * Λ.I fun _ ↦ 1 := by
  rw [← I_cmul]; simp

theorem I_mono {f g : (GR n) → ℝ} (hf : Gd f) (hg : Gd g) (h : ∀ x, f x ≤ g x) : Λ.I f ≤ Λ.I g :=
  integral_mono hf.int hg.int h

theorem I_nonneg {f : (GR n) → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ Λ.I f := integral_nonneg h

theorem vol_pos : 0 < Λ.I fun _ ↦ 1 := by
  simp only [I, integral_const, smul_eq_mul, mul_one, mu0, measureReal_restrict_apply_univ]
  exact ENNReal.toReal_pos dom_ne_zero dom_ne_top

end Lt

end

end DirectPart.K
