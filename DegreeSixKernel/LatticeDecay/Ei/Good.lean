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

public import DegreeSixKernel.Imports
public import DegreeSixKernel.LatticeDecay.Ei.Lim
public import DegreeSixKernel.LatticeDecay.Ei.Lat
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Subgroups of finite index are dense at split places. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.deprecated false

namespace LatticeDecay.Ei

open KernelCore.DT KernelCore.DT.Flt LatticeDecay.Ei.BN WithZero
open scoped Quaternion

noncomputable section
section Val
variable {K : Type} [Field K]

/-- The filtration of a discrete valuation with uniformizer `π`. -/
def vflt (w : Valuation K ℤᵐ⁰) (π : K) (h0 : π ≠ 0) (h1 : w π < 1) : Flt K where
  sm k x := w x ≤ w π ^ k
  mono h hx := hx.trans (pow_le_pow_right_of_le_one' h1.le h)
  zero k := by simp
  one := by simp
  add hx hy := Valuation.map_add_le _ hx hy
  neg hx := by rwa [Valuation.map_neg]
  mul hx hy := by rw [map_mul, pow_add]; exact mul_le_mul' hx hy
  inv {x} hx := by
    have hlt : w (x - 1) < 1 := hx.trans_lt (by simpa using h1)
    have hx1 : w x = 1 := by simpa using Valuation.map_one_add_of_lt w hlt
    exact ⟨fun e ↦ by simp [e] at hx1, by simp [hx1]⟩
  π := π
  π_ne := h0
  π_comm x := Commute.all _ _
  π_sm := by simp
  π_sat {k x} h := by
    rw [map_mul, pow_succ'] at h
    exact le_of_mul_le_mul_left h (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 h0))
  bd x := by
    by_cases hx : x = 0
    · exact ⟨0, by simp [hx]⟩
    have hx' : w x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
    obtain ⟨b, hb⟩ := exists_pow_le h1 (inv_ne_zero hx')
    refine ⟨b, ?_⟩
    rw [map_mul, map_pow, pow_zero, ← inv_mul_cancel₀ hx']
    exact mul_le_mul' hb le_rfl

end Val

section Comp
variable {F : Type} [Field F] [NumberField F] {m : ℕ}

/-- The `m`-adic filtration of the completion at `u`. -/
def cflt (hm : m ≠ 0) (u : Pl F) (hu : Abv m u) : Flt (u.adicCompletion F) :=
  vflt Valued.v (m : u.adicCompletion F) (Nat.cast_ne_zero.2 hm) (by
    rwa [← map_natCast (algebraMap F (u.adicCompletion F)), valued_alg])

theorem cflt_sm (hm : m ≠ 0) {u : Pl F} (hu : Abv m u) (k : ℕ) (x : u.adicCompletion F) :
    (cflt hm u hu).sm k x ↔ Valued.v x ≤ vl u (m : F) ^ k := by
  change Valued.v x ≤ Valued.v (m : u.adicCompletion F) ^ k ↔ _
  rw [← map_natCast (algebraMap F (u.adicCompletion F)), valued_alg]

theorem cflt_alg (hm : m ≠ 0) {u : Pl F} (hu : Abv m u) (k : ℕ) (c : F) :
    (cflt hm u hu).sm k (algebraMap F _ c) ↔ vl u c ≤ vl u (m : F) ^ k := by
  rw [cflt_sm, valued_alg]

theorem exists_dense (hm : m ≠ 0) {u : Pl F} (hu : Abv m u) (k : ℕ) (x : u.adicCompletion F) :
    ∃ c : F, (cflt hm u hu).sm k (algebraMap F _ c - x) := by
  have hγ : vl u (m : F) ^ k ≠ 0 := pow_ne_zero _ (vl_natCast_ne_zero u hm)
  have ho := (u.isOpen_setOf_valued_le (K := F) hγ).preimage (continuous_sub_right x)
  obtain ⟨c, hc⟩ := (IsDedekindDomain.HeightOneSpectrum.denseRange_algebraMap F u).exists_mem_open
    ho ⟨x, by simp⟩
  exact ⟨c, (cflt_sm hm hu k _).2 hc⟩

/-- Simultaneous approximation in the completions above `m`. -/
theorem exists_approx_c (hm : m ≠ 0) (k : ℕ)
    (x : ∀ u : {u : Pl F // Abv m u}, u.1.adicCompletion F) :
    ∃ c : F, ∀ u, (cflt hm u.1 u.2).sm k (algebraMap F _ c - x u) := by
  classical
  choose a ha using fun u ↦ exists_dense hm u.2 k (x u)
  obtain ⟨c, hc⟩ := exists_approx (abvSet F m) (fun u ↦ if h : Abv m u then a ⟨u, h⟩ else 0)
    (fun u ↦ vl u (m : F) ^ k) fun u _ ↦ pow_ne_zero _ (vl_natCast_ne_zero u hm)
  refine ⟨c, fun u ↦ ?_⟩
  have h1 := (hc u.1 ((mem_abvSet hm).2 u.2)).le
  simp only [u.2, dite_true] at h1
  have := (cflt hm u.1 u.2).add ((cflt_alg hm u.2 k _).2 h1) (ha u)
  rwa [map_sub, sub_add_sub_cancel] at this

end Comp

section Crd
variable {F A K : Type} [Field F] [NumberField F] [DivisionRing A] [Algebra F A] [IsCub F A]
  [Field K] [Algebra F K] (ρ : A →ₐ[F] M3 K) {Φ : Flt K}

/-- Coordinates of a matrix in the basis `ob`. -/
def crd (i : Fin 9) (X : M3 K) : K := (ρ (dl F A i) * X).trace

theorem crd_rep (i : Fin 9) (x : A) : crd ρ i (ρ x) = algebraMap F K (co F i x) := by
  rw [crd, ← map_mul, trace_rep ρ, tr_dl]; rfl

theorem crd_sub (i : Fin 9) (X Y : M3 K) : crd ρ i (X - Y) = crd ρ i X - crd ρ i Y := by
  rw [crd, crd, crd, Matrix.mul_sub, Matrix.trace_sub]

theorem sum_crd (X : M3 K) : ∑ i, crd ρ i X • ρ (ob F A i) = X := by
  simp only [crd]
  obtain ⟨w, rfl⟩ := (KernelCore.Ord.extendHom_bijective (n := 3)
    (IsCub.finrank_eq (F := F) (A := A)) ρ).2 X
  induction w using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, Matrix.mul_add, Matrix.trace_add, add_smul,
      Finset.sum_add_distrib, ha, hb]
  | tmul r d =>
    conv_rhs => rw [KernelCore.Ord.extendHom_tmul, ← (ob F A).sum_repr d]
    simp only [KernelCore.Ord.extendHom_tmul, Matrix.mul_smul, Matrix.trace_smul, ← map_mul,
      trace_rep ρ, tr_dl, map_sum, map_smul, Finset.smul_sum, smul_eq_mul, mul_smul,
      algebraMap_smul]

theorem rep_eq (x : A) : ρ x = ∑ i, algebraMap F K (co F i x) • ρ (ob F A i) := by
  conv_lhs => rw [← sum_crd ρ (ρ x)]
  simp only [crd_rep]

variable (Φ) in
theorem exists_crd_of_msm : ∃ b, ∀ k (X : M3 K), Φ.msm (k + b) X → ∀ i, Φ.sm k (crd ρ i X) := by
  choose b hb using fun i ↦ exists_mbd (F := Φ) (ρ (dl F A i))
  refine ⟨Finset.univ.sup b, fun k X hX i ↦ ?_⟩
  change Φ.sm k (∑ l, (ρ (dl F A i) * X) l l)
  refine Φ.sum _ fun l _ ↦ ?_
  have := Finset.le_sup (f := b) (Finset.mem_univ i)
  exact (hb i k X (hX.mono (by omega))).1 l l

variable (Φ) in
theorem exists_msm_of_sum : ∃ b, ∀ k (c : Fin 9 → K), (∀ i, Φ.sm (k + b) (c i)) →
    Φ.msm k (∑ i, c i • ρ (ob F A i)) := by
  obtain ⟨b, hb⟩ := Φ.exists_bd_all fun p : Fin 9 × Fin 3 × Fin 3 ↦ ρ (ob F A p.1) p.2.1 p.2.2
  refine ⟨b, fun k c hc s t ↦ ?_⟩
  rw [Matrix.sum_apply]
  exact Φ.sum _ fun i _ ↦ Φ.bdR (hb (i, s, t)) (hc i)

end Crd

/-- `(nr a)⁻¹ • a ^ 3`. -/
def cubA (F : Type) {A : Type} [Field F] [CharZero F] [DivisionRing A] [Algebra F A] [IsCub F A]
    (a : A) : A := (nr F a)⁻¹ • a ^ 3

section Cub
variable {F A : Type} [Field F] [CharZero F] [DivisionRing A] [Algebra F A] [IsCub F A]

theorem nr_cubA {a : A} (ha : nr F a ≠ 0) : nr F (cubA F a) = 1 := by
  rw [cubA, nr_smul, map_pow, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ ha)]

theorem rep_cubA {K : Type} [Field K] [Algebra F K] (ρ : A →ₐ[F] M3 K) (a : A) :
    ρ (cubA F a) = cubM (ρ a) := by
  rw [cubA, cubM, map_smul, map_pow, det_rep' ρ, ← map_inv₀ (algebraMap F K), algebraMap_smul]

end Cub

theorem cm_cubM_pow {K : Type} [Field K] {Φ : Flt K} (Y : SL3 K) (r n : ℕ) :
    Nb Φ Y fun M ↦ Φ.msm n (cubM M ^ r - (Y : M3 K) ^ (3 * r)) := by
  have := (cm_cubM (Φ := Φ) Y).pow r n
  simpa only [CM, cubM_coe, ← pow_mul] using this

section Fam
variable {F A G ι : Type} [Field F] [NumberField F] [DivisionRing A] [Algebra F A] [IsCub F A]
  [Group G] [Fintype ι] [DecidableEq ι] [Nonempty ι] {K : ι → Type} [∀ i, Field (K i)]
  [∀ i, Algebra F (K i)] [∀ i, CharZero (K i)] (ρ : ∀ i, A →ₐ[F] M3 (K i))
  (Φ : ∀ i, Flt (K i))

/-- The representation on `G`. -/
def repG {K : Type} [Field K] [Algebra F K] (ρ : A →ₐ[F] M3 K) (f : G →* A) : G →* M3 K :=
  ρ.toRingHom.toMonoidHom.comp f

/-- A subgroup of finite index is dense in the product of the local groups. -/
theorem exists_near_all (f : G →* A) (hmk : ∀ a, nr F a = 1 → ∃ g, f g = a)
    (happ : ∀ (Y : ∀ i, M3 (K i)) (j : ℕ), ∃ a : A, ∀ i, (Φ i).msm j (ρ i a - Y i))
    (H : Subgroup G) [H.FiniteIndex] (hf : ∀ g, nr F (f g) = 1) (x : G) (n : ℕ) :
    ∃ g ∈ H, ∀ i, (Φ i).msm n (ρ i (f g) - ρ i (f x)) := by
  obtain ⟨r, hr, hH⟩ := exists_pow_mem_sub H
  refine combine H (fun i k x g ↦ (Φ i).msm k (ρ i (f g) - ρ i (f x)))
    (fun i k x ↦ msm_self k _) (fun i _ _ _ _ h h' ↦ h'.mono h)
    (fun i x y k ↦ (exists_mul_near (Φ := Φ i) (ρ i (f x)) (ρ i (f y)) k).imp
      fun j hj g h hg hh ↦ by simpa only [map_mul] using hj _ _ hg hh) (fun i x n ↦ ?_) x n
  let Q : ℕ → G → Prop := fun n g ↦ ∀ l, l ≠ i → (Φ l).msm n (ρ l (f g) - 1)
  have hQ1 : ∀ n, Q n 1 := fun n l _ ↦ by rw [map_one, map_one]; exact msm_self n 1
  have hQm : ∀ n g h, Q n g → Q n h → Q n (g * h) := fun n g h hg hh l hl ↦ by
    have h1 := hg l hl
    have h2 := hh l hl
    have h3 : (Φ l).msm 0 (ρ l (f g)) := by
      simpa using (h1.mono (Nat.zero_le _)).add msm_one
    have := (h3.mulL h2).add h1
    rwa [Matrix.mul_sub, Matrix.mul_one, sub_add_sub_cancel, ← map_mul, ← map_mul] at this
  let X : SL3 (K i) := ⟨ρ i (f x), by rw [det_rep' (ρ i), hf x, map_one]⟩
  have happ' : ∀ (Y : SL3 (K i)) (j n : ℕ), ∃ g : G, Q n (g ^ r) ∧
      ∃ M, (Φ i).msm j (M - (Y : M3 (K i))) ∧ repG (ρ i) f g = cubM M := fun Y j n ↦ by
    choose jl hjl using fun l ↦ cm_cubM_pow (Φ := Φ l) 1 r n
    obtain ⟨j', hj'⟩ := nb_det (Φ := Φ i) Y 0
    obtain ⟨a, ha⟩ := happ (Function.update (fun _ ↦ 1) i (Y : M3 (K i)))
      (j + j' + Finset.univ.sup jl)
    have hai : (Φ i).msm (j + j' + Finset.univ.sup jl) (ρ i a - (Y : M3 (K i))) := by
      simpa using ha i
    have ha0 : nr F a ≠ 0 := fun e ↦ (Φ i).ne (hj' _ (hai.mono (by omega))) (by
      rw [det_rep' (ρ i), e, map_zero])
    obtain ⟨g, hg⟩ := hmk _ (nr_cubA ha0)
    refine ⟨g, fun l hl ↦ ?_, ρ i a, hai.mono (by omega), ?_⟩
    · have h1 := ha l
      rw [Function.update_of_ne hl] at h1
      have := Finset.le_sup (f := jl) (Finset.mem_univ l)
      have h2 := hjl l _ (h1.mono (by omega))
      rw [map_pow, map_pow, hg, rep_cubA]
      simpa using h2
    · change ρ i (f g) = _
      rw [hg, rep_cubA]
  obtain ⟨g, hg, hgQ, hgX⟩ := lim_all (Φ := Φ i) (repG (ρ i) f) H Q hQ1 hQm
    (fun h h' l hl ↦ (h' l hl).mono h) hr hH happ' X n
  exact ⟨g, hg, hgX, fun l hl ↦ by rw [map_one, map_one]; exact hgQ l hl⟩

end Fam

section Main
variable {F A G : Type} [Field F] [NumberField F] [DivisionRing A] [Algebra F A] [IsCub F A]
  [Group G] {m : ℕ}

/-- If `A` splits above `m`, every subgroup of finite index of `SL₁(A)` is dense above `m`. -/
theorem exists_near_co (hm : m ≠ 0) (hne : ∃ u : Pl F, Abv m u)
    (hs : ∀ u : Pl F, Abv m u → Nonempty (A →ₐ[F] M3 (u.adicCompletion F)))
    (f : G →* A) (hmk : ∀ a, nr F a = 1 → ∃ g, f g = a) (hf : ∀ g, nr F (f g) = 1)
    (H : Subgroup G) [H.FiniteIndex] (x : G) (k : ℕ) :
    ∃ g ∈ H, Co F m k (f g - f x) := by
  classical
  let ι := {u : Pl F // Abv m u}
  have : Fintype ι := (finite_abv (K := F) hm).fintype
  have : Nonempty ι := hne.elim fun u hu ↦ ⟨⟨u, hu⟩⟩
  let ρ : ∀ u : ι, A →ₐ[F] M3 (u.1.adicCompletion F) := fun u ↦ (hs u.1 u.2).some
  let Φ : ∀ u : ι, Flt (u.1.adicCompletion F) := fun u ↦ cflt hm u.1 u.2
  choose b hb using fun u ↦ exists_crd_of_msm (ρ u) (Φ u)
  choose c hc using fun u ↦ exists_msm_of_sum (ρ u) (Φ u)
  have happ : ∀ (Y : ∀ u : ι, M3 (u.1.adicCompletion F)) (j : ℕ),
      ∃ a : A, ∀ u, (Φ u).msm j (ρ u a - Y u) := fun Y j ↦ by
    choose a ha using fun i ↦ exists_approx_c hm (j + Finset.univ.sup c) fun u ↦ crd (ρ u) i (Y u)
    refine ⟨∑ i, a i • ob F A i, fun u ↦ ?_⟩
    have := Finset.le_sup (f := c) (Finset.mem_univ u)
    have h := hc u j (fun i ↦ algebraMap F _ (a i) - crd (ρ u) i (Y u))
      fun i ↦ (Φ u).mono (by omega) (ha i u)
    simp only [sub_smul, Finset.sum_sub_distrib, sum_crd, algebraMap_smul] at h
    rwa [map_sum, show (∑ i, ρ u (a i • ob F A i)) = ∑ i, a i • ρ u (ob F A i) by
      simp only [map_smul]]
  obtain ⟨g, hg, h⟩ := exists_near_all ρ Φ f hmk happ H hf x (k + Finset.univ.sup b)
  refine ⟨g, hg, fun i u hu ↦ ?_⟩
  have := Finset.le_sup (f := b) (Finset.mem_univ (⟨u, hu⟩ : ι))
  have h1 := hb ⟨u, hu⟩ k (ρ ⟨u, hu⟩ (f g - f x))
    (by rw [map_sub]; exact (h ⟨u, hu⟩).mono (by omega)) i
  rw [crd_rep] at h1
  exact (cflt_alg hm hu k _).1 h1

end Main

end

end LatticeDecay.Ei
end
