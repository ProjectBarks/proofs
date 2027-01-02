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

public import SuperApproximation.Bounded.ModelKernels

/-!
# Integral forms on the order `O` modulo `q`
-/

@[expose] public section

set_option linter.all false

namespace Expansion

open Finset SuperApproximation Shared

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

section
variable {q₀ q : ℕ}

open Classical in
/-- An `S`-integer read in the subring. -/
def toR (q₀ : ℕ) (x : ℚ) : sint q₀ := if h : x ∈ sint q₀ then ⟨x, h⟩ else 0

theorem coe_toR {x : ℚ} (h : x ∈ sint q₀) : (toR q₀ x : ℚ) = x := by
  unfold toR; rw [dite_eq_left h]

/-- The value of an integral form at an `S`-integral vector. -/
def sdot {n : ℕ} (l : Fin n → ℤ) (x : Fin n → sint q₀) : sint q₀ := ∑ j, (l j : sint q₀) * x j

theorem coe_sdot {n : ℕ} (l : Fin n → ℤ) (x : Fin n → sint q₀) :
    (sdot l x : ℚ) = (fun j => (l j : ℚ)) ⬝ᵥ fun j => (x j : ℚ) := by
  simp [sdot, dotProduct]

theorem sintMod_sdot {n : ℕ} (hq : q.Coprime q₀) (l : Fin n → ℤ) (x : Fin n → sint q₀) :
    sintMod hq (sdot l x) = (fun j => (l j : ZMod q)) ⬝ᵥ fun j => sintMod hq (x j) := by
  simp [sdot, dotProduct]

/-- The matrix of a linear form on matrices. -/
def formMat {D : ℕ} (f : QMat D →ₗ[ℚ] ℚ) : QMat D := Matrix.of fun i j => f (Matrix.single i j 1)

theorem mform_formMat {D : ℕ} (f : QMat D →ₗ[ℚ] ℚ) (x : QMat D) : mform (formMat f) x = f x := by
  conv_rhs => rw [Matrix.matrix_eq_sum_single x]
  simp only [map_sum, mform, formMat, Matrix.of_apply]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_comm, ← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]

variable {ι : Type*} [Fintype ι] {V : Submodule ℚ (ι → ℚ)} (C : Coord V)

/-- The integral form with coordinates `l`. -/
def cform (l : Fin C.n → ℤ) : (ι → ℚ) →ₗ[ℚ] ℚ where
  toFun y := (fun j => (l j : ℚ)) ⬝ᵥ C.co y
  map_add' x y := by simp [dotProduct_add]
  map_smul' c x := by simp [dotProduct_smul]

theorem cform_apply (l : Fin C.n → ℤ) (y : ι → ℚ) :
    cform C l y = (fun j => (l j : ℚ)) ⬝ᵥ C.co y := rfl

theorem cform_single (l : Fin C.n → ℤ) (j : Fin C.n) :
    cform C l (C.emb (Pi.single j 1)) = l j := by
  rw [cform_apply, C.co_emb, dotProduct_single, mul_one]

theorem cform_int (l : Fin C.n → ℤ) {y : ι → ℚ} (hy : y ∈ V) (hi : ∀ i, (y i).den = 1) :
    (cform C l y).den = 1 := by
  have hx : IntV (C.co y) := (C.int _).2 (by rwa [C.emb_co y hy])
  obtain ⟨z, hz⟩ := exists_castV hx
  rw [cform_apply, ← hz]
  have : ((fun j => (l j : ℚ)) ⬝ᵥ castV _ z) = ((l ⬝ᵥ z : ℤ) : ℚ) := by
    simp [dotProduct, castV_apply]
  rw [this]; exact den_one_intCast _

/-- `S`-integral coordinates. -/
def sco (q₀ : ℕ) (y : ι → ℚ) : Fin C.n → sint q₀ := fun j => toR q₀ (C.co y j)

theorem coe_sco (hq₀ : 1 ≤ q₀) {y : ι → ℚ} (hy : y ∈ V) (hs : ∀ i, y i ∈ sint q₀) :
    (fun j => (sco C q₀ y j : ℚ)) = C.co y := funext fun j => coe_toR (C.co_sint hq₀ hy hs j)

/-- Coordinates modulo `q`. -/
def rco (hq : q.Coprime q₀) (y : ι → ℚ) : Fin C.n → ZMod q := fun j => sintMod hq (sco C q₀ y j)

/-- The `j`-th basis vector modulo `q`. -/
def rbas (q : ℕ) (j : Fin C.n) : ι → ZMod q := fun i => ratMod q (C.emb (Pi.single j 1) i)

/-- Embedding modulo `q`. -/
def remb (q : ℕ) : (Fin C.n → ZMod q) →ₗ[ZMod q] (ι → ZMod q) :=
  Fintype.linearCombination (ZMod q) (rbas C q)

theorem remb_rco (hq₀ : 1 ≤ q₀) (hq : q.Coprime q₀) {y : ι → ℚ} (hy : y ∈ V)
    (hs : ∀ i, y i ∈ sint q₀) : remb C q (rco C hq y) = fun i => ratMod q (y i) := by
  funext i
  let b : Fin C.n → sint q₀ := fun j => toR q₀ (C.emb (Pi.single j 1) i)
  have hb : ∀ j, (b j : ℚ) = C.emb (Pi.single j 1) i := fun j =>
    coe_toR (sint_of_den (C.int_single j i))
  have e : (⟨y i, hs i⟩ : sint q₀) = ∑ j, sco C q₀ y j * b j := by
    apply Subtype.ext
    have e' := congrFun (C.emb_co y hy) i
    rw [C.emb_eq_sum, ← coe_sco C hq₀ hy hs] at e'
    change y i = _
    rw [← e']
    simp [hb]
  change _ = sintMod hq ⟨y i, hs i⟩
  rw [e, map_sum, remb, Fintype.linearCombination_apply, Finset.sum_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [map_mul, sintMod_apply hq (b j), hb]; rfl

theorem dv_sdot_iff (hq₀ : 1 ≤ q₀) {y : ι → ℚ} (hy : y ∈ V) (hs : ∀ i, y i ∈ sint q₀)
    (l : Fin C.n → ℤ) : DvdS q₀ q (cform C l y) ↔ Dv q (sdot l (sco C q₀ y)) := by
  rw [dv_iff_dvdS, coe_sdot, coe_sco C hq₀ hy hs]; rfl

end

/-! ### Forms on `O` -/

section
variable {q₀ d q : ℕ} {Ω : Finset (GL (Fin d) ℚ)} (M : Model q₀ d Ω)

/-- The form on matrices with coordinates `l` on `O`. -/
def oform (𝔤 : LieModel) (l : Fin 𝔤.coordO.n → ℤ) : QMat 𝔤.D :=
  formMat (cform 𝔤.coordO l ∘ₗ (flatV 𝔤.D).toLinearMap)

theorem mform_oform (𝔤 : LieModel) (l : Fin 𝔤.coordO.n → ℤ) (x : QMat 𝔤.D) :
    mform (oform 𝔤 l) x = cform 𝔤.coordO l (flatV _ x) := mform_formMat _ _

theorem oform_prim (𝔤 : LieModel) {l : Fin 𝔤.coordO.n → ℤ} (hl : Primitive q l) :
    𝔤.PrimForm q (oform 𝔤 l) := by
  refine ⟨fun x hx => ?_, fun p hp hd => ?_⟩
  · rw [mform_oform]
    exact cform_int _ _ (𝔤.mem_EV.2 hx.1) fun ij => hx.2 _ _
  · obtain ⟨j, hj⟩ := hl p hp hd
    refine ⟨(flatV _).symm (𝔤.coordO.emb (Pi.single j 1)),
      ⟨𝔤.mem_EV.1 (𝔤.coordO.emb_mem _), fun a b => 𝔤.coordO.int_single j (a, b)⟩, ?_⟩
    rwa [mform_oform, LinearEquiv.apply_symm_apply, cform_single, Rat.num_intCast]

theorem A_mem_EV (g : gen Ω) : flatV _ (M.A g) ∈ M.𝔤.EV := M.𝔤.mem_EV.2 (M.A_mem g)

/-- A set whose reductions modulo `p` do not span `O` lies in the zeros of a nonzero form. -/
theorem exists_form_of_not_span {p : ℕ} (hp : p.Prime) (hc : p.Coprime q₀) (S : Set (gen Ω))
    (hS : ¬ ∀ x ∈ M.𝔤.O, redM p x ∈ Submodule.span (ZMod p) ((fun g => red p (M.ρ g)) '' S)) :
    ∃ l : Fin M.𝔤.coordO.n → ℤ, (∃ j, ¬ (p : ℤ) ∣ l j) ∧
      ∀ g ∈ S, DvdS q₀ p (cform M.𝔤.coordO l (flatV _ (M.A g))) := by
  have : Fact p.Prime := ⟨hp⟩
  have hq₀ := M.valid.1
  set C := M.𝔤.coordO
  let W := Submodule.span (ZMod p) ((fun g => rco C hc (flatV _ (M.A g))) '' S)
  have hW : W < ⊤ := by
    refine lt_top_iff_ne_top.2 fun hW => hS fun x hx => ?_
    have hxV : flatV _ x ∈ M.𝔤.EV := M.𝔤.mem_EV.2 hx.1
    have h1 : remb C p (rco C hc (flatV _ x)) ∈ W.map (remb C p) :=
      Submodule.mem_map_of_mem (hW ▸ Submodule.mem_top)
    rw [remb_rco C hq₀ hc hxV fun ij => sint_of_den (hx.2 _ _), Submodule.map_span] at h1
    let un : (Fin M.𝔤.D × Fin M.𝔤.D → ZMod p) →ₗ[ZMod p] RMat p M.𝔤.D :=
      { toFun := fun y => Matrix.of fun i j => y (i, j)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have h2 := Submodule.mem_map_of_mem (f := un) h1
    rw [Submodule.map_span] at h2
    refine Submodule.span_mono ?_ h2
    rintro _ ⟨_, ⟨_, ⟨g, hg, rfl⟩, rfl⟩, rfl⟩
    refine ⟨g, hg, ?_⟩
    change _ = un (remb C p (rco C hc _))
    rw [remb_rco C hq₀ hc (A_mem_EV M g) fun ij => M.A_sint g _ _]
    rfl
  obtain ⟨f, hf, hWf⟩ := Submodule.exists_le_ker_of_lt_top W hW
  let l : Fin C.n → ℤ := fun j => (f (Pi.single j 1)).val
  have hl : ∀ v : Fin C.n → ZMod p, (fun j => (l j : ZMod p)) ⬝ᵥ v = f v := fun v => by
    conv_rhs => rw [pi_eq_sum_univ' v]
    simp only [map_sum, map_smul, smul_eq_mul, dotProduct, l, Int.cast_natCast,
      ZMod.natCast_zmod_val]
    exact sum_congr rfl fun j _ => mul_comm _ _
  refine ⟨l, ?_, fun g hg => ?_⟩
  · by_contra h
    push Not at h
    refine hf (LinearMap.ext fun v => ?_)
    rw [← hl]
    exact sum_eq_zero fun j _ => by
      simp only [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (h j), zero_mul]
  · rw [dv_sdot_iff C hq₀ (A_mem_EV M g) fun ij => M.A_sint g _ _, dv_sint_iff ⟨hp.pos, hc⟩,
      sintMod_sdot, hl]
    exact hWf (Submodule.subset_span ⟨g, hg, rfl⟩)

/-- Combining forms over a set of primes. -/
theorem exists_form_crt {n : ℕ} (J : Finset ℕ) (hJ : ∀ p ∈ J, p.Prime) (l : ℕ → Fin n → ℤ)
    (hl : ∀ p ∈ J, ∃ j, ¬ (p : ℤ) ∣ l p j) :
    ∃ z : Fin n → ℤ, Primitive (∏ p ∈ J, p) z ∧ ∀ p ∈ J, ∀ j, (p : ℤ) ∣ z j - l p j := by
  have hco : (J : Set ℕ).Pairwise fun p p' => p.Coprime p' := fun p hp p' hp' hne =>
    (Nat.coprime_primes (hJ p hp) (hJ p' hp')).2 hne
  choose z hz using fun j => exists_crt J id (fun p => l p j) (fun p hp => (hJ p hp).ne_zero) hco
  refine ⟨z, fun t ht htd => ?_, fun p hp j => hz j p hp⟩
  obtain ⟨p, hp, htp⟩ := (Nat.prime_iff.1 ht).exists_mem_finset_dvd htd
  obtain rfl := (Nat.prime_dvd_prime_iff_eq ht (hJ p hp)).1 htp
  obtain ⟨j, hj⟩ := hl t hp
  exact ⟨j, fun h => hj (by simpa using dvd_sub h (hz j t hp))⟩

end

end

end Expansion
