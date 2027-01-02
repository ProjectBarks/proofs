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

public import ThinPart.GapTheory.QMod
public import ThinPart.Shared.Split

@[expose] public section

set_option linter.all false

/-!
# A short frame from a spanning family and the bounds on the gauge
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.openClassical false

namespace GapTheory

open Matrix Finset ThinPart OrbitGeom Shared Real
open LieArith (repLat mem_repLat intLat_repLat cju)
open GapTheory.QF GapTheory.QF.Algebra
open scoped Classical

noncomputable section

/-! ### Finding an anisotropic vector -/

section Aniso

variable {F : Type} [Field F] [CharZero F] {V W : Type} [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W]

/-- A symmetric bilinear form not vanishing on the image of a linear map is anisotropic at
the sum of the images of two members of a spanning set. -/
theorem exists_aniso {S : Set V} (hS : Submodule.span F S = ⊤) (L : V →ₗ[F] W)
    (β : W →ₗ[F] W →ₗ[F] F) (hβ : ∀ x y, β x y = β y x) {v w : V} (hvw : β (L v) (L w) ≠ 0) :
    ∃ s ∈ insert 0 S, ∃ t ∈ insert 0 S, β (L (s + t)) (L (s + t)) ≠ 0 := by
  by_contra hne
  push Not at hne
  have h0 : ∀ s ∈ S, β (L s) (L s) = 0 := fun s hs => by
    simpa using hne s (Or.inr hs) 0 (Or.inl rfl)
  have h1 : ∀ s ∈ S, ∀ t ∈ S, β (L s) (L t) = 0 := fun s hs t ht => by
    have := hne s (Or.inr hs) t (Or.inr ht)
    simp only [map_add, LinearMap.add_apply, h0 s hs, h0 t ht, hβ (L t) (L s)] at this
    linear_combination this / 2
  have h2 : ∀ s ∈ S, ∀ t, β (L s) (L t) = 0 := fun s hs t =>
    LinearMap.eqOn_span' (f := β (L s) ∘ₗ L) (g := 0) (fun t ht => h1 s hs t ht)
      (hS ▸ Submodule.mem_top)
  exact hvw (LinearMap.eqOn_span' (f := β.flip (L w) ∘ₗ L) (g := 0) (fun s hs => h2 s hs w)
    (hS ▸ Submodule.mem_top))

variable {D : ℕ} {c : Bracket D F}

variable (c) in
/-- `xi` as a linear map. -/
def xiL : Mat D F →ₗ[F] Vec D F where
  toFun := xi c
  map_add' := xi_add
  map_smul' := xi_smul

theorem Tri.exists_pair (h : Tri c) (h0 : 0 < D) {S : Set (Mat D F)}
    (hS : Submodule.span F S = ⊤) :
    ∃ s₁ ∈ insert 0 S, ∃ s₂ ∈ insert 0 S, ∃ t₁ ∈ insert 0 S, ∃ t₂ ∈ insert 0 S,
      killing c (xi c (s₁ + s₂)) (xi c (s₁ + s₂)) ≠ 0 ∧
      killing c (br c (xi c (s₁ + s₂)) (xi c (t₁ + t₂)))
        (br c (xi c (s₁ + s₂)) (xi c (t₁ + t₂))) ≠ 0 := by
  have hne : ∀ v : Vec D F, v ≠ 0 → ∃ w, killing c v w ≠ 0 := fun v hv => by
    by_contra hn; push Not at hn; exact hv (eq_zero_of_killing h.ss hn)
  obtain ⟨w, hw⟩ := hne _ (eb_ne_zero (⟨0, h0⟩ : Fin D))
  obtain ⟨s₁, hs₁, s₂, hs₂, hx⟩ := exists_aniso hS (xiL c) (killL c) (killing_comm c)
    (v := ad c (eb ⟨0, h0⟩)) (w := ad c w) (by simpa [xiL, h.xi_ad] using hw)
  set x := xi c (s₁ + s₂) with hxdef
  obtain ⟨v, w, hvw⟩ : ∃ v w, killing c (br c x v) (br c x w) ≠ 0 := by
    by_contra hn; push Not at hn
    have h4 : ∀ v, killing c x x • v = killing c x v • x := fun v => by
      rw [← sub_eq_zero]
      refine eq_zero_of_killing h.ss fun u => ?_
      have := hn v u
      rw [h.kil_br_br] at this
      rw [kil_sub_l, kil_smul_l, kil_smul_l]
      rw [killing_comm c v x] at this; linear_combination -2 * this
    have h5 : ad c (eb ⟨0, h0⟩) = 0 := ext_of_mulVec_single fun i => by
      rw [ad_mulVec, zero_mulVec]
      have := congrArg₂ (br c) (h4 (eb ⟨0, h0⟩)) (h4 (eb i))
      simp only [br_smul_left, br_smul_right, h.ss.alt, smul_zero, smul_smul,
        smul_eq_zero] at this
      exact this.resolve_left (mul_ne_zero hx hx)
    exact hw (by simp [killing, h5])
  let β : Vec D F →ₗ[F] Vec D F →ₗ[F] F := (killL c).compl₁₂ (brL c x) (brL c x)
  obtain ⟨t₁, ht₁, t₂, ht₂, hy⟩ := exists_aniso hS (xiL c) β (fun u v => killing_comm c _ _)
    (v := ad c v) (w := ad c w) (by simpa [xiL, h.xi_ad, β] using hvw)
  exact ⟨s₁, hs₁, s₂, hs₂, t₁, ht₁, t₂, ht₂, hx, by simpa [xiL, β] using hy⟩

end Aniso

/-! ### Signed sums of group elements -/

variable {A : Amb} {P : Arith A}

/-- Evaluation of a signed list. -/
def evW (r : Rat P) (l : List (ℤ × P.Γ)) : Mat P.D P.k :=
  (l.map fun p => (p.1 : P.k) • r.σ p.2).sum

/-- The total weight of a signed list. -/
def wtW (l : List (ℤ × P.Γ)) : ℝ := (l.map fun p => |(p.1 : ℝ)|).sum

/-- `Z` is an integral combination of total weight at most `m` of elements moving `x` by at
most `L`. -/
def SmW (r : Rat P) (x : A.G) (L m : ℝ) (Z : Mat P.D P.k) : Prop :=
  ∃ l : List (ℤ × P.Γ), wtW l ≤ m ∧ (∀ p ∈ l, displ (p.2 : A.G) x ≤ L) ∧ evW r l = Z

theorem displ_inv (g x : A.G) : displ g⁻¹ x = displ g x := by
  change A.dst x (g⁻¹ * x) = A.dst x (g * x)
  rw [← dst_left g, mul_inv_cancel_left, dst_symm]

theorem displ_one (x : A.G) : displ 1 x = 0 := by
  simp [displ, (opLen A.c).len_one]

variable {r : Rat P} {x : A.G}

theorem wtW_nonneg (l : List (ℤ × P.Γ)) : 0 ≤ wtW l :=
  List.sum_nonneg fun _ h => by obtain ⟨p, -, rfl⟩ := List.mem_map.1 h; exact abs_nonneg _

theorem evW_append (l l' : List (ℤ × P.Γ)) : evW r (l ++ l') = evW r l + evW r l' := by
  simp [evW]

theorem wtW_append (l l' : List (ℤ × P.Γ)) : wtW (l ++ l') = wtW l + wtW l' := by simp [wtW]

theorem SmW.of (γ : P.Γ) {L : ℝ} (h : displ (γ : A.G) x ≤ L) : SmW r x L 1 (r.σ γ) :=
  ⟨[(1, γ)], by simp [wtW], by simpa using h, by simp [evW]⟩

theorem SmW.mono {L L' m m' : ℝ} {Z : Mat P.D P.k} (h : SmW r x L m Z) (hL : L ≤ L')
    (hm : m ≤ m') : SmW r x L' m' Z :=
  let ⟨l, h1, h2, h3⟩ := h; ⟨l, h1.trans hm, fun p hp => (h2 p hp).trans hL, h3⟩

theorem SmW.add {L m m' : ℝ} {Z Z' : Mat P.D P.k} (h : SmW r x L m Z) (h' : SmW r x L m' Z') :
    SmW r x L (m + m') (Z + Z') :=
  let ⟨l, h1, h2, h3⟩ := h; let ⟨l', h1', h2', h3'⟩ := h'
  ⟨l ++ l', by rw [wtW_append]; linarith, fun p hp => (List.mem_append.1 hp).elim (h2 p) (h2' p),
    by rw [evW_append, h3, h3']⟩

theorem smulW (n : ℤ) (l : List (ℤ × P.Γ)) :
    wtW (l.map fun p => (n * p.1, p.2)) = |(n : ℝ)| * wtW l ∧
      evW r (l.map fun p => (n * p.1, p.2)) = (n : P.k) • evW r l := by
  induction l with
  | nil => simp [wtW, evW]
  | cons p l ih =>
    simp only [wtW, evW, List.map_cons, List.sum_cons] at *
    rw [ih.1, ih.2]; push_cast
    exact ⟨by rw [abs_mul]; ring, by rw [smul_add, mul_smul]⟩

theorem SmW.smul {L m : ℝ} {Z : Mat P.D P.k} (h : SmW r x L m Z) (n : ℤ) :
    SmW r x L (|(n : ℝ)| * m) ((n : P.k) • Z) := by
  obtain ⟨l, h1, h2, rfl⟩ := h
  refine ⟨l.map fun p => (n * p.1, p.2), ?_, ?_, (smulW n l).2⟩
  · rw [(smulW (r := r) n l).1]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  · intro p hp; obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp; exact h2 q hq

theorem SmW.neg {L m : ℝ} {Z : Mat P.D P.k} (h : SmW r x L m Z) : SmW r x L m (-Z) := by
  simpa using h.smul (-1)

theorem SmW.sub {L m m' : ℝ} {Z Z' : Mat P.D P.k} (h : SmW r x L m Z) (h' : SmW r x L m' Z') :
    SmW r x L (m + m') (Z - Z') := by
  rw [sub_eq_add_neg]; exact h.add h'.neg

theorem SmW.mul {L L' m m' : ℝ} {Z Z' : Mat P.D P.k} (h : SmW r x L m Z)
    (h' : SmW r x L' m' Z') : SmW r x (L + L') (m * m') (Z * Z') := by
  obtain ⟨l, h1, h2, rfl⟩ := h
  obtain ⟨l', h1', h2', rfl⟩ := h'
  have key : ∀ l : List (ℤ × P.Γ), (∀ p ∈ l, displ (p.2 : A.G) x ≤ L) →
      ∃ o : List (ℤ × P.Γ), wtW o = wtW l * wtW l' ∧ (∀ p ∈ o, displ (p.2 : A.G) x ≤ L + L') ∧
        evW r o = evW r l * evW r l' := by
    intro l hl
    induction l with
    | nil => exact ⟨[], by simp [wtW], by simp, by simp [evW]⟩
    | cons p l ih =>
      obtain ⟨o, o1, o2, o3⟩ := ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
      have one : ∀ l' : List (ℤ × P.Γ),
          wtW (l'.map fun q => (p.1 * q.1, p.2 * q.2)) = |(p.1 : ℝ)| * wtW l' ∧
          evW r (l'.map fun q => (p.1 * q.1, p.2 * q.2)) =
            ((p.1 : P.k) • r.σ p.2) * evW r l' := fun l' => by
        induction l' with
        | nil => simp [wtW, evW]
        | cons q l' ih =>
          simp only [wtW, evW, List.map_cons, List.sum_cons] at *
          rw [ih.1, ih.2]; push_cast
          refine ⟨by rw [abs_mul]; ring, ?_⟩
          rw [mul_add, smul_mul_smul_comm, map_mul]
      refine ⟨(l'.map fun q => (p.1 * q.1, p.2 * q.2)) ++ o, ?_, ?_, ?_⟩
      · rw [wtW_append, (one l').1, o1]; simp only [wtW, List.map_cons, List.sum_cons]; ring
      · intro q hq
        rcases List.mem_append.1 hq with hq | hq
        · obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
          exact displ_mul2 (hl p List.mem_cons_self) (h2' q' hq')
        · exact o2 q hq
      · rw [evW_append, (one l').2, o3]; simp only [evW, List.map_cons, List.sum_cons, add_mul]
  obtain ⟨o, o1, o2, o3⟩ := key l h2
  exact ⟨o, o1 ▸ mul_le_mul h1 h1' (wtW_nonneg _) ((wtW_nonneg _).trans h1), o2, o3⟩

theorem SmW.mem {L m : ℝ} {Z : Mat P.D P.k} (h : SmW r x L m Z) : Z ∈ repLat r.σ := by
  obtain ⟨l, -, -, rfl⟩ := h
  induction l with
  | nil => exact zero_mem _
  | cons p l ih =>
    simp only [evW, List.map_cons, List.sum_cons] at *
    refine add_mem ?_ ih
    rw [Int.cast_smul_eq_zsmul]; exact zsmul_mem (mem_repLat _ _) _

theorem int_tr {Z : Mat P.D P.k} (h : Z ∈ repLat r.σ) : IsIntegral ℤ Z.trace := by
  have := intLat_repLat r.σ r.integral Z h 1 (map_one r.σ ▸ mem_repLat r.σ 1)
  rwa [mul_one] at this

theorem SmW.tr_le (Q : Compl P.pr) {L m : ℝ} {Z : Mat P.D P.k} (h : SmW r x L m Z)
    {M : Mat P.D P.k} {g : A.G} (hM : P.Realizes M g) {S : ℝ} (hS : displ g x ≤ S)
    (σ : P.k →+* ℂ) : ‖σ (M * Z).trace‖ ≤ m * exp (trProf P.pr (S + L) σ) := by
  obtain ⟨l, h1, h2, rfl⟩ := h
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 (exp_pos _).le)
  clear h1
  induction l with
  | nil => simp [evW, wtW]
  | cons p l ih =>
    simp only [evW, wtW, List.map_cons, List.sum_cons] at *
    rw [mul_add, trace_add, map_add, mul_smul_comm, trace_smul, smul_eq_mul, map_mul, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ (ih fun q hq =>
      h2 q (List.mem_cons_of_mem _ hq)))
    rw [norm_mul, map_intCast, Complex.norm_intCast]
    exact mul_le_mul_of_nonneg_left (Q.tr_le A.adm.1 (preserves_mul hM.1 (r.aut p.2))
      (by rw [map_mul, hM.2, r.real_eq, mat_mul])
      ((displ_mul_le _ _ _).trans (add_le_add hS (h2 p List.mem_cons_self))) σ) (abs_nonneg _)

end

end GapTheory
