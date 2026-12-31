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

public import Fried.Geometry

/-! Lifts and winding numbers of loops in `ℝ/ℤ`, and loops built from periodic paths. -/

@[expose] public section


set_option linter.unusedSectionVars false

namespace Fried.Growth

open Set Filter Topology

noncomputable section

/-- `ℓ` lifts the loop `γ` and advances by `n` per period. -/
structure IsLift (γ : Loop UnitAddCircle) (ℓ : ℝ → ℝ) (n : ℤ) : Prop where
  cont : Continuous ℓ
  coe : ∀ t : ℝ, (ℓ t : UnitAddCircle) = γ t
  add : ∀ t, ℓ (t + 1) = ℓ t + n

lemma coe_eq_coe {x y : ℝ} : (x : UnitAddCircle) = y ↔ ∃ k : ℤ, x = y + k := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩; exact ⟨k, by simp at hk; linarith⟩
  · rintro ⟨k, rfl⟩; exact ⟨k, by simp⟩

@[simp] lemma coe_int (k : ℤ) : ((k : ℝ) : UnitAddCircle) = 0 :=
  (AddCircle.coe_eq_zero_iff _).2 ⟨k, by simp⟩

@[simp] lemma coe_one' : ((1 : ℝ) : UnitAddCircle) = 0 := AddCircle.coe_period 1

lemma coe_nat (k : ℕ) : ((k : ℝ) : UnitAddCircle) = 0 := by exact_mod_cast coe_int k

/-- A continuous integer-valued function on a preconnected space is constant. -/
lemma int_const {X : Type} [TopologicalSpace X] {f : X → ℝ} {s : Set X} (hs : IsPreconnected s)
    (hf : ContinuousOn f s) (hi : ∀ x ∈ s, (f x : UnitAddCircle) = 0) {x y : X} (hx : x ∈ s)
    (hy : y ∈ s) : f x = f y :=
  (AddCircle.isCoveringMap_coe (1 : ℝ)).constOn_of_comp hs hf
    (fun a ha b hb => by simp [hi a ha, hi b hb]) hx hy

lemma exists_lift_real (f : C(ℝ, UnitAddCircle)) :
    ∃ ℓ : ℝ → ℝ, Continuous ℓ ∧ ∀ t, (ℓ t : UnitAddCircle) = f t := by
  obtain ⟨e, he⟩ := QuotientAddGroup.mk_surjective (f 0)
  obtain ⟨F, ⟨-, hF⟩, -⟩ :=
    (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts f 0 e he
  exact ⟨F, F.continuous, fun t => congrFun hF t⟩

/-- The loop as a periodic path. -/
def per {X : Type} [TopologicalSpace X] (c : Loop X) : C(ℝ, X) :=
  ⟨fun t => c t, c.continuous.comp (AddCircle.continuous_mk' 1)⟩

@[simp] lemma per_apply {X : Type} [TopologicalSpace X] (c : Loop X) (t : ℝ) : per c t = c t := rfl

lemma exists_isLift (γ : Loop UnitAddCircle) : ∃ ℓ n, IsLift γ ℓ n := by
  obtain ⟨ℓ, hc, hℓ⟩ := exists_lift_real (per γ)
  simp only [per_apply] at hℓ
  obtain ⟨n, hn⟩ := coe_eq_coe.1 (show (ℓ (0 + 1) : UnitAddCircle) = ℓ 0 by simp [hℓ])
  refine ⟨ℓ, n, hc, hℓ, fun t => ?_⟩
  have := int_const (f := fun t => ℓ (t + 1) - ℓ t) isPreconnected_univ (by fun_prop)
    (fun t _ => by simp [hℓ]) (mem_univ t) (mem_univ 0)
  linarith

/-- The winding number. -/
def wind (γ : Loop UnitAddCircle) : ℤ := (exists_isLift γ).choose_spec.choose

/-- A chosen lift. -/
def lift (γ : Loop UnitAddCircle) : ℝ → ℝ := (exists_isLift γ).choose

lemma isLift_lift (γ : Loop UnitAddCircle) : IsLift γ (lift γ) (wind γ) :=
  (exists_isLift γ).choose_spec.choose_spec

lemma IsLift.sub_const {γ : Loop UnitAddCircle} {ℓ ℓ' : ℝ → ℝ} {n n' : ℤ} (h : IsLift γ ℓ n)
    (h' : IsLift γ ℓ' n') (t : ℝ) : ℓ t - ℓ' t = ℓ 0 - ℓ' 0 := by
  have := h.cont; have := h'.cont
  exact int_const (f := fun t => ℓ t - ℓ' t) isPreconnected_univ (by fun_prop)
    (fun t _ => by simp [h.coe, h'.coe]) (mem_univ t) (mem_univ 0)

lemma IsLift.wind_eq {γ : Loop UnitAddCircle} {ℓ : ℝ → ℝ} {n : ℤ} (h : IsLift γ ℓ n) :
    wind γ = n := by
  have h' := isLift_lift γ
  have e := h.sub_const h' (0 + 1)
  rw [h.add, h'.add] at e
  exact_mod_cast (show (wind γ : ℝ) = n by linarith)

lemma IsLift.shift {γ : Loop UnitAddCircle} {ℓ : ℝ → ℝ} {n : ℤ} (h : IsLift γ ℓ n) (k : ℤ)
    (t : ℝ) : ℓ (t + k) = ℓ t + k * n := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    push_cast at ih ⊢
    rw [← add_assoc, h.add, ih]; ring
  | pred k ih =>
    have := h.add (t + ((-(k : ℤ) - 1 : ℤ) : ℝ))
    push_cast at ih this ⊢
    rw [show t + (-(k : ℝ) - 1) + 1 = t + -(k : ℝ) by ring, ih] at this
    linarith

lemma exists_lift_of {A : Type} [TopologicalSpace A] [SimplyConnectedSpace A]
    [LocallyPathConnectedSpace A] (f : C(A, UnitAddCircle)) (a : A) :
    ∃ ℓ : A → ℝ, Continuous ℓ ∧ ∀ t, (ℓ t : UnitAddCircle) = f t := by
  obtain ⟨e, he⟩ := QuotientAddGroup.mk_surjective (f a)
  obtain ⟨F, ⟨-, hF⟩, -⟩ :=
    (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts f a e he
  exact ⟨F, F.continuous, fun t => congrFun hF t⟩

lemma wind_of_homotopic {γ γ' : Loop UnitAddCircle} (H : γ.Homotopic γ') : wind γ = wind γ' := by
  obtain ⟨H⟩ := H
  let G : C(ℝ × ℝ, UnitAddCircle) :=
    ⟨fun p => H (projIcc 0 1 zero_le_one p.1, p.2), by fun_prop⟩
  obtain ⟨L, hLc, hL⟩ := exists_lift_of G 0
  have hG : ∀ r t, G (r, t + 1) = G (r, t) := fun r t => by simp [G]
  have hi : ∀ p : ℝ × ℝ, ((L (p.1, p.2 + 1) - L p : ℝ) : UnitAddCircle) = 0 := fun p => by
    rw [AddCircle.coe_sub, hL, hL, hG, sub_self]
  obtain ⟨n, hn⟩ := coe_eq_coe.1 (show (L (0, 0 + 1) : UnitAddCircle) = L (0, 0) by
    rw [hL, hL, hG])
  have hd : ∀ r t, L (r, t + 1) = L (r, t) + n := fun r t => by
    have := int_const (f := fun p : ℝ × ℝ => L (p.1, p.2 + 1) - L p) isPreconnected_univ
      (Continuous.continuousOn (by fun_prop)) (fun p _ => hi p) (mem_univ (r, t)) (mem_univ (0, 0))
    simp only at this
    linarith
  have k : ∀ (r : ℝ) (δ : Loop UnitAddCircle), (∀ t : ℝ, G (r, t) = δ t) → wind δ = n :=
    fun r δ hδ => IsLift.wind_eq (ℓ := fun t => L (r, t))
      ⟨by fun_prop, fun t => (hL _).trans (hδ t), hd r⟩
  rw [k 0 γ fun t => by simp [G], k 1 γ' fun t => by simp [G]]

/-- Winding number of a loop under a circle-valued map. -/
def W {X : Type} [TopologicalSpace X] (φ : C(X, UnitAddCircle)) (c : Loop X) : ℤ := wind (φ.comp c)

lemma W_congr {X : Type} [TopologicalSpace X] (φ : C(X, UnitAddCircle)) {c d : Loop X}
    (h : c.Homotopic d) : W φ c = W φ d :=
  wind_of_homotopic ((ContinuousMap.Homotopic.refl φ).comp h)

lemma W_eq_zero_of_null {X : Type} [TopologicalSpace X] (φ : C(X, UnitAddCircle)) {c : Loop X}
    (h : c.Nullhomotopic) : W φ c = 0 := by
  obtain ⟨x, hx⟩ := h
  rw [W_congr φ hx]
  obtain ⟨e, he⟩ := QuotientAddGroup.mk_surjective (φ x)
  exact IsLift.wind_eq (ℓ := fun _ => e) ⟨continuous_const, fun _ => he, fun _ => by simp⟩

/-! ### Loops from periodic paths -/

lemma coe_fract (t : ℝ) : ((Int.fract t : ℝ) : UnitAddCircle) = t :=
  coe_eq_coe.2 ⟨-⌊t⌋, by rw [Int.fract]; push_cast; ring⟩

/-- The loop defined by a continuous `1`-periodic path. -/
def mkLoop {X : Type} [TopologicalSpace X] (f : ℝ → X) (hf : Continuous f)
    (hp : Function.Periodic f 1) : Loop X :=
  ⟨AddCircle.liftIco 1 0 f, AddCircle.liftIco_zero_continuous (by simpa using (hp 0).symm)
    hf.continuousOn⟩

lemma mkLoop_apply {X : Type} [TopologicalSpace X] (f : ℝ → X) (hf : Continuous f)
    (hp : Function.Periodic f 1) (t : ℝ) : mkLoop f hf hp t = f t := by
  change AddCircle.liftIco 1 0 f t = f t
  rw [← coe_fract t, AddCircle.liftIco_zero_coe_apply ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩]
  simpa using hp.sub_int_mul_eq (x := t) ⌊t⌋

lemma loop_ext {X : Type} [TopologicalSpace X] {c d : Loop X} (h : ∀ t : ℝ, c t = d t) : c = d := by
  ext x
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  exact h t

/-- A homotopy of loops from a homotopy of periodic paths. -/
lemma homotopic_of_per {X : Type} [TopologicalSpace X] {c d : Loop X} (F : ℝ → ℝ → X)
    (hF : Continuous fun p : unitInterval × ℝ => F p.1 p.2)
    (hp : ∀ r ∈ Icc (0 : ℝ) 1, Function.Periodic (F r) 1)
    (h0 : ∀ t : ℝ, F 0 t = c t) (h1 : ∀ t : ℝ, F 1 t = d t) : c.Homotopic d := by
  have hq : IsQuotientMap (Prod.map (id : unitInterval → unitInterval)
      ((↑) : ℝ → UnitAddCircle)) :=
    (IsOpenMap.id.prodMap QuotientAddGroup.isOpenMap_coe).isQuotientMap
      (by fun_prop) (Function.Surjective.prodMap Function.surjective_id
        QuotientAddGroup.mk_surjective)
  let G : unitInterval × UnitAddCircle → X := fun p =>
    AddCircle.liftIco 1 0 (F p.1) p.2
  have hG : ∀ (r : unitInterval) (t : ℝ), G (r, t) = F r t := fun r t => by
    simp only [G]
    rw [← coe_fract t, AddCircle.liftIco_zero_coe_apply ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩]
    simpa using (hp r r.2).sub_int_mul_eq (x := t) ⌊t⌋
  refine ⟨⟨⟨G, hq.continuous_iff.2 ?_⟩, fun x => ?_, fun x => ?_⟩⟩
  · convert hF using 1; ext ⟨r, t⟩; exact hG r t
  · obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact (hG 0 t).trans (h0 t)
  · obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact (hG 1 t).trans (h1 t)

end
end Fried.Growth
