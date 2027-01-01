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

/-!
# Superlinear growth of orbit spans over a finite field

Abstract form of Lemma 20(c). An operator `B` acts on a vector space `V` over a finite
field, modulo a `B`-stable subspace `I`, with no periodic vectors outside `I`. If every
finite set of vectors of a `B`-stable subspace `W` is fixed by some operator commuting
with `B` that moves `W` modulo `I`, then `W` contains arbitrarily many vectors whose
`B`-orbits are jointly independent.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace AbelianLayer

open Module Submodule Finset

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- `∑ e < m, c e • B ^ e x`. -/
def comb (B : End F V) (x : V) (m : ℕ) (c : ℕ → F) : V := ∑ e ∈ range m, c e • (B ^ e) x

/-- The span of `x, B x, …, B ^ (m - 1) x`. -/
def cyc (B : End F V) (x : V) (m : ℕ) : Submodule F V :=
  span F ((fun e : ℕ => (B ^ e) x) '' (range m : Set ℕ))

theorem pow_succ_apply' (B : End F V) (e : ℕ) (x : V) : (B ^ (e + 1)) x = B ((B ^ e) x) := by
  rw [pow_succ']; rfl

theorem pow_add_apply' (B : End F V) (e f : ℕ) (x : V) : (B ^ (e + f)) x = (B ^ e) ((B ^ f) x) := by
  rw [pow_add]; rfl

theorem mem_cyc (B : End F V) (x : V) {e m : ℕ} (h : e < m) : (B ^ e) x ∈ cyc B x m :=
  subset_span ⟨e, by simpa using h, rfl⟩

theorem comb_mem_cyc (B : End F V) (x : V) (m : ℕ) (c : ℕ → F) : comb B x m c ∈ cyc B x m :=
  sum_mem fun _ he => smul_mem _ _ (mem_cyc B x (mem_range.1 he))

theorem cyc_le {B : End F V} {x : V} {m : ℕ} {Z : Submodule F V}
    (h : ∀ e < m, (B ^ e) x ∈ Z) : cyc B x m ≤ Z :=
  span_le.2 (by rintro _ ⟨e, he, rfl⟩; exact h e (by simpa using he))

theorem comb_eq_zero (B : End F V) (x : V) {m : ℕ} {c : ℕ → F} (h : ∀ e < m, c e = 0) :
    comb B x m c = 0 :=
  sum_eq_zero fun e he => by rw [h e (mem_range.1 he), zero_smul]

theorem map_comb {B D : End F V} (hD : ∀ x, D (B x) = B (D x)) (x : V) (m : ℕ) (c : ℕ → F) :
    D (comb B x m c) = comb B (D x) m c := by
  have hp : ∀ e, D ((B ^ e) x) = (B ^ e) (D x) := fun e => by
    induction e with
    | zero => rfl
    | succ e ih => rw [pow_succ_apply', pow_succ_apply', hD, ih]
  simp only [comb, map_sum, map_smul, hp]

theorem comb_sub (B : End F V) (x y : V) (m : ℕ) (c : ℕ → F) :
    comb B (x - y) m c = comb B x m c - comb B y m c := by
  simp only [comb, map_sub, smul_sub, sum_sub_distrib]

/-- `B` preserves `I`, is injective modulo `I` and has no periodic vectors modulo `I`
outside `I`. -/
structure Aperiodic (B : End F V) (I : Submodule F V) : Prop where
  stable : ∀ x ∈ I, B x ∈ I
  inj : ∀ x, B x ∈ I → x ∈ I
  per : ∀ x (i : ℕ), 1 ≤ i → (B ^ i) x - x ∈ I → x ∈ I

/-- The `B`-orbits of the vectors `y i` are jointly linearly independent modulo `I`. -/
def Indep (B : End F V) (I : Submodule F V) {ι : Type*} [Fintype ι] (y : ι → V) : Prop :=
  ∀ (m : ℕ) (c : ι → ℕ → F), (∑ i, comb B (y i) m (c i)) ∈ I → ∀ i, ∀ e < m, c i e = 0

namespace Aperiodic

variable {B : End F V} {I : Submodule F V}

theorem stable_pow (h : Aperiodic B I) (e : ℕ) {x : V} (hx : x ∈ I) : (B ^ e) x ∈ I := by
  induction e with
  | zero => exact hx
  | succ e ih => rw [pow_succ_apply']; exact h.stable _ ih

theorem inj_pow (h : Aperiodic B I) (e : ℕ) {x : V} (hx : (B ^ e) x ∈ I) : x ∈ I := by
  induction e with
  | zero => exact hx
  | succ e ih => rw [pow_succ_apply'] at hx; exact ih (h.inj _ hx)

theorem comb_mem (h : Aperiodic B I) {x : V} (hx : x ∈ I) (m : ℕ) (c : ℕ → F) :
    comb B x m c ∈ I :=
  sum_mem fun e _ => smul_mem _ _ (h.stable_pow e hx)

variable [Finite F]

/-- A vector whose orbit lies in a finite-dimensional space modulo `I` lies in `I`. -/
theorem mem_of_finite (h : Aperiodic B I) {z : V} {Z : Submodule F V} [FiniteDimensional F Z]
    (hz : ∀ e, (B ^ e) z ∈ Z ⊔ I) : z ∈ I := by
  have : Finite Z := Module.finite_of_finite F
  choose r hr i hi hri using fun e => mem_sup.1 (hz e)
  obtain ⟨e, f, hne, hef⟩ := Finite.exists_ne_map_eq_of_infinite fun e => (⟨r e, hr e⟩ : Z)
  have key : ∀ e f, e < f → r e = r f → z ∈ I := fun e f hlt heq => by
    refine h.per z (f - e) (by omega) (h.inj_pow e ?_)
    rw [map_sub, ← pow_add_apply', Nat.add_sub_cancel' hlt.le, ← hri, ← hri, heq,
      add_sub_add_left_eq_sub]
    exact I.sub_mem (hi f) (hi e)
  have hef' : r e = r f := congrArg Subtype.val hef
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact key e f hlt hef'
  · exact key f e hlt hef'.symm

/-- A recurrence places the whole orbit in a finite-dimensional space modulo `I`. -/
theorem mem_of_rec (h : Aperiodic B I) {z : V} {m : ℕ} (hm : (B ^ m) z ∈ cyc B z m ⊔ I) :
    z ∈ I := by
  have : FiniteDimensional F (cyc B z m) :=
    FiniteDimensional.span_of_finite F ((range m).finite_toSet.image _)
  have hmap : (cyc B z m ⊔ I).map B ≤ cyc B z m ⊔ I := by
    rw [map_le_iff_le_comap]
    refine sup_le (cyc_le fun e he => ?_) fun x hx => mem_sup_right (h.stable x hx)
    rw [mem_comap, ← pow_succ_apply']
    rcases Nat.lt_or_ge (e + 1) m with h1 | h1
    · exact mem_sup_left (mem_cyc B z h1)
    · rwa [show e + 1 = m by omega]
  refine h.mem_of_finite (Z := cyc B z m) fun e => ?_
  induction e with
  | zero =>
    rcases Nat.eq_zero_or_pos m with rfl | h0
    · exact hm
    · exact mem_sup_left (mem_cyc B z h0)
  | succ e ih => rw [pow_succ_apply']; exact hmap ⟨_, ih, rfl⟩

/-- **No torsion.** A vector satisfying a nontrivial linear recurrence modulo `I` lies in `I`. -/
theorem mem_of_comb (h : Aperiodic B I) {z : V} :
    ∀ (m : ℕ) (c : ℕ → F), comb B z m c ∈ I → (∃ e < m, c e ≠ 0) → z ∈ I
  | 0, _, _, ⟨_, he, _⟩ => absurd he (Nat.not_lt_zero _)
  | m + 1, c, hc, ⟨e, he, hce⟩ => by
    rw [comb, sum_range_succ] at hc
    by_cases hcm : c m = 0
    · rw [hcm, zero_smul, add_zero] at hc
      exact h.mem_of_comb m c hc ⟨e, by
        rcases Nat.lt_succ_iff_lt_or_eq.1 he with h1 | rfl
        · exact h1
        · exact absurd hcm hce, hce⟩
    · refine h.mem_of_rec (m := m) ?_
      have h1 : c m • (B ^ m) z ∈ cyc B z m ⊔ I := by
        have := (cyc B z m ⊔ I).sub_mem (mem_sup_right hc)
          (mem_sup_left (comb_mem_cyc B z m c))
        rwa [comb, add_sub_cancel_left] at this
      exact (Submodule.smul_mem_iff _ hcm).1 h1

/-- If an independent family cannot be extended by `x`, then every operator commuting with
`B` and fixing the family modulo `I` fixes `x` modulo `I`. -/
theorem sub_mem_of_not_indep (h : Aperiodic B I) {ι : Type*} [Fintype ι] {y : ι → V}
    (hy : Indep B I y) {x : V} (hx : ¬ Indep B I fun o : Option ι => o.elim x y)
    {D : End F V} (hD : ∀ x, D (B x) = B (D x)) (hDI : ∀ x ∈ I, D x ∈ I)
    (hDy : ∀ i, D (y i) - y i ∈ I) : D x - x ∈ I := by
  unfold Indep at hx
  push Not at hx
  obtain ⟨m, c, hc, o, e, he, hce⟩ := hx
  rw [Fintype.sum_option] at hc
  simp only [Option.elim] at hc
  have hne : ∃ e < m, c none e ≠ 0 := by
    by_contra hno
    push Not at hno
    rw [comb_eq_zero B x hno, zero_add] at hc
    cases o with
    | none => exact hce (hno e he)
    | some i => exact hce (hy m (fun i => c (some i)) hc i e he)
  refine h.mem_of_comb m (c none) ?_ hne
  have h1 := I.sub_mem (hDI _ hc) hc
  rw [map_add, map_sum, add_sub_add_comm, ← sum_sub_distrib] at h1
  simp only [map_comb hD, ← comb_sub] at h1
  exact (I.add_mem_iff_left (sum_mem fun i _ => h.comb_mem (hDy i) _ _)).1 h1

/-- **Unbounded rank.** -/
theorem exists_indep (h : Aperiodic B I) (W : Submodule F V)
    (kill : ∀ T : Finset V, (∀ t ∈ T, t ∈ W) → ∃ D : End F V, (∀ x, D (B x) = B (D x)) ∧
      (∀ x ∈ I, D x ∈ I) ∧ (∀ t ∈ T, D t - t ∈ I) ∧ ¬ ∀ x ∈ W, D x - x ∈ I) (s : ℕ) :
    ∃ y : Fin s → V, (∀ i, y i ∈ W) ∧ Indep B I y := by
  classical
  induction s with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun _ _ _ i => i.elim0⟩
  | succ s ih =>
    obtain ⟨y, hyW, hy⟩ := ih
    by_contra hno
    obtain ⟨D, hD, hDI, hDT, hDW⟩ := kill (univ.image y) fun t ht => by
      obtain ⟨i, -, rfl⟩ := mem_image.1 ht; exact hyW i
    refine hDW fun x hx => h.sub_mem_of_not_indep hy (fun hx' => hno ?_) hD hDI
      fun i => hDT _ (mem_image_of_mem _ (mem_univ i))
    refine ⟨fun i => ((finSuccEquiv s) i).elim x y, fun i => ?_, fun m c hc i => ?_⟩
    · exact (show ∀ o : Option (Fin s), o.elim x y ∈ W from fun o => o.casesOn hx hyW) _
    · have := hx' m (fun o => c ((finSuccEquiv s).symm o)) (by
        rw [← (finSuccEquiv s).sum_comp]; simpa using hc) ((finSuccEquiv s) i)
      simpa using this

end Aperiodic

/-- An independent family of `s` vectors whose first `m` translates lie in `Z` forces
`s * m ≤ dim Z`. -/
theorem Indep.le_finrank {B : End F V} {I : Submodule F V} {ι : Type*} [Fintype ι] {y : ι → V}
    (hy : Indep B I y) {Z : Submodule F V} [FiniteDimensional F Z] (m : ℕ)
    (hZ : ∀ i, ∀ e < m, (B ^ e) (y i) ∈ Z) : Fintype.card ι * m ≤ finrank F Z := by
  classical
  let v : ι × Fin m → Z := fun p => ⟨(B ^ (p.2 : ℕ)) (y p.1), hZ _ _ p.2.2⟩
  have hv : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg p
    let c : ι → ℕ → F := fun i e => if he : e < m then g (i, ⟨e, he⟩) else 0
    have hsum : (∑ i, comb B (y i) m (c i)) = 0 := by
      have := congrArg Subtype.val hg
      simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero, v,
        Fintype.sum_prod_type] at this
      rw [← this]
      refine sum_congr rfl fun i _ => ?_
      rw [comb, ← Fin.sum_univ_eq_sum_range (fun e => c i e • (B ^ e) (y i))]
      exact sum_congr rfl fun e _ => by simp [c]
    have := hy m c (hsum ▸ I.zero_mem) p.1 p.2 p.2.2
    simpa [c] using this
  simpa using hv.fintype_card_le_finrank

/-- **Superlinear growth.** -/
theorem Aperiodic.growth [Finite F] {B : End F V} {I : Submodule F V} (h : Aperiodic B I)
    (Z : ℕ → Submodule F V) [∀ n, FiniteDimensional F (Z n)] (hmono : Monotone Z)
    (hstep : ∀ n, ∀ x ∈ Z n, B x ∈ Z (n + 1)) (W : Submodule F V) (hW : ∀ x ∈ W, ∃ n, x ∈ Z n)
    (kill : ∀ T : Finset V, (∀ t ∈ T, t ∈ W) → ∃ D : End F V, (∀ x, D (B x) = B (D x)) ∧
      (∀ x ∈ I, D x ∈ I) ∧ (∀ t ∈ T, D t - t ∈ I) ∧ ¬ ∀ x ∈ W, D x - x ∈ I) (s : ℕ) :
    ∃ n₀, ∀ n, n₀ ≤ n → s * (n + 1) ≤ finrank F (Z n) := by
  classical
  obtain ⟨y, hyW, hy⟩ := h.exists_indep W kill (2 * s)
  choose k hk using fun i => hW _ (hyW i)
  let n₀ := univ.sup k
  have h0 : ∀ i, y i ∈ Z n₀ := fun i => hmono (le_sup (f := k) (mem_univ i)) (hk i)
  have hpow : ∀ i e, (B ^ e) (y i) ∈ Z (n₀ + e) := fun i e => by
    induction e with
    | zero => exact h0 i
    | succ e ih => rw [pow_succ_apply']; exact hstep _ _ ih
  refine ⟨2 * n₀ + 1, fun n hn => ?_⟩
  have := hy.le_finrank (Z := Z n) (n - n₀ + 1) fun i e he => hmono (by omega) (hpow i e)
  rw [Fintype.card_fin] at this
  refine le_trans ?_ this
  rw [mul_comm 2 s, mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

end AbelianLayer
