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

public import SuperApproximation.Extraction.System
public import SuperApproximation.Extraction.Cover

/-!
# Extraction and covering over a fixed system
-/

@[expose] public section

set_option linter.all false

namespace Shared

open Finset Matrix SuperApproximation
open Calculus (Dp)
open Calculus.Ad (PVec tp vp vec_eq_sum Ds Dv ds_smul_dp adq dp_adq ds_pow dv_pow_iff
  dp_pow_smul gP dp_gP exists_nat_dv evAt)
open AffModel
open scoped commutatorElement

set_option linter.unusedSectionVars false

noncomputable section
variable {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} {M : AffModel q₀ d Ω} {G : Alg M} {κ : ℕ}

/-- The ratio of `covD` to `k`. -/
def covZ (R : ℕ) : ℕ := 40 * R + 82

theorem covD_le {R κ k : ℕ} (h : κ ≤ k) : covD R κ k ≤ covZ R * k := by
  unfold covD fillD extT covZ; nlinarith

theorem le_covD (R κ k : ℕ) : 20 * k ≤ covD R κ k := by unfold covD fillD; omega

/-- The length bound of the core step. -/
def coreLen (G : Alg M) (T C N : ℕ) : ℕ := covLen G T C ((vcost 2000 1 + 1) * C) N

/-- The family equal to `x` at `r` and to `0` elsewhere. -/
def famAt {D r : ℕ} [Fact r.Prime] (x : PVec r D) : Fam D := fun p _ =>
  if e : r = p then (e ▸ x : PVec p D) else 0

theorem famAt_self {D r : ℕ} [Fact r.Prime] (x : PVec r D) : famAt x r = x := by
  simp [famAt]

theorem dv_famAt {D r : ℕ} [Fact r.Prime] {x : PVec r D} {a : ℕ → ℕ} (hx : Dv (a r) x) (p : ℕ)
    [Fact p.Prime] : Dv (a p) (famAt x p) := by
  by_cases e : r = p
  · subst e; rwa [famAt_self]
  · simp only [famAt, e, dite_false]; exact Dv.zero _

/-- Extending a family by zero. -/
def famOf {D : ℕ} {J : Finset ℕ} [∀ i : J, Fact (i : ℕ).Prime] (x : ∀ i : J, PVec i D) : Fam D := fun p _ =>
  if h : p ∈ J then x ⟨p, h⟩ else 0

theorem famOf_coe {D : ℕ} {J : Finset ℕ} [∀ i : J, Fact (i : ℕ).Prime] (x : ∀ i : J, PVec i D) (i : J) :
    famOf x i = x i := dite_eq_left i.2

theorem dv_famOf {D : ℕ} {J : Finset ℕ} [∀ i : J, Fact (i : ℕ).Prime] {x : ∀ i : J, PVec i D} {a : ℕ → ℕ}
    (hx : ∀ i : J, Dv (a i) (x i)) (p : ℕ) [Fact p.Prime] : Dv (a p) (famOf x p) := by
  by_cases h : p ∈ J
  · rw [famOf_coe x ⟨p, h⟩]; exact hx ⟨p, h⟩
  · unfold famOf; rw [dite_eq_right h]; exact Dv.zero _

namespace XSys
variable (X : XSys G κ)

/-- A section of the Levi factor at depth `l - κ`. -/
def Sec (Y : Set (gen Ω)) : Prop :=
  ∀ x : Fam M.𝔤.D, (∀ p ∈ X.J, ∀ [Fact p.Prime], Dv (X.l p - κ : ℕ) (x p)) →
    ∃ y ∈ Y, ∀ p ∈ X.J, ∀ [Fact p.Prime], M.Nr p (X.m p) y (x p)

/-- The board over a subset of the primes. -/
def board (J' : Finset ℕ) (hJ' : J' ⊆ X.J) : Board G κ J' where
  p i := i
  prime i := ⟨(X.hJ i (hJ' i.2)).1⟩
  L i := @X.L i ⟨(X.hJ i (hJ' i.2)).1⟩ (hJ' i.2)
  m i := X.m i

variable {X} {Y : Set (gen Ω)}

theorem Sec.open' (hS : X.Sec Y) (i : X.I) (x : PVec i M.𝔤.D) (hx : Dv (X.l i) x) :
    ∃ g ∈ X.H, Dv (X.m i) (M.xP i g - x) := by
  obtain ⟨r, hr⟩ := i
  have := (X.hJ.mem hr).1
  obtain ⟨y, -, h⟩ := hS (famAt x) fun p _ _ => (dv_famAt (a := X.l) hx p).mono (by omega)
  refine ⟨y, X.mem_md.2 fun p hp => ?_, ?_⟩
  · obtain ⟨_, hq⟩ := X.hJ.mem hp
    have := X.ar ⟨p, hp⟩
    simp only at this
    exact (h p hp).kh hq (dv_famAt hx p) (by omega) (by omega)
  · have := (h r hr).2
    rwa [famAt_self] at this

theorem Sec.covers (hS : X.Sec Y) : CoversIn X.H (M.kH (X.md X.m)) Y := fun g hg => by
  have hg' := X.mem_md.1 hg
  obtain ⟨y, hy, h⟩ := hS (fun p _ => M.xP p g) fun p hp _ => by
    have := X.ar ⟨p, hp⟩
    simp only at this
    exact (X.L p hp).dvx' (hg' p hp) (by omega) (by omega)
  refine ⟨y, hy, X.mem_md.2 fun p hp => ?_⟩
  obtain ⟨_, hq⟩ := X.hJ.mem hp
  have := X.ar ⟨p, hp⟩
  simp only at this
  exact KH_inv_mul hq (h p hp).1 (KH.mono (M := M) hq (hg' p hp) (by omega)) (dv_symm (h p hp).2)

theorem Sec.board (hS : X.Sec Y) {J' : Finset ℕ} (hJ' : J' ⊆ X.J) :
    (X.board J' hJ').Sec Y fun i => X.l i - κ := fun x hx => by
  have : ∀ i : J', Fact (i : ℕ).Prime := (X.board J' hJ').prime
  obtain ⟨y, hy, h⟩ := hS (famOf x) fun p _ _ => dv_famOf (a := fun p => X.l p - κ) hx p
  refine ⟨y, hy, fun i => ?_⟩
  have := h i (hJ' i.2)
  rw [famOf_coe x i] at this; exact this

open Classical in
/-- Extraction and covering over a fixed system. -/
theorem core {A : Set (gen Ω)} {C : ℕ} (hS : X.Sec (ball A C)) {B : Set (gen Ω)}
    (hB : ∀ g ∈ B, g ∈ X.H ∧ g ∈ ball A C) {θ : ℝ} (hθ : 0 < θ)
    (hsel : ∀ (U : Finset X.I) (f : X.I → Frm M), (∀ i ∈ U, M.PrimForm i (f i).1 (f i).2) →
      ∃ g ∈ B, X.badw U f g ≤ θ / 2)
    (T : ℕ) (hT : 16 * (20 * M.n * ∑ i, X.wt i) < T * θ) (N : ℕ)
    (hm : ∀ p ∈ X.J, covD G.R κ (X.k p) ≤ X.m p) (hN : ∀ p ∈ X.J, X.m p ≤ N * X.k p) :
    ∃ J' ⊆ X.J, ∑ p ∈ X.J \ J', (X.k p : ℝ) * Real.log p ≤ θ ∧
      CoversIn (M.kA (∏ p ∈ J', p ^ covD G.R κ (X.k p))) (M.kA (∏ p ∈ J', p ^ X.m p))
        (ball A (coreLen G T C N)) := by
  obtain ⟨t, ht, u, hu, hw⟩ := X.seeds hS.open' hS.covers hB hθ hsel T hT
  set J' := X.J.filter fun p => ∃ h : p ∈ X.J, X.Gen u ⟨p, h⟩
  have hJ' : J' ⊆ X.J := filter_subset _ _
  have hP : Primes q₀ J' := fun p hp => X.hJ p (hJ' hp)
  refine ⟨J', hJ', le_trans (le_of_eq ?_) hw, fun g hg => ?_⟩
  · have : X.J \ J' = (univ.filter fun i => ¬ X.Gen u i).map (Function.Embedding.subtype _) := by
      ext p
      simp only [J', mem_sdiff, mem_filter, mem_map, mem_univ, true_and,
        Function.Embedding.coe_subtype, Subtype.exists, exists_and_right, exists_eq_right]
      tauto
    rw [this, sum_map]; rfl
  obtain ⟨y, hy, h⟩ := Board.cover (B := X.board J' hJ') X.hκ (hS.board hJ') (fun i => X.k i)
    (fun i => (Nat.sub_le _ _).trans (X.hk i (hJ' i.2))) (fun i => X.hk' i (hJ' i.2))
    (fun i => hm i (hJ' i.2)) N (fun i => hN i (hJ' i.2)) u (fun j => (hu j).1)
    (fun j i => X.mem_md.1 (hu j).2 i (hJ' i.2))
    (fun i => (mem_filter.1 i.2).2.choose_spec) g
    fun i => (mem_prod_iff M.famA hP).1 hg i i.2
  refine ⟨y, ball_le (Nat.add_le_add_right (fillLen_mono ht) _) hy,
    (mem_prod_iff M.famA hP).2 fun p hp => h ⟨p, hp⟩⟩

end XSys

end

end Shared
