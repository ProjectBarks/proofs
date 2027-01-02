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

public import HomologyGrowth.CheapRebuilding.Base

@[expose] public section

/-!
# Homotopy domination of a complex below a given degree

`Dom deg d k R M` says that the identity of the complex `(deg, d)` factors, up to homotopy and
on chains of degree `< k`, through a based free abelian group of rank at most `R`, all maps
involved having norm at most `M`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.openClassical false

namespace CheapRebuilding

noncomputable section
open Classical Finsupp

variable {B C D S : Type}

/-- Chains of degree `< k`. -/
abbrev Low (deg : B → ℕ) (k : ℕ) (c : Ch B) : Prop := Supp (fun b => deg b < k) c

/-- A differential on a graded based group. -/
structure IsCx (deg : B → ℕ) (d : Mp B B) : Prop where
  sh : Sh deg deg 0 1 d
  sq : ∀ c, d (d c) = 0

theorem Low.mono {deg : B → ℕ} {k l : ℕ} {c : Ch B} (hc : Low deg k c) (h : k ≤ l) : Low deg l c :=
  Supp.mono hc fun _ hb => lt_of_lt_of_le hb h

theorem low_zero {deg : B → ℕ} {c : Ch B} (hc : Low deg 0 c) : c = 0 :=
  Supp.eq_zero hc fun _ h => Nat.not_lt_zero _ h

theorem low_bs {deg : B → ℕ} {k : ℕ} {b : B} (h : deg b < k) : Low deg k (bs b) :=
  Supp.single (p := fun b => deg b < k) h 1

/-- `f` maps degree `i` into degrees `j` with `j + t ≤ i + s`. -/
def Filt (deg : B → ℕ) (deg' : C → ℕ) (s t : ℕ) (f : Mp B C) : Prop :=
  Gr deg deg' (fun i j => j + t ≤ i + s) f

theorem Sh.filt {deg : B → ℕ} {deg' : C → ℕ} {s t : ℕ} {f : Mp B C} (hf : Sh deg deg' s t f) :
    Filt deg deg' s t f := fun b => (hf b).mono fun _ h => h.le

theorem Filt.low {deg : B → ℕ} {deg' : C → ℕ} {s t k l : ℕ} {f : Mp B C}
    (hf : Filt deg deg' s t f) {c : Ch B} (hc : Low deg k c) (hkl : ∀ i < k, i + s < l + t) :
    Low deg' l (f c) :=
  Gr.supp hf (p := (· < k)) (q := (· < l)) hc fun i _ h1 h2 => by have := hkl i h1; omega

theorem Filt.comp {deg : B → ℕ} {deg' : C → ℕ} {deg'' : D → ℕ} {s t s' t' : ℕ} {f : Mp B C}
    {g : Mp C D} (hg : Filt deg' deg'' s' t' g) (hf : Filt deg deg' s t f) :
    Filt deg deg'' (s + s') (t + t') (g ∘ₗ f) := fun b =>
  (hf b).map g fun c hc => (hg c).mono fun _ h => by omega

theorem Filt.mono {deg : B → ℕ} {deg' : C → ℕ} {s t s' t' : ℕ} {f : Mp B C}
    (hf : Filt deg deg' s t f) (h : s + t' ≤ s' + t) : Filt deg deg' s' t' f :=
  fun b => (hf b).mono fun _ h' => by omega

theorem Filt.add {deg : B → ℕ} {deg' : C → ℕ} {s t : ℕ} {f g : Mp B C}
    (hf : Filt deg deg' s t f) (hg : Filt deg deg' s t g) : Filt deg deg' s t (f + g) :=
  fun b => (hf b).add (hg b)

theorem Filt.zero {deg : B → ℕ} {deg' : C → ℕ} {s t : ℕ} : Filt deg deg' s t (0 : Mp B C) :=
  fun _ => Supp.zero

theorem IsCx.low {deg : B → ℕ} {d : Mp B B} (h : IsCx deg d) {k : ℕ} {c : Ch B}
    (hc : Low deg k c) : Low deg k (d c) := h.sh.filt.low hc fun _ _ => by omega

/-- Data dominating `(deg, d)` below degree `k`. -/
structure DomD (deg : B → ℕ) (d : Mp B B) (k : ℕ) (E : Type) where
  dE : Mp E E
  u : Mp B E
  v : Mp E B
  h : Mp B B
  hu : ∀ c, Low deg k c → dE (u c) = u (d c)
  hv : ∀ e, d (v e) = v (dE e)
  low : ∀ e, Low deg k (v e)
  hh : ∀ c, Low deg k c → d (h c) + h (d c) = c - v (u c)
  hl : Filt deg deg 1 0 h

/-- `f` has norm at most `M` on basis elements of degree `< k`. -/
def BdL (deg : B → ℕ) (k M : ℕ) (f : Mp B C) : Prop := ∀ b, deg b < k → nrm (f (bs b)) ≤ M

theorem BdL.le {deg : B → ℕ} {k M : ℕ} {f : Mp B C} (hf : BdL deg k M f) {c : Ch B}
    (hc : Low deg k c) : nrm (f c) ≤ M * nrm c := nrm_map_le hc f hf

theorem BdL.le' {deg : B → ℕ} {k M a : ℕ} {f : Mp B C} (hf : BdL deg k M f) {c : Ch B}
    (hc : Low deg k c) (ha : nrm c ≤ a) : nrm (f c) ≤ M * a :=
  (hf.le hc).trans (Nat.mul_le_mul_left _ ha)

theorem Bd.le' {M a : ℕ} {f : Mp B C} (hf : Bd M f) {c : Ch B} (ha : nrm c ≤ a) :
    nrm (f c) ≤ M * a := (hf.le c).trans (Nat.mul_le_mul_left _ ha)

theorem BdL.mono {deg : B → ℕ} {k M N : ℕ} {f : Mp B C} (hf : BdL deg k M f) (h : M ≤ N) :
    BdL deg k N f := fun b hb => (hf b hb).trans h

theorem nrm_add_le' {c d : Ch B} {a b : ℕ} (h : nrm c ≤ a) (h' : nrm d ≤ b) : nrm (c + d) ≤ a + b :=
  (nrm_add_le c d).trans (Nat.add_le_add h h')

theorem nrm_bs_le (b : B) : nrm (bs b) ≤ 1 := by simp

/-- `(deg, d)` is dominated below `k` by a group of rank `≤ R` with norms `≤ M`. -/
def Dom (deg : B → ℕ) (d : Mp B B) (k : ℕ) (R : ℝ) (M : ℕ) : Prop :=
  ∃ (E : Type) (_ : Fintype E) (r : DomD deg d k E),
    (Fintype.card E : ℝ) ≤ R ∧ Bd M r.dE ∧ BdL deg k M r.u ∧ Bd M r.v ∧ BdL deg k M r.h

theorem Dom.mono {deg : B → ℕ} {d : Mp B B} {k : ℕ} {R R' : ℝ} {M M' : ℕ} (H : Dom deg d k R M)
    (hR : R ≤ R') (hM : M ≤ M') : Dom deg d k R' M' := by
  obtain ⟨E, _, r, h1, h2, h3, h4, h5⟩ := H
  exact ⟨E, _, r, h1.trans hR, h2.mono hM, h3.mono hM, h4.mono hM, h5.mono hM⟩

theorem dom_zero (deg : B → ℕ) (d : Mp B B) : Dom deg d 0 0 0 :=
  ⟨Empty, inferInstance,
    { dE := 0, u := 0, v := 0, h := 0
      hu := fun _ _ => by simp
      hv := fun _ => by simp
      low := fun _ => Supp.zero
      hh := fun c hc => by simp [low_zero hc]
      hl := Filt.zero }, by simp, Bd.zero, fun _ _ => by simp, Bd.zero,
    fun _ _ => by simp⟩

/-- A chain map defined below degree `k`. -/
structure CMap (deg : B → ℕ) (d : Mp B B) (deg' : C → ℕ) (d' : Mp C C) (k : ℕ) (f : Mp B C) :
    Prop where
  filt : Filt deg deg' 0 0 f
  comm : ∀ c, Low deg k c → d' (f c) = f (d c)

theorem CMap.low {deg : B → ℕ} {d : Mp B B} {deg' : C → ℕ} {d' : Mp C C} {k l : ℕ} {f : Mp B C}
    (hf : CMap deg d deg' d' k f) {c : Ch B} (hc : Low deg l c) : Low deg' l (f c) :=
  hf.filt.low hc fun _ _ => by omega

/-- `f` is bounded on degrees `< k`. -/
def BddL (deg : B → ℕ) (k : ℕ) (f : Mp B C) : Prop := ∃ M, BdL deg k M f

theorem BdL.bdd {deg : B → ℕ} {k M : ℕ} {f : Mp B C} (h : BdL deg k M f) : BddL deg k f := ⟨M, h⟩

theorem BddL.of_finite [Finite B] (deg : B → ℕ) (k : ℕ) (f : Mp B C) : BddL deg k f := by
  have := Fintype.ofFinite B
  exact ⟨Finset.univ.sup fun b => nrm (f (bs b)), fun b _ =>
    Finset.le_sup (f := fun b => nrm (f (bs b))) (Finset.mem_univ b)⟩

theorem Bd.of_finite [Finite B] (f : Mp B C) : ∃ M, Bd M f := by
  have := Fintype.ofFinite B
  exact ⟨Finset.univ.sup fun b => nrm (f (bs b)), fun b =>
    Finset.le_sup (f := fun b => nrm (f (bs b))) (Finset.mem_univ b)⟩

/-- Domination with an unspecified norm bound. -/
def DomE (deg : B → ℕ) (d : Mp B B) (k : ℕ) (R : ℝ) : Prop := ∃ M, Dom deg d k R M

theorem DomE.mono {deg : B → ℕ} {d : Mp B B} {k : ℕ} {R R' : ℝ} (H : DomE deg d k R)
    (hR : R ≤ R') : DomE deg d k R' := by
  obtain ⟨M, H⟩ := H; exact ⟨M, H.mono hR le_rfl⟩

theorem Dom.mk' {deg : B → ℕ} {d : Mp B B} {k : ℕ} {R : ℝ} {E : Type} [Fintype E]
    (r : DomD deg d k E) (hR : (Fintype.card E : ℝ) ≤ R) {M1 M2 : ℕ}
    (hu : BdL deg k M1 r.u) (hh : BdL deg k M2 r.h) : DomE deg d k R := by
  obtain ⟨M3, h3⟩ := Bd.of_finite r.dE
  obtain ⟨M4, h4⟩ := Bd.of_finite r.v
  exact ⟨M1 + M2 + M3 + M4, E, _, r, hR, h3.mono (by omega), hu.mono (by omega),
    h4.mono (by omega), hh.mono (by omega)⟩

/-- Transfer of domination along a homotopy left inverse. -/
theorem Dom.transfer {deg : B → ℕ} {d : Mp B B} {deg' : C → ℕ} {d' : Mp C C}
    {k : ℕ} {R : ℝ} {M N : ℕ} {f : Mp B C} {g : Mp C B} {h : Mp B B}
    (hf : CMap deg d deg' d' k f) (hg : CMap deg' d' deg d (k + 1) g)
    (hh : ∀ c, Low deg k c → d (h c) + h (d c) = c - g (f c)) (hl : Filt deg deg 1 0 h)
    (bf : BdL deg k N f) (bg : BdL deg' (k + 1) N g) (bh : BdL deg k N h)
    (H : Dom deg' d' k R M) : Dom deg d k R (N + N * (M * N) + M * N + N * M + M) := by
  obtain ⟨E, _, r, hR, b1, b2, b3, b4⟩ := H
  have up : ∀ c, Low deg' k c → Low deg' (k + 1) c := fun c hc => hc.mono k.le_succ
  have hl' : ∀ c, Low deg' k c → Low deg' (k + 1) (r.h c) := fun c hc =>
    r.hl.low hc fun _ _ => by omega
  refine ⟨E, _,
    { dE := r.dE, u := r.u ∘ₗ f, v := g ∘ₗ r.v, h := h + g ∘ₗ r.h ∘ₗ f
      hu := fun c hc => by simp only [LinearMap.comp_apply]; rw [r.hu _ (hf.low hc), hf.comm c hc]
      hv := fun e => by simp only [LinearMap.comp_apply]; rw [hg.comm _ (up _ (r.low e)), r.hv]
      low := fun e => hg.low (r.low e)
      hh := fun c hc => ?_
      hl := hl.add (((hg.filt.comp r.hl).comp hf.filt).mono (by omega)) }, hR,
    b1.mono (by omega), fun b hb => ?_, fun e => ?_, fun b hb => ?_⟩
  · simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add]
    have h1 := hh c hc
    have h2 := congrArg g (r.hh _ (hf.low hc))
    rw [map_add, map_sub, hf.comm c hc] at h2
    rw [hg.comm _ (hl' _ (hf.low hc))]
    calc _ = (d (h c) + h (d c)) + (g (d' (r.h (f c))) + g (r.h (f (d c)))) := by abel
      _ = _ := by rw [h1, h2]; abel
  · exact (b2.le' (hf.low (low_bs hb)) (bf b hb)).trans (by omega)
  · exact (bg.le' (up _ (r.low (bs e))) (b3 e)).trans (by omega)
  · have l1 := hf.low (low_bs hb)
    exact (nrm_add_le' (bh b hb) (bg.le' (hl' _ l1) (b4.le' l1 (bf b hb)))).trans (by omega)

end
end CheapRebuilding
