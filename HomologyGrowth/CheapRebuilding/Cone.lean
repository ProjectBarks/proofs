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

public import HomologyGrowth.CheapRebuilding.Retract

@[expose] public section

/-!
# Domination of mapping cones and direct sums
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.openClassical false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option maxHeartbeats 1000000

namespace CheapRebuilding

noncomputable section
open Classical Finsupp

variable {B C D S : Type}

theorem eq_of_lin {a b c e c' e' : Ch B} (h : c = e) (h' : c' = e')
    (k : a - b = (c - e) - (c' - e')) : a = b := by
  rw [← sub_eq_zero, k, h, h']; simp

theorem DomE.of [Finite B] {deg : B → ℕ} {d : Mp B B} {k : ℕ} {R : ℝ} {E : Type} [Fintype E]
    (r : DomD deg d k E) (hR : (Fintype.card E : ℝ) ≤ R) : DomE deg d k R := by
  obtain ⟨M1, h1⟩ := BddL.of_finite deg k r.u
  obtain ⟨M2, h2⟩ := BddL.of_finite deg k r.h
  exact Dom.mk' r hR h1 h2

theorem domE_zero (deg : B → ℕ) (d : Mp B B) : DomE deg d 0 0 := ⟨0, dom_zero deg d⟩

/-- Domination of an empty complex. -/
theorem domE_empty [IsEmpty B] (deg : B → ℕ) (d : Mp B B) (k : ℕ) : DomE deg d k 0 :=
  DomE.of (E := Empty)
    { dE := 0, u := 0, v := 0, h := 0
      hu := fun _ _ => by simp
      hv := fun _ => by simp
      low := fun _ => Supp.zero
      hh := fun c _ => by rw [Subsingleton.elim c 0]; simp
      hl := Filt.zero } (by simp)

theorem DomE.transfer [Finite B] [Finite C] {deg : B → ℕ} {d : Mp B B} {deg' : C → ℕ}
    {d' : Mp C C} {k : ℕ} {R : ℝ} {f : Mp B C} {g : Mp C B} {h : Mp B B}
    (hf : CMap deg d deg' d' k f) (hg : CMap deg' d' deg d (k + 1) g)
    (hh : ∀ c, Low deg k c → d (h c) + h (d c) = c - g (f c)) (hl : Filt deg deg 1 0 h)
    (H : DomE deg' d' k R) : DomE deg d k R := by
  obtain ⟨M, H⟩ := H
  obtain ⟨a, ha⟩ := BddL.of_finite deg k f
  obtain ⟨b, hb⟩ := BddL.of_finite deg' (k + 1) g
  obtain ⟨c, hc⟩ := BddL.of_finite deg k h
  exact ⟨_, H.transfer hf hg hh hl (ha.mono (Nat.le_add_right a (b + c)))
    (hb.mono (by omega)) (hc.mono (by omega))⟩

theorem filt_push {deg : B → ℕ} {deg' : C → ℕ} {s t : ℕ} (e : B → C)
    (he : ∀ b, deg' (e b) + t ≤ deg b + s) : Filt deg deg' s t (push e) := fun b => by
  rw [push_single]; exact Supp.single (p := fun c => deg' c + t ≤ deg b + s) (he b) 1

theorem push_push_inv (e : B ≃ C) (c : Ch B) : push e.symm (push e c) = c := by
  rw [push_push]
  have : push (e.symm ∘ e) = (LinearMap.id : Mp B B) := mp_ext fun b => by simp
  rw [this]; rfl

/-- Transport of domination along a bijection of bases. -/
theorem DomE.equiv [Finite B] [Finite C] {deg : B → ℕ} {d : Mp B B} {deg' : C → ℕ}
    {d' : Mp C C} {k : ℕ} {R : ℝ} (e : B ≃ C) (hdeg : ∀ b, deg' (e b) = deg b)
    (hd : ∀ b, d' (bs (e b)) = push e (d (bs b))) (H : DomE deg' d' k R) : DomE deg d k R := by
  have h1 : ∀ c, d' (push e c) = push e (d c) := fun c => by
    have : d' ∘ₗ push e = push e ∘ₗ d := mp_ext fun b => by simpa using hd b
    exact LinearMap.congr_fun this c
  refine H.transfer (f := push e) (g := push e.symm) (h := 0) ⟨filt_push _ fun b => by simp [hdeg],
    fun c _ => h1 c⟩ ⟨filt_push _ fun c => by simp [← hdeg], fun c _ => ?_⟩
    (fun c _ => by simp [push_push_inv]) Filt.zero
  obtain ⟨c, rfl⟩ : ∃ c', push e c' = c := ⟨push e.symm c, push_push_inv e.symm c⟩
  rw [h1, push_push_inv, push_push_inv]

/-- Domination of the mapping cone of a degree preserving chain map `f`. -/
theorem DomE.cone [Finite S] (σ : Spl B C S) {deg : B → ℕ} {d : Mp B B} {deg' : C → ℕ}
    {d' : Mp C C} {f : Mp B C} {K : ℕ} {R R' : ℝ}
    (hf : CMap deg d deg' d' K f)
    (H : DomE deg d (K - 1) R) (H' : DomE deg' d' K R') :
    DomE (σ.deg (fun b => deg b + 1) deg') (σ.cone d d' f) K (R + R') := by
  obtain ⟨_, E, _, r, hR, -⟩ := H
  obtain ⟨_, E', _, t, hR', -⟩ := H'
  let τ := splSum E E'
  have hx : ∀ c, Low (σ.deg (fun b => deg b + 1) deg') K c →
      Low deg (K - 1) (σ.fst c) ∧ Low deg' K (σ.snd c) := fun c hc => by
    obtain ⟨h1, h2⟩ := σ.supp_iff.1 hc
    simp only [Spl.deg_l, Spl.deg_r] at h1 h2
    exact ⟨h1.mono fun _ h => by omega, h2⟩
  have mk : ∀ c, Low deg (K - 1) (σ.fst c) → Low deg' K (σ.snd c) →
      Low (σ.deg (fun b => deg b + 1) deg') K c := fun c h1 h2 => by
    refine σ.supp_iff.2 ⟨?_, ?_⟩ <;> simp only [Spl.deg_l, Spl.deg_r]
    · exact Supp.mono h1 fun _ h => by omega
    · exact h2
  have up : ∀ x, Low deg (K - 1) x → Low deg K x := fun x h => h.mono (Nat.sub_le _ _)
  have l1 : ∀ x, Low deg (K - 1) x → Low deg' K (f (r.h x)) := fun x h =>
    hf.low (r.hl.low h fun _ _ => by omega)
  have l2 : ∀ x, Low deg (K - 1) x → Low deg' K (t.h (f x)) := fun x h =>
    t.hl.low (hf.low h) fun _ _ => by omega
  refine DomE.of (E := E ⊕ E')
    { dE := τ.cone r.dE t.dE (t.u ∘ₗ f ∘ₗ r.v)
      u := τ.pair (r.u ∘ₗ σ.fst) (t.u ∘ₗ (f ∘ₗ r.h ∘ₗ σ.fst + σ.snd))
      v := σ.pair (r.v ∘ₗ τ.fst) (-(t.h ∘ₗ f ∘ₗ r.v ∘ₗ τ.fst) + t.v ∘ₗ τ.snd)
      h := σ.pair (-(r.h ∘ₗ σ.fst)) (t.h ∘ₗ (f ∘ₗ r.h ∘ₗ σ.fst + σ.snd))
      hu := ?_, hv := ?_, low := ?_, hh := ?_, hl := ?_ } (by simpa using add_le_add hR hR')
  · intro c hc
    obtain ⟨h1, h2⟩ := hx c hc
    apply τ.ext
    · simp [r.hu _ h1]
    · simp only [Spl.snd_cone, Spl.fst_cone, Spl.fst_pair, Spl.snd_pair, LinearMap.comp_apply,
        LinearMap.add_apply]
      rw [t.hu _ ((l1 _ h1).add h2), map_add d', hf.comm _ (r.hl.low h1 fun _ _ => by omega)]
      have := congrArg (fun z => t.u (f z)) (r.hh _ h1)
      simp only [map_add, map_sub, map_neg] at this ⊢
      exact eq_of_lin this rfl (by abel)
  · intro e
    apply σ.ext
    · simp [r.hv]
    · simp only [Spl.snd_cone, Spl.fst_cone, Spl.fst_pair, Spl.snd_pair, LinearMap.comp_apply,
        LinearMap.add_apply, LinearMap.neg_apply, map_add, map_neg, neg_neg]
      rw [t.hv, ← r.hv, ← hf.comm _ (up _ (r.low _))]
      exact eq_of_lin rfl (t.hh _ (hf.low (up _ (r.low (τ.fst e))))) (by abel)
  · intro e
    apply mk
    · simpa using r.low _
    · simp only [Spl.snd_pair, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.neg_apply]
      exact (l2 _ (r.low _)).neg.add (t.low _)
  · intro c hc
    obtain ⟨h1, h2⟩ := hx c hc
    apply σ.ext
    · simp only [map_add, map_sub, Spl.fst_cone, Spl.fst_pair, LinearMap.comp_apply,
        LinearMap.neg_apply, map_neg, neg_neg]
      exact r.hh _ h1
    · simp only [map_add, map_sub, map_neg, Spl.fst_cone, Spl.snd_cone, Spl.fst_pair,
        Spl.snd_pair, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.neg_apply]
      have a1 := t.hh _ ((l1 _ h1).add h2)
      have a2 := congrArg (fun z => t.h (f z)) (r.hh _ h1)
      simp only [map_add, map_sub] at a1 a2
      rw [hf.comm _ (r.hl.low h1 fun _ _ => by omega)] at a1
      exact eq_of_lin a1 a2 (by abel)
  · intro s
    refine σ.supp_iff.2 ⟨?_, ?_⟩ <;>
      simp only [Spl.fst_pair, Spl.snd_pair, LinearMap.comp_apply, LinearMap.add_apply,
        LinearMap.neg_apply, Spl.deg_l, Spl.deg_r]
    · rcases σ.cases s with ⟨b, rfl⟩ | ⟨c, rfl⟩
      · rw [Spl.fst_l, Spl.deg_l]; exact ((r.hl b).mono fun _ h => by omega).neg
      · rw [Spl.fst_r]; simpa using Supp.zero
    · rcases σ.cases s with ⟨b, rfl⟩ | ⟨c, rfl⟩
      · rw [Spl.fst_l, Spl.snd_l, add_zero, Spl.deg_l]
        exact ((t.hl.comp hf.filt).comp r.hl b).mono fun _ h => by omega
      · rw [Spl.fst_r, Spl.snd_r, map_zero, map_zero, zero_add, Spl.deg_r]
        exact t.hl c

/-- Domination of direct sums. -/
theorem DomE.sum [Finite S] (σ : Spl B C S) {deg : B → ℕ} {d : Mp B B} {deg' : C → ℕ}
    {d' : Mp C C} {K : ℕ} {R R' : ℝ} (H : DomE deg d K R) (H' : DomE deg' d' K R') :
    DomE (σ.deg deg deg') (σ.pair (d ∘ₗ σ.fst) (d' ∘ₗ σ.snd)) K (R + R') := by
  obtain ⟨_, E, _, r, hR, -⟩ := H
  obtain ⟨_, E', _, t, hR', -⟩ := H'
  let τ := splSum E E'
  have hx : ∀ c, Low (σ.deg deg deg') K c → Low deg K (σ.fst c) ∧ Low deg' K (σ.snd c) :=
    fun c hc => by simpa using σ.supp_iff.1 hc
  refine DomE.of (E := E ⊕ E')
    { dE := τ.pair (r.dE ∘ₗ τ.fst) (t.dE ∘ₗ τ.snd)
      u := τ.pair (r.u ∘ₗ σ.fst) (t.u ∘ₗ σ.snd)
      v := σ.pair (r.v ∘ₗ τ.fst) (t.v ∘ₗ τ.snd)
      h := σ.pair (r.h ∘ₗ σ.fst) (t.h ∘ₗ σ.snd)
      hu := fun c hc => τ.ext (by simp [r.hu _ (hx c hc).1]) (by simp [t.hu _ (hx c hc).2])
      hv := fun e => σ.ext (by simp [r.hv]) (by simp [t.hv])
      low := fun e => σ.supp_iff.2 (by simpa using And.intro (r.low (τ.fst e)) (t.low (τ.snd e)))
      hh := fun c hc => σ.ext (by simpa using r.hh _ (hx c hc).1)
        (by simpa using t.hh _ (hx c hc).2)
      hl := fun s => ?_ } (by simpa using add_le_add hR hR')
  rcases σ.cases s with ⟨b, rfl⟩ | ⟨c, rfl⟩
  · exact σ.supp_iff.2 (by simpa using And.intro (r.hl b) (Supp.zero (p := fun c => deg' c + 0 ≤ deg b + 1)))
  · exact σ.supp_iff.2 (by simpa using And.intro (Supp.zero (p := fun b => deg b + 0 ≤ deg' c + 1)) (t.hl c))

end
end CheapRebuilding
