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

public import HomologyGrowth.CheapRebuilding.Build

@[expose] public section

/-!
# Domination with bounded maps
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.openClassical false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option maxHeartbeats 400000

namespace CheapRebuilding

noncomputable section
open Classical Finsupp
variable {B C D S : Type}

theorem Dom.intro {deg : B → ℕ} {d : Mp B B} {k : ℕ} {R : ℝ} {M : ℕ} {E : Type} [Fintype E]
    (r : DomD deg d k E) (hR : (Fintype.card E : ℝ) ≤ R) (h1 : Bd M r.dE) (h2 : BdL deg k M r.u)
    (h3 : Bd M r.v) (h4 : BdL deg k M r.h) : Dom deg d k R M := ⟨E, _, r, hR, h1, h2, h3, h4⟩

theorem bd_fst (σ : Spl B C S) : Bd 1 σ.fst := fun s => by
  rcases σ.cases s with ⟨b, rfl⟩ | ⟨c, rfl⟩ <;> simp
theorem bd_snd (σ : Spl B C S) : Bd 1 σ.snd := fun s => by
  rcases σ.cases s with ⟨b, rfl⟩ | ⟨c, rfl⟩ <;> simp

theorem BdL.glob {deg : B → ℕ} {k M : ℕ} {f : Mp B C} (h : BdL deg k M f) :
    Bd M (f ∘ₗ pr fun b => deg b < k) := fun b => by
  rw [LinearMap.comp_apply, pr_bs]; split_ifs with hb
  · exact h b hb
  · simp

/-- Domination data with globally bounded maps. -/
theorem Dom.glob {deg : B → ℕ} {d : Mp B B} {k : ℕ} {R : ℝ} {M : ℕ} (hd : Filt deg deg 0 0 d) (H : Dom deg d k R M) :
    ∃ (E : Type) (_ : Fintype E) (r : DomD deg d k E),
      (Fintype.card E : ℝ) ≤ R ∧ Bd M r.dE ∧ Bd M r.u ∧ Bd M r.v ∧ Bd M r.h := by
  obtain ⟨E, _, r, hR, b1, b2, b3, b4⟩ := H
  let p : Mp B B := pr fun b => deg b < k
  have hp : ∀ c, Low deg k c → p c = c := fun c hc => Supp.pr_eq hc
  have hlow : ∀ c, Low deg k (p c) := supp_pr _
  have hd' : ∀ c, Low deg k c → Low deg k (d c) := fun c hc => hd.low hc fun _ _ => by omega
  refine ⟨E, _, { r with
    u := r.u ∘ₗ p, h := r.h ∘ₗ p
    hu := fun c hc => by simp only [LinearMap.comp_apply, hp c hc, hp _ (hd' c hc), r.hu c hc]
    hh := fun c hc => by simp only [LinearMap.comp_apply, hp c hc, hp _ (hd' c hc), r.hh c hc]
    hl := fun b => ?_ }, hR, b1, b2.glob, b3, b4.glob⟩
  simp only [LinearMap.comp_apply, p, pr_bs]; split_ifs
  · exact r.hl b
  · rw [map_zero]; exact Supp.zero

/-- Domination of the mapping cone of a degree preserving chain map `f`. -/
theorem Dom.cone (σ : Spl B C S) {deg : B → ℕ} {d : Mp B B} {deg' : C → ℕ}
    {d' : Mp C C} {f : Mp B C} {K : ℕ} {R R' : ℝ} {M M' N : ℕ}
    (hd : Filt deg deg 0 0 d) (hd' : Filt deg' deg' 0 0 d')
    (hf : CMap deg d deg' d' K f) (bf : Bd N f)
    (H : Dom deg d (K - 1) R M) (H' : Dom deg' d' K R' M') :
    Dom (σ.deg (fun b => deg b + 1) deg') (σ.cone d d' f) K (R + R')
      (M + M + M' + M' + M' * (N * M + 1) + M' * (N * M)) := by
  obtain ⟨E, _, r, hR, r1, r2, r3, r4⟩ := (H.glob hd)
  obtain ⟨E', _, t, hR', t1, t2, t3, t4⟩ := (H'.glob hd')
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
  refine Dom.intro (E := E ⊕ E')
    { dE := τ.cone r.dE t.dE (t.u ∘ₗ f ∘ₗ r.v)
      u := τ.pair (r.u ∘ₗ σ.fst) (t.u ∘ₗ (f ∘ₗ r.h ∘ₗ σ.fst + σ.snd))
      v := σ.pair (r.v ∘ₗ τ.fst) (-(t.h ∘ₗ f ∘ₗ r.v ∘ₗ τ.fst) + t.v ∘ₗ τ.snd)
      h := σ.pair (-(r.h ∘ₗ σ.fst)) (t.h ∘ₗ (f ∘ₗ r.h ∘ₗ σ.fst + σ.snd))
      hu := ?_, hv := ?_, low := ?_, hh := ?_, hl := ?_ } (by simpa using add_le_add hR hR') ?_ ?_ ?_ ?_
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
  · exact ((τ.bd_pair (r1.comp (bd_fst τ)).neg ((t2.comp (bf.comp (r3.comp (bd_fst τ)))).add
      (t1.comp (bd_snd τ))))).mono (by simp only [mul_one]; omega)
  · exact fun s _ => (τ.bd_pair (r2.comp (bd_fst σ)) (t2.comp ((bf.comp (r4.comp (bd_fst σ))).add
      (bd_snd σ))) s).trans (by simp only [mul_one]; omega)
  · exact (σ.bd_pair (r3.comp (bd_fst τ)) ((t4.comp (bf.comp (r3.comp (bd_fst τ)))).neg.add
      (t3.comp (bd_snd τ)))).mono (by simp only [mul_one]; omega)
  · exact fun s _ => (σ.bd_pair (r4.comp (bd_fst σ)).neg (t4.comp ((bf.comp (r4.comp (bd_fst σ))).add
      (bd_snd σ))) s).trans (by simp only [mul_one]; omega)

/-- Domination of direct sums. -/
theorem Dom.sum (σ : Spl B C S) {deg : B → ℕ} {d : Mp B B} {deg' : C → ℕ}
    {d' : Mp C C} {K : ℕ} {R R' : ℝ} {M M' : ℕ} (hd : Filt deg deg 0 0 d) (hd' : Filt deg' deg' 0 0 d')
    (H : Dom deg d K R M) (H' : Dom deg' d' K R' M') :
    Dom (σ.deg deg deg') (σ.pair (d ∘ₗ σ.fst) (d' ∘ₗ σ.snd)) K (R + R') (M + M') := by
  obtain ⟨E, _, r, hR, r1, r2, r3, r4⟩ := (H.glob hd)
  obtain ⟨E', _, t, hR', t1, t2, t3, t4⟩ := (H'.glob hd')
  let τ := splSum E E'
  have hx : ∀ c, Low (σ.deg deg deg') K c → Low deg K (σ.fst c) ∧ Low deg' K (σ.snd c) :=
    fun c hc => by simpa using σ.supp_iff.1 hc
  refine Dom.intro (E := E ⊕ E')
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
    ((τ.bd_pair (r1.comp (bd_fst τ)) (t1.comp (bd_snd τ))).mono (by omega))
    (fun s _ => (τ.bd_pair (r2.comp (bd_fst σ)) (t2.comp (bd_snd σ)) s).trans (by omega))
    ((σ.bd_pair (r3.comp (bd_fst τ)) (t3.comp (bd_snd τ))).mono (by omega))
    (fun s _ => (σ.bd_pair (r4.comp (bd_fst σ)) (t4.comp (bd_snd σ)) s).trans (by omega))
  rcases σ.cases s with ⟨b, rfl⟩ | ⟨c, rfl⟩
  · exact σ.supp_iff.2 (by simpa using And.intro (r.hl b) (Supp.zero (p := fun c => deg' c + 0 ≤ deg b + 1)))
  · exact σ.supp_iff.2 (by simpa using And.intro (Supp.zero (p := fun b => deg b + 0 ≤ deg' c + 1)) (t.hl c))


/-- Domination of a finite complex by its skeleton. -/
theorem dom_self [Finite B] {deg : B → ℕ} {d : Mp B B} (hd : IsCx deg d) {k M : ℕ}
    (bd : BdL deg k M d) : Dom deg d k (Nat.card {b // deg b < k}) (M + 1) := by
  have := Fintype.ofFinite {b // deg b < k}
  let e : {b // deg b < k} → B := Subtype.val
  have low : ∀ c, Low deg k (push e c) := fun c => (supp_range e c).mono fun _ ⟨b, h⟩ => h ▸ b.2
  have back : ∀ c, Low deg k c → push e (pull e c) = c := fun c hc =>
    push_pull_eq (Supp.mono hc fun b hb => ⟨⟨b, hb⟩, rfl⟩)
  have bp : Bd 1 (pull e) := fun c => by
    by_cases h : ∃ b, e b = c
    · obtain ⟨b, rfl⟩ := h; rw [pull_bs Subtype.val_injective]; simp
    · rw [pull_out h]; simp
  refine Dom.intro (E := {b // deg b < k})
    { dE := pull e ∘ₗ d ∘ₗ push e, u := pull e, v := push e, h := 0
      hu := fun c hc => by simp only [LinearMap.comp_apply, back c hc]
      hv := fun c => (back _ (hd.low (low c))).symm
      low := low
      hh := fun c hc => by simp [back c hc]
      hl := Filt.zero } (by simp) (fun b => ?_) (fun b _ => (bp b).trans (by omega))
      ((bd_push e).mono (by omega)) (fun _ _ => by simp)
  change nrm (pull e (d (push e (bs b)))) ≤ _
  rw [push_single]
  have h1 := bp.le (d (bs (e b)))
  have h2 : nrm (d (bs (e b))) ≤ M := bd b.1 b.2
  exact h1.trans (by omega)
end
end CheapRebuilding
