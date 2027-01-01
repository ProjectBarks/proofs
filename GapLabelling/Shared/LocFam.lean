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

public import GapLabelling.Shared.LocBuild

@[expose] public section

section
/-!
# Naturality of the canonical local operators
-/

noncomputable section

namespace GapLabelling.Shared

open GapLabelling.Oper
open scoped InnerProductSpace

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace LS

variable {C C' : Type} {M : Sq} {nb : Nbr C} {P : Finset C} {nb' : Nbr C'} {P' : Finset C'}
  {φ : C → C'}

/-- Pullback of a family. -/
def pl (φ : C → C') (f : C' → Fib) : C → Fib := fun c => f (φ c)

open Classical in
/-- Pushforward of a family. -/
def ps (φ : C → C') (P : Finset C) (f : C → Fib) : C' → Fib := fun x =>
  if h : ∃ c ∈ P, φ c = x then f h.choose else 0

theorem wedge_congr {w w' g g' : C → Fib} (hw : On P w w') (hg : On P g g') :
    M.wedge P w g = M.wedge P w' g' :=
  Finset.sum_congr rfl fun c hc => by rw [hw c hc, hg c hc]

theorem K0_congr {f g : C → Fib} (h : On P f g) (hf : K0 M nb P f) : K0 M nb P g :=
  ⟨conf_congr h hf.1, by rw [← ip_congr (refl' _) h]; exact hf.2⟩

section iso
variable (I : PatchIso nb P nb' P' φ)
include I

theorem pl_ps (f : C → Fib) : On P (pl φ (ps φ P f)) f := fun c hc => by
  have h : ∃ d ∈ P, φ d = φ c := ⟨c, hc, rfl⟩
  simp only [pl, ps, dite_eq_left h]
  rw [I.inj h.choose_spec.1 hc h.choose_spec.2]

theorem sum_iso {A : Type} [AddCommMonoid A] (F : C' → A) : ∑ x ∈ P', F x = ∑ c ∈ P, F (φ c) := by
  classical
  have : P' = P.image φ := by
    ext x; rw [Finset.mem_image]; exact ⟨I.surj x, fun ⟨c, hc, e⟩ => e ▸ I.maps c hc⟩
  rw [this, Finset.sum_image I.inj]

theorem card_iso : P'.card = P.card := by
  simpa using sum_iso I fun _ => (1 : ℕ)

theorem nonempty_iso : P'.Nonempty ↔ P.Nonempty :=
  ⟨fun ⟨x, hx⟩ => let ⟨c, hc, _⟩ := I.surj x hx; ⟨c, hc⟩, fun ⟨c, hc⟩ => ⟨_, I.maps c hc⟩⟩

theorem ip_iso (f g : C' → Fib) : ip P (pl φ f) (pl φ g) = ip P' f g :=
  (sum_iso I fun x => ⟪f x, g x⟫_ℂ).symm

theorem ip_ps_l (f : C → Fib) (g : C' → Fib) : ip P' (ps φ P f) g = ip P f (pl φ g) := by
  rw [← ip_iso I, ip_congr (pl_ps I f) (refl' _)]

theorem ip_ps_r (f : C' → Fib) (g : C → Fib) : ip P' f (ps φ P g) = ip P (pl φ f) g := by
  rw [← ip_iso I, ip_congr (refl' _) (pl_ps I g)]

theorem on_iso {f g : C' → Fib} : On P (pl φ f) (pl φ g) ↔ On P' f g :=
  ⟨fun h x hx => let ⟨c, hc, e⟩ := I.surj x hx; e ▸ h c hc, fun h c hc => h _ (I.maps c hc)⟩

theorem conf_iso (f : C' → Fib) : M.Conf nb P (pl φ f) ↔ M.Conf nb' P' f := by
  constructor
  · intro h x hx s hs
    obtain ⟨c, hc, rfl⟩ := I.surj x hx
    have hs' := (I.mem c hc s).1 hs
    rw [I.comm c hc s hs']
    exact h c hc s hs'
  · intro h c hc s hs
    have := h _ (I.maps c hc) s ((I.mem c hc s).2 hs)
    rwa [I.comm c hc s hs] at this

theorem conf0_iso (f : C' → Fib) : M.Conf0 nb P (pl φ f) ↔ M.Conf0 nb' P' f := by
  refine and_congr (conf_iso I f) ⟨fun h x hx s hs => ?_, fun h c hc s hs => ?_⟩
  · obtain ⟨c, hc, rfl⟩ := I.surj x hx
    exact h c hc s fun h' => hs ((I.mem c hc s).2 h')
  · exact h _ (I.maps c hc) s fun h' => hs ((I.mem c hc s).1 h')

theorem conf_ps {f : C → Fib} (h : M.Conf nb P f) : M.Conf nb' P' (ps φ P f) :=
  (conf_iso I _).1 (conf_congr (fun c hc => (pl_ps I f c hc).symm) h)

theorem conf0_ps {f : C → Fib} (h : M.Conf0 nb P f) : M.Conf0 nb' P' (ps φ P f) :=
  (conf0_iso I _).1 (conf0_congr (fun c hc => (pl_ps I f c hc).symm) h)

theorem wedge_iso (w g : C' → Fib) : M.wedge P (pl φ w) (pl φ g) = M.wedge P' w g :=
  (sum_iso I fun x => ⟪M.grad (g x), M.J (w x)⟫_ℂ).symm

theorem exact_pull (hE : M.Exact nb' P') : M.Exact nb P where
  green f g hf hg := by
    change M.wedge P (dg M.grad f) g = 0
    rw [← wedge_congr (dg_congr M.grad (pl_ps I f)) (pl_ps I g)]
    exact (wedge_iso I (dg M.grad (ps φ P f)) _).trans (hE.green _ _ (conf_ps I hf) (conf0_ps I hg))
  const f hf h0 := by
    obtain ⟨z, hz⟩ := hE.const _ (conf_ps I hf) ((on_iso I (f := dg M.grad (ps φ P f)) (g := 0)).1
      fun c hc => (dg_congr M.grad (pl_ps I f) c hc).trans (h0 c hc))
    exact ⟨z, fun c hc => (pl_ps I f c hc).symm.trans (hz _ (I.maps c hc))⟩
  poinc w hw := by
    obtain ⟨f, hf, hfw⟩ := hE.poinc (ps φ P w) fun g hg => by
      rw [← wedge_iso I, wedge_congr (pl_ps I w) (refl' _)]
      exact hw _ ((conf0_iso I g).2 hg)
    exact ⟨pl φ f, (conf_iso I f).2 hf, fun c hc => (hfw _ (I.maps c hc)).trans (pl_ps I w c hc)⟩
  dirich := by
    obtain ⟨K, hK⟩ := hE.dirich
    refine ⟨K, fun g hg => ?_⟩
    have := hK _ (conf0_ps I hg)
    rw [sum_iso I, sum_iso I] at this
    have e : ∀ c ∈ P, ps φ P g (φ c) = g c := pl_ps I g
    have e1 : ∑ c ∈ P, ‖ps φ P g (φ c)‖ ^ 2 = ∑ c ∈ P, ‖g c‖ ^ 2 :=
      Finset.sum_congr rfl fun c hc => by rw [e c hc]
    have e2 : ∑ c ∈ P, ‖M.grad (ps φ P g (φ c))‖ ^ 2 = ∑ c ∈ P, ‖M.grad (g c)‖ ^ 2 :=
      Finset.sum_congr rfl fun c hc => by rw [e c hc]
    rwa [e1, e2] at this

theorem exact_push (hE : M.Exact nb P) : M.Exact nb' P' where
  green f g hf hg := by
    rw [← wedge_iso I]
    exact hE.green _ _ ((conf_iso I f).2 hf) ((conf0_iso I g).2 hg)
  const f hf h0 := by
    obtain ⟨z, hz⟩ := hE.const _ ((conf_iso I f).2 hf) fun c hc => h0 _ (I.maps c hc)
    exact ⟨z, (on_iso I (g := fun _ => z • M.one)).1 hz⟩
  poinc w hw := by
    obtain ⟨f, hf, hfw⟩ := hE.poinc (pl φ w) fun g hg => by
      rw [← wedge_congr (refl' _) (pl_ps I g), wedge_iso I]
      exact hw _ (conf0_ps I hg)
    exact ⟨ps φ P f, conf_ps I hf, (on_iso I (f := dg M.grad (ps φ P f))).1
      fun c hc => (dg_congr M.grad (pl_ps I f) c hc).trans (hfw c hc)⟩
  dirich := by
    obtain ⟨K, hK⟩ := hE.dirich
    refine ⟨K, fun g hg => ?_⟩
    rw [sum_iso I, sum_iso I]
    exact hK _ ((conf0_iso I g).2 hg)

theorem sol_iso {K : (C → Fib) → Prop} {K' : (C' → Fib) → Prop}
    (hK : ∀ f, K (pl φ f) ↔ K' f) (hc : ∀ f g, On P f g → K f → K g) {T : FOp}
    {w v : C' → Fib} (h : Sol P' K' (dg T) w v) : Sol P K (dg T) (pl φ w) (pl φ v) := by
  refine ⟨(hK v).2 h.1, fun x hx => ?_⟩
  have := h.2 _ ((hK _).1 (hc _ _ (fun c hc => (pl_ps I x c hc).symm) hx))
  rw [← ip_iso I] at this
  rw [← this]
  exact ip_congr (refl' _) (dg_congr T fun c hc => (pl_ps I x c hc).symm)

theorem sol1_iso {g u : C' → Fib} (h : Sol1 M nb' P' g u) : Sol1 M nb P (pl φ g) (pl φ u) := by
  obtain ⟨⟨v, hv, hu⟩, h2⟩ := h
  refine ⟨⟨pl φ v, (conf0_iso I v).2 hv, (on_iso I).2 hu⟩, fun x hx => ?_⟩
  have := h2 _ (conf0_ps I hx)
  rw [ip_ps_l I, ← ip_iso I] at this
  rw [← this]
  exact ip_congr (dg_congr _ fun c hc => (pl_ps I x c hc).symm) (refl' _)

theorem K0_iso (f : C' → Fib) : K0 M nb P (pl φ f) ↔ K0 M nb' P' f := by
  rw [K0, K0, conf_iso I, ← ip_iso I]; rfl

theorem pl_sgl {y : C} (hy : y ∈ P) (a : Fib) : On P (pl φ (sgl (φ y) a)) (sgl y a) :=
  fun c hc => by
    classical
    by_cases e : c = y
    · subst e; simp [pl, sgl]
    · have : φ c ≠ φ y := fun h => e (I.inj hc hy h)
      simp [pl, sgl, e, this]

theorem blk_iso {B : Blk C} {B' : Blk C'}
    (h : ∀ f', On P (pl φ (B'.ap P' f')) (B.ap P (pl φ f'))) {x y : C} (hx : x ∈ P)
    (hy : y ∈ P) : B' (φ x) (φ y) = B x y := by
  ext1 a
  have := h (sgl (φ y) a) x hx
  rwa [pl, ap_sgl B' (I.maps y hy), ap_congr B (pl_sgl I hy a), ap_sgl B hy] at this

theorem spec_iso (hM : M.Valid) (hP : P.Nonempty) (hE : M.Exact nb P) {L : LocOps C}
    {L' : LocOps C'} (hL : Spec M nb P L) (hL' : Spec M nb' P' L') {x y : C} (hx : x ∈ P)
    (hy : y ∈ P) : L'.p (φ x) (φ y) = L.p x y ∧ L'.r (φ x) (φ y) = L.r x y ∧
      L'.h0 (φ x) (φ y) = L.h0 x y ∧ L'.h1 (φ x) (φ y) = L.h1 x y ∧ L'.avg (φ y) = L.avg y :=
  ⟨blk_iso I (fun f => sol_p_unique hM hP hE
      (sol_iso I (conf_iso I) (fun _ _ => conf_congr) (hL'.p f)) (hL.p _)) hx hy,
    blk_iso I (fun f => sol_r_unique hM hP hE
      (sol_iso I (conf0_iso I) (fun _ _ => conf0_congr) (hL'.r f)) (hL.r _)) hx hy,
    blk_iso I (fun f => sol_h0_unique hM hP hE
      (sol_iso I (K0_iso I) (fun _ _ => K0_congr) (hL'.h0 f)) (hL.h0 _)) hx hy,
    blk_iso I (fun f => sol1_unique hM hP hE (sol1_iso I (hL'.h1 f)) (hL.h1 _)) hx hy,
    by simp [hL.avg, hL'.avg, av, hy, I.maps y hy, card_iso I]⟩

end iso

open Classical in
/-- The canonical local operators. -/
def ops (hM : M.Valid) (nb : Nbr C) (P : Finset C) : LocOps C :=
  if h : P.Nonempty ∧ M.Exact nb P then (exists_spec hM h.1 h.2).choose
  else ⟨0, 0, 0, 0, 0⟩

theorem ops_spec (hM : M.Valid) (hP : P.Nonempty) (hE : M.Exact nb P) :
    Spec M nb P (ops hM nb P) := by
  rw [ops, dite_eq_left ⟨hP, hE⟩]
  exact (exists_spec hM hP hE).choose_spec

theorem ops_neg (hM : M.Valid) (h : ¬ (P.Nonempty ∧ M.Exact nb P)) :
    ops hM nb P = ⟨0, 0, 0, 0, 0⟩ := by
  rw [ops, dite_eq_right h]

end LS

/-- Canonical local operators exist. -/
theorem locFamExists : LocFamExists := fun M hM => ⟨{
  ops := fun nb P => LS.ops hM nb P
  valid := fun _ _ hP hE => (LS.ops_spec hM hP hE).valid hM hP hE
  iso := fun nb P _ _ _ I x hx y hy => by
    by_cases h : P.Nonempty ∧ M.Exact nb P
    · exact LS.spec_iso I hM h.1 h.2 (LS.ops_spec hM h.1 h.2)
        (LS.ops_spec hM ((LS.nonempty_iso I).2 h.1) (LS.exact_push I h.2)) hx hy
    · rw [LS.ops_neg hM h, LS.ops_neg hM fun h' =>
        h ⟨(LS.nonempty_iso I).1 h'.1, LS.exact_pull I h'.2⟩]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩ }⟩

end GapLabelling.Shared
end
end
