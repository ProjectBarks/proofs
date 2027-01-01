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

public import GapLabelling.Arith.DatNav

@[expose] public section

section
noncomputable section

namespace GapLabelling.Arith.Dat

open GapLabelling.Shared GapLabelling.Oper Function

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

lemma per_le {α : Type*} {f : α → α} {x : α} {N : ℕ} (h : ∃ k, 0 < k ∧ k ≤ N ∧ f^[k] x = x) :
    0 < minimalPeriod f x ∧ minimalPeriod f x ≤ N := by
  obtain ⟨k, hk, hN, e⟩ := h
  exact ⟨IsPeriodicPt.minimalPeriod_pos hk e, (IsPeriodicPt.minimalPeriod_le hk e).trans hN⟩

/-- Predecessor along a cycle. -/
def prv {α : Type*} (f : α → α) (x : α) : α := f^[minimalPeriod f x - 1] x

lemma app_prv {α : Type*} {f : α → α} {x : α} (h : 0 < minimalPeriod f x) : f (prv f x) = x := by
  rw [prv, ← iterate_succ_apply' f, Nat.succ_eq_add_one, Nat.sub_add_cancel h,
    iterate_minimalPeriod]

lemma prv_app {α : Type*} {f : α → α} {x : α} (h : 0 < minimalPeriod f x) : prv f (f x) = x := by
  rw [prv, minimalPeriod_apply (minimalPeriod_pos_iff_mem_periodicPts.1 h),
    ← iterate_succ_apply f, Nat.succ_eq_add_one, Nat.sub_add_cancel h, iterate_minimalPeriod]

lemma iter_map {α β : Type*} {f : α → α} {g : β → β} {φ : α → β} (h : ∀ x, g (φ x) = φ (f x))
    (i : ℕ) (x : α) : g^[i] (φ x) = φ (f^[i] x) := ((Function.Semiconj.iterate_right
      (fun x => (h x).symm) i) x).symm

lemma per_map' {α β : Type*} {f : α → α} {g : β → β} {φ : α → β} (hφ : Injective φ)
    (h : ∀ x, g (φ x) = φ (f x)) (x : α) : minimalPeriod g (φ x) = minimalPeriod f x :=
  minimalPeriod_eq_minimalPeriod_iff.2 fun n => by
    change _ = _ ↔ _ = _; rw [iter_map h, hφ.eq_iff]

variable {o : Off} (S : Surf o)

/-- Navigation on all darts. -/
def nav (p : Pl) : Nav (Dart S.n) := ⟨nextAt S.st p, prv (nextAt S.st p), twinAt S.st p⟩

lemma per_nav (p : Pl) (d : Dart S.n) : Per (nav S p) S.N d :=
  ⟨per_le (S.next_per p d), per_le (S.rot_per p d)⟩

def On (p : Pl) (d : Dart S.n) : Prop := (linksAt S.st p d).isSome

abbrev Dt (p : Pl) := {d : Dart S.n // On S p d}

lemma on_iter {p : Pl} {d : Dart S.n} (h : On S p d) (i : ℕ) : On S p ((nextAt S.st p)^[i] d) := by
  induction i with
  | zero => exact h
  | succ i ih => rw [iterate_succ_apply']; exact S.next_some p _ ih

def nxS (p : Pl) (d : Dt S p) : Dt S p := ⟨nextAt S.st p d, S.next_some p _ d.2⟩
def pvS (p : Pl) (d : Dt S p) : Dt S p := ⟨prv (nextAt S.st p) d, on_iter S d.2 _⟩
def twS (p : Pl) (d : Dt S p) : Dt S p := ⟨twinAt S.st p d, S.twin_some p _ d.2⟩

lemma nxS_iter (p : Pl) (i : ℕ) (d : Dt S p) : ((nxS S p)^[i] d).1 = (nextAt S.st p)^[i] d :=
  (iter_map (f := nxS S p) (φ := Subtype.val) (fun _ => rfl) i d).symm

lemma rotS_iter (p : Pl) (i : ℕ) (d : Dt S p) :
    ((nxS S p ∘ twS S p)^[i] d).1 = (rotAt S.st p)^[i] d :=
  (iter_map (f := nxS S p ∘ twS S p) (φ := Subtype.val) (fun _ => rfl) i d).symm

def rsys (p : Pl) : RSys (Dt S p) where
  next := nxS S p
  prev := pvS S p
  twin := twS S p
  next_prev d := Subtype.ext (app_prv (per_nav S p d).1.1)
  prev_next d := Subtype.ext (prv_app (per_nav S p d).1.1)
  twin_twin d := Subtype.ext (S.twin_twin p d)
  twin_ne d e := S.twin_ne p d d.2 (congrArg Subtype.val e)
  next_per d := let ⟨k, hk, _, e⟩ := S.next_per p d; ⟨k, hk, Subtype.ext ((nxS_iter S p k d).trans e)⟩
  rot_per d := let ⟨k, hk, _, e⟩ := S.rot_per p d; ⟨k, hk, Subtype.ext ((rotS_iter S p k d).trans e)⟩

lemma per_nxS (p : Pl) (d : Dt S p) :
    minimalPeriod (rsys S p).next d = minimalPeriod (nextAt S.st p) d :=
  (per_map' (f := nxS S p) (g := nextAt S.st p) Subtype.val_injective (fun _ => rfl) d).symm

lemma per_rotS (p : Pl) (d : Dt S p) :
    minimalPeriod (rsys S p).rot d = minimalPeriod (rotAt S.st p) d :=
  (per_map' (f := (rsys S p).rot) (g := rotAt S.st p) Subtype.val_injective (fun _ => rfl) d).symm

lemma per_S (p : Pl) (d : Dt S p) : Per (navOf (rsys S p)) S.N d := by
  change (0 < minimalPeriod (rsys S p).next d ∧ minimalPeriod (rsys S p).next d ≤ _) ∧
    (0 < minimalPeriod (rsys S p).rot d ∧ minimalPeriod (rsys S p).rot d ≤ _)
  rw [per_nxS, per_rotS]; exact per_nav S p d

lemma ag_S (p : Pl) (k : ℕ) (d : Dt S p) : Ag (navOf (rsys S p)) (nav S p) Subtype.val k d :=
  Ag.of_all (V := navOf (rsys S p)) (W := nav S p) (φ := Subtype.val) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) k d

lemma self_of_mem {p : Pl} {c : Cell (Dt S p)} (l s : Fin 3) (y : Cell (Dt S p))
    (h : y ∈ pat (rsys S p) l s c) : c ∈ pat (rsys S p) l s c :=
  (self_mem_pat _ _ _ _).2 ((same_iff _ _ _ _ _).1 ((mem_pat _ _ _ _ _).1 h)).1


section Surf2
variable {o : Off} (S : Surf o)

lemma self_nav {p : Pl} {c : Cell (Dart S.n)} (hc : On S p c.1) (l s : Fin 3)
    (y : Cell (Dart S.n)) (h : y ∈ (nav S p).pat l s c) : c ∈ (nav S p).pat l s c := by
  obtain ⟨d, ij⟩ := c
  have e := ((ag_S S p (rad S.N) ⟨d, hc⟩).pat (c := (⟨d, hc⟩, ij)) Subtype.val_injective
    (fun _ => per_S S p _) l s).1
  change _ = _ at e
  rw [show ((d, ij) : Cell (Dart S.n)) = cmap Subtype.val ((⟨d, hc⟩ : Dt S p), ij) from rfl, e]
    at h ⊢
  obtain ⟨z, hz, -⟩ := Finset.mem_image.1 h
  exact Finset.mem_image_of_mem _ (self_of_mem S l s z hz)

/-! #### Equivariance -/

lemma shift_inj {n : ℕ} (h : Lam) : Injective (Dart.shift (n := n) h) := fun a b e => by
  simpa [Dart.shift, Prod.ext_iff] using e

lemma links_sh (p : Pl) (h : Lam) (d : Dart S.n) :
    linksAt S.st (p + proj h) (d.shift h) =
      (linksAt S.st p d).map fun l => ⟨l.next.shift h, l.twin.shift h⟩ := by
  have : p + proj h - proj (d.2 + h) = p - proj d.2 := by rw [proj_add]; abel
  simp only [linksAt, Dart.shift, this, Option.map_map]
  congr 1; funext l; simp [Function.comp, Dart.shift, add_assoc]

lemma on_sh (p : Pl) (h : Lam) (d : Dart S.n) : On S (p + proj h) (d.shift h) ↔ On S p d := by
  simp [On, links_sh]

lemma nx_sh (p : Pl) (h : Lam) (d : Dart S.n) :
    nextAt S.st (p + proj h) (d.shift h) = (nextAt S.st p d).shift h := by
  simp only [nextAt, links_sh]; cases linksAt S.st p d <;> rfl

lemma tw_sh (p : Pl) (h : Lam) (d : Dart S.n) :
    twinAt S.st (p + proj h) (d.shift h) = (twinAt S.st p d).shift h := by
  simp only [twinAt, links_sh]; cases linksAt S.st p d <;> rfl

lemma ag_sh (p : Pl) (h : Lam) (k : ℕ) (d : Dart S.n) :
    Ag (nav S p) (nav S (p + proj h)) (Dart.shift h) k d :=
  Ag.of_all (V := nav S p) (W := nav S (p + proj h)) (φ := Dart.shift h) (nx_sh S p h)
    (fun d => by
      change prv _ _ = Dart.shift h (prv _ _)
      rw [prv, prv, per_map' (shift_inj h) (nx_sh S p h), iter_map (nx_sh S p h)])
    (tw_sh S p h) k d

/-! #### Locality -/

lemma lcl_links (d : Dart S.n) : Lcl o fun p => linksAt S.st p d :=
  (Lcl.shift (f := S.st d.1) (let ⟨L, hL⟩ := S.cut d.1; ⟨L, fun p q h => hL p q fun l hl =>
    bit_iff.1 (h l hl)⟩) d.2).map _

lemma lcl_on (d : Dart S.n) : Lcl o fun p => On S p d := (lcl_links S d).map fun l => (l.isSome : Prop)

lemma lcl_nx (d : Dart S.n) : Lcl o fun p => nextAt S.st p d :=
  (lcl_links S d).map fun l => (l.map Links.next).getD d

lemma lcl_tw (d : Dart S.n) : Lcl o fun p => twinAt S.st p d :=
  (lcl_links S d).map fun l => (l.map Links.twin).getD d

lemma lcl_iter (d : Dart S.n) : ∀ i, Lcl o fun p => (nextAt S.st p)^[i] d
  | 0 => Lcl.const d
  | i + 1 => ((lcl_iter d i).bind (F := fun e p => nextAt S.st p e) fun e _ => lcl_nx S e).congr
      fun p => (iterate_succ_apply' _ _ _).symm

lemma per_eq_of {α : Type} {f g : α → α} {x : α} {N : ℕ}
    (hf : 0 < minimalPeriod f x ∧ minimalPeriod f x ≤ N)
    (hg : 0 < minimalPeriod g x ∧ minimalPeriod g x ≤ N) (h : ∀ i ≤ N, f^[i] x = g^[i] x) :
    minimalPeriod g x = minimalPeriod f x := per_map (f := f) (g := g) (φ := id) injective_id hf.1 hf.2
      fun i hi => (h i hi).symm

lemma lcl_pv (d : Dart S.n) : Lcl o fun p => prv (nextAt S.st p) d := by
  obtain ⟨L, hL⟩ := Lcl.pi (F := fun (i : Fin (S.N + 1)) p => (nextAt S.st p)^[i.1] d)
    fun i => lcl_iter S d i
  refine ⟨L, fun p q hpq => ?_⟩
  have h : ∀ i ≤ S.N, (nextAt S.st p)^[i] d = (nextAt S.st q)^[i] d := fun i hi =>
    congrFun (hL p q hpq) ⟨i, by omega⟩
  simp only [prv]
  rw [per_eq_of (f := nextAt S.st p) (g := nextAt S.st q) (per_nav S p d).1 (per_nav S q d).1 h]
  exact h _ ((Nat.sub_le _ _).trans (per_nav S p d).1.2)

/-- Darts within `k` steps. -/
def ball (p : Pl) : ℕ → Dart S.n → Finset (Dart S.n)
  | 0, d => {d}
  | k + 1, d => insert d (ball p k ((nav S p).nx d) ∪ ball p k ((nav S p).pv d) ∪
      ball p k ((nav S p).tw d))

lemma self_ball (p : Pl) (k : ℕ) (d : Dart S.n) : d ∈ ball S p k d := by
  cases k <;> simp [ball]

lemma lcl_moves (e : Dart S.n) :
    Lcl o fun p => ((nav S p).nx e, (nav S p).pv e, (nav S p).tw e) :=
  (lcl_nx S e).map₂ ((lcl_pv S e).map₂ (lcl_tw S e) Prod.mk) Prod.mk

lemma lcl_ball : ∀ (k : ℕ) (d : Dart S.n), Lcl o fun p => ball S p k d
  | 0, d => Lcl.const _
  | k + 1, d => (lcl_moves S d).bind (F := fun m p => insert d (ball S p k m.1 ∪
      ball S p k m.2.1 ∪ ball S p k m.2.2)) fun m _ =>
      (((lcl_ball k m.1).map₂ (lcl_ball k m.2.1) (· ∪ ·)).map₂ (lcl_ball k m.2.2)
        (· ∪ ·)).map (insert d)

lemma ag_of_ball {p q : Pl} : ∀ (k : ℕ) (d : Dart S.n),
    (∀ e ∈ ball S p k d, (nav S p).nx e = (nav S q).nx e ∧ (nav S p).pv e = (nav S q).pv e ∧
      (nav S p).tw e = (nav S q).tw e) → Ag (nav S p) (nav S q) id k d
  | 0, _, _ => trivial
  | k + 1, d, h => by
    obtain ⟨h1, h2, h3⟩ := h d (self_ball S p _ d)
    exact ⟨⟨h1.symm, h2.symm, h3.symm⟩, ag_of_ball k _ fun e he => h e (by simp [ball, he]),
      ag_of_ball k _ fun e he => h e (by simp [ball, he]),
      ag_of_ball k _ fun e he => h e (by simp [ball, he])⟩

/-- A function of the navigation near `d` is local. -/
lemma lcl_rel (d : Dart S.n) (k : ℕ) : ∃ L : Finset Line, ∀ p q,
    (∀ l ∈ L, bit o l p = bit o l q) →
      On S p d = On S q d ∧ Ag (nav S p) (nav S q) id k d := by
  have hB : Lcl o fun p => (ball S p k d, fun e => if e ∈ ball S p k d then
      ((nav S p).nx e, (nav S p).pv e, (nav S p).tw e) else (e, e, e)) :=
    (lcl_ball S k d).bind (F := fun B p => (B, fun e => if e ∈ B then
      ((nav S p).nx e, (nav S p).pv e, (nav S p).tw e) else (e, e, e))) fun B _ =>
      Lcl.congr ((Lcl.finset B fun e _ => lcl_moves S e).map fun v => (B, fun e =>
        if he : e ∈ B then v ⟨e, he⟩ else (e, e, e))) fun p => by simp
  obtain ⟨L, hL⟩ := (lcl_on S d).map₂ hB Prod.mk
  refine ⟨L, fun p q hpq => ?_⟩
  obtain ⟨h1, h2⟩ := Prod.mk.inj (hL p q hpq)
  obtain ⟨h2, h3⟩ := Prod.mk.inj h2
  refine ⟨h1, ?_⟩
  refine ag_of_ball S k d fun e he => ?_
  have := congrFun h3 e
  rw [if_pos he, if_pos (h2 ▸ he)] at this
  simpa using this

lemma lcl_ag {A : Type*} (d : Dart S.n) (k : ℕ) {f : Pl → A}
    (h : ∀ p q, On S p d = On S q d → Ag (nav S p) (nav S q) id k d → f p = f q) :
    Lcl o f := let ⟨L, hL⟩ := lcl_rel S d k; ⟨L, fun p q e => h p q (hL p q e).1 (hL p q e).2⟩

lemma bnd_on (t : Fin S.n) : Bnd fun p => On S p (t, 0) :=
  Bnd.mono (P := fun p => On S p (t, 0)) (S.bdd t) fun p hp => by simpa [On, linksAt] using hp

end Surf2

end GapLabelling.Arith.Dat
end
end
