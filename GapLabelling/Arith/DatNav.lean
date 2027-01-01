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

public import GapLabelling.Arith.DatSem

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

/-! ### Transport of cycles -/

section Cyc
variable {D E : Type} {f : D → D} {g : E → E} {φ : D → E}

lemma per_map (hφ : Injective φ) {d : D} {N : ℕ} (h0 : 0 < minimalPeriod f d)
    (hN : minimalPeriod f d ≤ N) (h : ∀ i ≤ N, g^[i] (φ d) = φ (f^[i] d)) :
    minimalPeriod g (φ d) = minimalPeriod f d := by
  have hp : IsPeriodicPt g (minimalPeriod f d) (φ d) := by
    change g^[_] _ = _; rw [h _ hN, iterate_minimalPeriod]
  refine le_antisymm (hp.minimalPeriod_le h0) ?_
  have hq : IsPeriodicPt f (minimalPeriod g (φ d)) d := hφ (by
    rw [← h _ ((hp.minimalPeriod_le h0).trans hN)]; exact iterate_minimalPeriod)
  exact hq.minimalPeriod_le (hp.minimalPeriod_pos h0)

lemma cyc_map [DecidableEq D] [DecidableEq E] (hφ : Injective φ) {d : D} {N : ℕ}
    (h0 : 0 < minimalPeriod f d) (hN : minimalPeriod f d ≤ N)
    (h : ∀ i ≤ N, g^[i] (φ d) = φ (f^[i] d)) : cyc g (φ d) = (cyc f d).image φ := by
  rw [cyc, cyc, per_map hφ h0 hN h, Finset.image_image]
  exact Finset.image_congr fun i hi => h i ((Finset.mem_range.1 hi).le.trans hN)

end Cyc

/-! ### Local agreement of navigations -/

/-- `φ` intertwines `V` and `W` for `k` steps around `d`. -/
def Ag {D E : Type} (V : Nav D) (W : Nav E) (φ : D → E) : ℕ → D → Prop
  | 0, _ => True
  | k + 1, d => (W.nx (φ d) = φ (V.nx d) ∧ W.pv (φ d) = φ (V.pv d) ∧ W.tw (φ d) = φ (V.tw d)) ∧
      Ag V W φ k (V.nx d) ∧ Ag V W φ k (V.pv d) ∧ Ag V W φ k (V.tw d)

def cmap {D E : Type} (φ : D → E) (c : Cell D) : Cell E := (φ c.1, c.2)

lemma cmap_inj {D E : Type} {φ : D → E} (hφ : Injective φ) : Injective (cmap φ) :=
  fun _ _ h => Prod.ext (hφ (congrArg (·.1) h)) (congrArg (·.2) h : _ = _)

/-- Cycles through `d` have length in `[1, N]`. -/
def Per {D : Type} (V : Nav D) (N : ℕ) (d : D) : Prop :=
  (0 < minimalPeriod V.nx d ∧ minimalPeriod V.nx d ≤ N) ∧
    (0 < minimalPeriod V.rot d ∧ minimalPeriod V.rot d ≤ N)

def mvN {D : Type} (V : Nav D) : Mv → D → D
  | .h, d => d
  | .rot, d => V.rot d
  | .nx, d => V.nx d
  | .pv, d => V.pv d
  | .ri, d => V.rinv d

lemma nb_loc {D : Type} (V : Nav D) (d : D) (i j t : Fin 4) :
    V.nb (d, i, j) t = ((mvN V (loc i j t).1 d, (loc i j t).2.1), (loc i j t).2.2) := by
  simp only [Nav.nb, loc]
  split_ifs <;> rfl

namespace Ag
variable {D E : Type} {V : Nav D} {W : Nav E} {φ : D → E}

lemma mono : ∀ {k m : ℕ} {d : D}, m ≤ k → Ag V W φ k d → Ag V W φ m d
  | _, 0, _, _, _ => trivial
  | 0, _ + 1, _, h, _ => absurd h (by omega)
  | _ + 1, _ + 1, _, h, a => ⟨a.1, mono (Nat.le_of_succ_le_succ h) a.2.1,
      mono (Nat.le_of_succ_le_succ h) a.2.2.1, mono (Nat.le_of_succ_le_succ h) a.2.2.2⟩

lemma of_all (h1 : ∀ d, W.nx (φ d) = φ (V.nx d)) (h2 : ∀ d, W.pv (φ d) = φ (V.pv d))
    (h3 : ∀ d, W.tw (φ d) = φ (V.tw d)) : ∀ k d, Ag V W φ k d
  | 0, _ => trivial
  | k + 1, d => ⟨⟨h1 d, h2 d, h3 d⟩, of_all h1 h2 h3 k _, of_all h1 h2 h3 k _, of_all h1 h2 h3 k _⟩

lemma nx {k : ℕ} {d : D} (a : Ag V W φ (k + 1) d) : W.nx (φ d) = φ (V.nx d) ∧ Ag V W φ k (V.nx d) :=
  ⟨a.1.1, a.2.1⟩
lemma pv {k : ℕ} {d : D} (a : Ag V W φ (k + 1) d) : W.pv (φ d) = φ (V.pv d) ∧ Ag V W φ k (V.pv d) :=
  ⟨a.1.2.1, a.2.2.1⟩
lemma tw {k : ℕ} {d : D} (a : Ag V W φ (k + 1) d) : W.tw (φ d) = φ (V.tw d) ∧ Ag V W φ k (V.tw d) :=
  ⟨a.1.2.2, a.2.2.2⟩
lemma rot {k : ℕ} {d : D} (a : Ag V W φ (k + 2) d) :
    W.rot (φ d) = φ (V.rot d) ∧ Ag V W φ k (V.rot d) := by
  unfold Nav.rot; rw [a.tw.1]; exact a.tw.2.nx
lemma rinv {k : ℕ} {d : D} (a : Ag V W φ (k + 2) d) :
    W.rinv (φ d) = φ (V.rinv d) ∧ Ag V W φ k (V.rinv d) := by
  unfold Nav.rinv; rw [a.pv.1]; exact a.pv.2.tw

lemma iter {f : D → D} {g : E → E}
    (hf : ∀ k d, Ag V W φ (k + 2) d → g (φ d) = φ (f d) ∧ Ag V W φ k (f d)) {k : ℕ} :
    ∀ (i : ℕ) {d : D}, Ag V W φ (k + 2 * i) d → g^[i] (φ d) = φ (f^[i] d) ∧ Ag V W φ k (f^[i] d)
  | 0, _, a => ⟨rfl, a⟩
  | i + 1, d, a => by
    rw [iterate_succ_apply, iterate_succ_apply, (hf _ _ a).1]
    exact iter hf i (hf _ _ a).2

lemma iter_nx {k d} (a : Ag V W φ (k + 2) d) : W.nx (φ d) = φ (V.nx d) ∧ Ag V W φ k (V.nx d) :=
  ⟨a.nx.1, a.nx.2.mono (Nat.le_succ _)⟩

lemma go {k : ℕ} {d : D} (a : Ag V W φ (k + 2) d) (t : Stp) :
    W.go t (φ d) = φ (V.go t d) ∧ Ag V W φ k (V.go t d) := by
  cases t
  · exact ⟨rfl, a.mono (by omega)⟩
  · exact ⟨a.pv.1, a.pv.2.mono (by omega)⟩
  · exact a.rinv

lemma mv {k : ℕ} {d : D} (a : Ag V W φ (k + 2) d) (m : Mv) :
    mvN W m (φ d) = φ (mvN V m d) ∧ Ag V W φ k (mvN V m d) := by
  cases m
  · exact ⟨rfl, a.mono (by omega)⟩
  · exact a.rot
  · exact ⟨a.nx.1, a.nx.2.mono (by omega)⟩
  · exact ⟨a.pv.1, a.pv.2.mono (by omega)⟩
  · exact a.rinv

lemma nb {k : ℕ} {c : Cell D} (a : Ag V W φ (k + 2) c.1) (t : Fin 4) :
    W.nb (cmap φ c) t = (cmap φ (V.nb c t).1, (V.nb c t).2) ∧ Ag V W φ k (V.nb c t).1.1 := by
  obtain ⟨d, i, j⟩ := c
  simp only [cmap, nb_loc, (a.mv _).1]
  exact ⟨trivial, (a.mv _).2⟩

end Ag


lemma grid_map {D E : Type} [DecidableEq D] [DecidableEq E] (φ : D → E) (ds : Finset D)
    (P : Fin 4 → Fin 4 → Prop) [∀ i j, Decidable (P i j)] :
    grid (ds.image φ) P = (grid ds P).image (cmap φ) := by
  ext ⟨e, i, j⟩
  simp only [mem_grid, Finset.mem_image, cmap, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨⟨d, hd, rfl⟩, h⟩; exact ⟨d, i, j, ⟨hd, h⟩, rfl, rfl, rfl⟩
  · rintro ⟨d, _, _, ⟨hd, h⟩, rfl, rfl, rfl⟩; exact ⟨⟨d, hd, rfl⟩, h⟩

/-- The darts carrying squares of a patch. -/
def darts {D : Type} [DecidableEq D] (V : Nav D) : Kind → D → Finset D
  | .N, d => cyc V.rot d
  | .F, d => cyc V.nx d
  | .E, d => {d, V.tw d, V.nx d, V.nx (V.tw d)}
  | .NE, d => {d, V.rot d}
  | .EF, d => {d, V.nx d}
  | _, d => {d}

lemma mem_darts {D : Type} [DecidableEq D] {V : Nav D} {k : Kind} {d : D} {c : Cell D}
    (h : c ∈ V.cells k d) : c.1 ∈ darts V k d := by
  cases k <;> simp only [Nav.cells, darts, mem_grid, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton] at h ⊢ <;> tauto

namespace Ag
variable {D E : Type} [DecidableEq D] [DecidableEq E] {V : Nav D} {W : Nav E} {φ : D → E}
  {N : ℕ}

lemma cells (hφ : Injective φ) {k : ℕ} {d : D} (a : Ag V W φ (k + 2 * N + 2) d) (hp : Per V N d)
    (K : Kind) : W.cells K (φ d) = (V.cells K d).image (cmap φ) ∧
      ∀ e ∈ darts V K d, Ag V W φ k e := by
  have a2 : Ag V W φ (k + 2) d := a.mono (by omega)
  have a0 : Ag V W φ k d := a.mono (by omega)
  have hr : ∀ i ≤ N, W.rot^[i] (φ d) = φ (V.rot^[i] d) ∧ Ag V W φ k (V.rot^[i] d) :=
    fun i hi => iter (fun _ _ => rot) i (a.mono (by omega))
  have hn : ∀ i ≤ N, W.nx^[i] (φ d) = φ (V.nx^[i] d) ∧ Ag V W φ k (V.nx^[i] d) :=
    fun i hi => iter (fun _ _ => iter_nx) i (a.mono (by omega))
  have hc : ∀ (f : D → D), minimalPeriod f d ≤ N → (∀ i ≤ N, Ag V W φ k (f^[i] d)) →
      ∀ e ∈ cyc f d, Ag V W φ k e := by
    intro f hf h e he
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 he
    exact h i ((Finset.mem_range.1 hi).le.trans hf)
  cases K <;> simp only [Nav.cells, darts, Finset.image_union, ← grid_map, Finset.image_insert,
    Finset.image_singleton]
  · rw [cyc_map hφ hp.2.1 hp.2.2 fun i hi => (hr i hi).1]
    exact ⟨rfl, hc _ hp.2.2 fun i hi => (hr i hi).2⟩
  · rw [a.tw.1, a.nx.1, a.tw.2.nx.1]
    refine ⟨rfl, fun e he => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    exacts [a0, a2.tw.2.mono (by omega), a2.nx.2.mono (by omega), a2.tw.2.nx.2]
  · rw [cyc_map hφ hp.1.1 hp.1.2 fun i hi => (hn i hi).1]
    exact ⟨rfl, hc _ hp.1.2 fun i hi => (hn i hi).2⟩
  · rw [a2.rot.1]
    refine ⟨rfl, fun e he => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    exacts [a0, a2.rot.2]
  · rw [a2.nx.1]
    refine ⟨rfl, fun e he => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    exacts [a0, a2.nx.2.mono (by omega)]
  all_goals exact ⟨trivial, fun e he => by rw [Finset.mem_singleton.1 he]; exact a0⟩

end Ag

/-- Radius needed around a dart. -/
def rad (N : ℕ) : ℕ := 2 + 2 * N + 2 + 2

lemma Ag.pat {D E : Type} [DecidableEq D] [DecidableEq E] {V : Nav D} {W : Nav E} {φ : D → E}
    {N : ℕ} (hφ : Injective φ) {c : Cell D} (a : Ag V W φ (rad N) c.1)
    (hp : ∀ t, Per V N (V.go t c.1)) (l s : Fin 3) :
    W.pat l s (cmap φ c) = (V.pat l s c).image (cmap φ) ∧
      PatchIso V.nb (V.pat l s c) W.nb (W.pat l s (cmap φ c)) (cmap φ) ∧
      ∀ y ∈ V.pat l s c, Ag V W φ 2 y.1 := by
  have key : W.pat l s (cmap φ c) = (V.pat l s c).image (cmap φ) ∧
      ∀ y ∈ V.pat l s c, Ag V W φ 2 y.1 := by
    simp only [Nav.pat, cmap]
    rcases slot l s c.2.1 c.2.2 with _ | ⟨K, t⟩
    · simp
    · simp only [(a.go t).1]
      obtain ⟨h1, h2⟩ := (a.go t).2.cells hφ (hp t) K
      exact ⟨h1, fun y hy => h2 _ (mem_darts hy)⟩
  obtain ⟨h1, h2⟩ := key
  refine ⟨h1, ⟨(cmap_inj hφ).injOn, fun x hx => ?_, fun x hx => ?_, fun x hx t => ?_,
    fun x hx t _ => ((h2 x hx).nb t).1⟩, h2⟩
  · rw [h1] at hx; exact Finset.mem_image.1 hx
  · rw [h1]; exact Finset.mem_image_of_mem _ hx
  · rw [h1, ((h2 x hx).nb t).1, (cmap_inj hφ).mem_finset_image]

/-- Entry of a patch operator. -/
def pent {D : Type} [DecidableEq D] {M : Sq} (L : LocFam M) (V : Nav D) (k : PK) (l s : Fin 3)
    (c y : Cell D) : FOp :=
  if y ∈ V.pat l s c then k.blk (V.pat l s c) (L.ops V.nb (V.pat l s c)) c y else 0

lemma pent_map {D E : Type} [DecidableEq D] [DecidableEq E] {M : Sq} (L : LocFam M)
    {V : Nav D} {W : Nav E} {φ : D → E} {N : ℕ} (hφ : Injective φ) {c : Cell D}
    (a : Ag V W φ (rad N) c.1) (hp : ∀ t, Per V N (V.go t c.1))
    (hc : ∀ l s y, y ∈ V.pat l s c → c ∈ V.pat l s c) (k : PK) (l s : Fin 3) (y : Cell D) :
    pent L W k l s (cmap φ c) (cmap φ y) = pent L V k l s c y := by
  obtain ⟨h1, h2, -⟩ := a.pat hφ hp l s
  unfold pent
  by_cases hy : y ∈ V.pat l s c
  · rw [if_pos hy, if_pos (h2.maps y hy)]
    obtain ⟨e1, e2, e3, e4, e5⟩ := L.iso _ _ _ _ _ h2 c (hc l s y hy) y hy
    cases k <;> simp only [PK.blk, e1, e2, e3, e4, e5]
    rw [h1, Finset.card_image_of_injective _ (cmap_inj hφ)]
  · rw [if_neg hy, if_neg (by rwa [h1, (cmap_inj hφ).mem_finset_image])]

end GapLabelling.Arith.Dat
end
end
