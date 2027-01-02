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

public import HomologyGrowth.CheapRebuilding.Coinv

@[expose] public section

/-!
# The bar resolution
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
open Cx Shared
variable {α : Type} {G : Type} [Group G]

theorem bdL_ofFn {n : ℕ} (v : Fin (n + 1) → α) :
    bdL (List.ofFn v) = ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • bs (List.ofFn (v ∘ i.succAbove)) := by
  induction n with
  | zero => simp [List.ofFn_succ, bdL_cons, bdL]
  | succ n ih =>
    rw [List.ofFn_succ, bdL_cons, ih, Fin.sum_univ_succ (n := n + 1), map_sum, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, push_single, List.ofFn_succ (f := v ∘ i.succ.succAbove)]
      simp [pow_succ]; rfl

theorem exists_ofFn {l : List α} (hl : l ≠ []) : ∃ n, ∃ v : Fin (n + 1) → α, List.ofFn v = l := by
  rcases l with _ | ⟨a, l⟩
  · exact absurd rfl hl
  · exact ⟨l.length, (a :: l).get, List.ofFn_get _⟩

theorem ofFn_inj'' {n m : ℕ} {v : Fin n → α} {w : Fin m → α} (h : List.ofFn v = List.ofFn w) :
    (⟨n, v⟩ : Σ n, Fin n → α) = ⟨m, w⟩ := List.ofFn_inj'.1 h

variable (G) in
/-- The homogeneous bar resolution. -/
abbrev bar : Cx G := lcx (Act.of G G)

theorem bar_free : (bar G).Free := fun (l : List G) hl g e => by
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil l fun e => hl (by change l.length = 0; simp [e])
  simpa [Act.of] using (mem_lcx_stab _ l g).1 e a ha

theorem bar_ex (k : ℕ) : (bar G).Ex k := fun r _ z hz hd =>
  ⟨push (List.cons (1 : G)) z, supp_push _ hz fun l hl => by
    change List.length l = r at hl; change List.length _ = _; simp [hl],
   by change bd G _ = _; change bd G z = 0 at hd; rw [bd_cons, hd]; simp⟩

variable (G) in
/-- Basis of the inhomogeneous bar complex. -/
abbrev BarI := Σ n : ℕ, Fin n → G

def barDeg (x : BarI G) : ℕ := x.1 + 1

/-- The inhomogeneous differential. -/
def barD1 {n : ℕ} (g : Fin (n + 1) → G) : Ch (BarI G) :=
  bs ⟨n, fun i => g i.succ⟩ + ∑ j : Fin (n + 1),
    (-1 : ℤ) ^ ((j : ℕ) + 1) • bs ⟨n, Fin.contractNth j (· * ·) g⟩

def barD : Mp (BarI G) (BarI G) := lin fun x => match x with
  | ⟨0, _⟩ => 0
  | ⟨_ + 1, g⟩ => barD1 g

@[simp] theorem barD_zero (g : Fin 0 → G) : barD (bs (⟨0, g⟩ : BarI G)) = 0 := by simp [barD]
@[simp] theorem barD_succ {n : ℕ} (g : Fin (n + 1) → G) :
    barD (bs (⟨n + 1, g⟩ : BarI G)) = barD1 g := by simp [barD]

/-- Successive differences. -/
def diffs {n : ℕ} (v : Fin (n + 1) → G) : Fin n → G := fun i => (v i.castSucc)⁻¹ * v i.succ

theorem diffs_pp {n : ℕ} (g : Fin n → G) : diffs (Fin.partialProd g) = g :=
  funext (Fin.partialProd_right_inv g)

theorem diffs_mul {n : ℕ} (a : G) (v : Fin (n + 1) → G) : diffs (fun i => a * v i) = diffs v :=
  funext fun i => by simp [diffs, mul_assoc]

def barQ1 (l : List G) : Ch (BarI G) :=
  if h : ∃ n, ∃ v : Fin (n + 1) → G, List.ofFn v = l then
    bs ⟨h.choose, diffs h.choose_spec.choose⟩ else 0

theorem barQ1_ofFn {n : ℕ} (v : Fin (n + 1) → G) : barQ1 (List.ofFn v) = bs ⟨n, diffs v⟩ := by
  have h : ∃ n, ∃ v' : Fin (n + 1) → G, List.ofFn v' = List.ofFn v := ⟨n, v, rfl⟩
  rw [barQ1, dite_eq_left h]
  have key : ∀ (m : ℕ) (w : Fin (m + 1) → G), List.ofFn w = List.ofFn v →
      bs (⟨m, diffs w⟩ : BarI G) = bs ⟨n, diffs v⟩ := fun m w e => by
    obtain rfl : m = n := by simpa using congrArg List.length e
    rw [List.ofFn_injective e]
  exact key _ _ h.choose_spec.choose_spec

theorem barQ1_nil : barQ1 ([] : List G) = 0 := by
  rw [barQ1, dite_eq_right]
  rintro ⟨n, v, e⟩; simp at e

def barQ : Mp (List G) (BarI G) := lin barQ1

@[simp] theorem barQ_bs (l : List G) : barQ (bs l) = barQ1 l := by simp [barQ]

def barS (x : BarI G) : List G := List.ofFn (Fin.partialProd x.2)

theorem barQ_smul_ofFn {n : ℕ} (a : G) (v : Fin (n + 1) → G) :
    barQ1 (List.ofFn fun i => a * v i) = barQ1 (List.ofFn v) := by
  rw [barQ1_ofFn, barQ1_ofFn, diffs_mul]

theorem barD_barS (x : BarI G) : barD (bs x) = barQ (bd G (bs (barS x))) := by
  obtain ⟨_ | n, g⟩ := x
  · rw [barD_zero, barS, bd_bs, List.ofFn_succ, bdL_cons]; simp [bdL, barQ1_nil]
  · rw [barD_succ, barS, bd_bs, bdL_ofFn, Fin.sum_univ_succ, map_add, map_sum, barD1]
    congr 1
    · rw [Fin.val_zero, pow_zero, one_smul, barQ_bs, Fin.succAbove_zero,
        show Fin.partialProd g ∘ Fin.succ = fun i => g 0 * Fin.partialProd (Fin.tail g) i from
          funext (Fin.partialProd_succ' g), barQ_smul_ofFn, barQ1_ofFn, diffs_pp]; rfl
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, barQ_bs, ← Fin.partialProd_contractNth, barQ1_ofFn, diffs_pp]; rfl

theorem bar_sm (a : G) {n : ℕ} (v : Fin n → G) :
    (List.ofFn v).map (a * ·) = List.ofFn fun i => a * v i := (List.ofFn_comp' _ _).symm

theorem bar_surj {l : List G} (hl : l ≠ []) :
    ∃ x : BarI G, ∃ a : G, (barS x).map (a * ·) = l := by
  obtain ⟨n, v, rfl⟩ := exists_ofFn hl
  refine ⟨⟨n, diffs v⟩, v 0, ?_⟩
  rw [barS, bar_sm]
  exact congrArg List.ofFn (Fin.partialProd_left_inv v)

theorem barQ_inv (a : G) (c : Ch (List G)) : barQ (push (List.map (a * ·)) c) = barQ c :=
  mp_apply_ext (f := barQ ∘ₗ push (List.map (a * ·))) (fun l => by
    simp only [LinearMap.comp_apply, push_single, barQ_bs]
    by_cases hl : l = []
    · subst hl; rfl
    · obtain ⟨n, v, rfl⟩ := exists_ofFn hl
      rw [bar_sm, barQ_smul_ofFn]) c

theorem barQ_map (a : G) (l : List G) : barQ (bs (l.map (a * ·))) = barQ (bs l) := by
  simpa using barQ_inv a (bs l)

theorem barD_barQ (c : Ch (List G)) : barD (barQ c) = barQ (bd G c) :=
  mp_apply_ext (f := barD ∘ₗ barQ) (g := barQ ∘ₗ bd G) (fun l => by
    simp only [LinearMap.comp_apply]
    by_cases hl : l = []
    · subst hl; simp [barQ1_nil, bdL]
    · obtain ⟨x, a, rfl⟩ := bar_surj hl
      rw [barQ_map, bd_bs, bdL_map, barQ_inv, ← bd_bs,
        ← barD_barS, barQ_bs, barS, barQ1_ofFn, diffs_pp]) c

theorem barD_cx : IsCx (barDeg (G := G)) barD := by
  refine isCx_of (fun ⟨n, g⟩ => ⟨fun h => by simp [barDeg] at h, fun r hr => ?_⟩) fun x => ?_
  · obtain rfl : n = r := by simpa [barDeg] using hr
    rcases n with _ | n
    · rw [barD_zero]; exact Supp.zero
    · rw [barD_succ]
      exact (Supp.single (p := fun x => barDeg x = n + 1) rfl 1).add
        (Supp.sum _ _ fun j _ => (Supp.single (p := fun x => barDeg x = n + 1) rfl 1).smul _)
  · rw [barD_barS, barD_barQ, isCx_bd.sq, map_zero]

variable (G) in
def coinvBar : Coinv (bar G) (BarI G) where
  q := barQ
  s := barS
  deg := barDeg
  d := barD
  cx := barD_cx
  sdeg x := List.length_ofFn
  pos x := Nat.succ_ne_zero _
  qs x := by
    change barQ (bs (barS x)) = _
    rw [barQ_bs, barS, barQ1_ofFn, diffs_pp]
  inv a l := by
    have := barQ_inv a (bs l)
    rwa [push_single] at this
  surj l hl := bar_surj fun e => hl (by change List.length l = 0; rw [e]; rfl)
  zero l hl := by
    change barQ (bs l) = 0
    rw [List.eq_nil_of_length_eq_zero hl, barQ_bs, barQ1_nil]
  comm := barD_barS

end
end CheapRebuilding
