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

public import CriticalFPP.Local

/-!
# Geometry and connectivity on the lattice

Boxes, open connectivity inside finite sets, lattice automorphisms and measurability.
-/

@[expose] public section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace CriticalFPP.Proof
open Finset Real MeasureTheory ProbabilityTheory Filter Topology Relation
open Classical

noncomputable section

instance (d : ℕ) : Countable (Edge d) := inferInstanceAs (Countable {e : Sym2 (Site d) // _})

section Geo
variable {d : ℕ}

lemma perc_eq (d : ℕ) (p : ℝ) : perc d p = pm (Edge d) p := rfl

/-- Directions. -/
abbrev Dir (d : ℕ) := Fin d × Bool

def sg (b : Bool) : ℤ := if b then 1 else -1

def mv (x : Site d) (a : Dir d) : Site d := fun i => if i = a.1 then x i + sg a.2 else x i

def rev (a : Dir d) : Dir d := (a.1, !a.2)

@[simp] lemma mv_self (x : Site d) (a : Dir d) : mv x a a.1 = x a.1 + sg a.2 := by simp [mv]
lemma mv_ne (x : Site d) (a : Dir d) {i : Fin d} (h : i ≠ a.1) : mv x a i = x i := by simp [mv, h]
@[simp] lemma mv_rev (x : Site d) (a : Dir d) : mv (mv x a) (rev a) = x := by
  funext i; obtain ⟨j, b⟩ := a; by_cases h : i = j
  · subst h; cases b <;> simp [mv, rev, sg]
  · simp [mv, rev, h]

lemma adj_mv (x : Site d) (a : Dir d) : Adj x (mv x a) := by
  unfold Adj
  rw [sum_eq_single a.1]
  · cases h : a.2 <;> simp [sg, h]
  · intro i _ hi; simp [mv_ne x a hi]
  · simp

lemma adj_symm {x y : Site d} (h : Adj x y) : Adj y x := by
  unfold Adj at *; rwa [sum_congr rfl fun i _ => show (y i - x i).natAbs = (x i - y i).natAbs by omega]

lemma exists_mv {x y : Site d} (h : Adj x y) : ∃ a, y = mv x a := by
  unfold Adj at h
  obtain ⟨i, _, hi⟩ : ∃ i ∈ (univ : Finset (Fin d)), (x i - y i).natAbs ≠ 0 := by
    by_contra hc
    simp only [not_exists, not_and, not_not] at hc
    rw [sum_eq_zero hc] at h; omega
  rw [← add_sum_erase _ _ (mem_univ i)] at h
  have h1 : (x i - y i).natAbs = 1 := by omega
  have h2 : ∀ j ∈ univ.erase i, (x j - y j).natAbs = 0 :=
    sum_eq_zero_iff.1 (by omega)
  refine ⟨(i, decide (y i = x i + 1)), funext fun j => ?_⟩
  by_cases hj : j = i
  · subst hj; simp only [mv, sg, ite_true, decide_eq_true_eq]
    split_ifs with hc <;> omega
  · rw [mv_ne _ _ hj]; have := h2 j (mem_erase.2 ⟨hj, mem_univ _⟩); omega

lemma mv_inj {x : Site d} {a b : Dir d} (h : mv x a = mv x b) : a = b := by
  obtain ⟨i, s⟩ := a; obtain ⟨j, t⟩ := b
  have h1 := congrFun h i
  by_cases hij : i = j
  · subst hij; cases s <;> cases t <;> simp [mv, sg] at h1 ⊢ <;> omega
  · cases s <;> simp [mv, sg, hij] at h1

def edg {x y : Site d} (h : Adj x y) : Edge d := ⟨s(x, y), x, y, rfl, h⟩

lemma edg_symm {x y : Site d} (h : Adj x y) : edg (adj_symm h) = edg h :=
  Subtype.ext Sym2.eq_swap

lemma edg_eq {x y x' y' : Site d} (h : Adj x y) (h' : Adj x' y') :
    edg h = edg h' ↔ (x = x' ∧ y = y') ∨ (x = y' ∧ y = x') := by
  rw [← Sym2.eq_iff]; exact Subtype.mk_eq_mk

def E1 (x : Site d) (a : Dir d) : Edge d := edg (adj_mv x a)

lemma E1_rev (x : Site d) (a : Dir d) : E1 (mv x a) (rev a) = E1 x a := by
  unfold E1; rw [edg_eq]; right; simp

/-! ### Sup norm and boxes -/

lemma supNorm_le {x : Site d} {n : ℕ} : supNorm x ≤ n ↔ ∀ i, (x i).natAbs ≤ n := by
  simp [supNorm]

lemma le_supNorm (x : Site d) (i : Fin d) : (x i).natAbs ≤ supNorm x :=
  le_sup (f := fun i => (x i).natAbs) (mem_univ i)

lemma exists_supNorm [NeZero d] (x : Site d) : ∃ i, (x i).natAbs = supNorm x := by
  obtain ⟨i, _, hi⟩ := exists_mem_eq_sup univ univ_nonempty fun i => (x i).natAbs
  exact ⟨i, hi.symm⟩

@[simp] lemma supNorm_zero : supNorm (0 : Site d) = 0 := by simp [supNorm]

lemma adj_close {x y : Site d} (h : Adj x y) (i : Fin d) : (x i - y i).natAbs ≤ 1 :=
  h ▸ single_le_sum (f := fun i => (x i - y i).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)

lemma supNorm_adj {x y : Site d} (h : Adj x y) : supNorm y ≤ supNorm x + 1 :=
  supNorm_le.2 fun i => by have := adj_close h i; have := le_supNorm x i; omega

lemma supNorm_sub_comm (x y : Site d) : supNorm (x - y) = supNorm (y - x) := by
  unfold supNorm; congr 1; funext i; simp only [Pi.sub_apply]; omega

lemma supNorm_tri (x y z : Site d) : supNorm (x - z) ≤ supNorm (x - y) + supNorm (y - z) :=
  supNorm_le.2 fun i => by
    have := le_supNorm (x - y) i; have := le_supNorm (y - z) i
    simp only [Pi.sub_apply] at *; omega

lemma supNorm_sub_le (x y : Site d) : supNorm (x - y) ≤ supNorm x + supNorm y := by
  have := supNorm_tri x 0 y
  rwa [sub_zero, supNorm_sub_comm 0, sub_zero] at this

lemma supNorm_add_le (x y : Site d) : supNorm (x + y) ≤ supNorm x + supNorm y :=
  supNorm_le.2 fun i => by
    have := le_supNorm x i; have := le_supNorm y i
    simp only [Pi.add_apply]; omega

/-- The box of radius `n` around `c`. -/
def bx (c : Site d) (n : ℕ) : Finset (Site d) :=
  Fintype.piFinset fun i => Icc (c i - n) (c i + n)

lemma mem_bx {c x : Site d} {n : ℕ} : x ∈ bx c n ↔ supNorm (x - c) ≤ n := by
  simp only [bx, Fintype.mem_piFinset, mem_Icc, supNorm_le, Pi.sub_apply]
  exact forall_congr' fun i => by omega

lemma mem_bx0 {x : Site d} {n : ℕ} : x ∈ bx 0 n ↔ supNorm x ≤ n := by rw [mem_bx, sub_zero]

lemma card_bx (c : Site d) (n : ℕ) : (bx c n).card = (2 * n + 1) ^ d := by
  unfold bx
  rw [Fintype.card_piFinset, prod_congr rfl (g := fun _ => 2 * n + 1) fun i _ => by
    rw [Int.card_Icc]; omega]
  simp

/-! ### Walks -/

def lst (ω : Config d) (x y : Site d) (c : ℕ) : Prop :=
  ∃ h : Adj x y, (if ω (edg h) then 0 else 1) = c

lemma lw_to_path {ω : Config d} {x y : Site d} {c : ℕ} (h : LatticeWalk ω x y c) :
    Path (lst ω) x y c := by
  induction h with
  | nil x => exact Path.nil x
  | cons h _ ih => exact Path.cons ⟨h, rfl⟩ ih

lemma path_to_lw {ω : Config d} {x y : Site d} {c : ℕ} (h : Path (lst ω) x y c) :
    LatticeWalk ω x y c := by
  induction h with
  | nil x => exact LatticeWalk.nil x
  | cons hs _ ih => obtain ⟨h, rfl⟩ := hs; exact LatticeWalk.cons h ih

lemma latticeTime_eq (ω : Config d) (A : Set (Site d)) :
    latticeTime ω A = dist (lst ω) {0} A := by
  unfold latticeTime dist
  simp only [Set.mem_singleton_iff, exists_eq_left,
    show ∀ x y c, LatticeWalk ω x y c ↔ Path (lst ω) x y c from
      fun _ _ _ => ⟨lw_to_path, path_to_lw⟩]

/-! ### Restricted open connectivity -/

/-- Open steps allowed by `ok`. -/
def ost (ω : Config d) (ok : Site d → Site d → Prop) (x y : Site d) : Prop :=
  ∃ h : Adj x y, ok x y ∧ ω (edg h) = true

def Rch (ω : Config d) (ok : Site d → Site d → Prop) (x y : Site d) : Prop :=
  ReflTransGen (ost ω ok) x y

/-- Steps inside `U`. -/
def ins (U : Set (Site d)) (x y : Site d) : Prop := x ∈ U ∧ y ∈ U

lemma Rch.mono {ω ω' : Config d} {ok ok' : Site d → Site d → Prop} {x y : Site d}
    (h : ∀ x y (a : Adj x y), ok x y → ω (edg a) = true → ok' x y ∧ ω' (edg a) = true)
    (hr : Rch ω ok x y) : Rch ω' ok' x y := by
  induction hr with
  | refl => exact ReflTransGen.refl
  | tail _ hs ih => obtain ⟨a, h1, h2⟩ := hs; exact ih.tail ⟨a, h _ _ a h1 h2⟩

lemma Rch.incr {ok : Site d → Site d → Prop} (x y : Site d) : Incr fun ω => Rch ω ok x y :=
  fun _ _ h => Rch.mono fun _ _ a h1 h2 => ⟨h1, h _ h2⟩

lemma Rch.dep {ok : Site d → Site d → Prop} {s : Set (Edge d)}
    (hs : ∀ x y (a : Adj x y), ok x y → edg a ∈ s) (x y : Site d) : Dep s fun ω => Rch ω ok x y :=
  fun _ _ H => propext ⟨Rch.mono fun x y a h1 h2 => ⟨h1, H _ (hs x y a h1) ▸ h2⟩,
    Rch.mono fun x y a h1 h2 => ⟨h1, (H _ (hs x y a h1)).symm ▸ h2⟩⟩

lemma Rch.trans {ω : Config d} {ok : Site d → Site d → Prop} {x y z : Site d}
    (h : Rch ω ok x y) (h' : Rch ω ok y z) : Rch ω ok x z := ReflTransGen.trans h h'

lemma Rch.single {ω : Config d} {ok : Site d → Site d → Prop} {x y : Site d} (a : Adj x y)
    (h1 : ok x y) (h2 : ω (edg a) = true) : Rch ω ok x y := ReflTransGen.single ⟨a, h1, h2⟩

lemma Rch.symm {ω : Config d} {U : Set (Site d)} {x y : Site d} (h : Rch ω (ins U) x y) :
    Rch ω (ins U) y x := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hs ih =>
    obtain ⟨a, h1, h2⟩ := hs
    exact ReflTransGen.head ⟨adj_symm a, h1.symm, by rwa [edg_symm a]⟩ ih

lemma Rch.weaken {ω : Config d} {ok ok' : Site d → Site d → Prop} {x y : Site d}
    (h : ∀ x y, ok x y → ok' x y) (hr : Rch ω ok x y) : Rch ω ok' x y :=
  hr.mono fun x y _ h1 h2 => ⟨h x y h1, h2⟩

lemma Rch.toPath {ω : Config d} {ok : Site d → Site d → Prop} {x y : Site d}
    (h : Rch ω ok x y) : Path (lst ω) x y 0 := by
  induction h with
  | refl => exact Path.nil _
  | tail _ hs ih => obtain ⟨a, _, h2⟩ := hs; exact ih.tail (w := 0) ⟨a, by simp [h2]⟩

lemma rch_of_path0 {ω : Config d} {x y : Site d} {c : ℕ} (h : Path (lst ω) x y c) (hc : c = 0) :
    Rch ω (fun _ _ => True) x y := by
  induction h with
  | nil => exact ReflTransGen.refl
  | cons hs _ ih =>
    obtain ⟨a, rfl⟩ := hs
    cases ho : ω (edg a)
    · simp [ho] at hc
    · exact ReflTransGen.head ⟨a, trivial, ho⟩ (ih (by simpa [ho] using hc))

/-- Edges touching a finite set of sites. -/
def edgesOf (U : Finset (Site d)) : Finset (Edge d) :=
  (U ×ˢ (univ : Finset (Dir d))).image fun q => E1 q.1 q.2

lemma mem_edgesOf {U : Finset (Site d)} {x y : Site d} (a : Adj x y) (hx : x ∈ U) :
    edg a ∈ edgesOf U := by
  obtain ⟨b, rfl⟩ := exists_mv a
  exact mem_image.2 ⟨(x, b), by simp [hx], rfl⟩

/-- Edges inside a finite set. -/
def edgesIn (U : Finset (Site d)) : Finset (Edge d) :=
  ((U ×ˢ (univ : Finset (Dir d))).filter fun q => mv q.1 q.2 ∈ U).image fun q => E1 q.1 q.2

lemma mem_edgesIn {U : Finset (Site d)} {x y : Site d} (a : Adj x y) :
    edg a ∈ edgesIn U ↔ x ∈ U ∧ y ∈ U := by
  constructor
  · intro h
    obtain ⟨⟨u, b⟩, hq, he⟩ := mem_image.1 h
    simp only [mem_filter, mem_product, mem_univ, and_true] at hq
    rcases (edg_eq _ _).1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hq
    · exact hq.symm
  · rintro ⟨hx, hy⟩
    obtain ⟨b, rfl⟩ := exists_mv a
    exact mem_image.2 ⟨(x, b), by simp [hx, hy], rfl⟩

/-- `x` is joined to `y` inside `U`. -/
def Cn (U : Finset (Site d)) (x y : Site d) (ω : Config d) : Prop := Rch ω (ins U) x y

lemma Cn.dep (U : Finset (Site d)) (x y : Site d) : Dep {e | e ∈ (edgesIn U).toList} (Cn U x y) :=
  Rch.dep (fun _ _ a h => mem_toList.2 ((mem_edgesIn a).2 h)) x y

lemma Cn.incr (U : Finset (Site d)) (x y : Site d) : Incr (Cn U x y) := Rch.incr x y

lemma Cn.mono {U U' : Finset (Site d)} (h : U ⊆ U') {x y : Site d} {ω : Config d}
    (hc : Cn U x y ω) : Cn U' x y ω := hc.weaken fun _ _ h' => ⟨h h'.1, h h'.2⟩

/-- `c` is joined to the sphere of radius `n` around it. -/
def Arm (c : Site d) (n : ℕ) (ω : Config d) : Prop :=
  ∃ y ∈ bx c n, supNorm (y - c) = n ∧ Cn (bx c n) c y ω

lemma Arm.dep (c : Site d) (n : ℕ) : Dep {e | e ∈ (edgesIn (bx c n)).toList} (Arm c n) :=
  fun ω ω' H => by
    unfold Arm; congr 1; funext y; rw [Cn.dep _ c y ω ω' H]

lemma Arm.incr (c : Site d) (n : ℕ) : Incr (Arm c n) :=
  fun ω ω' h ⟨y, hy, hn, hc⟩ => ⟨y, hy, hn, Cn.incr _ _ _ ω ω' h hc⟩

/-- Either the walk stays in `C`, or it has a first exit. -/
lemma rch_exit {ω : Config d} {ok : Site d → Site d → Prop} {C : Set (Site d)} {x y : Site d}
    (h : Rch ω ok x y) (hx : x ∈ C) :
    (y ∈ C ∧ Rch ω (fun a b => ok a b ∧ ins C a b) x y) ∨
      ∃ u ∈ C, ∃ v, v ∉ C ∧ ∃ a : Adj u v, ok u v ∧ ω (edg a) = true ∧
        Rch ω (fun a b => ok a b ∧ ins C a b) x u ∧ Rch ω ok v y := by
  induction h with
  | refl => exact Or.inl ⟨hx, ReflTransGen.refl⟩
  | @tail u v _ hs ih =>
    rcases ih with ⟨hu, hr⟩ | ⟨u', hu', v', hv', a, h1, h2, h3, h4⟩
    · obtain ⟨a, h1, h2⟩ := hs
      by_cases hv : v ∈ C
      · exact Or.inl ⟨hv, ReflTransGen.tail hr ⟨a, ⟨h1, hu, hv⟩, h2⟩⟩
      · exact Or.inr ⟨u, hu, v, hv, a, h1, h2, hr, ReflTransGen.refl⟩
    · exact Or.inr ⟨u', hu', v', hv', a, h1, h2, h3, ReflTransGen.tail h4 hs⟩

/-- The last exit from `C`. -/
lemma rch_last {ω : Config d} {ok : Site d → Site d → Prop} {C : Set (Site d)} {x y : Site d}
    (h : Rch ω ok x y) (hx : x ∈ C) (hy : y ∉ C) :
    ∃ u ∈ C, ∃ v, v ∉ C ∧ ∃ a : Adj u v, ok u v ∧ ω (edg a) = true ∧ Rch ω ok x u ∧
      Rch ω (fun a b => ok a b ∧ ins Cᶜ a b) v y := by
  induction h with
  | refl => exact absurd hx hy
  | @tail u v hr hs ih =>
    obtain ⟨a, h1, h2⟩ := hs
    by_cases hu : u ∈ C
    · exact ⟨u, hu, v, hy, a, h1, h2, hr, ReflTransGen.refl⟩
    · obtain ⟨u', hu', v', hv', a', g1, g2, g3, g4⟩ := ih hu
      exact ⟨u', hu', v', hv', a', g1, g2, g3, ReflTransGen.tail g4 ⟨a, ⟨h1, hu, hy⟩, h2⟩⟩

lemma adj_sub {x y : Site d} (h : Adj x y) (c : Site d) : Adj (x - c) (y - c) := by
  simpa [Adj] using h

/-- First time a walk reaches distance `n` from its start. -/
lemma arm_of_rch {ω : Config d} {ok : Site d → Site d → Prop} {c y : Site d} {n : ℕ}
    (h : Rch ω ok c y) (hn : n ≤ supNorm (y - c)) :
    ∃ z, supNorm (z - c) = n ∧ Rch ω (fun a b => ok a b ∧ ins (bx c n) a b) c z := by
  rcases n with _ | n
  · exact ⟨c, by simp, ReflTransGen.refl⟩
  rcases rch_exit (C := (bx c n : Set (Site d))) h (mem_coe.2 (mem_bx.2 (by simp))) with
    ⟨hy, _⟩ | ⟨u, hu, v, hv, a, h1, h2, h3, _⟩
  · have := mem_bx.1 (mem_coe.1 hy); omega
  · rw [mem_coe, mem_bx] at hu hv
    have := supNorm_adj (adj_sub a c)
    have hsub : ∀ w, w ∈ (bx c n : Set (Site d)) → w ∈ (bx c (n + 1) : Set (Site d)) :=
      fun w hw => mem_coe.2 (mem_bx.2 ((mem_bx.1 (mem_coe.1 hw)).trans (Nat.le_succ _)))
    exact ⟨v, by omega, ReflTransGen.tail (h3.weaken fun _ _ g => ⟨g.1, hsub _ g.2.1, hsub _ g.2.2⟩)
      ⟨a, ⟨h1, hsub _ (mem_coe.2 (mem_bx.2 hu)), mem_coe.2 (mem_bx.2 (by omega))⟩, h2⟩⟩

lemma Arm.of_rch {ω : Config d} {ok : Site d → Site d → Prop} {c y : Site d} {n : ℕ}
    (h : Rch ω ok c y) (hn : n ≤ supNorm (y - c)) : Arm c n ω := by
  obtain ⟨z, hz, hr⟩ := arm_of_rch h hn
  exact ⟨z, mem_bx.2 hz.le, hz, hr.weaken fun _ _ g => g.2⟩

lemma Arm.mono {ω : Config d} {c : Site d} {n m : ℕ} (h : n ≤ m) (ha : Arm c m ω) : Arm c n ω := by
  obtain ⟨z, _, hz, hr⟩ := ha
  exact Arm.of_rch hr (hz ▸ h)

end Geo

/-! ### Probabilities of local events -/

section Glob
variable {ι : Type*} [Countable ι]

/-- Probability of an event. -/
def Pb (p : ℝ) (f : (ι → Bool) → Prop) : ℝ := (pm ι p).real {ω | f ω}

def Loc (s : Finset ι) (f : (ι → Bool) → Prop) : Prop := Dep (s : Set ι) f

lemma Loc.mono {s t : Finset ι} {f : (ι → Bool) → Prop} (h : Loc s f) (hst : s ⊆ t) : Loc t f :=
  Dep.mono h (coe_subset.2 hst)

lemma Loc.list {s : Finset ι} {f : (ι → Bool) → Prop} (h : Loc s f) : Dep {e | e ∈ s.toList} f :=
  Dep.mono h fun e he => mem_toList.2 he

lemma Loc.and {s t : Finset ι} {f g : (ι → Bool) → Prop} (hf : Loc s f) (hg : Loc t g) :
    Loc (s ∪ t) fun ω => f ω ∧ g ω := Dep.mono (Dep.and hf hg) (by simp)

lemma Loc.not {s : Finset ι} {f : (ι → Bool) → Prop} (hf : Loc s f) : Loc s fun ω => ¬ f ω :=
  Dep.map hf Not

lemma Loc.ex {κ : Type*} {s : Finset ι} {t : Finset κ} {f : κ → (ι → Bool) → Prop}
    (hf : ∀ i ∈ t, Loc s (f i)) : Loc s fun ω => ∃ i ∈ t, f i ω :=
  fun ω ω' H => propext (exists_congr fun i => and_congr_right fun hi => by rw [hf i hi ω ω' H])

lemma Loc.all {κ : Type*} {s : Finset ι} {t : Finset κ} {f : κ → (ι → Bool) → Prop}
    (hf : ∀ i ∈ t, Loc s (f i)) : Loc s fun ω => ∀ i ∈ t, f i ω :=
  fun ω ω' H => propext (forall_congr' fun i => imp_congr_right fun hi => by rw [hf i hi ω ω' H])

lemma Loc.meas {s : Finset ι} {f : (ι → Bool) → Prop} (h : Loc s f) : MeasurableSet {ω | f ω} :=
  meas_Pr h.list

lemma Pb_mono (p : ℝ) {f g : (ι → Bool) → Prop} (h : ∀ ω, f ω → g ω) : Pb p f ≤ Pb p g :=
  measureReal_mono h

lemma Pb_congr (p : ℝ) {f g : (ι → Bool) → Prop} (h : ∀ ω, f ω ↔ g ω) : Pb p f = Pb p g := by
  rw [show f = g from funext fun ω => propext (h ω)]

lemma Pb_nonneg (p : ℝ) (f : (ι → Bool) → Prop) : 0 ≤ Pb p f := measureReal_nonneg
lemma Pb_le_one (p : ℝ) (f : (ι → Bool) → Prop) : Pb p f ≤ 1 := measureReal_le_one

lemma Pb_union {κ : Type*} (p : ℝ) (t : Finset κ) (f : κ → (ι → Bool) → Prop) :
    Pb p (fun ω => ∃ i ∈ t, f i ω) ≤ ∑ i ∈ t, Pb p (f i) := by
  unfold Pb
  have : {ω | ∃ i ∈ t, f i ω} = ⋃ i ∈ t, {ω | f i ω} := by ext; simp
  rw [this]; exact measureReal_biUnion_finset_le _ _

lemma Pb_or (p : ℝ) (f g : (ι → Bool) → Prop) : Pb p (fun ω => f ω ∨ g ω) ≤ Pb p f + Pb p g :=
  measureReal_union_le _ _

lemma Pb_not (p : ℝ) {s : Finset ι} {f : (ι → Bool) → Prop} (h : Loc s f) :
    Pb p (fun ω => ¬ f ω) = 1 - Pb p f := by
  unfold Pb
  rw [show {ω | ¬ f ω} = {ω | f ω}ᶜ from rfl, probReal_compl_eq_one_sub h.meas]

variable {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1)
include hp

lemma Pb_eq {s : Finset ι} {f : (ι → Bool) → Prop} (h : Loc s f) : Pb p f = Pr p s.toList f :=
  real_Pr hp.1 hp.2 (nodup_toList s) h.list

lemma Pb_indep {s t : Finset ι} {f g : (ι → Bool) → Prop} (hf : Loc s f) (hg : Loc t g)
    (hd : Disjoint s t) : Pb p (fun ω => f ω ∧ g ω) = Pb p f * Pb p g := by
  have hd' : ∀ e ∈ t.toList, e ∉ s.toList := fun e he he' =>
    disjoint_left.1 hd (mem_toList.1 he') (mem_toList.1 he)
  have hn : (s.toList ++ t.toList).Nodup :=
    List.nodup_append.2 ⟨nodup_toList s, nodup_toList t, fun a ha b hb hab => hd' b hb (hab ▸ ha)⟩
  rw [Pb_eq hp hf, Pb_eq hp hg, ← Pr_and p hf.list hg.list hd', Pb]
  exact real_Pr hp.1 hp.2 hn ((Dep.and hf.list hg.list).mono fun e he => by
    simpa using he)

lemma Pb_harris {s : Finset ι} {f g : (ι → Bool) → Prop} (hf : Loc s f) (hg : Loc s g)
    (if_ : Incr f) (ig : Incr g) : Pb p f * Pb p g ≤ Pb p fun ω => f ω ∧ g ω := by
  rw [Pb_eq hp hf, Pb_eq hp hg, Pb_eq hp ((hf.and hg).mono (union_subset le_rfl le_rfl))]
  exact Pr_harris hp.1 hp.2 if_ ig _

lemma Pb_harris_all {κ : Type*} {s : Finset ι} (t : Finset κ) {f : κ → (ι → Bool) → Prop}
    (hf : ∀ i ∈ t, Loc s (f i)) (hi : ∀ i ∈ t, Incr (f i)) :
    ∏ i ∈ t, Pb p (f i) ≤ Pb p fun ω => ∀ i ∈ t, f i ω := by
  induction t using Finset.induction_on with
  | empty => simp [Pb]
  | insert i t hit ih =>
    rw [prod_insert hit, Pb_congr p (f := fun ω => ∀ j ∈ insert i t, f j ω)
      (g := fun ω => f i ω ∧ ∀ j ∈ t, f j ω) fun ω => forall_mem_insert _ _ _]
    have hf' := fun j hj => hf j (mem_insert_of_mem hj)
    have hi' := fun j hj => hi j (mem_insert_of_mem hj)
    exact (mul_le_mul_of_nonneg_left (ih hf' hi') (Pb_nonneg _ _)).trans
      (Pb_harris hp (hf i (mem_insert_self _ _)) (Loc.all hf') (hi i (mem_insert_self _ _))
        fun ω ω' h H j hj => hi' j hj ω ω' h (H j hj))

lemma Pb_all (s : Finset ι) (b : Bool) :
    Pb p (fun ω => ∀ e ∈ s, ω e = b) = (if b then p else 1 - p) ^ s.card := by
  have : Loc s fun ω => ∀ e ∈ s, ω e = b := fun ω ω' H =>
    propext (forall₂_congr fun e he => by rw [H e he])
  rw [Pb_eq hp this, Pr, Ex, ← length_toList, ← avg_all p b _ (nodup_toList s) fun _ => false]
  simp

lemma Pb_one (e : ι) : Pb p (fun ω => ω e = true) = p := by simpa using Pb_all hp {e} true

lemma Pb_map {σ : ι → ι} (hσ : Function.Injective σ) {s : Finset ι} {f : (ι → Bool) → Prop}
    (hf : Loc s f) : Pb p (fun ω => f (ω ∘ σ)) = Pb p f := by
  rw [Pb_eq hp hf, ← Pr_map p hσ s.toList f, Pb]
  exact real_Pr hp.1 hp.2 ((nodup_toList s).map hσ) fun ω ω' H =>
    hf _ _ fun e he => H _ (List.mem_map_of_mem (mem_toList.2 he))

end Glob

lemma Pb_mono_p {ι : Type*} [Countable ι] {p q : ℝ} (h0 : 0 ≤ p) (hpq : p ≤ q) (h1 : q ≤ 1)
    {s : Finset ι} {f : (ι → Bool) → Prop} (hf : Loc s f) (hi : Incr f) : Pb p f ≤ Pb q f := by
  rw [Pb_eq ⟨h0, hpq.trans h1⟩ hf, Pb_eq ⟨h0.trans hpq, h1⟩ hf]
  exact avg_mono_p h0 hpq h1 hi.ind _ _

lemma Pb_cont {ι : Type*} [Countable ι] {s : Finset ι} {f : (ι → Bool) → Prop} (hf : Loc s f) :
    ContinuousOn (fun p => Pb p f) (Set.Icc 0 1) :=
  (avg_cont s.toList (fun ω => ind (f ω)) fun _ => false).continuousOn.congr
    fun _ hp => Pb_eq hp hf
end
end CriticalFPP.Proof

namespace CriticalFPP.Proof
open Finset Real MeasureTheory ProbabilityTheory Filter Topology Relation
open Classical

noncomputable section

section Iso
variable {d : ℕ}

lemma Cn.loc (U : Finset (Site d)) (x y : Site d) : Loc (edgesIn U) (Cn U x y) :=
  Rch.dep (fun _ _ a h => (mem_edgesIn a).2 h) x y

lemma Arm.loc (c : Site d) (n : ℕ) : Loc (edgesIn (bx c n)) (Arm c n) :=
  Loc.ex fun y _ => Dep.map (Cn.loc _ c y) fun P => supNorm (y - c) = n ∧ P

lemma edgesIn_disj {U U' : Finset (Site d)} (h : Disjoint U U') :
    Disjoint (edgesIn U) (edgesIn U') := by
  refine disjoint_left.2 fun e he he' => ?_
  obtain ⟨_, x, y, rfl, a⟩ := e
  exact disjoint_left.1 h ((mem_edgesIn a).1 he).1 ((mem_edgesIn a).1 he').1

/-- A lattice automorphism. -/
structure Iso (d : ℕ) where
  f : Site d ≃ Site d
  adj : ∀ x y, Adj (f x) (f y) ↔ Adj x y
  nrm : ∀ x y, supNorm (f x - f y) = supNorm (x - y)

def Iso.edge (σ : Iso d) (e : Edge d) : Edge d :=
  ⟨e.1.map σ.f, by obtain ⟨_, x, y, rfl, a⟩ := e; exact ⟨_, _, rfl, (σ.adj x y).2 a⟩⟩

lemma Iso.edge_inj (σ : Iso d) : Function.Injective σ.edge := fun _ _ h =>
  Subtype.ext (Sym2.map.injective σ.f.injective (congrArg Subtype.val h))

lemma Iso.rch (σ : Iso d) {ω : Config d} {U : Set (Site d)} {x y : Site d}
    (h : Rch (ω ∘ σ.edge) (ins U) x y) : Rch ω (ins (σ.f '' U)) (σ.f x) (σ.f y) := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hs ih =>
    obtain ⟨a, h1, h2⟩ := hs
    exact ih.tail ⟨(σ.adj _ _).2 a, ⟨⟨_, h1.1, rfl⟩, ⟨_, h1.2, rfl⟩⟩, h2⟩

def Iso.symm (σ : Iso d) : Iso d :=
  ⟨σ.f.symm, fun x y => by rw [← σ.adj]; simp, fun x y => by rw [← σ.nrm]; simp⟩

lemma Iso.rch_iff (σ : Iso d) (ω : Config d) (U : Set (Site d)) (x y : Site d) :
    Rch (ω ∘ σ.edge) (ins U) x y ↔ Rch ω (ins (σ.f '' U)) (σ.f x) (σ.f y) := by
  refine ⟨σ.rch, fun h => ?_⟩
  have : (ω ∘ σ.edge) ∘ σ.symm.edge = ω := by
    funext e; apply congrArg ω; apply Subtype.ext
    change (e.1.map σ.f.symm).map σ.f = e.1
    simp [Sym2.map_map]
  rw [← this] at h
  have := σ.symm.rch h
  simpa [Iso.symm, Set.image_image] using this

def tr (c : Site d) : Iso d :=
  ⟨Equiv.addRight c, fun x y => by simp [Adj], fun x y => by simp⟩

@[simp] lemma tr_apply (c x : Site d) : (tr c).f x = x + c := rfl

lemma Iso.image_bx (σ : Iso d) (c : Site d) (n : ℕ) :
    σ.f '' (bx c n : Set (Site d)) = bx (σ.f c) n := by
  ext y
  obtain ⟨x, rfl⟩ := σ.f.surjective y
  simp [mem_bx, σ.nrm]

lemma Pb_cn_iso {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (σ : Iso d) (c x y : Site d) (n : ℕ) :
    Pb p (Cn (bx (σ.f c) n) (σ.f x) (σ.f y)) = Pb p (Cn (bx c n) x y) := by
  rw [← Pb_map hp σ.edge_inj (Cn.loc _ x y)]
  exact Pb_congr p fun ω => by rw [Cn, Cn, σ.rch_iff, σ.image_bx]

lemma Pb_arm_tr {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (c : Site d) (n : ℕ) :
    Pb p (Arm c n) = Pb p (Arm (0 : Site d) n) := by
  rw [← Pb_map hp (tr c).edge_inj (Arm.loc 0 n)]
  refine Pb_congr p fun ω => ?_
  simp only [Arm, Cn, (tr c).rch_iff, Iso.image_bx, tr_apply, zero_add, sub_zero]
  constructor
  · rintro ⟨y, _, hy, h⟩
    exact ⟨y - c, mem_bx0.2 hy.le, hy, by simpa using h⟩
  · rintro ⟨y, _, hy, h⟩
    exact ⟨y + c, mem_bx.2 (by simp [hy]), by simp [hy], h⟩

/-! ### Measurability -/

/-- Reachability in at most `L` steps with cost at most `k`. -/
def RL (ω : Config d) (x : Site d) : ℕ → Site d → ℕ → Prop
  | 0, y, _ => x = y
  | L + 1, y, k => RL ω x L y k ∨ ∃ a : Dir d,
      (if ω (E1 x a) then 0 else 1) ≤ k ∧ RL ω (mv x a) L y (k - if ω (E1 x a) then 0 else 1)

lemma RL_path {ω : Config d} {L : ℕ} {x y : Site d} {k : ℕ} (h : RL ω x L y k) :
    ∃ c ≤ k, Path (lst ω) x y c := by
  induction L generalizing x k with
  | zero => exact ⟨0, Nat.zero_le _, h ▸ Path.nil x⟩
  | succ L ih =>
    rcases h with h | ⟨a, ha, h⟩
    · exact ih h
    · obtain ⟨c, hc, hp⟩ := ih h
      exact ⟨_, Nat.add_le_of_le_sub' ha hc, Path.cons (w := if ω (E1 x a) then 0 else 1) ⟨adj_mv x a, rfl⟩ hp⟩

lemma RL_succ {ω : Config d} {L : ℕ} {x y : Site d} {k : ℕ} (h : RL ω x L y k) :
    RL ω x (L + 1) y k := Or.inl h

lemma path_RL {ω : Config d} {x y : Site d} {c : ℕ} (h : Path (lst ω) x y c) :
    ∃ L, ∀ k, c ≤ k → RL ω x L y k := by
  induction h with
  | nil => exact ⟨0, fun _ _ => rfl⟩
  | @cons x y z w c hs _ ih =>
    obtain ⟨L, hL⟩ := ih
    obtain ⟨a, rfl⟩ := hs
    obtain ⟨b, rfl⟩ := exists_mv a
    exact ⟨L + 1, fun k hk => Or.inr ⟨b, le_trans (Nat.le_add_right _ _) hk,
      hL _ (Nat.le_sub_of_add_le' hk)⟩⟩

lemma meas_RL (L : ℕ) (x y : Site d) (k : ℕ) : MeasurableSet {ω : Config d | RL ω x L y k} := by
  induction L generalizing x k with
  | zero => exact MeasurableSet.const _
  | succ L ih =>
    refine MeasurableSet.union (s₂ := {ω : Config d | ∃ a : Dir d,
      (if ω (E1 x a) then 0 else 1) ≤ k ∧ RL ω (mv x a) L y (k - if ω (E1 x a) then 0 else 1)})
      (ih x k) ?_
    rw [Set.ofPred_exists]
    refine MeasurableSet.iUnion fun a => ?_
    have : {ω : Config d | (if ω (E1 x a) then 0 else 1) ≤ k ∧
        RL ω (mv x a) L y (k - if ω (E1 x a) then 0 else 1)} =
        ({ω | ω (E1 x a) = true} ∩ {ω | RL ω (mv x a) L y k}) ∪
        ({ω | ω (E1 x a) = false} ∩ {ω | 1 ≤ k ∧ RL ω (mv x a) L y (k - 1)}) := by
      ext ω; cases h : ω (E1 x a) <;> simp [h]
    rw [this]
    have m : ∀ b, MeasurableSet {ω : Config d | ω (E1 x a) = b} := fun b =>
      measurableSet_eq_fun (measurable_pi_apply (E1 x a)) measurable_const
    exact ((m true).inter (ih _ _)).union ((m false).inter ((MeasurableSet.const _).inter (ih _ _)))

lemma meas_within (x y : Site d) (k : ℕ) :
    MeasurableSet {ω : Config d | ∃ c ≤ k, Path (lst ω) x y c} := by
  have : {ω : Config d | ∃ c ≤ k, Path (lst ω) x y c} = ⋃ L, {ω | RL ω x L y k} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun ⟨c, hc, hp⟩ => let ⟨L, hL⟩ := path_RL hp; ⟨L, hL k hc⟩, fun ⟨_, h⟩ => RL_path h⟩
  rw [this]; exact MeasurableSet.iUnion fun L => meas_RL L x y k

lemma meas_rch (x y : Site d) : MeasurableSet {ω : Config d | Rch ω (fun _ _ => True) x y} := by
  convert meas_within x y 0 using 3 with ω
  exact ⟨fun h => ⟨0, le_rfl, h.toPath⟩, fun ⟨c, hc, hp⟩ => rch_of_path0 hp (by omega)⟩

end Iso
end
end CriticalFPP.Proof

