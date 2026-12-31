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
public import RankedDistances.Defs

/-!
# Sanity checks

Checks that the definitions of `Challenge.lean` mean what the sources mean. Nothing in the proof
depends on this module.
-/

@[expose] public section

namespace RankedDistances.Sanity

open Module

/-! ### Orders and distances -/

/-- A relation defined by an injective rank is a strict total order. -/
theorem sto_of_rank {α β : Type*} [LinearOrder β] (f : α → β) (hf : Function.Injective f) :
    IsStrictTotalOrder α fun x y => f x < f y where
  trichotomous _ _ h1 h2 := hf (le_antisymm (not_lt.1 h2) (not_lt.1 h1))
  irrefl _ := lt_irrefl _
  trans _ _ _ := lt_trans

/-- Strict total orders on the pairs exist for every `n` (lexicographic order). -/
theorem exists_order (n : ℕ) : ∃ r : Fin n × Fin n → Fin n × Fin n → Prop, IsStrictTotalOrder _ r :=
  ⟨_, sto_of_rank (fun x : Fin n × Fin n => toLex x) toLex.injective⟩

/-- Points with different distances always induce a strict total order. -/
theorem order_of_points {n m : ℕ} (p q : Fin n → EuclideanSpace ℝ (Fin m))
    (h : Function.Injective fun x : Fin n × Fin n => dist (p x.1) (q x.2)) :
    IsStrictTotalOrder (Fin n × Fin n) fun x y => dist (p x.1) (q x.2) < dist (p y.1) (q y.2) := sto_of_rank _ h

/-- If the distances realize a strict total order, different pairs have different distances. -/
theorem distances_differ {n m : ℕ} {p q : Fin n → EuclideanSpace ℝ (Fin m)} {r : Fin n × Fin n → Fin n × Fin n → Prop}
    [IsStrictTotalOrder _ r] (h : ∀ i j k l, dist (p i) (q j) < dist (p k) (q l) ↔ r (i, j) (k, l)) :
    Function.Injective fun x : Fin n × Fin n => dist (p x.1) (q x.2) := by
  intro x y e
  rcases trichotomous_of r x y with h1 | h1 | h1
  · exact absurd ((h _ _ _ _).2 h1) (not_lt.2 (le_of_eq e.symm))
  · exact h1
  · exact absurd ((h _ _ _ _).2 h1) (not_lt.2 (le_of_eq e))

/-- One placement induces only one order. -/
theorem order_unique {n m : ℕ} {p q : Fin n → EuclideanSpace ℝ (Fin m)} {r r' : Fin n × Fin n → Fin n × Fin n → Prop}
    (h : ∀ i j k l, dist (p i) (q j) < dist (p k) (q l) ↔ r (i, j) (k, l))
    (h' : ∀ i j k l, dist (p i) (q j) < dist (p k) (q l) ↔ r' (i, j) (k, l)) : r = r' := by
  funext x y; exact propext ((h x.1 x.2 y.1 y.2).symm.trans (h' x.1 x.2 y.1 y.2))

/-! ### General position -/

/-- `GeneralPosition` agrees with Mathlib's affine independence of every `d + 1` of the points, for every `d`. -/
theorem gp_iff_affineIndependent {ι : Type*} {d : ℕ} (x : ι → EuclideanSpace ℝ (Fin d)) :
    GeneralPosition x ↔ ∀ s : Finset ι, s.card = d + 1 → AffineIndependent ℝ fun i : s => x i := by
  refine forall_congr' fun s => forall_congr' fun hs => ?_
  have hc : Fintype.card s = d + 1 := by simpa using hs
  rw [affineIndependent_iff_finrank_vectorSpan_eq ℝ _ hc]
  have hf : finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  obtain ⟨i0, hi0⟩ : s.Nonempty := Finset.card_pos.1 (by omega)
  constructor
  · intro h
    by_contra hne
    have hsp : vectorSpan ℝ (Set.range fun i : s => x i) ≠ ⊤ := fun e => hne (by rw [e, finrank_top, hf])
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (mt Submodule.orthogonal_eq_bot_iff.1 hsp)
    refine h ⟨a, inner ℝ a (x i0), ha0, fun i hi => ?_⟩
    have := (Submodule.mem_orthogonal' _ a).1 ha (x i - x i0)
      (vsub_mem_vectorSpan ℝ (Set.mem_range_self (⟨i, hi⟩ : s)) (Set.mem_range_self (⟨i0, hi0⟩ : s)))
    rwa [inner_sub_right, sub_eq_zero] at this
  · rintro h ⟨a, b, ha, hab⟩
    have e : vectorSpan ℝ (Set.range fun i : s => x i) = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [h, hf])
    have ho : a ∈ (vectorSpan ℝ (Set.range fun i : s => x i))ᗮ := by
      rw [Submodule.mem_orthogonal']
      intro u hu
      rw [vectorSpan] at hu
      refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h1 h2 => by rw [inner_add_right, h1, h2, add_zero])
        (fun c _ _ h1 => by rw [inner_smul_right, h1, mul_zero]) hu
      rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
      simp [inner_sub_right, hab i.1 i.2, hab j.1 j.2]
    rw [e, Submodule.top_orthogonal_eq_bot] at ho
    exact ha ho

/-- For `d ≥ 1` and at least `d + 1` points, general position makes the points different. -/
theorem gp_injective {ι : Type*} [Fintype ι] {d : ℕ} (hd : 1 ≤ d) (hc : d + 1 ≤ Fintype.card ι)
    {x : ι → EuclideanSpace ℝ (Fin d)} (h : GeneralPosition x) : Function.Injective x := by
  classical
  intro i j e
  by_contra ne
  obtain ⟨s, hs, hsc⟩ := Finset.exists_superset_card_eq (s := {i, j}) (n := d + 1) (by rw [Finset.card_pair ne]; omega) hc
  have := ((gp_iff_affineIndependent x).1 h s hsc).injective (a₁ := ⟨i, hs (by simp)⟩) (a₂ := ⟨j, hs (by simp)⟩) e
  exact ne (congrArg Subtype.val this)

/-- General position passes to subfamilies. -/
theorem gp_comp {ι κ : Type*} {d : ℕ} (f : κ ↪ ι) {x : ι → EuclideanSpace ℝ (Fin d)} (h : GeneralPosition x) :
    GeneralPosition (fun k => x (f k)) := by
  rintro s hs ⟨a, b, ha, hab⟩
  refine h (s.map f) (by rw [Finset.card_map]; exact hs) ⟨a, b, ha, fun i hi => ?_⟩
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
  exact hab j hj

/-- General position of both groups together gives general position of each group separately. -/
theorem gp_separate {ι κ : Type*} {d : ℕ} {p : ι → EuclideanSpace ℝ (Fin d)} {q : κ → EuclideanSpace ℝ (Fin d)}
    (h : GeneralPosition (Sum.elim p q)) : GeneralPosition p ∧ GeneralPosition q :=
  ⟨gp_comp ⟨Sum.inl, Sum.inl_injective⟩ h, gp_comp ⟨Sum.inr, Sum.inr_injective⟩ h⟩

/-- Three points of a line in the plane are not in general position. -/
example : ¬ GeneralPosition (d := 2) (fun i : Fin 3 => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(i : ℝ), 0]) := by
  intro h
  refine h Finset.univ (by simp) ⟨EuclideanSpace.single 1 1, 0, ?_, fun i _ => ?_⟩
  · intro e
    have := congrFun (congrArg (⇑) e) 1
    simp at this
  · simp [EuclideanSpace.inner_single_left]

/-- For `d = 1` general position of a family says exactly that the points are different. -/
theorem gp_one_iff {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin 1)) : GeneralPosition x ↔ Function.Injective x := by
  classical
  constructor
  · intro h i j e
    by_contra ne
    refine h {i, j} (Finset.card_pair ne) ⟨EuclideanSpace.single 0 1, inner ℝ (EuclideanSpace.single 0 1) (x i), ?_, ?_⟩
    · intro e0
      have := congrFun (congrArg (⇑) e0) 0
      simp at this
    · intro k hk
      rcases Finset.mem_insert.1 hk with rfl | hk
      · rfl
      · rw [Finset.mem_singleton.1 hk, e]
  · rintro h s hs ⟨a, b, ha, hab⟩
    obtain ⟨i, j, ne, rfl⟩ := Finset.card_eq_two.1 hs
    apply ne
    apply h
    have e := (hab i (by simp)).trans (hab j (by simp)).symm
    have a0 : a 0 ≠ 0 := fun z => ha (by ext k; rw [Subsingleton.elim k 0]; simpa using z)
    ext k
    rw [Subsingleton.elim k 0]
    simp only [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial] at e
    exact mul_left_cancel₀ a0 (by linarith)

/-! ### Unique distances -/

/-- `UniqueDistances` is injectivity of the distance on unordered pairs of different points. -/
theorem unique_iff {ι : Type*} {d : ℕ} (x : ι → EuclideanSpace ℝ (Fin d)) :
    UniqueDistances x ↔ ∀ e f : Sym2 ι, ¬ e.IsDiag → ¬ f.IsDiag →
      Sym2.lift ⟨fun s u => dist (x s) (x u), fun _ _ => dist_comm _ _⟩ e =
        Sym2.lift ⟨fun s u => dist (x s) (x u), fun _ _ => dist_comm _ _⟩ f → e = f := by
  constructor
  · intro h e f
    induction e with | _ s u
    induction f with | _ a b
    intro h1 h2 h3
    have := h s u a b (by simpa using h1) (by simpa using h2) (by simpa using h3)
    rw [Set.pair_eq_pair_iff] at this
    exact Sym2.eq_iff.2 this
  · intro h s u a b h1 h2 h3
    rw [Set.pair_eq_pair_iff]
    exact Sym2.eq_iff.1 (h s(s, u) s(a, b) (by simpa using h1) (by simpa using h2) (by simpa using h3))

/-- Three equally spaced points of the line do not satisfy it. -/
example : ¬ UniqueDistances (d := 1) (fun i : Fin 3 => (EuclideanSpace.equiv (Fin 1) ℝ).symm ![(i : ℝ)]) := by
  intro h
  have e := h 0 1 1 2 (by decide) (by decide) (by simp [EuclideanSpace.dist_eq, Real.dist_eq]; norm_num)
  have : (0 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) := e ▸ (by simp)
  revert this
  simp

/-! ### The parameter `R(K_{n,n})` -/

/-- The length of an edge for a placement `p`. -/
noncomputable def len {V : Type*} {d : ℕ} (p : V → EuclideanSpace ℝ (Fin d)) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v => dist (p u) (p v), fun _ _ => dist_comm _ _⟩

/-- Every total order on the edges of `G` is realizable in `ℝ^d`, as in Section 1.1 of arXiv:2608.15853v3. -/
def RealizableIn {V : Type*} (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ r : G.edgeSet → G.edgeSet → Prop, IsStrictTotalOrder _ r →
    ∃ p : V → EuclideanSpace ℝ (Fin d), Function.Injective p ∧ Function.Injective (fun e : G.edgeSet => len p e) ∧
      ∀ e f : G.edgeSet, len p e < len p f ↔ r e f

/-- The parameter `R(G)` of arXiv:2608.15853v3. -/
noncomputable def R {V : Type*} (G : SimpleGraph V) : ℕ := sInf {d | RealizableIn G d}

/-- The edges of `K_{n,n}` are the pairs `(i, j)`. -/
noncomputable def edge (n : ℕ) : Fin n × Fin n ≃ (completeBipartiteGraph (Fin n) (Fin n)).edgeSet :=
  Equiv.ofBijective (fun x => ⟨s(.inl x.1, .inr x.2), by simp⟩) <| by
    constructor
    · rintro ⟨i, j⟩ ⟨k, l⟩ h
      simpa using h
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        rcases u with i | i <;> rcases v with j | j
        · simp at he
        · exact ⟨(i, j), rfl⟩
        · exact ⟨(j, i), Subtype.ext Sym2.eq_swap⟩
        · simp at he

lemma len_edge {n d : ℕ} (p : Fin n ⊕ Fin n → EuclideanSpace ℝ (Fin d)) (x : Fin n × Fin n) :
    len p (edge n x) = dist (p (.inl x.1)) (p (.inr x.2)) := rfl

/-- For `K_{n,n}`, the condition of arXiv:2608.15853v3 is `RealizesAll`. -/
theorem realizableIn_iff (n d : ℕ) : RealizableIn (completeBipartiteGraph (Fin n) (Fin n)) d ↔ RealizesAll n d := by
  constructor
  · intro h r hr
    obtain ⟨p, hp, -, h⟩ := h (fun e f => r ((edge n).symm e) ((edge n).symm f))
      { trichotomous := fun e f h1 h2 => (edge n).symm.injective (hr.trichotomous _ _ h1 h2)
        irrefl := fun e => hr.irrefl _
        trans := fun _ _ _ => hr.trans _ _ _ }
    refine ⟨fun i => p (.inl i), fun j => p (.inr j), ?_, fun i j k l => ?_⟩
    · have : Sum.elim (fun i => p (.inl i)) (fun j => p (.inr j)) = p := by ext x : 1; cases x <;> rfl
      rwa [this]
    · simpa [len_edge] using h (edge n (i, j)) (edge n (k, l))
  · intro h r hr
    obtain ⟨p, q, hp, h⟩ := h (fun x y => r (edge n x) (edge n y))
      { trichotomous := fun e f h1 h2 => (edge n).injective (hr.trichotomous _ _ h1 h2)
        irrefl := fun e => hr.irrefl _
        trans := fun _ _ _ => hr.trans _ _ _ }
    have key : ∀ e f, len (Sum.elim p q) e.1 < len (Sum.elim p q) f.1 ↔ r e f := by
      intro e f
      obtain ⟨x, rfl⟩ := (edge n).surjective e
      obtain ⟨y, rfl⟩ := (edge n).surjective f
      exact h x.1 x.2 y.1 y.2
    refine ⟨_, hp, fun e f hef => hr.trichotomous _ _ ?_ ?_, key⟩
    · rw [← key]; exact hef.not_lt
    · rw [← key]; exact hef.not_gt

/-- Given the statement of `isLeast_realizesAll`, the parameter of the paper is `R(K_{n,n}) = n - 1`. -/
theorem R_eq (h : ∀ n : ℕ, 2 ≤ n → IsLeast {m : ℕ | RealizesAll n m} (n - 1)) (n : ℕ) (hn : 2 ≤ n) : R (completeBipartiteGraph (Fin n) (Fin n)) = n - 1 := by
  unfold R
  simp only [realizableIn_iff]
  exact (h n hn).csInf_eq

/-- For `n = 1` two different points are needed, so the least dimension is `1`, not `n - 1 = 0`. -/
theorem isLeast_one : IsLeast {m : ℕ | RealizesAll 1 m} 1 := by
  constructor
  · intro r hr
    refine ⟨fun _ => EuclideanSpace.single 0 0, fun _ => EuclideanSpace.single 0 1, ?_, fun i j k l => ?_⟩
    · rintro (i | i) (j | j) h
      · rw [Subsingleton.elim i j]
      · have := congrArg (fun v => v 0) h
        simp at this
      · have := congrArg (fun v => v 0) h
        simp at this
      · rw [Subsingleton.elim i j]
    · rw [Subsingleton.elim i k, Subsingleton.elim j l]
      simpa using hr.irrefl (k, l)
  · intro m h
    by_contra hm
    obtain rfl : m = 0 := by omega
    obtain ⟨p, q, hp, -⟩ := h (fun x y => x < y ∧ False)
      { trichotomous := fun _ _ _ _ => Subsingleton.elim _ _
        irrefl := fun _ h => h.2
        trans := fun _ _ _ h _ => h.2.elim }
    exact Sum.inl_ne_inr (hp (Subsingleton.elim (Sum.elim p q (.inl 0)) (Sum.elim p q (.inr 0))))

end RankedDistances.Sanity
