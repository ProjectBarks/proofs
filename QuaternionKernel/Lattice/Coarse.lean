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

/-!
# Consequences of a proper cobounded action

A group `Γ` acts on a type `X` carrying an invariant function `d : X → X → ℝ` that obeys the
triangle inequality. No other axiom of a metric is used, so `d` may be a sum of hyperbolic
and tree distances, or `log` of a submultiplicative size.
-/

@[expose] public section

namespace QuaternionKernel.Lattice

open Set Relation

/-- An invariant coarse distance. -/
structure CDist (Γ X : Type) [Group Γ] [MulAction Γ X] where
  d : X → X → ℝ
  o : X
  self : ∀ x, d x x ≤ 0
  symm : ∀ x y, d x y = d y x
  trans : ∀ x y z, d x z ≤ d x y + d y z
  smul : ∀ (γ : Γ) x y, d (γ • x) (γ • y) = d x y

/-- `y` is reached from `x` in `n` steps of length at most `c`. -/
inductive Chain {X : Type} (d : X → X → ℝ) (c : ℝ) : X → ℕ → X → Prop
  | refl (x : X) : Chain d c x 0 x
  | tail {x y z : X} {n : ℕ} : Chain d c x n y → d y z ≤ c → Chain d c x (n + 1) z

/-- `γ` is a product of at most `n` elements of `S`. -/
def ProdLE {Γ : Type} [Group Γ] (S : Set Γ) (n : ℕ) (γ : Γ) : Prop :=
  ∃ w : List Γ, w.length ≤ n ∧ (∀ s ∈ w, s ∈ S) ∧ w.prod = γ

theorem ProdLE.mem_closure {Γ : Type} [Group Γ] {S : Set Γ} {n : ℕ} {γ : Γ}
    (h : ProdLE S n γ) : γ ∈ Subgroup.closure S := by
  obtain ⟨w, -, hw, rfl⟩ := h
  exact Subgroup.list_prod_mem _ fun s hs => Subgroup.subset_closure (hw s hs)

theorem ProdLE.snoc {Γ : Type} [Group Γ] {S : Set Γ} {n : ℕ} {γ s : Γ}
    (h : ProdLE S n γ) (hs : s ∈ S) : ProdLE S (n + 1) (γ * s) := by
  obtain ⟨w, hl, hw, rfl⟩ := h
  refine ⟨w ++ [s], by simpa using hl, fun t ht => ?_, by simp⟩
  rcases List.mem_append.1 ht with ht | ht
  exacts [hw t ht, (List.mem_singleton.1 ht) ▸ hs]

theorem ProdLE.mono {Γ : Type} [Group Γ] {S : Set Γ} {n m : ℕ} {γ : Γ}
    (h : ProdLE S n γ) (hnm : n ≤ m) : ProdLE S m γ :=
  let ⟨w, hl, hw⟩ := h; ⟨w, hl.trans hnm, hw⟩

namespace CDist

variable {Γ X : Type} [Group Γ] [MulAction Γ X] (D : CDist Γ X)

/-- Displacement of the origin. -/
def len (γ : Γ) : ℝ := D.d D.o (γ • D.o)

/-- The ball about the origin. -/
def ball (R : ℝ) : Set X := {x | D.d D.o x ≤ R}

theorem len_mul_le (γ δ : Γ) : D.len (γ * δ) ≤ D.len γ + D.len δ := by
  unfold len; rw [mul_smul, ← D.smul γ D.o (δ • D.o)]; exact D.trans _ _ _

theorem len_inv (γ : Γ) : D.len γ⁻¹ = D.len γ := by
  unfold len; rw [← D.smul γ, smul_inv_smul, D.symm]

theorem d_smul_le {γ δ : Γ} {x y : X} :
    D.len (γ⁻¹ * δ) ≤ D.d (γ • D.o) x + D.d x y + D.d (δ • D.o) y := by
  unfold len
  rw [← D.smul γ, mul_smul, smul_inv_smul, D.symm (δ • D.o) y]
  exact (D.trans _ y _).trans (by linarith [D.trans (γ • D.o) x y])

/-- Every point is within `C` of the orbit of the origin. -/
def Cobounded (C : ℝ) : Prop := ∀ x, ∃ γ : Γ, D.d (γ • D.o) x ≤ C

/-- Finitely many elements move the origin by at most `R`. -/
def Proper : Prop := ∀ R, {γ : Γ | D.len γ ≤ R}.Finite

variable {D}

theorem Cobounded.cover {C : ℝ} (h : D.Cobounded C) (x : X) : ∃ γ : Γ, γ • x ∈ D.ball C := by
  obtain ⟨γ, hγ⟩ := h x
  exact ⟨γ⁻¹, by rwa [ball, mem_ofPred_eq, ← D.smul γ, smul_inv_smul]⟩

theorem cobounded_of_cover {C : ℝ} (h : ∀ x, ∃ γ : Γ, γ • x ∈ D.ball C) : D.Cobounded C :=
  fun x => let ⟨γ, hγ⟩ := h x; ⟨γ⁻¹, by rwa [← D.smul γ, smul_inv_smul]⟩

theorem Proper.finite_overlap (h : D.Proper) (R R' : ℝ) :
    {γ : Γ | ∃ x ∈ D.ball R, γ • x ∈ D.ball R'}.Finite :=
  (h (R + R')).subset fun γ ⟨x, hx, hx'⟩ => by
    change D.d D.o (γ • D.o) ≤ R + R'
    have : D.d (γ • x) (γ • D.o) ≤ R := by rwa [D.smul, D.symm]
    linarith [D.trans D.o (γ • x) (γ • D.o), show D.d D.o (γ • x) ≤ R' from hx']

theorem Proper.finite_stab (h : D.Proper) (x : X) : Finite (MulAction.stabilizer Γ x) := by
  refine ((h (D.d D.o x + D.d D.o x)).subset fun γ hγ => ?_).to_subtype
  have e : γ • x = x := hγ
  have : D.d x (γ • D.o) = D.d D.o x := by rw [D.symm, ← D.smul γ D.o x, e]
  exact (D.trans _ x _).trans (by rw [this])

/-- Finitely many orbits when balls are finite. -/
theorem Cobounded.finite_orbits {C : ℝ} (h : D.Cobounded C) (hB : (D.ball C).Finite) :
    Finite (MulAction.orbitRel.Quotient Γ X) := by
  have := hB.to_subtype
  refine Finite.of_surjective (fun x : D.ball C => (Quotient.mk _ x.1 :
    MulAction.orbitRel.Quotient Γ X)) fun q => ?_
  induction q using Quotient.inductionOn with
  | h x =>
    obtain ⟨γ, hγ⟩ := h.cover x
    exact ⟨⟨_, hγ⟩, Quotient.sound ⟨γ, rfl⟩⟩

/-- **Quantitative generation.** A chain of `n` steps from `o` to `γ • o` writes `γ` as a
product of at most `n + 1` elements of length at most `2C + c`. -/
theorem prodLE_of_chain {C c : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c) (h : D.Cobounded C) {γ : Γ}
    {n : ℕ} (hch : Chain D.d c D.o n (γ • D.o)) :
    ProdLE {s | D.len s ≤ 2 * C + c} (n + 1) γ := by
  have key : ∀ {x n}, Chain D.d c D.o n x → ∃ δ : Γ, D.d (δ • D.o) x ≤ C ∧
      ProdLE {s | D.len s ≤ 2 * C + c} n δ := by
    intro x n hx
    induction hx with
    | refl => exact ⟨1, by rw [one_smul]; exact (D.self _).trans hC, [], le_rfl, by simp, rfl⟩
    | @tail y z n _ hyz ih =>
      obtain ⟨δ, hδ, hp⟩ := ih
      obtain ⟨ε, hε⟩ := h z
      have hs : D.len (δ⁻¹ * ε) ≤ 2 * C + c := by
        linarith [D.d_smul_le (γ := δ) (δ := ε) (x := y) (y := z)]
      exact ⟨ε, hε, by simpa using hp.snoc (s := δ⁻¹ * ε) hs⟩
  obtain ⟨δ, hδ, hp⟩ := key hch
  have := D.d_smul_le (γ := δ) (δ := γ) (x := γ • D.o) (y := γ • D.o)
  simpa using hp.snoc (s := δ⁻¹ * γ) (by change D.len _ ≤ _; linarith [D.self (γ • D.o)])

/-- **Finite generation**, with an explicit symmetric generating set containing `1`. -/
theorem exists_gens {C c : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c) (h : D.Cobounded C) (hp : D.Proper)
    (hch : ∀ γ : Γ, ∃ n, Chain D.d c D.o n (γ • D.o)) :
    ∃ S : Finset Γ, (1 : Γ) ∈ S ∧ (∀ s ∈ S, s⁻¹ ∈ S) ∧ (∀ s ∈ S, D.len s ≤ 2 * C + c) ∧
      Subgroup.closure (S : Set Γ) = ⊤ := by
  classical
  refine ⟨(hp (2 * C + c)).toFinset, ?_, fun s hs => ?_, fun s hs => ?_, ?_⟩
  · simp only [Finite.mem_toFinset, mem_ofPred_eq, len, one_smul]; linarith [D.self D.o]
  · simp only [Finite.mem_toFinset, mem_ofPred_eq, len_inv] at hs ⊢; exact hs
  · simpa using hs
  · rw [Finite.coe_toFinset, eq_top_iff]
    intro γ _
    obtain ⟨n, hn⟩ := hch γ
    exact (prodLE_of_chain hC hc h hn).mem_closure

theorem fg {C c : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c) (h : D.Cobounded C) (hp : D.Proper)
    (hch : ∀ γ : Γ, ∃ n, Chain D.d c D.o n (γ • D.o)) : Group.FG Γ := by
  obtain ⟨S, -, -, -, hS⟩ := exists_gens hC hc h hp hch
  exact Group.fg_iff.2 ⟨S, hS, S.finite_toSet⟩

end CDist

/-! ### Building chains -/

theorem Chain.single {X : Type} {d : X → X → ℝ} {c : ℝ} {x y : X} (h : d x y ≤ c) :
    Chain d c x 1 y := .tail (.refl x) h

theorem Chain.append {X : Type} {d : X → X → ℝ} {c : ℝ} {x y z : X} {n m : ℕ}
    (h : Chain d c x n y) (h' : Chain d c y m z) : Chain d c x (n + m) z := by
  induction h' with
  | refl => exact h
  | tail _ hs ih => exact .tail ih hs

theorem Chain.map {X Y : Type} {d : X → X → ℝ} {d' : Y → Y → ℝ} {c c' : ℝ} (f : X → Y)
    (hf : ∀ x y, d x y ≤ c → d' (f x) (f y) ≤ c') {x y : X} {n : ℕ} (h : Chain d c x n y) :
    Chain d' c' (f x) n (f y) := by
  induction h with
  | refl => exact .refl _
  | tail _ hs ih => exact .tail ih (hf _ _ hs)

theorem Chain.of_reflTransGen {X : Type} {d : X → X → ℝ} {c : ℝ} {r : X → X → Prop}
    (hr : ∀ x y, r x y → d x y ≤ c) {x y : X} (h : ReflTransGen r x y) :
    ∃ n, Chain d c x n y := by
  induction h with
  | refl => exact ⟨0, .refl _⟩
  | tail _ hs ih => exact let ⟨n, hn⟩ := ih; ⟨n + 1, .tail hn (hr _ _ hs)⟩

/-- In a group generated by `S`, left multiplication by products gives chains. -/
theorem Chain.of_closure {G : Type} [Group G] {d : G → G → ℝ} {c : ℝ} {S : Set G}
    (hd : ∀ g x y, d (g * x) (g * y) = d x y) (hsymm : ∀ x y, d x y = d y x)
    (hS : ∀ s ∈ S, d 1 s ≤ c) {g : G} (hg : g ∈ Subgroup.closure S) (x : G) :
    ∃ n, Chain d c x n (x * g) := by
  induction hg using Subgroup.closure_induction generalizing x with
  | mem s hs => exact ⟨1, .single (by simpa [hd] using (hd x 1 s).trans_le (hS s hs))⟩
  | one => exact ⟨0, by rw [mul_one]; exact .refl _⟩
  | mul a b _ _ ha hb =>
    obtain ⟨n, hn⟩ := ha x; obtain ⟨m, hm⟩ := hb (x * a)
    exact ⟨n + m, by rw [← mul_assoc]; exact hn.append hm⟩
  | inv a _ ha =>
    obtain ⟨n, hn⟩ := ha (x * a⁻¹)
    rw [inv_mul_cancel_right] at hn
    refine ⟨n, ?_⟩
    clear ha
    generalize x * a⁻¹ = y at hn ⊢
    induction hn with
    | refl => exact .refl _
    | tail _ hs ih => exact (Nat.add_comm 1 _ ▸ (Chain.single ((hsymm _ _).trans_le hs)).append ih)

/-! ### Orbit representatives and fundamental domains -/

section Domain

variable {Γ X : Type} [Group Γ] [MulAction Γ X]

/-- One representative of each orbit, chosen inside a set meeting every orbit. The three
conclusions are the fields `exists_mem_base`, `base_unique` of `Crit.Model`. -/
theorem exists_base (B : Set X) (hB : B.Finite) (h : ∀ x, ∃ γ : Γ, γ • x ∈ B) :
    ∃ base : Finset X, (base : Set X) ⊆ B ∧ (∀ x : X, ∃ b ∈ base, ∃ g : Γ, g • b = x) ∧
      ∀ b ∈ base, ∀ b' ∈ base, ∀ g : Γ, g • b = b' → b = b' := by
  classical
  let q : X → MulAction.orbitRel.Quotient Γ X := Quotient.mk _
  have hex : ∀ o, ∃ b ∈ B, q b = o := fun o => by
    induction o using Quotient.inductionOn with
    | h x => obtain ⟨γ, hγ⟩ := h x; exact ⟨_, hγ, Quotient.sound ⟨γ, rfl⟩⟩
  let sel : MulAction.orbitRel.Quotient Γ X → X := fun o => (hex o).choose
  have hsel : ∀ x, sel (q x) ∈ B ∧ q (sel (q x)) = q x := fun x => (hex _).choose_spec
  have hfin : (sel '' (q '' B)).Finite := (hB.image q).image sel
  refine ⟨hfin.toFinset, ?_, fun x => ?_, ?_⟩
  · rintro _ hb
    obtain ⟨_, ⟨x, -, rfl⟩, rfl⟩ := hfin.mem_toFinset.1 hb
    exact (hsel x).1
  · obtain ⟨γ, hγ⟩ : ∃ γ : Γ, γ • sel (q x) = x := Quotient.exact (hsel x).2.symm
    exact ⟨_, hfin.mem_toFinset.2 ⟨_, ⟨_, (hsel x).1, (hsel x).2⟩, rfl⟩, γ, hγ⟩
  · intro b hb b' hb' g hg
    obtain ⟨_, ⟨x, -, rfl⟩, rfl⟩ := hfin.mem_toFinset.1 hb
    obtain ⟨_, ⟨y, -, rfl⟩, rfl⟩ := hfin.mem_toFinset.1 hb'
    have : q (sel (q y)) = q (sel (q x)) := Quotient.sound ⟨g, hg⟩
    rw [(hsel x).2, (hsel y).2] at this
    rw [this]

end Domain

end QuaternionKernel.Lattice
