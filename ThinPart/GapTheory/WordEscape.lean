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

public import ThinPart.GapTheory.AlmostLaw
public import ThinPart.GapTheory.Coeffs

@[expose] public section

set_option linter.all false

/-!
# Escaping the zero set of a trace of a word

`wordRep F ρ N` is the `N`-th tensor power of `g ↦ (1, ρ g, ρ g⁻¹)`.  Every slice (one variable
free, the others fixed) of `tr(w u) - tr u`, for a word `w` of length at most `N`, is a linear
function of `wordRep F ρ N`.  Consequently, if the function is nonzero somewhere, it is nonzero
at a tuple of elements of any set `T` whose image spans the same space (`exists_tuple_mem`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace GapTheory

open PiTensorProduct Submodule Module CTree
open scoped TensorProduct

/-! ### Coordinatewise replacement -/

/-- If each coordinate can be moved into `T` keeping `f` nonzero, all coordinates can. -/
theorem exists_tuple_mem {G K : Type*} [Zero K] [Inhabited G] (f : (ℕ → G) → K) (N : ℕ)
    (T : Set G) {t₀ : G} (ht₀ : t₀ ∈ T)
    (hdep : ∀ v w : ℕ → G, (∀ i < N, v i = w i) → f v = f w)
    (hstep : ∀ (v : ℕ → G) (i : ℕ), f v ≠ 0 → ∃ g ∈ T, f (Function.update v i g) ≠ 0)
    {v₀ : ℕ → G} (h₀ : f v₀ ≠ 0) : ∃ v : ℕ → G, (∀ i, v i ∈ T) ∧ f v ≠ 0 := by
  have key : ∀ k, ∃ v : ℕ → G, (∀ i < k, v i ∈ T) ∧ f v ≠ 0 := by
    intro k
    induction k with
    | zero => exact ⟨v₀, fun i hi => absurd hi (Nat.not_lt_zero i), h₀⟩
    | succ k ih =>
      obtain ⟨v, hv, hf⟩ := ih
      obtain ⟨g, hg, hfg⟩ := hstep v k hf
      refine ⟨_, fun i hi => ?_, hfg⟩
      by_cases e : i = k
      · subst e; simpa using hg
      · rw [Function.update_of_ne e]; exact hv i (by omega)
  obtain ⟨v, hv, hf⟩ := key N
  refine ⟨fun i => if i < N then v i else t₀, fun i => ?_, ?_⟩
  · by_cases hi : i < N
    · simpa [hi] using hv i hi
    · simpa [hi] using ht₀
  · rwa [← hdep v _ fun i hi => by simp [hi]]

/-! ### The function attached to a tree -/

namespace CTree

/-- The index of a letter: `a` has index `0`, the conjugator `c` has index `c + 2`. -/
def idx (p : Letter) : ℕ := p.1.elim 0 (· + 2)

/-- Value of the tree on a tuple; coordinate `1` is reserved for the test element. -/
def val {G : Type*} [Group G] (t : CTree) (v : ℕ → G) : G := t.eval (v 0) fun c => v (c + 2)

/-- `tr(t(v) v₁) - tr v₁`. -/
def defect {G K : Type*} [Group G] [Sub K] (t : CTree) (tr : G → K) (v : ℕ → G) : K :=
  tr (t.val v * v 1) - tr (v 1)

/-- A bound for the indices used. -/
def nvars (t : CTree) : ℕ := t.vars.foldr max 0 + 3

theorem le_foldr_max {l : List ℕ} {i : ℕ} (h : i ∈ l) : i ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem defect_congr {G K : Type*} [Group G] [Sub K] (t : CTree) (tr : G → K) (v w : ℕ → G)
    (h : ∀ i < t.nvars, v i = w i) : t.defect tr v = t.defect tr w := by
  have h0 : v 0 = w 0 := h 0 (by unfold nvars; omega)
  have h1 : v 1 = w 1 := h 1 (by unfold nvars; omega)
  have : t.val v = t.val w := by
    unfold val; rw [h0]
    exact eval_congr _ t fun i hi => h _ (by have := le_foldr_max hi; unfold nvars; omega)
  rw [defect, defect, this, h1]

theorem exists_defect_ne {G K : Type*} [Group G] [Sub K] [Zero K] {t : CTree}
    (hnd : t.vars.Nodup) (hpos : t.Pos) (tr : G → K) {a : G} {Good : G → Prop}
    (hG : Greedy a Good) (hdet : ∀ x, Good x → ∃ u, tr (x * u) - tr u ≠ 0) :
    ∃ v, t.defect tr v ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_good hG t hnd hpos
  obtain ⟨u, hu⟩ := hdet _ hv
  refine ⟨fun i => Nat.casesOn i a fun j => Nat.casesOn j u v, ?_⟩
  exact hu

end CTree

/-! ### The linearizing representation -/

/-- One slot: a scalar, the value and the inverse value. -/
abbrev Slot (F B : Type*) := F × B × Bᵐᵒᵖ

variable {F G B : Type*} [Field F] [Group G] [Ring B] [Algebra F B]

variable (F) in
def slotRep (ρ : G →* B) : G →* Slot F B where
  toFun g := (1, ρ g, MulOpposite.op (ρ g⁻¹))
  map_one' := by simp [Prod.one_eq_mk]
  map_mul' g h := by simp

variable (F) in
/-- The representation linearizing words of length `N`. -/
noncomputable def wordRep (ρ : G →* B) (N : ℕ) : G →* ⨂[F] _ : Fin N, Slot F B := powRep F (slotRep F ρ) N

/-- The dimension bound for `wordRep`. -/
def wordDim (d N : ℕ) : ℕ := (1 + 2 * d) ^ N

theorem finrank_wordRep_le [FiniteDimensional F B] (ρ : G →* B) {d : ℕ} (hd : finrank F B ≤ d)
    (N : ℕ) : finrank F (envTop F (wordRep F ρ N)) ≤ wordDim d N := by
  classical
  refine (Submodule.finrank_le _).trans ?_
  rw [finrank_eq_card_basis (Basis.piTensorProduct fun _ : Fin N => Module.finBasis F (Slot F B)),
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, wordDim]
  gcongr
  rw [finrank_prod, finrank_prod, finrank_self, ← (MulOpposite.opLinearEquiv F (M := B)).finrank_eq]
  omega

/-- The slot reading a constant. -/
def slotConst (b : B) : Slot F B →ₗ[F] B := (LinearMap.toSpanSingleton F B b) ∘ₗ LinearMap.fst F F _

def slotPos : Slot F B →ₗ[F] B := LinearMap.fst F B _ ∘ₗ LinearMap.snd F F _

def slotNeg : Slot F B →ₗ[F] B :=
  (MulOpposite.opLinearEquiv F (M := B)).symm.toLinearMap ∘ₗ LinearMap.snd F B _ ∘ₗ
    LinearMap.snd F F _

/-- A product of at most `N` slots is linear in `wordRep`. -/
theorem exists_linear_prod (ρ : G →* B) {N : ℕ} (l : List (Slot F B →ₗ[F] B)) (hl : l.length ≤ N) :
    ∃ L : (⨂[F] _ : Fin N, Slot F B) →ₗ[F] B,
      ∀ g, L (wordRep F ρ N g) = (l.map fun φ => φ (slotRep F ρ g)).prod := by
  let l' := l ++ List.replicate (N - l.length) (slotConst 1)
  have hl' : l'.length = N := by simp [l']; omega
  let φ : Fin N → Slot F B →ₗ[F] B := fun i => l'.get (i.cast hl'.symm)
  refine ⟨lift ((MultilinearMap.mkPiAlgebraFin F N B).compLinearMap φ), fun g => ?_⟩
  change lift ((MultilinearMap.mkPiAlgebraFin F N B).compLinearMap φ)
    (tprod F fun _ => slotRep F ρ g) = _
  rw [lift.tprod, MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebraFin_apply]
  have e : (List.ofFn fun i => φ i (slotRep F ρ g)) = l'.map fun φ => φ (slotRep F ρ g) := by
    apply List.ext_get <;> simp [φ, hl']
  rw [e]
  simp [l', slotConst, slotRep]

/-- The slot of a letter when coordinate `i` is free. -/
def letterSlot (ρ : G →* B) (v : ℕ → G) (i : ℕ) (p : Letter) : Slot F B →ₗ[F] B :=
  if idx p = i then (if p.2 then slotNeg else slotPos)
  else slotConst (ρ (if p.2 then (v (idx p))⁻¹ else v (idx p)))

theorem map_evalW (ρ : G →* B) (v : ℕ → G) (i : ℕ) (g : G) (w : List Letter) :
    ((w.map (letterSlot (F := F) ρ v i)).map fun φ => φ (slotRep F ρ g)).prod =
      ρ (evalW (Function.update v i g 0) (fun c => Function.update v i g (c + 2)) w) := by
  induction w with
  | nil => simp
  | cons p w ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, ih, evalW_cons, map_mul]
    congr 1
    obtain ⟨o, b⟩ := p
    have e : o.elim (Function.update v i g 0) (fun c => Function.update v i g (c + 2)) =
        Function.update v i g (idx (o, b)) := by cases o <;> rfl
    simp only [evalL, e, letterSlot]
    by_cases h : idx (o, b) = i
    · rw [ite_eq_left h, h, Function.update_self]
      cases b <;> simp [slotPos, slotNeg, slotRep]
    · rw [ite_eq_right h, Function.update_of_ne h]
      simp [slotConst, slotRep]

/-- Each slice of the defect is linear in `wordRep`. -/
theorem exists_linear_defect (ρ : G →* B) (tr : B →ₗ[F] F) (t : CTree) {N : ℕ}
    (hN : t.len + 1 ≤ N) (v : ℕ → G) (i : ℕ) :
    ∃ ℓ : (⨂[F] _ : Fin N, Slot F B) →ₗ[F] F,
      ∀ g, ℓ (wordRep F ρ N g) = t.defect (fun x => tr (ρ x)) (Function.update v i g) := by
  let s : Slot F B →ₗ[F] B := if i = 1 then slotPos else slotConst (ρ (v 1))
  have hs : ∀ g, s (slotRep F ρ g) = ρ (Function.update v i g 1) := by
    intro g
    by_cases h : i = 1
    · subst h; simp [s, slotPos, slotRep]
    · simp [s, h, slotConst, slotRep, Function.update_of_ne (Ne.symm h)]
  obtain ⟨L, hL⟩ := exists_linear_prod (F := F) ρ (t.word.map (letterSlot ρ v i) ++ [s])
    (by simpa [length_word] using hN)
  obtain ⟨L', hL'⟩ := exists_linear_prod (F := F) (N := N) ρ [s] (by simp; omega)
  refine ⟨tr ∘ₗ (L - L'), fun g => ?_⟩
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, hL, hL', map_sub, List.map_append,
    List.prod_append, map_evalW, evalW_word, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, hs, defect, val, map_mul]

/-- **Escape.**  If the defect is nonzero somewhere on `G` and every linear form on `wordRep`
that is nonzero somewhere on `G` is nonzero somewhere on `T`, then the defect is nonzero at a
tuple of elements of `T`. -/
theorem exists_defect_ne_of_span (ρ : G →* B) (tr : B →ₗ[F] F) (t : CTree) {N : ℕ}
    (hN : t.len + 1 ≤ N) {T : Set G} {t₀ : G} (ht₀ : t₀ ∈ T)
    (hT : ∀ g, wordRep F ρ N g ∈ span F (wordRep F ρ N '' T))
    (h : ∃ v, t.defect (fun x => tr (ρ x)) v ≠ 0) :
    ∃ v : ℕ → G, (∀ i, v i ∈ T) ∧ t.defect (fun x => tr (ρ x)) v ≠ 0 := by
  have : Inhabited G := ⟨1⟩
  obtain ⟨v₀, h₀⟩ := h
  refine exists_tuple_mem _ t.nvars T ht₀ (t.defect_congr _) (fun v i hv => ?_) h₀
  obtain ⟨ℓ, hℓ⟩ := exists_linear_defect ρ tr t hN v i
  by_contra hcon
  push Not at hcon
  have hker : span F (wordRep F ρ N '' T) ≤ LinearMap.ker ℓ := by
    rw [span_le]; rintro _ ⟨g, hg, rfl⟩
    exact (hℓ g).trans (hcon g hg)
  have := hker (hT (v i))
  rw [LinearMap.mem_ker, hℓ, Function.update_eq_self] at this
  exact hv this

end GapTheory
