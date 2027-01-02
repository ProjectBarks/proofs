/-
Part of the original code: https://github.com/constantterm/gln (anonymous), Apache License 2.0.
Copyright 2026 Brandon Barker (modifications).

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

public import HomologyGrowth.Shared.Base

@[expose] public section

/-!
# Brown's criterion from a coarse combing

A proper left-invariant bornology on a group `Γ`, given by an increasing family of finite
sets `N r` (the elements of size `≤ r`), together with a coarse combing out of `1`, yields
a filtration of the bar complex satisfying `Shared.BarFilt`.

The list coboundary and prism operators (`cob`, `prism` and their lemmas) are adapted from
`ArtinConjecture/SolubleLayers/ZetaCocycles/KroneckerCocycle/Coboundary.lean`, and the chain
operators `dl`, `ex`, `mp`, `cone` and their lemmas from
`ArtinConjecture/SolubleLayers/LinearMethod/ZetaOperator/FiniteDomination/Chains.lean`, of
https://github.com/constantterm/gln (anonymous, Apache-2.0). Changes: the operators are
restated for types in `Type` and `ℤ`-linear maps, some proofs are rewritten, and they are
connected to the boundary map `bd` and the chains `chains` used here. The section on
bornologies and combings is new.
-/

set_option autoImplicit false

namespace ReductionTheory

open Shared

noncomputable section

/-! ### Chains on lists -/

abbrev Ch (α : Type) := List α →₀ ℤ

section Chains

variable {α β A B : Type} [AddCommGroup A] [AddCommGroup B]

def cob (c : List α → A) : List α → A
  | [] => 0
  | x :: s => c s - cob (fun t => c (x :: t)) s

theorem map_cob (f : A →ₗ[ℤ] B) (c : List α → A) (s : List α) :
    f (cob c s) = cob (fun t => f (c t)) s := by
  induction s generalizing c <;> simp [cob, *]

theorem cob_sub (c c' : List α → A) (s : List α) :
    cob (fun t => c t - c' t) s = cob c s - cob c' s := by
  induction s generalizing c c' with
  | nil => simp [cob]
  | cons x s ih => simp only [cob, ih]; abel

theorem cob_map (f : β → α) (c : List α → A) (s : List β) :
    cob c (s.map f) = cob (fun t => c (t.map f)) s := by
  induction s generalizing c <;> simp [cob, *]

def prism (f g : β → α) (c : List α → A) : List β → A
  | [] => 0
  | x :: s => c (f x :: g x :: s.map g) - prism f g (fun t => c (f x :: t)) s

theorem map_prism (e : A →ₗ[ℤ] B) (f g : β → α) (c : List α → A) (s : List β) :
    e (prism f g c s) = prism f g (fun t => e (c t)) s := by
  induction s generalizing c <;> simp [prism, *]

theorem prism_sub (f g : β → α) (c c' : List α → A) (s : List β) :
    prism f g (fun t => c t - c' t) s = prism f g c s - prism f g c' s := by
  induction s generalizing c c' with
  | nil => simp [prism]
  | cons x s ih => simp only [prism, ih]; abel

theorem cob_prism (f g : β → α) (c : List α → A) (s : List β) :
    cob (prism f g c) s = c (s.map g) - c (s.map f) - prism f g (cob c) s := by
  induction s generalizing c with
  | nil => simp [prism, cob]
  | cons x s ih =>
    simp only [prism, cob, cob_sub, prism_sub, ih, List.map_cons, cob_map]; abel

theorem prism_mem {S : Submodule ℤ A} {c : List α → A} {f g : β → α} {s : List β}
    (h : ∀ t : List α, (∀ i ∈ t, ∃ x ∈ s, i = f x ∨ i = g x) → t.length = s.length + 1 →
      c t ∈ S) : prism f g c s ∈ S := by
  induction s generalizing c with
  | nil => exact zero_mem _
  | cons x s ih =>
    exact sub_mem (h _ (by simp; grind) (by simp))
      (ih fun t ht e => h _ (by simp; grind) (by simpa))

def dl (s : List α) : Ch α := .single s 1
def ex (f : List α → A) : Ch α →ₗ[ℤ] A := Finsupp.linearCombination ℤ f
def mp (f : β → α) : Ch β →ₗ[ℤ] Ch α := ex fun s => dl (s.map f)
def cone (x : α) : Ch α →ₗ[ℤ] Ch α := ex fun s => dl (x :: s)

@[simp] theorem ex_dl (f : List α → A) (s : List α) : ex f (dl s) = f s := by simp [ex, dl]

theorem ch_ext (f g : Ch α →ₗ[ℤ] A) (h : ∀ s, f (dl s) = g (dl s)) (z : Ch α) : f z = g z :=
  LinearMap.congr_fun (Finsupp.lhom_ext' fun s => LinearMap.ext_ring (h s)) z

theorem bdL_eq (s : List α) : bdL s = cob dl s := by
  induction s with
  | nil => rfl
  | cons a l ih =>
    rw [bdL, ih]
    have := map_cob (Finsupp.lmapDomain ℤ ℤ (List.cons a)) dl l
    simp only [Finsupp.lmapDomain_apply] at this
    rw [this, cob]
    simp [dl]

theorem bd_eq (z : Ch α) : bd α z = ex (cob dl) z := by
  rw [show (cob dl : List α → Ch α) = bdL from funext fun s => (bdL_eq s).symm]; rfl

theorem bd_mp (f : β → α) (z : Ch β) : bd α (mp f z) = mp f (bd β z) := by
  simp only [bd_eq]
  exact ch_ext (ex (cob dl) ∘ₗ mp f) (mp f ∘ₗ ex (cob dl))
    (by simp [mp, map_cob, cob_map]) z

theorem bd_cone (x : α) {z : Ch α} (h : bd α z = 0) : bd α (cone x z) = z := by
  rw [bd_eq] at h ⊢
  simpa [h] using ch_ext (ex (cob dl) ∘ₗ cone x) (.id - cone x ∘ₗ ex (cob dl))
    (by simp [cone, cob, map_cob]) z

theorem bd_prism (f g : β → α) {z : Ch β} (h : bd β z = 0) :
    bd α (ex (prism f g dl) z) = mp g z - mp f z := by
  rw [bd_eq] at h ⊢
  simpa [h] using ch_ext (ex (cob dl) ∘ₗ ex (prism f g dl))
    (mp g - mp f - ex (prism f g dl) ∘ₗ ex (cob dl))
    (by simp [mp, map_cob, map_prism, cob_prism]) z

theorem mp_mp {γ : Type} (f : γ → β) (g : β → α) (z : Ch γ) :
    mp g (mp f z) = mp (fun x => g (f x)) z :=
  ch_ext (mp g ∘ₗ mp f) _ (by simp [mp, Function.comp_def]) z

theorem mp_id (z : Ch α) : mp (fun x => x) z = z := ch_ext _ .id (by simp [mp]) z

theorem dl_mem {C : Set (List α)} {n : ℕ} {s : List α} (h : s ∈ C) (l : s.length = n) :
    dl s ∈ chains C n := Finsupp.single_mem_supported _ _ ⟨h, l⟩

theorem ex_mem {C : Set (List α)} {n : ℕ} {z : Ch α} {S : Submodule ℤ A} {f : List α → A}
    (hz : z ∈ chains C n) (h : ∀ t ∈ C, t.length = n → f t ∈ S) : ex f z ∈ S :=
  S.sum_mem fun t m => S.smul_mem _ (h t (hz m).1 (hz m).2)

end Chains

/-! ### Bornologies and combings -/

/-- A proper left-invariant bornology on `Γ`: `N r` is the finite set of elements of
size at most `r`. -/
structure Born (Γ : Type) [Group Γ] where
  N : ℕ → Set Γ
  mono : Monotone N
  fin : ∀ r, (N r).Finite
  exh : ∀ g, ∃ r, g ∈ N r
  inv : ∀ r, ∃ s, ∀ g ∈ N r, g⁻¹ ∈ N s
  mul : ∀ r, ∃ s, ∀ g ∈ N r, ∀ h ∈ N r, g * h ∈ N s

/-- A coarse combing of `Γ` out of `1`: paths `t ↦ ψ t g` from `1` to `g`. -/
structure Comb {Γ : Type} [Group Γ] (b : Born Γ) where
  ψ : ℕ → Γ → Γ
  start : ∀ g, ψ 0 g = 1
  stop : ∀ g, ∃ t, ∀ t' ≥ t, ψ t' g = g
  lip : ∀ r, ∃ s, ∀ t g h, g⁻¹ * h ∈ b.N r → (ψ t g)⁻¹ * ψ t h ∈ b.N s
  step : ∃ s, ∀ t g, (ψ t g)⁻¹ * ψ (t + 1) g ∈ b.N s

namespace Born

variable {Γ : Type} [Group Γ] (b : Born Γ)

/-- Lists of diameter at most `r`. -/
def rips (r : ℕ) : Set (List Γ) := {l | ∀ x ∈ l, ∀ y ∈ l, x⁻¹ * y ∈ b.N r}

theorem rips_mono : Monotone b.rips := fun _ _ h _ hl x hx y hy => b.mono h (hl x hx y hy)

/-- One scale absorbing products of up to three elements of size `≤ r` or their inverses. -/
theorem absorb (r : ℕ) : ∃ s, r ≤ s ∧ (1 : Γ) ∈ b.N s ∧ (∀ g ∈ b.N r, g⁻¹ ∈ b.N s) ∧
    ∀ g ∈ b.N r, ∀ h ∈ b.N r, g * h ∈ b.N s := by
  obtain ⟨s0, h0⟩ := b.exh 1
  obtain ⟨s1, h1⟩ := b.inv r
  obtain ⟨s2, h2⟩ := b.mul r
  exact ⟨r + s0 + s1 + s2, by omega, b.mono (by omega) h0,
    fun g hg => b.mono (by omega) (h1 g hg), fun g hg h hh => b.mono (by omega) (h2 g hg h hh)⟩

theorem cocompact (i r : ℕ) : ∃ R : Finset (List Γ), ∀ l ∈ b.rips i, l.length = r →
    ∃ g : Γ, l.map (g * ·) ∈ R := by
  classical
  have := (b.fin i).fintype
  refine ⟨Finset.univ.image fun v : Fin r → b.N i => List.ofFn fun j => (v j : Γ), ?_⟩
  rintro l hl rfl
  rcases l with _ | ⟨a, l⟩
  · exact ⟨1, Finset.mem_image.2 ⟨Fin.elim0, Finset.mem_univ _, by simp⟩⟩
  · refine ⟨a⁻¹, Finset.mem_image.2 ⟨fun j => ⟨a⁻¹ * (a :: l).get j,
      hl a (by simp) _ (List.get_mem _ _)⟩, by simp, ?_⟩⟩
    apply List.ext_getElem <;> simp

end Born

variable {Γ : Type} [Group Γ]

theorem Comb.stop_finset {b : Born Γ} (c : Comb b) (s : Finset Γ) :
    ∃ t, ∀ t' ≥ t, ∀ g ∈ s, c.ψ t' g = g := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s _ ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨u, hu⟩ := c.stop a
    refine ⟨max t u, fun t' h g hg => ?_⟩
    rcases Finset.mem_insert.1 hg with rfl | hg
    · exact hu t' (le_of_max_le_right h)
    · exact ht t' (le_of_max_le_left h) g hg

/-- A group with a coarse combing satisfies Brown's criterion. -/
theorem Comb.barFilt {b : Born Γ} (c : Comb b) : BarFilt Γ := by
  classical
  refine ⟨b.rips, b.rips_mono, by simp [Born.rips], ?_, ?_, b.cocompact, ?_⟩
  · intro i l hl k _ x hx y hy
    exact hl x (List.mem_of_mem_eraseIdx hx) y (List.mem_of_mem_eraseIdx hy)
  · intro i g l hl x hx y hy
    obtain ⟨x, hx', rfl⟩ := List.mem_map.1 hx
    obtain ⟨y, hy', rfl⟩ := List.mem_map.1 hy
    simpa [mul_assoc] using hl x hx' y hy'
  · intro i r
    obtain ⟨s1, h1⟩ := c.lip i
    obtain ⟨s2, h2⟩ := c.step
    obtain ⟨u, hu, o, hinv, -⟩ := b.absorb (s1 + s2)
    obtain ⟨v, hv, -, -, hmul⟩ := b.absorb u
    obtain ⟨w, hw, -, -, hmul'⟩ := b.absorb v
    have m1 : ∀ g ∈ b.N s1, g ∈ b.N u := fun g h => b.mono (by omega) h
    have m2 : ∀ g ∈ b.N s2, g ∈ b.N (s1 + s2) := fun g h => b.mono (by omega) h
    refine ⟨w, fun z hz hz0 => ?_⟩
    -- the vertices of a prism are close
    have key : ∀ t x y, x⁻¹ * y ∈ b.N i → ∀ p q,
        (p = c.ψ t x ∨ p = c.ψ (t + 1) x) → (q = c.ψ t y ∨ q = c.ψ (t + 1) y) →
        p⁻¹ * q ∈ b.N w := by
      intro t x y hxy p q hp hq
      have a : p⁻¹ * c.ψ t x ∈ b.N u := by
        rcases hp with rfl | rfl
        · simpa using o
        · simpa using hinv _ (m2 _ (h2 t x))
      have e : (c.ψ t y)⁻¹ * q ∈ b.N v := by
        rcases hq with rfl | rfl
        · simpa using b.mono hv o
        · exact b.mono (by omega) (h2 t y)
      have := hmul' _ (hmul _ a _ (m1 _ (h1 t x y hxy))) _ e
      simpa [mul_assoc] using this
    obtain ⟨T, hT⟩ := c.stop_finset (z.support.biUnion List.toFinset)
    have hfin : mp (c.ψ T) z = z := by
      conv_rhs => rw [← mp_id z]
      simp only [mp, ex, Finsupp.linearCombination_apply]
      refine Finsupp.sum_congr fun l hl => ?_
      congr 2
      exact List.map_congr_left fun g hg =>
        hT T le_rfl g (Finset.mem_biUnion.2 ⟨l, hl, List.mem_toFinset.2 hg⟩)
    have hstart : mp (c.ψ 0) z = mp (fun _ => (1 : Γ)) z := by
      rw [show c.ψ 0 = fun _ => 1 from funext c.start]
    refine ⟨cone 1 (mp (c.ψ 0) z) +
      ∑ t ∈ Finset.range T, ex (prism (c.ψ t) (c.ψ (t + 1)) dl) z, add_mem ?_ ?_, ?_⟩
    · rw [hstart]
      refine ex_mem (ex_mem hz (S := chains {l | ∀ x ∈ l, x = 1} r) fun l _ hl =>
        dl_mem (by simp) (by simpa using hl)) fun l hl e => dl_mem ?_ (by simp [e])
      have : ∀ x ∈ (1 : Γ) :: l, x = 1 := List.forall_mem_cons.2 ⟨rfl, hl⟩
      intro x hx y hy
      rw [this x hx, this y hy]
      simpa using b.mono (hv.trans hw) o
    · refine Submodule.sum_mem _ fun t _ => ex_mem hz fun l hl e => prism_mem fun s hs e' =>
        dl_mem (fun p hp q hq => ?_) (e' ▸ e ▸ rfl)
      obtain ⟨x, hx, hp⟩ := hs p hp
      obtain ⟨y, hy, hq⟩ := hs q hq
      exact key t x y (hl x hx y hy) p q hp hq
    · rw [map_add, map_sum, bd_cone _ (by rw [bd_mp, hz0, map_zero]),
        Finset.sum_congr rfl fun t _ => bd_prism (c.ψ t) (c.ψ (t + 1)) hz0,
        Finset.sum_range_sub (fun t => mp (c.ψ t) z), hfin]
      abel

end

end ReductionTheory
