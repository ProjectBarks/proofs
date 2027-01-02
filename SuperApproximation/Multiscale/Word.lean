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

public import SuperApproximation.Multiscale.Coset

/-!
# Words with independent random letters

`mean Ω f` is the average of `f` over `Ω`. `box S` is the set of tuples `v : Fin N → α` with
`v j ∈ S j`. A `Wd G` is a product built from the letters `v j` and constants; when its letters
have distinct indices, the law of its value on a uniform tuple of `box S` is `Wd.law`.
-/

@[expose] public section

set_option linter.all false

namespace Expansion

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

/-! ### Means -/

section Mean
variable {α β : Type*} {Ω : Finset α}

/-- The average of `f` over `Ω`. -/
def mean (Ω : Finset α) (f : α → ℝ) : ℝ := (∑ x ∈ Ω, f x) / #Ω

theorem mean_congr {f g : α → ℝ} (h : ∀ x ∈ Ω, f x = g x) : mean Ω f = mean Ω g := by
  rw [mean, mean, sum_congr rfl h]

theorem mean_mono {f g : α → ℝ} (h : ∀ x ∈ Ω, f x ≤ g x) : mean Ω f ≤ mean Ω g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)

theorem mean_nonneg {f : α → ℝ} (h : ∀ x ∈ Ω, 0 ≤ f x) : 0 ≤ mean Ω f :=
  div_nonneg (sum_nonneg h) (Nat.cast_nonneg _)

theorem mean_const (hΩ : Ω.Nonempty) (c : ℝ) : mean Ω (fun _ => c) = c := by
  rw [mean, sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hΩ.card_pos.ne')]

theorem mean_add (f g : α → ℝ) : mean Ω (fun x => f x + g x) = mean Ω f + mean Ω g := by
  simp only [mean, sum_add_distrib, add_div]

theorem mean_sub (f g : α → ℝ) : mean Ω (fun x => f x - g x) = mean Ω f - mean Ω g := by
  simp only [mean, sum_sub_distrib, sub_div]

theorem mean_mul_left (c : ℝ) (f : α → ℝ) : mean Ω (fun x => c * f x) = c * mean Ω f := by
  simp only [mean, ← mul_sum, mul_div_assoc]

theorem mean_mul_right (c : ℝ) (f : α → ℝ) : mean Ω (fun x => f x * c) = mean Ω f * c := by
  simp only [mean, ← sum_mul, div_mul_eq_mul_div]

theorem mean_sum (s : Finset β) (f : β → α → ℝ) :
    mean Ω (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, mean Ω (f i) := by
  simp only [mean, ← sum_div]; rw [sum_comm]

theorem mean_comm (Ω' : Finset β) (f : α → β → ℝ) :
    mean Ω (fun x => mean Ω' (f x)) = mean Ω' fun y => mean Ω fun x => f x y := by
  simp only [mean, ← sum_div]
  rw [sum_comm, div_right_comm]

theorem exists_mean_le (hΩ : Ω.Nonempty) (f : α → ℝ) : ∃ x ∈ Ω, mean Ω f ≤ f x := by
  obtain ⟨x, hx, h⟩ := exists_max_image Ω f hΩ
  exact ⟨x, hx, (mean_mono h).trans_eq (mean_const hΩ _)⟩

theorem mean_le_const (hΩ : Ω.Nonempty) {f : α → ℝ} {c : ℝ} (h : ∀ x ∈ Ω, f x ≤ c) :
    mean Ω f ≤ c := (mean_mono h).trans_eq (mean_const hΩ c)

theorem le_mean_const (hΩ : Ω.Nonempty) {f : α → ℝ} {c : ℝ} (h : ∀ x ∈ Ω, c ≤ f x) :
    c ≤ mean Ω f := (mean_const hΩ c).symm.trans_le (mean_mono h)

/-- The mean of a function of `φ` when all fibers of `φ` over `T` have the same size. -/
theorem mean_comp_of_fibers [DecidableEq β] {T : Finset β} {φ : α → β} {M : ℕ} (hM : 0 < M)
    (hφ : ∀ x ∈ Ω, φ x ∈ T) (hfib : ∀ b ∈ T, #{x ∈ Ω | φ x = b} = M) (f : β → ℝ) :
    mean Ω (fun x => f (φ x)) = mean T f := by
  have hc : #Ω = #T * M := by
    rw [card_eq_sum_card_fiberwise hφ, sum_congr rfl hfib, sum_const, smul_eq_mul]
  have hs : ∑ x ∈ Ω, f (φ x) = M * ∑ b ∈ T, f b := by
    rw [← sum_fiberwise_of_maps_to hφ, mul_sum]
    refine sum_congr rfl fun b hb => ?_
    rw [sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2], sum_const, hfib b hb, nsmul_eq_mul]
  rw [mean, mean, hs, hc, Nat.cast_mul, mul_comm (#T : ℝ),
    mul_div_mul_left _ _ (Nat.cast_ne_zero.2 hM.ne')]

end Mean

/-! ### Boxes -/

section Box
variable {α β γ : Type*} [One α] {N : ℕ}

/-- The tuples with `j`-th entry in `S j`. -/
def box (S : ℕ → Finset α) (N : ℕ) : Finset (Fin N → α) := Fintype.piFinset fun j => S j

/-- The `j`-th entry of a tuple. -/
def rd (v : Fin N → α) (j : ℕ) : α := if h : j < N then v ⟨j, h⟩ else 1

theorem rd_coe (v : Fin N → α) (j : Fin N) : rd v j = v j := dite_eq_left j.2

theorem mem_box {S : ℕ → Finset α} {v : Fin N → α} : v ∈ box S N ↔ ∀ j < N, rd v j ∈ S j := by
  rw [box, Fintype.mem_piFinset]
  exact ⟨fun h j hj => by rw [rd, dite_eq_left hj]; exact h _,
    fun h j => rd_coe v j ▸ h j j.2⟩

theorem box_nonempty {S : ℕ → Finset α} (h : ∀ j < N, (S j).Nonempty) : (box S N).Nonempty :=
  Fintype.piFinset_nonempty.2 fun j => h j j.2

/-- `f` depends only on the entries with index in `I`. -/
def DepOn (I : ℕ → Prop) (f : (ℕ → α) → β) : Prop := ∀ v w, (∀ j, I j → v j = w j) → f v = f w

/-- Functions of disjoint sets of coordinates are independent. -/
theorem mean_box_indep {S : ℕ → Finset α} {I : ℕ → Prop} {f : (ℕ → α) → β} {g : (ℕ → α) → γ}
    (hf : DepOn I f) (hg : DepOn (fun j => ¬ I j) g) (F : β → γ → ℝ) :
    mean (box S N) (fun v => F (f (rd v)) (g (rd v))) =
      mean (box S N) fun v => mean (box S N) fun w => F (f (rd v)) (g (rd w)) := by
  classical
  rcases (box S N).eq_empty_or_nonempty with h0 | hne
  · simp [h0, mean]
  set mix : (Fin N → α) → (Fin N → α) → Fin N → α := fun v w j => if I j then v j else w j
    with hmix
  have hmem : ∀ v ∈ box S N, ∀ w ∈ box S N, mix v w ∈ box S N := fun v hv w hw => by
    rw [box, Fintype.mem_piFinset] at *
    intro j; simp only [hmix]; split_ifs
    exacts [hv j, hw j]
  have hmf : ∀ v w, f (rd (mix v w)) = f (rd v) := fun v w => hf _ _ fun j hj => by
    unfold rd; split_ifs <;> simp [hmix, hj]
  have hmg : ∀ v w, g (rd (mix v w)) = g (rd w) := fun v w => hg _ _ fun j hj => by
    unfold rd; split_ifs <;> simp [hmix, hj]
  have hmm : ∀ v w, mix (mix v w) (mix w v) = v := fun v w => by
    funext j; simp only [hmix]; split_ifs <;> rfl
  rw [← mean_const hne (mean (box S N) fun v => F (f (rd v)) (g (rd v)))]
  have e : (mean (box S N) fun _ => mean (box S N) fun v => F (f (rd v)) (g (rd v))) =
      mean (box S N) fun v => mean (box S N) fun _ => F (f (rd v)) (g (rd v)) :=
    mean_comm _ _
  rw [e]
  simp only [mean, ← sum_div, ← sum_product']
  congr 2
  refine sum_nbij' (fun p => (mix p.1 p.2, mix p.2 p.1)) (fun p => (mix p.1 p.2, mix p.2 p.1))
    ?_ ?_ ?_ ?_ ?_
  · intro p hp; rw [mem_product] at *; exact ⟨hmem _ hp.1 _ hp.2, hmem _ hp.2 _ hp.1⟩
  · intro p hp; rw [mem_product] at *; exact ⟨hmem _ hp.1 _ hp.2, hmem _ hp.2 _ hp.1⟩
  · intro p _; simp [hmm]
  · intro p _; simp [hmm]
  · intro p _; simp only [hmf, hmg]

/-- The `j`-th entry of a uniform tuple is uniform. -/
theorem mean_box_coord {S : ℕ → Finset α} (hS : ∀ j < N, (S j).Nonempty) {j : ℕ} (hj : j < N)
    (F : α → ℝ) : mean (box S N) (fun v => F (rd v j)) = mean (S j) F := by
  classical
  set i : Fin N := ⟨j, hj⟩
  have hrd : ∀ v : Fin N → α, rd v j = v i := fun v => rd_coe v i
  simp only [hrd]
  have hupd : ∀ v ∈ box S N, ∀ a ∈ S j, Function.update v i a ∈ box S N := fun v hv a ha => by
    rw [box, Fintype.mem_piFinset] at *
    intro l
    by_cases hl : l = i
    · subst hl; simpa [i] using ha
    · rw [Function.update_of_ne hl]; exact hv l
  have hmem : ∀ v ∈ box S N, v i ∈ S j := fun v hv => Fintype.mem_piFinset.1 hv i
  -- each value is attained equally often
  have hcard : ∀ a ∈ S j, ∀ b ∈ S j,
      #{v ∈ box S N | v i = a} = #{v ∈ box S N | v i = b} := fun a ha b hb => by
    refine card_nbij' (fun v => Function.update v i b) (fun v => Function.update v i a)
      ?_ ?_ ?_ ?_
    · intro v hv
      simp only [coe_filter, Set.mem_ofPred_eq] at *
      exact ⟨hupd v hv.1 b hb, by simp⟩
    · intro v hv
      simp only [coe_filter, Set.mem_ofPred_eq] at *
      exact ⟨hupd v hv.1 a ha, by simp⟩
    · intro v hv
      simp only [coe_filter, Set.mem_ofPred_eq] at hv
      simp [← hv.2]
    · intro v hv
      simp only [coe_filter, Set.mem_ofPred_eq] at hv
      simp [← hv.2]
  obtain ⟨v, hv⟩ := box_nonempty hS
  exact mean_comp_of_fibers (Ω := box S N) (T := S j) (φ := fun (v : Fin N → α) => v i)
    (M := #{w ∈ box S N | w i = v i}) (card_pos.2 ⟨v, mem_filter.2 ⟨hv, rfl⟩⟩) hmem
    (fun b hb => hcard b hb _ (hmem v hv)) F

end Box

/-! ### Words -/

/-- A product of letters `v j` and constants. -/
inductive Wd (G : Type) where
  | var : ℕ → Wd G
  | cst : G → Wd G
  | mul : Wd G → Wd G → Wd G
  | inv : Wd G → Wd G

namespace Wd

variable {G H : Type}

/-- The value of the word. -/
def eval [Group G] (v : ℕ → G) : Wd G → G
  | var j => v j
  | cst c => c
  | mul a b => eval v a * eval v b
  | inv a => (eval v a)⁻¹

/-- The indices of the letters. -/
def vars : Wd G → List ℕ
  | var j => [j]
  | cst _ => []
  | mul a b => vars a ++ vars b
  | inv a => vars a

/-- The number of letters and constants. -/
def len : Wd G → ℕ
  | var _ => 1
  | cst _ => 1
  | mul a b => len a + len b
  | inv a => len a

/-- Apply `φ` to the constants. -/
def map (φ : G → H) : Wd G → Wd H
  | var j => var j
  | cst c => cst (φ c)
  | mul a b => mul (map φ a) (map φ b)
  | inv a => inv (map φ a)

/-- All constants satisfy `P`. -/
def AllC (P : G → Prop) : Wd G → Prop
  | var _ => True
  | cst c => P c
  | mul a b => AllC P a ∧ AllC P b
  | inv a => AllC P a

theorem vars_map (φ : G → H) (w : Wd G) : (w.map φ).vars = w.vars := by
  induction w <;> simp [map, vars, *]

theorem eval_congr [Group G] (w : Wd G) {v v' : ℕ → G} (h : ∀ j ∈ w.vars, v j = v' j) :
    w.eval v = w.eval v' := by
  induction w with
  | var j => exact h j (by simp [vars])
  | cst c => rfl
  | mul a b iha ihb =>
    simp only [eval]
    rw [iha fun j hj => h j (by simp [vars, hj]), ihb fun j hj => h j (by simp [vars, hj])]
  | inv a ih => simp only [eval]; rw [ih h]

theorem eval_map [Group G] [Group H] (φ : G →* H) (v : ℕ → G) (w : Wd G) :
    (w.map φ).eval (fun j => φ (v j)) = φ (w.eval v) := by
  induction w <;> simp [map, eval, *]

theorem eval_mem [Group G] {A : Set G} {v : ℕ → G} (w : Wd G) (hv : ∀ j ∈ w.vars, v j ∈ A)
    (hc : w.AllC (· ∈ A)) : w.eval v ∈ Calculus.wordBall A w.len := by
  induction w with
  | var j => exact Calculus.mem_wordBall_of_mem (hv j (by simp [vars])) le_rfl
  | cst c => exact Calculus.mem_wordBall_of_mem hc le_rfl
  | mul a b iha ihb =>
    exact Calculus.mul_mem_wordBall (iha (fun j hj => hv j (by simp [vars, hj])) hc.1)
      (ihb (fun j hj => hv j (by simp [vars, hj])) hc.2)
  | inv a ih => exact Calculus.inv_mem_wordBall (ih hv hc)

variable [Fintype G] [Group G] [DecidableEq G]

/-- The law of the value when the letter `j` is uniform on `S j`. -/
def law (S : ℕ → Finset G) : Wd G → G → ℝ
  | var j => unif (S j)
  | cst c => pt c
  | mul a b => avg (law S a) (law S b)
  | inv a => flp (law S a)

theorem isProb_law {S : ℕ → Finset G} (w : Wd G) (hS : ∀ j ∈ w.vars, (S j).Nonempty) :
    IsProb (w.law S) := by
  induction w with
  | var j => exact isProb_unif (hS j (by simp [vars]))
  | cst c => exact isProb_pt c
  | mul a b iha ihb =>
    exact (iha fun j hj => hS j (by simp [vars, hj])).mul
      (ihb fun j hj => hS j (by simp [vars, hj]))
  | inv a ih => exact isProb_flp (ih hS)

theorem law_congr {S T : ℕ → Finset G} (w : Wd G) (h : ∀ j ∈ w.vars, S j = T j) :
    w.law S = w.law T := by
  induction w with
  | var j => simp only [law]; rw [h j (by simp [vars])]
  | cst c => rfl
  | mul a b iha ihb =>
    simp only [law]
    rw [iha fun j hj => h j (by simp [vars, hj]), ihb fun j hj => h j (by simp [vars, hj])]
  | inv a ih => simp only [law]; rw [ih h]

/-- The law of the value of a word with distinct letters on a uniform tuple. -/
theorem mean_eval {S : ℕ → Finset G} {N : ℕ} (hS : ∀ j < N, (S j).Nonempty) (w : Wd G)
    (hnd : w.vars.Nodup) (hlt : ∀ j ∈ w.vars, j < N) (F : G → ℝ) :
    mean (box S N) (fun v => F (w.eval (rd v))) = ∑ x, w.law S x * F x := by
  induction w generalizing F with
  | var j =>
    rw [law, sum_unif_mul]
    exact mean_box_coord hS (hlt j (by simp [vars])) F
  | cst c =>
    rw [law, sum_pt_mul]
    simp only [eval]
    exact mean_const (box_nonempty hS) _
  | mul a b iha ihb =>
    rw [vars, List.nodup_append] at hnd
    simp only [eval, law]
    rw [sum_avg_mul, mean_box_indep (I := (· ∈ a.vars)) (f := a.eval) (g := b.eval)
      (fun v w h => a.eval_congr h)
      (fun v w h => b.eval_congr fun j hj => h j fun hj' => hnd.2.2 j hj' j hj rfl)
      fun x y => F (x * y)]
    have hb : ∀ x, (mean (box S N) fun w => F (x * b.eval (rd w))) =
        ∑ y, b.law S y * F (x * y) := fun x =>
      ihb hnd.2.1 (fun j hj => hlt j (by simp [vars, hj])) fun y => F (x * y)
    simp only [hb]
    exact iha hnd.1 (fun j hj => hlt j (by simp [vars, hj])) fun x => ∑ y, b.law S y * F (x * y)
  | inv a ih =>
    simp only [eval, law]
    rw [ih hnd hlt fun x => F x⁻¹, ← sum_inv']
    simp [flp]

end Wd

end

end Expansion
