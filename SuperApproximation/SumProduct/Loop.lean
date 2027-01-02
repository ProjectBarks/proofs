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

public import SuperApproximation.Bilinear.AlmostHom
public import SuperApproximation.Tools.Amplify
public import SuperApproximation.SumProduct.Cover

@[expose] public section

set_option linter.all false

namespace SumProduct

open Finset
set_option linter.style.openClassical false
open scoped Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

open Real (exp log)
open VF (red rep)

/-! # Building frames from defects of the section -/

section Count
variable {X : Type*} [Fintype X]

/-- The number of points satisfying `Q`. -/
def cnt (Q : X → Prop) : ℝ := ∑ x, ind (Q x)

theorem cnt_eq (Q : X → Prop) [DecidablePred Q] : cnt Q = #{x | Q x} := sum_ind _ _

theorem cnt_nonneg (Q : X → Prop) : 0 ≤ cnt Q := sum_nonneg fun _ _ => ind_nonneg _

theorem cnt_mono {Q Q' : X → Prop} (h : ∀ x, Q x → Q' x) : cnt Q ≤ cnt Q' :=
  sum_le_sum fun x _ => by
    by_cases hx : Q x
    · rw [ind_pos hx, ind_pos (h x hx)]
    · rw [ind_neg hx]; exact ind_nonneg _

theorem cnt_congr {Q Q' : X → Prop} (h : ∀ x, Q x ↔ Q' x) : cnt Q = cnt Q' :=
  le_antisymm (cnt_mono fun x => (h x).1) (cnt_mono fun x => (h x).2)

theorem cnt_le_add {Q Q' Q'' : X → Prop} (h : ∀ x, Q x → Q' x ∨ Q'' x) :
    cnt Q ≤ cnt Q' + cnt Q'' := by
  rw [cnt, cnt, cnt, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  by_cases hx : Q x
  · rw [ind_pos hx]
    rcases h x hx with h | h
    · rw [ind_pos h]; linarith [ind_nonneg (Q'' x)]
    · rw [ind_pos h]; linarith [ind_nonneg (Q' x)]
  · rw [ind_neg hx]; linarith [ind_nonneg (Q' x), ind_nonneg (Q'' x)]

theorem cnt_equiv (e : X ≃ X) (Q : X → Prop) : cnt (fun x => Q (e x)) = cnt Q :=
  Equiv.sum_comp e fun x => ind (Q x)

theorem cnt_prod (Q : X → Prop) : cnt (fun t : X × X => Q t.1) = Fintype.card X * cnt Q := by
  rw [cnt, Fintype.sum_prod_type, cnt, mul_sum]
  simp

theorem ind_le_one (Q : Prop) : ind Q ≤ 1 := by unfold ind; split_ifs <;> norm_num

theorem cnt_le (Q : X → Prop) : cnt Q ≤ Fintype.card X := by
  simpa [cnt] using sum_le_sum fun x (_ : x ∈ univ) => ind_le_one (Q x)

/-- Some outcome keeps at least `c` times the weight. -/
theorem exists_keep' [Nonempty X] {κ : Type*} (J : Finset κ) (w : κ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (Q : X → κ → Prop) (c : ℝ) (h : ∀ i ∈ J, c * Fintype.card X ≤ cnt (Q · i)) :
    ∃ x, c * ∑ i ∈ J, w i ≤ ∑ i ∈ J with Q x i, w i := by
  obtain ⟨x, hx⟩ := Calculus.exists_average_le fun x => ∑ i ∈ J, w i * ind (Q x i)
  refine ⟨x, ?_⟩
  have e : ∑ i ∈ J with Q x i, w i = ∑ i ∈ J, w i * ind (Q x i) := by
    rw [sum_filter]; exact sum_congr rfl fun i _ => by unfold ind; split_ifs <;> simp
  rw [e]
  refine le_trans ?_ hx
  have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  rw [le_div_iff₀ hX, sum_comm, mul_sum, sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [← mul_sum]
  have := mul_le_mul_of_nonneg_left (h i hi) (hw i)
  unfold cnt at this
  linarith

/-- Some outcome has at most the expected weight. -/
theorem exists_drop' [Nonempty X] {κ : Type*} (J : Finset κ) (w : κ → ℝ)
    (Q : X → κ → Prop) (c : ℝ) (h : ∀ i ∈ J, cnt (Q · i) ≤ c * Fintype.card X)
    (hw : ∀ i, 0 ≤ w i) :
    ∃ x, ∑ i ∈ J, w i * ind (Q x i) ≤ c * ∑ i ∈ J, w i := by
  obtain ⟨x, hx⟩ := Calculus.exists_average_le fun x => -∑ i ∈ J, w i * ind (Q x i)
  refine ⟨x, ?_⟩
  have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  simp only [sum_neg_distrib, neg_div, neg_le_neg_iff] at hx
  refine hx.trans ?_
  rw [div_le_iff₀ hX, sum_comm, mul_sum, sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [← mul_sum]
  have := mul_le_mul_of_nonneg_left (h i hi) (hw i)
  unfold cnt at this
  linarith

end Count

theorem ind_ite {Q Q' : Prop} {_ : Decidable Q'} (h : Q ↔ Q') :
    ind Q = if Q' then 1 else 0 := by
  by_cases hq : Q
  · rw [ind_pos hq, ite_eq_left (h.1 hq)]
  · rw [ind_neg hq, ite_eq_right (mt h.2 hq)]

/-- Additive form of the correction of almost homomorphisms. -/
theorem exists_addHom {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] (ψ : G → H)
    (h : 12 * cnt (fun t : G × G => ψ (t.1 + t.2) ≠ ψ t.1 + ψ t.2) ≤
      (Fintype.card G : ℝ) * Fintype.card G) :
    ∃ f : G →+ H, Fintype.card G * cnt (fun x => f x ≠ ψ x) ≤
      2 * cnt (fun t : G × G => ψ (t.1 + t.2) ≠ ψ t.1 + ψ t.2) := by
  let ψ' : Multiplicative G → Multiplicative H := fun x => Multiplicative.ofAdd (ψ x.toAdd)
  have e : (Calculus.homDefect ψ' : ℝ) =
      cnt (fun t : G × G => ψ (t.1 + t.2) ≠ ψ t.1 + ψ t.2) := by
    rw [cnt, Calculus.homDefect_eq_sum, Fintype.sum_prod_type]
    push_cast
    refine Fintype.sum_equiv Multiplicative.toAdd _ _ fun x =>
      Fintype.sum_equiv Multiplicative.toAdd _ _ fun y => ?_
    exact (ind_ite Iff.rfl).symm
  have e0 : Fintype.card (Multiplicative G) = Fintype.card G :=
    Fintype.card_congr Multiplicative.toAdd
  rw [← e] at h ⊢
  obtain ⟨f, hf⟩ := Calculus.exists_monoidHom_of_homDefect ψ' (by rw [e0]; exact_mod_cast h)
  refine ⟨AddMonoidHom.mk' (fun x => (f (Multiplicative.ofAdd x)).toAdd)
    fun x y => congrArg Multiplicative.toAdd (f.map_mul x y), ?_⟩
  have hf' := (Nat.cast_le (α := ℝ)).2 hf
  push_cast at hf'
  rw [e0] at hf'
  refine le_trans (le_of_eq ?_) hf'
  congr 1
  rw [cnt, ← sum_boole]
  refine Fintype.sum_equiv Multiplicative.ofAdd _ _ fun x => ?_
  exact ind_ite Iff.rfl

theorem quarter_cnt {X V : Type*} [Fintype X] [AddCommGroup V] (f : X → V) (W : AddSubgroup V)
    {m : ℕ} (hm : 0 < m) (h : (Fintype.card X : ℝ) ≤ m * cnt fun x => f x ∉ W) :
    (1 / 4 : ℝ) * Fintype.card ((Fin m → X) × (Fin m → Bool)) ≤
      cnt fun ω : (Fin m → X) × (Fin m → Bool) =>
        Expansion.bsum (fun i => f (ω.1 i)) ω.2 ∉ W := by
  rw [cnt_eq] at h ⊢
  convert Expansion.quarter_le_bsum f W hm (by exact_mod_cast h)

namespace Sys
variable {ι Ω E : Type} [CommRing E] [Fintype ι] [Fintype Ω]

/-- A covering of `G` by realizable vectors. -/
structure Cov (S : Sys ι Ω E) (N : ι → ℕ) (k : ℕ) where
  ξ : S.GV k
  σ : S.G N → S.GV k
  hξ : ∀ i, (S.V i).DV 0 (ξ i)
  hσ : ∀ g i, (S.V i).DV 0 (σ g i)
  rσ : ∀ g, S.RlV 1 1 (σ g)
  sec : ∀ g i, red 0 (N i) (ξ i ⬝ᵥ σ g i) = g i

theorem exists_cov {S : Sys ι Ω E} {N : ι → ℕ} {k : ℕ} {β : ℝ} (h : S.NC β N)
    (hE : S.energy N k β < 2) [Nonempty Ω] : Nonempty (S.Cov N k) :=
  let ⟨ξ, σ, h1, h2, h3, h4⟩ := exists_cover h hE
  ⟨⟨ξ, σ, h1, h2, h3, h4⟩⟩

namespace Cov
variable {S : Sys ι Ω E} {N : ι → ℕ} {k : ℕ} (C : S.Cov N k)

/-- The defect of additivity. -/
def dfc (t : S.G N × S.G N) : S.GV k := C.σ t.1 + C.σ t.2 - C.σ (t.1 + t.2)

/-- A vector killed by `ξ` modulo `N`. -/
def Ker (z : S.GV k) : Prop := ∀ i, (S.V i).DV 0 (z i) ∧ (S.V i).D (N i) (C.ξ i ⬝ᵥ z i)

theorem ker_dfc (t : S.G N × S.G N) : C.Ker (C.dfc t) := fun i => by
  have h1 := dot0 (C.hξ i) (C.hσ t.1 i)
  have h2 := dot0 (C.hξ i) (C.hσ t.2 i)
  have h3 := dot0 (C.hξ i) (C.hσ (t.1 + t.2) i)
  refine ⟨(S.V i).dv_sub ((S.V i).dv_add (C.hσ _ i) (C.hσ _ i)) (C.hσ _ i), ?_⟩
  simp only [dfc, Pi.sub_apply, Pi.add_apply, dotProduct_sub, dotProduct_add]
  rw [← VF.red_eq_iff ((S.V i).add h1 h2) h3, VF.red_add h1 h2, C.sec, C.sec, C.sec]; rfl

theorem rl_dfc (t : S.G N × S.G N) : S.RlV 1 3 (C.dfc t) :=
  ((C.rσ _).add (C.rσ _)).sub (C.rσ _)

/-- A random subsum of defects. -/
def smp {m : ℕ} (ω : (Fin m → S.G N × S.G N) × (Fin m → Bool)) : S.GV k :=
  Expansion.bsum (fun j => C.dfc (ω.1 j)) ω.2

theorem smp_apply {m : ℕ} (ω : (Fin m → S.G N × S.G N) × (Fin m → Bool)) (i : ι) :
    C.smp ω i = Expansion.bsum (fun j => C.dfc (ω.1 j) i) ω.2 := by
  simp only [smp, Expansion.bsum, Finset.sum_apply]
  exact sum_congr rfl fun j _ => by split_ifs <;> rfl

theorem ker_smp {m : ℕ} (ω : (Fin m → S.G N × S.G N) × (Fin m → Bool)) : C.Ker (C.smp ω) :=
  fun i => by
  rw [smp_apply, Expansion.bsum, dotProduct_sum]
  constructor
  · refine (S.V i).dv_sum fun j _ => ?_
    split_ifs
    exacts [(C.ker_dfc _ i).1, (S.V i).dv_zero _]
  · refine (S.V i).sum fun j _ => ?_
    split_ifs
    · exact (C.ker_dfc _ i).2
    · simpa using (S.V i).zero _

theorem rl_smp {m : ℕ} (ω : (Fin m → S.G N × S.G N) × (Fin m → Bool)) :
    S.RlV 1 (m * 3) (C.smp ω) := fun l => by
  have := Rl.sum (m := 3) (fun j i => (if ω.2 j then C.dfc (ω.1 j) else 0) i l) fun j => by
    split_ifs
    exacts [C.rl_dfc _ l, Rl.zero]
  rw [Fintype.card_fin] at this
  convert this using 1
  funext i
  simp [smp, Expansion.bsum]

end Cov
end Sys

/-- The vectors whose residual is deep. -/
def _root_.SumProduct.VF.Frame.sub {L : Type} [Field L] {V : VF L} {k r : ℕ}
    {Y : Fin r → Fin k → L} (F : V.Frame Y) (b : ℤ) : AddSubgroup (Fin k → L) where
  carrier := {x | V.DV b (F.res x)}
  add_mem' {x y} hx hy := by
    change V.DV b (F.res (x + y)); rw [F.res_add]; exact V.dv_add hx hy
  zero_mem' := by change V.DV b (F.res 0); rw [F.res_zero]; exact V.dv_zero _
  neg_mem' {x} hx := by
    change V.DV b (F.res (-x)); rw [← zero_sub, F.res_sub, F.res_zero]
    exact V.dv_sub (V.dv_zero _) hx

namespace Sys.Cov
variable {ι Ω E : Type} [CommRing E] [Fintype ι] [Fintype Ω]
variable {S : Sys ι Ω E} {N : ι → ℕ} {k : ℕ} (C : S.Cov N k) (b : ι → ℕ) (m : ℕ)

/-- The number of defects outside the frame. -/
def ndf {r : ℕ} {i : ι} {Y : Fin r → Fin k → (S.P i).L} (F : (S.V i).Frame Y) : ℝ :=
  cnt fun t => C.dfc t i ∉ F.sub (b i)

/-- The number of pairs. -/
abbrev np : ℝ := Fintype.card (S.G N × S.G N)

/-- `i` carries a frame of bounded loss in which defects are rare. -/
def Good {r : ℕ} (Y : Fin r → S.GV k) (i : ι) : Prop :=
  ∃ F : (S.V i).Frame fun j => Y j i, F.g ≤ r * b i ∧ m * C.ndf b F ≤ np (S := S) (N := N)

/-- The outcome of the loop. -/
def Out (w₀ : ℝ) : Prop :=
  ∃ (r : ℕ) (Y : Fin r → S.GV k) (J : Finset ι), r ≤ k ∧ w₀ ≤ S.wt J ∧
    (∀ j, C.Ker (Y j) ∧ S.RlV 1 (m * 3) (Y j)) ∧ ∀ i ∈ J, C.Good b m Y i

theorem _root_.SumProduct.Sys.cons_apply {r : ℕ} (z : S.GV k) (Y : Fin r → S.GV k) (i : ι) :
    (fun j => (Fin.cons z Y : Fin (r + 1) → S.GV k) j i) = Fin.cons (z i) fun j => Y j i :=
  funext fun j => Fin.cases rfl (fun _ => rfl) j

theorem loop (hm : 0 < m) (fuel : ℕ) : ∀ (r : ℕ) (Y : Fin r → S.GV k) (J : Finset ι),
    r + fuel = k → (∀ j, C.Ker (Y j) ∧ S.RlV 1 (m * 3) (Y j)) →
    (∀ i ∈ J, ∃ F : (S.V i).Frame fun j => Y j i, F.g ≤ r * b i) →
    C.Out b m ((1 / 8) ^ fuel * (1 / 2) * S.wt J) := by
  induction fuel with
  | zero =>
    intro r Y J hr hY hF
    refine ⟨r, Y, J, by omega, ?_, hY, fun i hi => ?_⟩
    · have := S.wt_nonneg J; simp; linarith
    · obtain ⟨F, hg⟩ := hF i hi
      refine ⟨F, hg, ?_⟩
      have : C.ndf b F = 0 := sum_eq_zero fun t _ => ind_neg fun h => h (by
        change (S.V i).DV _ (F.res _); rw [F.res_of_full (by omega)]; exact (S.V i).dv_zero _)
      rw [this, mul_zero]; positivity
  | succ fuel ih =>
    intro r Y J hr hY hF
    have hpow : (1 / 8 : ℝ) ^ (fuel + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    by_cases hJ : S.wt J ≤ 2 * S.wt {i ∈ J | C.Good b m Y i}
    · refine ⟨r, Y, {i ∈ J | C.Good b m Y i}, by omega, ?_, hY, fun i hi => (mem_filter.1 hi).2⟩
      have := S.wt_nonneg J
      nlinarith
    have hsplit := S.wt_split J (C.Good b m Y)
    set B := {i ∈ J | ¬ C.Good b m Y i} with hB
    have hBJ : B ⊆ J := filter_subset _ _
    have hbad : ∀ i ∈ B, ∃ F : (S.V i).Frame fun j => Y j i, F.g ≤ r * b i ∧
        np (S := S) (N := N) < m * C.ndf b F := fun i hi => by
      obtain ⟨F, hg⟩ := hF i (hBJ hi)
      exact ⟨F, hg, lt_of_not_ge fun h => (mem_filter.1 hi).2 ⟨F, hg, h⟩⟩
    let Q : (Fin m → S.G N × S.G N) × (Fin m → Bool) → ι → Prop := fun ω i =>
      ∃ F' : (S.V i).Frame fun j => (Fin.cons (C.smp ω) Y : Fin (r + 1) → S.GV k) j i,
        F'.g ≤ (r + 1 : ℕ) * b i
    obtain ⟨ω, hω⟩ := exists_keep' B S.w S.w_nonneg Q (1 / 4) fun i hi => by
      obtain ⟨F, hg, hlt⟩ := hbad i hi
      refine (quarter_cnt (fun t => C.dfc t i) (F.sub (b i)) hm hlt.le).trans
        (cnt_mono fun ω h => ?_)
      rw [← smp_apply] at h
      obtain ⟨F', hF'⟩ := F.extend (b := b i) h (C.ker_smp ω i).1
      show ∃ F' : (S.V i).Frame fun j => (Fin.cons (C.smp ω) Y : Fin (r + 1) → S.GV k) j i,
        F'.g ≤ (r + 1 : ℕ) * b i
      rw [cons_apply]
      exact ⟨F', by push_cast; linarith⟩
    obtain ⟨r', Y', J', h1, h2, h3⟩ := ih (r + 1) (Fin.cons (C.smp ω) Y) {i ∈ B | Q ω i}
      (by omega) (fun j => Fin.cases ⟨C.ker_smp ω, C.rl_smp ω⟩ hY j)
      fun i hi => (mem_filter.1 hi).2
    refine ⟨r', Y', J', h1, le_trans ?_ h2, h3⟩
    change 1 / 4 * S.wt B ≤ S.wt _ at hω
    have : (0 : ℝ) ≤ (1 / 8) ^ fuel := by positivity
    rw [pow_succ]
    have h8 : 1 / 8 * S.wt J ≤ S.wt {i ∈ B | Q ω i} := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h8 this]

/-- **The loop.** -/
theorem exists_frames (hm : 0 < m) (J : Finset ι) :
    C.Out b m ((1 / 8) ^ k * (1 / 2) * S.wt J) :=
  C.loop b m hm k 0 Fin.elim0 J (by omega) (fun j => j.elim0)
    fun i _ => ⟨VF.Frame.init _, by simp [VF.Frame.init]⟩

end Sys.Cov

end

end SumProduct
