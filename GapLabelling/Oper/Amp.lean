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

public import GapLabelling.Oper.Index
public import GapLabelling.Oper.StdFrame

@[expose] public section

section
/-!
# Finite amplifications of a frame

`Φ.amp κ` is the frame on `HSum κ E` (finitely many copies of `E`) indexed by `κ × ι`.
`slot i j T` is the operator with the single entry `T` from copy `j` to copy `i`,
`ent i j M` is the entry `(i, j)` of `M`, and `diagOp f` is block diagonal.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace GapLabelling.Oper

open MeasureTheory Filter Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal ComplexConjugate

noncomputable section

section Slot

variable {κ H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The operator on `HSum κ H` with the single entry `T` from copy `j` to copy `i`. -/
def slot (i j : κ) (T : H →L[ℂ] H) : HSum κ H →L[ℂ] HSum κ H := incl i ∘L T ∘L evl j

/-- The entry `(i, j)` of an operator on `HSum κ H`. -/
def ent (i j : κ) (M : HSum κ H →L[ℂ] HSum κ H) : H →L[ℂ] H := evl i ∘L M ∘L incl j

theorem slot_apply (i j : κ) (T : H →L[ℂ] H) (x : HSum κ H) : slot i j T x = incl i (T (x j)) :=
  rfl

theorem ent_apply (i j : κ) (M : HSum κ H →L[ℂ] HSum κ H) (x : H) :
    ent i j M x = M (incl j x) i := rfl

@[simp] theorem slot_mul_slot (i j k : κ) (S T : H →L[ℂ] H) :
    slot i j S * slot j k T = slot i k (S * T) := by
  ext1 x; simp [slot_apply]

@[simp] theorem slot_mul_slot_assoc (i j k : κ) (S T : H →L[ℂ] H)
    (M : HSum κ H →L[ℂ] HSum κ H) :
    slot i j S * (slot j k T * M) = slot i k (S * T) * M := by
  rw [← mul_assoc, slot_mul_slot]

theorem slot_mul_slot_ne (i : κ) {j l : κ} (k : κ) (h : j ≠ l) (S T : H →L[ℂ] H) :
    slot i j S * slot l k T = 0 := by
  ext1 x; simp [slot_apply, incl_apply_ne h]

@[simp] theorem slot_zero (i j : κ) : slot i j (0 : H →L[ℂ] H) = 0 := by
  ext1 x; simp [slot_apply]
@[simp] theorem slot_add (i j : κ) (S T : H →L[ℂ] H) :
    slot i j (S + T) = slot i j S + slot i j T := by ext1 x; simp [slot_apply]
@[simp] theorem slot_sub (i j : κ) (S T : H →L[ℂ] H) :
    slot i j (S - T) = slot i j S - slot i j T := by ext1 x; simp [slot_apply]
@[simp] theorem slot_neg (i j : κ) (T : H →L[ℂ] H) : slot i j (-T) = -slot i j T := by
  ext1 x; simp [slot_apply]
@[simp] theorem slot_smul (i j : κ) (c : ℂ) (T : H →L[ℂ] H) :
    slot i j (c • T) = c • slot i j T := by ext1 x; simp [slot_apply]
@[simp] theorem star_slot (i j : κ) (T : H →L[ℂ] H) : star (slot i j T) = slot j i (star T) := by
  simp [slot, star_eq_adjoint, adjoint_comp, comp_assoc, adjoint_incl, adjoint_evl]

theorem slot_sum {α : Type*} (i j : κ) (s : Finset α) (T : α → H →L[ℂ] H) :
    slot i j (∑ a ∈ s, T a) = ∑ a ∈ s, slot i j (T a) := by
  ext1 x; simp [slot_apply]

theorem continuous_slot (i j : κ) : Continuous (slot (H := H) i j) := by
  unfold slot; fun_prop

@[simp] theorem ent_slot (i j : κ) (T : H →L[ℂ] H) : ent i j (slot i j T) = T := by
  ext1 x; simp [slot_apply, ent_apply]

theorem ent_slot_ne {i j i' j' : κ} (h : ¬(i' = i ∧ j' = j)) (T : H →L[ℂ] H) :
    ent i' j' (slot i j T) = 0 := by
  ext1 x
  by_cases hj : j = j'
  · subst hj; simp [slot_apply, ent_apply, incl_apply_ne (fun e : i' = i => h ⟨e, rfl⟩)]
  · simp [slot_apply, ent_apply, incl_apply_ne hj]

theorem slot_injective (i j : κ) : Function.Injective (slot (H := H) i j) :=
  Function.LeftInverse.injective (g := ent i j) (ent_slot i j)

@[simp] theorem ent_zero (i j : κ) : ent i j (0 : HSum κ H →L[ℂ] HSum κ H) = 0 := by
  ext1 x; simp [ent_apply]
@[simp] theorem ent_add (i j : κ) (S T : HSum κ H →L[ℂ] HSum κ H) :
    ent i j (S + T) = ent i j S + ent i j T := by ext1 x; simp [ent_apply]
@[simp] theorem ent_sub (i j : κ) (S T : HSum κ H →L[ℂ] HSum κ H) :
    ent i j (S - T) = ent i j S - ent i j T := by ext1 x; simp [ent_apply]

theorem slot_ent (i j : κ) (M : HSum κ H →L[ℂ] HSum κ H) :
    slot i j (ent i j M) = slot i i 1 * M * slot j j 1 := by
  ext1 x; rfl

theorem isStarProjection_slot (i : κ) {p : H →L[ℂ] H} (hp : IsStarProjection p) :
    IsStarProjection (slot i i p) :=
  ⟨by change _ * _ = _; rw [slot_mul_slot, hp.isIdempotentElem.eq],
    by change star _ = _; rw [star_slot, hp.isSelfAdjoint.star_eq]⟩

variable [Fintype κ]

theorem sum_incl (x : HSum κ H) : ∑ i, incl i (x i) = x :=
  (hasSum_fintype _).unique (hasSum_incl x)

theorem sum_slot_one : ∑ i : κ, slot i i (1 : H →L[ℂ] H) = 1 := by
  ext1 x
  simp only [sum_apply, slot_apply]
  exact sum_incl x

theorem sum_slot_ent (M : HSum κ H →L[ℂ] HSum κ H) :
    ∑ i, ∑ j, slot i j (ent i j M) = M := by
  simp only [slot_ent, ← Finset.mul_sum, ← Finset.sum_mul, sum_slot_one, one_mul, mul_one]

/-- The block diagonal operator. -/
def diagOp (f : κ → H →L[ℂ] H) : HSum κ H →L[ℂ] HSum κ H := ∑ i, slot i i (f i)

@[simp] theorem diagOp_apply (f : κ → H →L[ℂ] H) (x : HSum κ H) (i : κ) :
    diagOp f x i = f i (x i) := by
  rw [diagOp, sum_apply, ← evl_apply, map_sum, Finset.sum_eq_single i]
  · simp [slot_apply]
  · intro j _ hj; simp [slot_apply, incl_apply_ne hj.symm]
  · simp

theorem diagOp_mul (f g : κ → H →L[ℂ] H) : diagOp f * diagOp g = diagOp fun i => f i * g i := by
  ext1 x; exact hsum_ext fun i => by simp

theorem star_diagOp (f : κ → H →L[ℂ] H) : star (diagOp f) = diagOp fun i => star (f i) := by
  ext1 x
  refine ext_inner_left ℂ fun y => ?_
  rw [inner_star_right]
  refine (lp.hasSum_inner _ _).unique ?_
  simpa [inner_star_right] using lp.hasSum_inner (𝕜 := ℂ) y (diagOp (fun i => star (f i)) x)

theorem diagOp_one : diagOp (fun _ : κ => (1 : H →L[ℂ] H)) = 1 := sum_slot_one

theorem isStarProjection_diagOp {f : κ → H →L[ℂ] H} (hf : ∀ i, IsStarProjection (f i)) :
    IsStarProjection (diagOp f) :=
  ⟨by change _ * _ = _; rw [diagOp_mul]; congr 1; funext i; exact (hf i).isIdempotentElem.eq,
    by change star _ = _; rw [star_diagOp]; congr 1; funext i
       exact (hf i).isSelfAdjoint.star_eq⟩

@[simp] theorem slot_mul_diagOp (i j : κ) (T : H →L[ℂ] H) (f : κ → H →L[ℂ] H) :
    slot i j T * diagOp f = slot i j (T * f j) := by ext1 x; simp [slot_apply]

@[simp] theorem diagOp_mul_slot (i j : κ) (T : H →L[ℂ] H) (f : κ → H →L[ℂ] H) :
    diagOp f * slot i j T = slot i j (f i * T) := by
  ext1 x
  refine hsum_ext fun k => ?_
  by_cases h : k = i
  · subst h; simp [slot_apply]
  · simp [slot_apply, incl_apply_ne h]

/-- Summation over a product with a finite first factor. -/
theorem hasSum_prod_fintype {α β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] {f : κ × α → β} {g : κ → β}
    (h : ∀ i, HasSum (fun a => f (i, a)) (g i)) : HasSum f (∑ i, g i) := by
  classical
  have hi : ∀ i, HasSum (fun a : κ × α => if a.1 = i then f a else 0) (g i) := fun i => by
    rw [← (Prod.mk_right_injective i).hasSum_iff]
    · simpa [Function.comp_def] using h i
    · rintro ⟨j, a⟩ hj
      exact ite_eq_right fun e => hj ⟨a, by simp_all⟩
  have := hasSum_sum (s := Finset.univ) fun i _ => hi i
  simpa using this

end Slot

namespace Frame

variable {n : ℕ} {X : Type} [MeasurableSpace X] {μ : Measure X} {ι E : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {Φ : Frame n μ ι E}
  {κ : Type} [Fintype κ]

variable (Φ κ) in
/-- The amplification of `Φ` to finitely many copies of `E`. -/
def amp : Frame n μ (κ × ι) (HSum κ E) where
  V a := incl a.1 ∘L Φ.V a.2
  supp := diagOp fun _ => Φ.supp
  inner_same a x y := by
    change ⟪incl a.1 (Φ.V a.2 x), incl a.1 (Φ.V a.2 y)⟫_ℂ = _
    rw [inner_incl_left, incl_apply_self, Φ.inner_same]
  inner_ne a b h x y := by
    change ⟪incl a.1 (Φ.V a.2 x), incl b.1 (Φ.V b.2 y)⟫_ℂ = _
    rw [inner_incl_left]
    by_cases h1 : a.1 = b.1
    · rw [h1, incl_apply_self]
      exact Φ.inner_ne _ _ (fun h2 => h (Prod.ext h1 h2)) _ _
    · rw [incl_apply_ne h1, inner_zero_right]
  supp_V a x := by
    change diagOp _ (incl a.1 (Φ.V a.2 x)) = incl a.1 (Φ.V a.2 x)
    have := congrArg (fun M : HSum κ E →L[ℂ] HSum κ E => M (incl a.1 (Φ.V a.2 x)))
      (diagOp_mul_slot a.1 a.1 (1 : E →L[ℂ] E) fun _ => Φ.supp)
    simp only [mul_ap, slot_apply, incl_apply_self, mul_one, one_apply_eq_self,
      Φ.supp_V] at this
    exact this
  star_supp := by simp [star_diagOp, Φ.star_supp]
  parseval x := by
    have h : ∀ a : κ × ι, adjoint (incl a.1 ∘L Φ.V a.2) x = Φ.C a.2 (x a.1) := fun a => by
      rw [adjoint_comp, adjoint_incl]; rfl
    simp only [h]
    have h2 := (hasSum_sq (diagOp (fun _ => Φ.supp) x)).unique (hasSum_fintype _)
    rw [h2]
    simp only [diagOp_apply]
    exact hasSum_prod_fintype fun i => hasSum_C (x i)

theorem amp_V (i : κ) (a : ι) (x : Hilbert n μ) : (Φ.amp κ).V (i, a) x = incl i (Φ.V a x) := rfl

theorem amp_C (i : κ) (a : ι) (x : HSum κ E) : (Φ.amp κ).C (i, a) x = Φ.C a (x i) := by
  change adjoint (incl i ∘L Φ.V a) x = _
  rw [adjoint_comp, adjoint_incl]; rfl

theorem amp_supp : (Φ.amp κ).supp = diagOp fun _ => Φ.supp := rfl

theorem blk_slot (i j : κ) (T : E →L[ℂ] E) (a b : ι) :
    (Φ.amp κ).blk (i, a) (j, b) (slot i j T) = Φ.blk a b T := by
  ext1 x; rw [blk_apply, amp_C, amp_V]; simp [slot_apply]

theorem blk_slot_ne {i j : κ} (T : E →L[ℂ] E) {a b : κ × ι} (h : ¬(a.1 = i ∧ b.1 = j)) :
    (Φ.amp κ).blk a b (slot i j T) = 0 := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  ext1 x; rw [blk_apply, amp_C, amp_V]
  by_cases hj : j = b1
  · subst hj
    simp [slot_apply, incl_apply_ne (fun e : a1 = i => h ⟨e, rfl⟩)]
  · simp [slot_apply, incl_apply_ne hj]

theorem amp_single (i j : κ) (a b : ι) (B : Op n μ) :
    (Φ.amp κ).single (i, a) (j, b) B = slot i j (Φ.single a b B) := by
  ext1 x
  rw [single_apply, amp_C, amp_V]; rfl

theorem amp_cut_single (i : κ) (a : ι) :
    (Φ.amp κ).cut {(i, a)} = slot i i (Φ.cut {a}) := by
  ext1 x
  rw [cut_apply, Finset.sum_singleton, amp_C, amp_V, slot_apply, cut_apply,
    Finset.sum_singleton]

/-- A diagonal operator whose entries commute with cuts commutes with cuts. -/
theorem diagOp_comm_cut {f : κ → E →L[ℂ] E} (hf : ∀ i F, f i * Φ.cut F = Φ.cut F * f i)
    (F : Finset (κ × ι)) : diagOp f * (Φ.amp κ).cut F = (Φ.amp κ).cut F * diagOp f := by
  have : (Φ.amp κ).cut F = ∑ a ∈ F, (Φ.amp κ).cut {a} := by simp [cut]
  rw [this, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  rintro ⟨i, a⟩ _
  rw [amp_cut_single, diagOp_mul_slot, slot_mul_diagOp, hf]

variable [TopologicalSpace X] [AddAction (Lattice n) X]

theorem slot_mem_loc (i j : κ) {T : E →L[ℂ] E} (hT : T ∈ Φ.Loc) :
    slot i j T ∈ (Φ.amp κ).Loc := by
  classical
  refine loc_induction (P := fun T => slot i j T ∈ (Φ.amp κ).Loc)
    (isClosed_loc.preimage (continuous_slot i j)) (fun F T h => ?_) hT
  rw [← h.1, ← h.2.1, ← mul_assoc, cut_mul_mul_cut, slot_sum]
  refine sum_mem_loc _ fun a _ => ?_
  rw [slot_sum]
  refine sum_mem_loc _ fun b _ => ?_
  rw [← amp_single]
  exact single_mem_loc _ _ (h.2.2 a b)

theorem slot_mem_mult (i j : κ) {T : E →L[ℂ] E} (hT : T ∈ Φ.Mult) :
    slot i j T ∈ (Φ.amp κ).Mult := by
  refine mem_mult_of_cut (mul_cut_mem_loc ?_) fun F => ?_
  · rintro ⟨k, a⟩
    rw [amp_cut_single]
    by_cases h : j = k
    · subst h; rw [slot_mul_slot]; exact slot_mem_loc _ _ (mult_mul_loc hT (cut_mem_loc _))
    · rw [slot_mul_slot_ne _ _ h]; exact loc_zero
  · have : (Φ.amp κ).cut F * slot i j T = ∑ b ∈ F, (Φ.amp κ).cut {b} * slot i j T := by
      simp [cut, Finset.sum_mul]
    rw [this]
    refine sum_mem_loc _ ?_
    rintro ⟨k, a⟩ _
    rw [amp_cut_single]
    by_cases h : k = i
    · subst h; rw [slot_mul_slot]; exact slot_mem_loc _ _ (loc_mul_mult (cut_mem_loc _) hT)
    · rw [slot_mul_slot_ne _ _ h]; exact loc_zero

theorem diagOp_mem_mult {f : κ → E →L[ℂ] E} (hf : ∀ i, f i ∈ Φ.Mult) :
    diagOp f ∈ (Φ.amp κ).Mult := sum_mem fun i _ => slot_mem_mult i i (hf i)

theorem Sub.inSlot {p : E →L[ℂ] E} (h : Φ.Sub p) (i : κ) : (Φ.amp κ).Sub (slot i i p) :=
  ⟨isStarProjection_slot i h.proj, slot_mem_mult i i h.mem⟩

theorem Mor.inSlot {p q D : E →L[ℂ] E} (h : Φ.Mor p q D) (i j : κ) :
    (Φ.amp κ).Mor (slot j j p) (slot i i q) (slot i j D) :=
  ⟨h.src.inSlot j, h.tgt.inSlot i, slot_mem_mult i j h.mem, by rw [slot_mul_slot, h.right],
    by rw [slot_mul_slot, h.left]⟩

theorem Inv.inSlot {p q D U : E →L[ℂ] E} (h : Φ.Inv p q D U) (i j : κ) :
    (Φ.amp κ).Inv (slot j j p) (slot i i q) (slot i j D) (slot j i U) :=
  ⟨h.fwd.inSlot i j, h.bwd.inSlot j i, by rw [slot_mul_slot, h.left_inv],
    by rw [slot_mul_slot, h.right_inv]⟩

variable [IsFiniteMeasure μ] [OpensMeasurableSpace X] [CompactSpace X] [Invariant n μ]
  [ContinuousVAdd (Lattice n) X]

theorem amp_ev (i : κ) (a : ι) : (Φ.amp κ).ev (i, a) = incl i (Φ.ev a) := rfl

theorem hasSum_slot_fiber {β : Type*} [AddCommMonoid β] [TopologicalSpace β] {j : κ}
    {f : κ × ι → β} {g : ι → β} {s : β} (h : HasSum g s) (h1 : ∀ a, f (j, a) = g a)
    (h0 : ∀ k a, k ≠ j → f (k, a) = 0) : HasSum f s := by
  rw [← (Prod.mk_right_injective j).hasSum_iff]
  · simpa [Function.comp_def, h1] using h
  · rintro ⟨k, a⟩ hk
    exact h0 k a fun e => hk ⟨a, by rw [e]⟩

theorem L2.inSlot {T : E →L[ℂ] E} (h : Φ.L2 T) (i j : κ) : (Φ.amp κ).L2 (slot i j T) :=
  ⟨slot_mem_loc i j h.1, (hasSum_slot_fiber (j := j) (Summable.hasSum h.2)
    (fun a => by simp [amp_ev, slot_apply, norm_incl])
    fun k a hk => by simp [amp_ev, slot_apply, incl_apply_ne hk.symm]).summable⟩

theorem tc_slot (i j : κ) {A : E →L[ℂ] E} (hA : A ∈ Φ.TC) : slot i j A ∈ (Φ.amp κ).TC :=
  tc_induction (P := fun A => slot i j A ∈ (Φ.amp κ).TC) hA
    (fun S T hS hT => by rw [← slot_mul_slot i j j]; exact (hS.inSlot i j).tc_mul (hT.inSlot j j))
    (by rw [slot_zero]; exact zero_mem _)
    (fun _ _ _ _ h h' => by rw [slot_add]; exact add_mem h h')
    fun c _ _ h => by rw [slot_smul]; exact Submodule.smul_mem _ c h

theorem tr_slot (i : κ) {A : E →L[ℂ] E} (hA : A ∈ Φ.TC) : (Φ.amp κ).tr (slot i i A) = Φ.tr A :=
  (hasSum_slot_fiber (j := i) (TC.hasSum_tr hA)
    (fun a => by simp [dg, amp_ev, slot_apply, inner_incl_left])
    fun k a hk => by simp [amp_ev, slot_apply, incl_apply_ne hk.symm]).tsum_eq

theorem GoodPar.inSlot {p q D Q : E →L[ℂ] E} (h : Φ.GoodPar p q D Q) (i j : κ) :
    (Φ.amp κ).GoodPar (slot j j p) (slot i i q) (slot i j D) (slot j i Q) :=
  ⟨h.fwd.inSlot i j, h.bwd.inSlot j i,
    by rw [slot_mul_slot, ← slot_sub]; exact tc_slot _ _ h.src,
    by rw [slot_mul_slot, ← slot_sub]; exact tc_slot _ _ h.tgt⟩

theorem Fredholm.inSlot {p q D : E →L[ℂ] E} (h : Φ.Fredholm p q D) (i j : κ) :
    (Φ.amp κ).Fredholm (slot j j p) (slot i i q) (slot i j D) :=
  (h.exists_good.choose_spec.inSlot i j).fredholm

theorem Fredholm.ind_slot {p q D : E →L[ℂ] E} (h : Φ.Fredholm p q D) (i j : κ) :
    (Φ.amp κ).ind (slot j j p) (slot i i q) (slot i j D) = Φ.ind p q D := by
  obtain ⟨Q, g⟩ := h.exists_good
  rw [(g.inSlot i j).ind_eq, g.ind_eq, slot_mul_slot, slot_mul_slot, ← slot_sub, ← slot_sub,
    tr_slot _ g.src, tr_slot _ g.tgt]

end Frame

end

end GapLabelling.Oper
end
