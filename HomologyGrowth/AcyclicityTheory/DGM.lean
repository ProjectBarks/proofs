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

public import HomologyGrowth.AcyclicityTheory.Conical
public import HomologyGrowth.AcyclicityTheory.Generic
public import HomologyGrowth.AcyclicityTheory.Bridge
public import HomologyGrowth.FormTheory.Bridge

@[expose] public section

/-!
# Acyclicity of the poset of nondegenerate subspaces

The homological form of the theorem of Devillers, Gramlich and Mühlherr over division rings
of characteristic zero. For a finite set of nondegenerate subspaces one chooses a generic
line `L` such that `W ⊔ L` is nondegenerate for each of them. The subspaces with this
property form a contractible poset, to which the hyperplanes are attached. The link of a
hyperplane `H` is described by the conditions that `W ⊔ C` be nondegenerate for finitely
many complements `C`, and is handled by induction.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.openClassical false

namespace AcyclicityTheory

noncomputable section
open Classical Module Submodule FormTheory

variable {D V : Type*} [DivisionRing D] [AddCommGroup V] [Module D V] [Module.Finite D V] [CharZero D]
  (F : Form D V)

/-- `W ⊔ C` is nondegenerate for every `C ∈ Cs`. -/
def Good (Cs : Finset (Submodule D V)) (W : Submodule D V) : Prop := ∀ C ∈ Cs, F.Nondeg (W ⊔ C)

/-- The proper nonzero good subspaces of `B`. -/
def Phan (Cs : Finset (Submodule D V)) (B W : Submodule D V) : Prop := ⊥ < W ∧ W < B ∧ Good F Cs W

theorem rk_sup_disj {B C : Submodule D V} (h : Disjoint B C) :
    finrank D ↥(B ⊔ C) = finrank D B + finrank D C := by
  have := finrank_sup_add_finrank_inf_eq B C; rwa [h.eq_bot, finrank_bot, add_zero] at this

theorem rk_sup_line {W L : Submodule D V} (hL : finrank D L = 1) (h : ¬ L ≤ W) :
    finrank D ↥(W ⊔ L) = finrank D W + 1 := by
  have := (subspaces D V).sup_rk (A := ⊥) (bot_lt_iff_ne_bot.2 fun e => by rw [e, finrank_bot] at hL; omega)
    (by simpa [subspaces] using hL) bot_le h
  exact this

theorem rk_sup_line_le {W L : Submodule D V} (hL : finrank D L = 1) :
    finrank D ↥(W ⊔ L) ≤ finrank D W + 1 := by
  have := finrank_sup_add_finrank_inf_eq W L; omega

attribute [local instance] Orient.ofLT

variable {F}

theorem exists_generic (hε : F.ε = 1) {Cs : Finset (Submodule D V)} {B : Submodule D V}
    (hCs : ∀ C ∈ Cs, F.Nondeg (B ⊔ C) ∧ Disjoint B C ∧ F.Nondeg C) (hB : B ≠ ⊥) (S : Finset (Submodule D V))
    (hS : ∀ W ∈ S, W < B ∧ Good F Cs W) :
    ∃ x ∈ B, x ≠ 0 ∧ ∀ W ∈ S, Good F Cs (W ⊔ D ∙ x) := by
  have hnd : ∀ i : Submodule D V × Submodule D V, i.1 ∈ S → i.2 ∈ Cs → F.Nondeg (i.1 ⊔ i.2) :=
    fun i h1 h2 => (hS _ h1).2 _ h2
  let P : Option (Submodule D V × Submodule D V) → V → Prop := fun o x => match o with
    | none => x ≠ 0
    | some i => ∃ h : F.Nondeg (i.1 ⊔ i.2), F.h (proj h x) (proj h x) ≠ 0
  suffices ∃ x ∈ B, ∀ o ∈ insert none ((S ×ˢ Cs).image some), P o x by
    obtain ⟨x, hx, hP⟩ := this
    refine ⟨x, hx, hP none (Finset.mem_insert_self _ _), fun W hW C hC => ?_⟩
    obtain ⟨h, h'⟩ := hP (some (W, C)) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
      (Finset.mk_mem_product hW hC)))
    rw [sup_right_comm]; exact nondeg_sup_span h h'
  refine exists_common B P _ ?_ ?_
  · intro o ho
    rcases Finset.mem_insert.1 ho with rfl | ho
    · exact (Submodule.ne_bot_iff B).1 hB
    obtain ⟨⟨W, C⟩, hi, rfl⟩ := Finset.mem_image.1 ho
    rw [Finset.mem_product] at hi
    have h := hnd _ hi.1 hi.2
    obtain ⟨h1, h2, -⟩ := hCs C hi.2
    have hW := (hS W hi.1).1
    have hlt : W ⊔ C < B ⊔ C := by
      refine (subspaces D V).lt_of_le (sup_le_sup_right hW.le C) ?_
      change finrank D ↥(W ⊔ C) < finrank D ↥(B ⊔ C)
      rw [rk_sup_disj h2, rk_sup_disj (h2.mono_left hW.le)]
      have := finrank_lt_finrank_of_lt hW; omega
    obtain ⟨x, hx, h'⟩ := exists_proj_noniso hε h h1 le_sup_right hlt
    exact ⟨x, hx, h, h'⟩
  · intro o ho x y hxy
    rcases Finset.mem_insert.1 ho with rfl | ho
    · refine Set.Subsingleton.finite fun n hn m hm => ?_
      simp only [P, Set.mem_ofPred_eq, not_not] at hn hm hxy
      have hy : y ≠ 0 := by rintro rfl; simp at hn; exact hxy.elim (· hn) (· rfl)
      by_contra hne
      have : ((n : D) - m) • y = 0 := by rw [sub_smul, add_left_cancel (hn.trans hm.symm), sub_self]
      exact hne (by exact_mod_cast sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right hy))
    obtain ⟨⟨W, C⟩, hi, rfl⟩ := Finset.mem_image.1 ho
    rw [Finset.mem_product] at hi
    have h := hnd _ hi.1 hi.2
    refine (finite_line_zeros F (proj h) x y (hxy.imp (fun h => h.2) fun h => h.2)).subset fun n hn => ?_
    exact not_not.1 fun h' => hn ⟨h, h'⟩

theorem pacyc_phan (hε : F.ε = 1) (m : ℕ) : ∀ (Cs : Finset (Submodule D V)) (B : Submodule D V),
    finrank D B = m → (∀ C ∈ Cs, F.Nondeg (B ⊔ C) ∧ Disjoint B C ∧ F.Nondeg C) →
    PAcyc (Phan F Cs B) (m - 1) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro Cs B hm hCs
  by_cases hm1 : m ≤ 1
  · rw [show m - 1 = 0 by omega]; exact pacyc_zero _
  have hB : B ≠ ⊥ := fun e => by rw [e, finrank_bot] at hm; omega
  refine @acyc_of_local _ (Orient.ofLT _) _ _ fun S => ?_
  let S' := insert ⊥ (S.filter fun W => Phan F Cs B W ∧ finrank D W + 2 ≤ m)
  obtain ⟨x, hxB, hx0, hx⟩ := exists_generic hε hCs hB S' fun W hW => by
    rcases Finset.mem_insert.1 hW with rfl | hW
    · exact ⟨bot_lt_iff_ne_bot.2 hB, fun C hC => by rw [bot_sup_eq]; exact (hCs C hC).2.2⟩
    · exact ⟨(Finset.mem_filter.1 hW).2.1.2.1, (Finset.mem_filter.1 hW).2.1.2.2⟩
  have hL1 : finrank D ↥(D ∙ x) = 1 := finrank_span_singleton hx0
  have hLB : D ∙ x ≤ B := (span_singleton_le_iff_mem _ _).2 hxB
  have ltB : ∀ W, W ≤ B → finrank D W < m → W < B := fun W h h' =>
    (subspaces D V).lt_of_le h (show finrank D W < finrank D B by omega)
  have rklt : ∀ {W W' : Submodule D V}, W < W' → finrank D W < finrank D W' := finrank_lt_finrank_of_lt
  have hL : Phan F Cs B (D ∙ x) := ⟨bot_lt_iff_ne_bot.2 (by simpa using hx0), ltB _ hLB (by omega),
    by simpa using hx ⊥ (Finset.mem_insert_self _ _)⟩
  set L := D ∙ x
  let Y : Submodule D V → Prop := fun W => Phan F Cs B W ∧ Phan F Cs B (W ⊔ L)
  let X : Submodule D V → Prop := fun W => Phan F Cs B W ∧ ¬ L ≤ W ∧ finrank D W + 1 = m
  have hY : PAcyc Y (m - 1) := pacyc_conical (· ⊔ L) (fun _ _ h => sup_le_sup_right h L) L
    ⟨hL, by rwa [sup_idem]⟩ (fun W hW => ⟨hW.2, by rw [sup_assoc, sup_idem]; exact hW.2⟩) (fun _ _ => le_sup_left)
    (fun _ _ => le_sup_right) _
  have hX : ∀ W, X W → W ⊔ L = B := fun W hW =>
    eq_of_le_of_finrank_le (sup_le hW.1.2.1.le hLB) (by rw [rk_sup_line hL1 hW.2.1]; have := hW.2.2; omega)
  have hXY : ∀ W, X W → ¬ Y W := fun W hW h => (hX W hW ▸ h.2.2.1).ne rfl
  have main : PAcyc (fun W => Y W ∨ X W) (m - 1) := by
    refine pacyc_attach (fun W W' h h' hlt => by have := rklt hlt; have := h.2.2; have := h'.2.2; omega)
      hY (fun H hH => ?_) hXY
    have hH1 := hH.2.2
    let Cs' := Cs ∪ Cs.image (· ⊔ L)
    have hgood : ∀ W, Good F Cs' W ↔ Good F Cs W ∧ Good F Cs (W ⊔ L) := fun W => by
      simp only [Good, Cs', Finset.forall_mem_union, Finset.forall_mem_image, sup_right_comm W L, sup_assoc]
    have := ih (finrank D H) (by omega) Cs' H rfl fun C hC => by
      rcases Finset.mem_union.1 hC with hC | hC
      · exact ⟨hH.1.2.2 C hC, (hCs C hC).2.1.mono_left hH.1.2.1.le, (hCs C hC).2.2⟩
      obtain ⟨C', hC', rfl⟩ := Finset.mem_image.1 hC
      obtain ⟨c1, c2, c3⟩ := hCs C' hC'
      have e : H ⊔ (C' ⊔ L) = B ⊔ C' := by rw [← hX H hH, sup_comm C', ← sup_assoc]
      refine ⟨e ▸ c1, disjoint_iff.2 (finrank_eq_zero.1 ?_), sup_comm L C' ▸ hL.2.2 C' hC'⟩
      have d1 := finrank_sup_add_finrank_inf_eq H (C' ⊔ L)
      rw [e, rk_sup_disj c2] at d1
      have := rk_sup_line_le (W := C') hL1; omega
    rw [show m - 1 - 1 = finrank D H - 1 by omega]
    refine this.congr fun W => ?_
    constructor
    · rintro ⟨w1, w2, w3⟩
      rw [hgood] at w3
      have := rklt w2; have := rk_sup_line_le (W := W) hL1
      exact ⟨⟨⟨w1, w2.trans hH.1.2.1, w3.1⟩, lt_of_lt_of_le w1 le_sup_left,
        ltB _ (sup_le (w2.trans hH.1.2.1).le hLB) (by omega), w3.2⟩, Or.inl w2⟩
    · rintro ⟨⟨w1, w2⟩, w3 | w3⟩
      · exact ⟨w1.1, w3, (hgood W).2 ⟨w1.2.2, w2.2.2⟩⟩
      · have := rklt w3; have := rklt w1.2.1; omega
  refine ⟨ordC fun W => Y W ∨ X W, fun s hs => ⟨fun W hW => (hs.1 W hW).elim (·.1) (·.1), hs.2⟩,
    fun s hs hsS => ⟨fun W hW => ?_, hs.2⟩, main⟩
  have hW' := hs.1 W hW
  by_cases hLW : L ≤ W
  · exact Or.inl ⟨hW', by rwa [sup_eq_left.2 hLW]⟩
  have := rklt hW'.2.1
  by_cases h2 : finrank D W + 2 ≤ m
  · have := rk_sup_line_le (W := W) hL1
    exact Or.inl ⟨hW', lt_of_lt_of_le hW'.1 le_sup_left, ltB _ (sup_le hW'.2.1.le hLB) (by omega),
      hx W (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hsS hW, hW', h2⟩))⟩
  · exact Or.inr ⟨hW', hLW, by omega⟩

/-- **Devillers–Gramlich–Mühlherr**, homological form in characteristic zero: the poset of
proper nonzero nondegenerate subspaces is `(dim V - 3)`-acyclic. -/
theorem dgm (hε : F.ε = 1) (hF : F.Nondeg ⊤) :
    PAcyc (fun W : Submodule D V => ⊥ < W ∧ W < ⊤ ∧ F.Nondeg W) (finrank D V - 1) := by
  have := pacyc_phan hε _ {⊥} ⊤ (finrank_top D V) (by simpa using ⟨hF, F.nondeg_bot⟩)
  exact this.congr fun W => by simp [Phan, Good]

/-- The statement `DGMC`. -/
theorem dgmC : Shared.DGMC := by
  intro X hU hnd
  have hε : X.ε = 1 ∨ X.ε = -1 := Or.inl hU.2.2.2.2
  have : CharZero X.D := charZero_of_injective_algebraMap (algebraMap X.F X.D).injective
  have : CharZero X.Dᵐᵒᵖ := ⟨fun a b h => Nat.cast_injective (R := X.D) (by simpa using congrArg MulOpposite.unop h)⟩
  have := dgm (F := toForm X.h hε) (by simp [toForm, hU.2.2.2.2]) (toForm_nondeg _ _ hnd)
  rw [finrank_vec] at this
  refine (this.congr fun W => ?_).toShared
  rw [bot_lt_iff_ne_bot, lt_top_iff_ne_top, Form.nondeg_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun x _ => imp_congr_left ?_
  exact forall₂_congr fun y _ => by rw [Form.comm_zero]; simp

end
end AcyclicityTheory
