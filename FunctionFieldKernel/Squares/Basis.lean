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

public import FunctionFieldKernel.Squares.Det

/-!
# Generators of `B₀` and further facts on `Det`
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.openClassical false
open scoped Classical

set_option autoImplicit false
set_option linter.all false

namespace SquareClasses

open KernelCore

open IsDedekindDomain Ideal

variable {K : Type} [Field K] [FFld K] [RatF K] {T Q : Finset (Pl K)}

/-- `b` lies, modulo squares, in the span of `G`. -/
def Spans (G : Finset (OInt K)) (b : K) : Prop := ∃ I ⊆ G, IsSquare (b * up (∏ g ∈ I, g))

/-- An irredundant generating set. -/
theorem exists_gens (R : Finset (OInt K)) (hR : ∀ r ∈ R, r ≠ 0) :
    ∃ G ⊆ R, ∀ r ∈ R, Spans G (up r) := by
  induction R using Finset.induction_on with
  | empty => exact ⟨∅, subset_rfl, by simp⟩
  | insert a R ha ih =>
    obtain ⟨G, hG, hs⟩ := ih fun r hr => hR r (Finset.mem_insert_of_mem hr)
    by_cases h : Spans G (up a)
    · exact ⟨G, hG.trans (Finset.subset_insert _ _), fun r hr =>
        (Finset.mem_insert.1 hr).elim (fun e => e ▸ h) (hs r)⟩
    · refine ⟨insert a G, Finset.insert_subset_insert _ hG, fun r hr => ?_⟩
      rcases Finset.mem_insert.1 hr with rfl | hr
      · exact ⟨{r}, by simp, by rw [Finset.prod_singleton]; exact ⟨_, rfl⟩⟩
      · obtain ⟨I, hI, h'⟩ := hs r hr
        exact ⟨I, hI.trans (Finset.subset_insert _ _), h'⟩

/-- A finite family of generators of `B₀`. -/
theorem exists_basis (hT : GenCl T) : ∃ (r : ℕ) (g : Fin r → OInt K),
    (∀ i, g i ≠ 0 ∧ ∀ v ∉ T, g i ∉ v.asIdeal) ∧
      ∀ b, InB T b → ∃ I : Finset (Fin r), IsSquare (b * up (∏ i ∈ I, g i)) := by
  obtain ⟨R, hR, hcov⟩ := exists_reps hT
  obtain ⟨G, hG, hs⟩ := exists_gens R fun r hr => (hR r hr).1
  refine ⟨G.card, fun i => (G.equivFin.symm i).1, fun i => hR _ (hG (G.equivFin.symm i).2),
    fun b hb => ?_⟩
  obtain ⟨r, hr, hbr⟩ := hcov b hb
  obtain ⟨I, hI, hrI⟩ := hs r hr
  refine ⟨Finset.univ.filter fun i => (G.equivFin.symm i).1 ∈ I, ?_⟩
  have : ∏ i ∈ Finset.univ.filter (fun i => (G.equivFin.symm i).1 ∈ I), (G.equivFin.symm i).1 =
      ∏ g ∈ I, g := by
    refine Finset.prod_nbij (fun i => (G.equivFin.symm i).1) (fun i hi => (Finset.mem_filter.1 hi).2)
      (fun i _ j _ e => G.equivFin.symm.injective (Subtype.ext e)) (fun g hg => ?_) fun _ _ => rfl
    exact ⟨G.equivFin ⟨g, hI hg⟩, by simpa using hg, by simp⟩
  rw [this]
  exact isSquare_trans (coe_ne_zero' (hR r hr).1) hbr hrI

theorem supp_prod {ι : Type} (g : ι → OInt K) (hg : ∀ i, g i ≠ 0 ∧ ∀ v ∉ T, g i ∉ v.asIdeal)
    (I : Finset ι) : (∏ i ∈ I, g i) ≠ 0 ∧ ∀ v ∉ T, (∏ i ∈ I, g i) ∉ v.asIdeal :=
  ⟨Finset.prod_ne_zero_iff.2 fun i _ => (hg i).1, fun v hv h => by
    obtain ⟨i, -, hi⟩ := v.isPrime.prod_mem_iff.1 h
    exact (hg i).2 v hv hi⟩

theorem notMem_of_span {a : OInt K} (h : Prime' T (span {a})) : a ≠ 0 ∧ ∀ v ∈ T, a ∉ v.asIdeal :=
  ⟨by rintro rfl; exact h.1 (by simp), fun v hv hm =>
    (ex_eq_zero v h.1).1 (h.2 v hv) (dvd_span_singleton.2 hm)⟩

/-- `det` vanishes on `Q` empty. -/
theorem cls_empty (x : K) : cls T (∅ : Finset (Pl K)) x = 0 := cls_of_sqAt (by simp)

namespace Setting

variable (hs : Setting T Q)
include hs

theorem card_grp' {r : ℕ} (g : Fin r → OInt K) (hg : ∀ i, g i ≠ 0 ∧ ∀ v ∉ T, g i ∉ v.asIdeal)
    (hcov : ∀ b, InB T b → ∃ I : Finset (Fin r), IsSquare (b * up (∏ i ∈ I, g i))) :
    2 ^ Q.card ≤ 2 ^ r * Fintype.card (Grp T Q) := by
  have h := hs.card_grp (R := Finset.univ.image fun I : Finset (Fin r) => ∏ i ∈ I, g i)
    (fun x hx => by
      obtain ⟨I, -, rfl⟩ := Finset.mem_image.1 hx
      exact inB_of_supp (supp_prod g hg I).1 (supp_prod g hg I).2)
    (fun b hb => by
      obtain ⟨I, hI⟩ := hcov b hb
      exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ I), hI⟩)
  refine h.trans (Nat.mul_le_mul_right _ (Finset.card_image_le.trans ?_))
  simp

theorem cls_mul' {a b : OInt K} (ha : ∀ v ∈ Q, a ∉ v.asIdeal) (hb : ∀ v ∈ Q, b ∉ v.asIdeal) :
    cls T Q (up (a * b)) = cls T Q (up a) + cls T Q (up b) := by
  rcases Q.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · simp [cls_empty]
  rw [up, map_mul]
  exact cls_mul (hs.evOn_of_prime ha (ne_zero_of_notMem v (ha v hv)))
    (hs.evOn_of_prime hb (ne_zero_of_notMem v (hb v hv)))

theorem Det_zero_iff {e : Ideal (OInt K)} (he : Adm' T Q e) :
    Det T Q e = 0 ↔ ∃ b, Rep T e b ∧ ∀ v ∈ Q, SqAt v b := by
  constructor
  · intro h
    obtain ⟨b, hb⟩ := hs.exists_rep he.1.1
    obtain ⟨c, hc, hbc⟩ := (hs.Det_eq_zero he hb).1 h
    exact ⟨b * c, ⟨mul_ne_zero hb.1 hc.1, fun q hq => by
      rw [ord_mul q hb.1 hc.1, show ord q b + ord q c - ex q e = ord q b - ex q e + ord q c by ring]
      exact (hb.2 q hq).add (hc.2 q hq)⟩, hbc⟩
  · rintro ⟨b, hb, h⟩
    rw [hs.Det_eq he hb]; exact cls_of_sqAt h

/-- `Det [A + c² z] = 0` when `A` is supported on `T` and every place of `Q` divides `c`. -/
theorem Det_cof {A c z h : OInt K} (hA : A ≠ 0) (hAT : ∀ v ∉ T, A ∉ v.asIdeal)
    (hh : h = A + c ^ 2 * z) (h0 : h ≠ 0) (hc : ∀ v ∈ Q, c ∈ v.asIdeal) :
    Det T Q (out T h) = 0 := by
  have hd : ∀ v ∈ Q, h - A ∈ v.asIdeal := fun v hv => by
    rw [hh, add_sub_cancel_left]
    exact mul_mem_right _ _ (pow_mem_of_mem _ (hc v hv) 2 two_pos)
  have hn : ∀ v ∈ Q, h ∉ v.asIdeal := fun v hv hm =>
    hAT v (hs.disj v hv) (by simpa using sub_mem hm (hd v hv))
  rw [hs.Det_out h0 (hs.adm_out h0 hn), hs.cls_congr_mod hn hd]
  exact cls_of_inB (inB_of_supp hA hAT)

end Setting

end SquareClasses
