/-
Copyright 2026 Brandon Barker.
This file contains material derived from https://github.com/constantterm/gln,
Functoriality/SmallRank/GroupTheory/LarsenPink/DimensionInequality.lean, licensed under the Apache License, Version 2.0.
Modifications: selected declarations were copied into a new namespace, with
new imports and a module header; declarations not needed here were left out.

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

public import SuperApproximation.Escape.Projective
public import SuperApproximation.Dimension.Geometry

/-!
# The abstract Larsen-Pink inequality in ultraproducts

Copied and adapted from constantterm/gln,
`Functoriality/SmallRank/GroupTheory/LarsenPink/DimensionInequality.lean` (Apache License 2.0).
-/

@[expose] public section

set_option linter.all false
open MvPolynomial Filter

namespace Shared.Dim
section
variable {k : ℕ → Type} [∀ n, Field (k n)] {K : Type} [Field K]
def IsUltraproduct (U : Ultrafilter ℕ) (π : (∀ n, k n) →+* K) : Prop :=
  Function.Surjective π ∧ ∀ a, π a = 0 ↔ ∀ᶠ n in (U : Filter ℕ), a n = 0
end
section

set_option linter.all false
open MvPolynomial Filter

namespace LP
section
variable {k : ℕ → Type} [∀ n, Field (k n)] {K : Type} [Field K] {σ : Type}

def lv (π : (∀ n, k n) →+* K) (a : ∀ n, σ → k n) : σ → K := fun i => π fun n => a n i

def st (U : Ultrafilter ℕ) (π : (∀ n, k n) →+* K) (S : ∀ n, Set (σ → k n)) : Set (σ → K) :=
  {y | ∃ a, (∀ᶠ n in (U : Filter ℕ), a n ∈ S n) ∧ y = lv π a}

variable {U : Ultrafilter ℕ} {π : (∀ n, k n) →+* K}

theorem pi_eq (h : IsUltraproduct U π) (a b : ∀ n, k n) :
    π a = π b ↔ ∀ᶠ n in (U : Filter ℕ), a n = b n := by
  rw [← sub_eq_zero, ← map_sub, h.2]
  simp [sub_eq_zero]

theorem ultralimitVec_surjective (h : IsUltraproduct U π) (y : σ → K) : ∃ a : ∀ n, σ → k n, y = lv π a := by
  choose c hc using h.1
  exact ⟨fun n i => c (y i) n, funext fun i => (hc (y i)).symm⟩

theorem ultralimitVec_eq_iff [Finite σ] (h : IsUltraproduct U π) (a b : ∀ n, σ → k n) :
    lv π a = lv π b ↔ ∀ᶠ n in (U : Filter ℕ), a n = b n := by
  simp only [funext_iff, lv, pi_eq h, eventually_all]

theorem mem_st [Finite σ] (h : IsUltraproduct U π) (S : ∀ n, Set (σ → k n)) (a : ∀ n, σ → k n) :
    lv π a ∈ st U π S ↔ ∀ᶠ n in (U : Filter ℕ), a n ∈ S n := by
  refine ⟨fun ⟨b, hb, e⟩ => ?_, fun ha => ⟨a, ha, rfl⟩⟩
  filter_upwards [hb, (ultralimitVec_eq_iff h a b).1 e] with n h1 h2
  rwa [h2]

theorem st_mono {S T : ∀ n, Set (σ → k n)} (hs : ∀ n, S n ⊆ T n) : st U π S ⊆ st U π T :=
  fun _ ⟨a, ha, e⟩ => ⟨a, ha.mono fun n x => hs n x, e⟩

theorem ev_subset [Finite σ] (h : IsUltraproduct U π) {S T : ∀ n, Set (σ → k n)}
    (hs : st U π S ⊆ st U π T) : ∀ᶠ n in (U : Filter ℕ), S n ⊆ T n := by
  by_contra hc
  rw [← Ultrafilter.eventually_not] at hc
  have : ∀ n, ∃ a : σ → k n, ¬ S n ⊆ T n → a ∈ S n ∧ a ∉ T n := by
    intro n
    by_cases h1 : S n ⊆ T n
    · exact ⟨0, fun x => (x h1).elim⟩
    · obtain ⟨a, ha⟩ := Set.not_subset.1 h1
      exact ⟨a, fun _ => ha⟩
  choose a ha using this
  have h1 := (mem_st h T a).1 (hs ((mem_st h S a).2 (hc.mono fun n x => (ha n x).1)))
  obtain ⟨n, h2, h3⟩ := (hc.and h1).exists
  exact (ha n h2).2 h3

theorem lift (h : IsUltraproduct U π) (P : MvPolynomial σ K) :
    ∃ p : ∀ n, (σ → k n) → k n, ∀ a, eval (lv π a) P = π fun n => p n (a n) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    obtain ⟨b, rfl⟩ := h.1 c
    exact ⟨fun n _ => b n, fun a => by simp⟩
  | add P Q hP hQ =>
    obtain ⟨p, hp⟩ := hP
    obtain ⟨q, hq⟩ := hQ
    refine ⟨fun n x => p n x + q n x, fun a => ?_⟩
    rw [map_add, hp, hq, ← map_add]; rfl
  | mul_X P i hP =>
    obtain ⟨p, hp⟩ := hP
    refine ⟨fun n x => p n x * x i, fun a => ?_⟩
    rw [map_mul, hp, eval_X, lv, ← map_mul]; rfl

theorem zero_int (h : IsUltraproduct U π) (P : MvPolynomial σ K) :
    ∃ z : ∀ n, Set (σ → k n), ∀ a, eval (lv π a) P = 0 ↔ ∀ᶠ n in (U : Filter ℕ), a n ∈ z n := by
  obtain ⟨p, hp⟩ := lift h P
  exact ⟨fun n => {x | p n x = 0}, fun a => by rw [hp, h.2]; rfl⟩

theorem zeros_int (h : IsUltraproduct U π) (T : Finset (MvPolynomial σ K)) :
    ∃ z : ∀ n, Set (σ → k n), ∀ a, (∀ P ∈ T, eval (lv π a) P = 0) ↔
      ∀ᶠ n in (U : Filter ℕ), a n ∈ z n := by
  choose z hz using fun P : MvPolynomial σ K => zero_int h P
  refine ⟨fun n => {x | ∀ P ∈ T, x ∈ z P n}, fun a => ?_⟩
  simp only [hz, Set.mem_ofPred_eq, eventually_all_finset]
end

def UltrafilterExponentLe (U : Ultrafilter ℕ) (N : ℕ → ℝ) (a : ℕ → ℕ) (α : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in (U : Filter ℕ), (a n : ℝ) ≤ N n ^ (α + ε)

variable {U : Ultrafilter ℕ} {N : ℕ → ℝ} {a b c : ℕ → ℕ} {α β : ℝ}

theorem UltrafilterExponentLe.of_le (h : UltrafilterExponentLe U N b α) (hab : ∀ᶠ n in (U : Filter ℕ), a n ≤ b n) : UltrafilterExponentLe U N a α := by
  intro ε hε
  filter_upwards [h ε hε, hab] with n h1 h2
  exact le_trans (by exact_mod_cast h2) h1

theorem UltrafilterExponentLe.mono (hN : Tendsto N U atTop) (h : UltrafilterExponentLe U N a α) (hab : α ≤ β) : UltrafilterExponentLe U N a β := by
  intro ε hε
  filter_upwards [h ε hε, hN.eventually_ge_atTop 1] with n h1 h2
  exact h1.trans (Real.rpow_le_rpow_of_exponent_le h2 (by linarith))

theorem UltrafilterExponentLe.closed (h : ∀ β, α < β → UltrafilterExponentLe U N a β) : UltrafilterExponentLe U N a α := by
  intro ε hε
  have := h (α + ε / 2) (by linarith) (ε / 2) (by linarith)
  rwa [show α + ε / 2 + ε / 2 = α + ε by ring] at this

theorem UltrafilterExponentLe.mul (hN : Tendsto N U atTop) (h : UltrafilterExponentLe U N a α) (h' : UltrafilterExponentLe U N b β) :
    UltrafilterExponentLe U N (fun n => a n * b n) (α + β) := by
  intro ε hε
  filter_upwards [h (ε / 2) (by linarith), h' (ε / 2) (by linarith), hN.eventually_gt_atTop 0]
    with n h1 h2 h3
  rw [show α + β + ε = (α + ε / 2) + (β + ε / 2) by ring, Real.rpow_add h3]
  push_cast
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

theorem UltrafilterExponentLe.const (hN : Tendsto N U atTop) (r : ℕ) : UltrafilterExponentLe U N (fun _ => r) 0 := by
  intro ε hε
  rw [zero_add]
  exact ((tendsto_rpow_atTop hε).comp hN).eventually_ge_atTop _

theorem UltrafilterExponentLe.zero (hN : Tendsto N U atTop) : UltrafilterExponentLe U N (fun _ => 0) α := by
  intro ε hε
  filter_upwards [hN.eventually_gt_atTop 0] with n h3
  simp only [Nat.cast_zero]
  positivity

theorem UltrafilterExponentLe.add (hN : Tendsto N U atTop) (h : UltrafilterExponentLe U N a α) (h' : UltrafilterExponentLe U N b α) :
    UltrafilterExponentLe U N (fun n => a n + b n) α := by
  have h1 : UltrafilterExponentLe U N (fun n => max (a n) (b n)) α := by
    intro ε hε
    filter_upwards [h ε hε, h' ε hε] with n h1 h2
    push_cast
    exact max_le h1 h2
  have h2 := (UltrafilterExponentLe.const hN 2).mul hN h1
  rw [zero_add] at h2
  exact h2.of_le (Eventually.of_forall fun n => by omega)

theorem UltrafilterExponentLe.sum (hN : Tendsto N U atTop) {ι : Type} (s : Finset ι) (f : ι → ℕ → ℕ)
    (h : ∀ i ∈ s, UltrafilterExponentLe U N (f i) α) : UltrafilterExponentLe U N (fun n => ∑ i ∈ s, f i n) α := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using UltrafilterExponentLe.zero hN
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add hN (ih fun j hj => h j (by simp [hj]))

theorem UltrafilterExponentLe.sq (hN : Tendsto N U atTop) (h : UltrafilterExponentLe U N (fun n => a n * a n) (2 * α)) :
    UltrafilterExponentLe U N a α := by
  intro ε hε
  filter_upwards [h (2 * ε) (by linarith), hN.eventually_gt_atTop 0] with n h1 h3
  rw [show 2 * α + 2 * ε = (α + ε) + (α + ε) by ring, Real.rpow_add h3] at h1
  push_cast at h1
  exact (mul_self_le_mul_self_iff (by positivity) (by positivity)).2 h1

theorem UltrafilterExponentLe.one (hN : Tendsto N U atTop) (h : ∀ n, (a n : ℝ) ≤ N n) : UltrafilterExponentLe U N a 1 := by
  intro ε hε
  filter_upwards [hN.eventually_ge_atTop 1] with n h2
  refine (h n).trans ?_
  simpa using Real.rpow_le_rpow_of_exponent_le h2 (show (1 : ℝ) ≤ 1 + ε by linarith)

end LP
end
section

set_option linter.all false
open MvPolynomial Filter

namespace LP
variable {k : ℕ → Type} [∀ n, Field (k n)] {K : Type} [Field K] {σ : Type} [Fintype σ]
  {U : Ultrafilter ℕ} {π : (∀ n, k n) →+* K} {N : ℕ → ℝ}

theorem le_of_irr (hG : Geo K) (h : IsUltraproduct U π) (hN : Tendsto N U atTop) {α : ℝ}
    (S : ∀ n, Set (σ → k n)) (hf : ∀ n, (S n).Finite)
    (H : ∀ X : ∀ n, Set (σ → k n), (∀ n, X n ⊆ S n) → Irr (st U π X) →
      UltrafilterExponentLe U N (fun n => (X n).ncard) α) : UltrafilterExponentLe U N (fun n => (S n).ncard) α := by
  obtain ⟨r, T, h1, h2⟩ := hG.comp (st U π S)
  choose z hz using fun i => zeros_int h (T i)
  have e : ∀ i, st U π (fun n => S n ∩ z i n) = {s ∈ st U π S | ∀ P ∈ T i, eval s P = 0} := by
    intro i
    ext y
    obtain ⟨a, rfl⟩ := ultralimitVec_surjective h y
    simp only [mem_st h, Set.mem_inter_iff, eventually_and, Set.mem_ofPred_eq, hz]
  have hs : ∀ᶠ n in (U : Filter ℕ), S n ⊆ ⋃ i, S n ∩ z i n := by
    apply ev_subset h
    intro y hy
    obtain ⟨i, hi⟩ := h1 y hy
    have : y ∈ st U π (fun n => S n ∩ z i n) := by rw [e]; exact ⟨hy, hi⟩
    exact st_mono (fun n => Set.subset_iUnion (fun i => S n ∩ z i n) i) this
  refine (UltrafilterExponentLe.sum hN Finset.univ (fun i n => (S n ∩ z i n).ncard) fun i _ =>
    H _ (fun n => Set.inter_subset_left) (by rw [e]; exact h2 i)).of_le ?_
  filter_upwards [hs] with n hn
  refine (Set.ncard_le_ncard hn ?_).trans (Set.ncard_iUnion_le_of_fintype _)
  exact (hf n).subset (Set.iUnion_subset fun i => Set.inter_subset_left)

theorem le_of_finite (h : IsUltraproduct U π) (hN : Tendsto N U atTop) (S : ∀ n, Set (σ → k n))
    (hf : (st U π S).Finite) : UltrafilterExponentLe U N (fun n => (S n).ncard) 0 := by
  choose a ha using fun y : σ → K => ultralimitVec_surjective h y
  have hs : ∀ᶠ n in (U : Filter ℕ), S n ⊆ (fun y => a y n) '' st U π S := by
    apply ev_subset h
    intro y hy
    exact ⟨a y, Eventually.of_forall fun n => ⟨y, hy, rfl⟩, ha y⟩
  refine (UltrafilterExponentLe.const hN (st U π S).ncard).of_le ?_
  filter_upwards [hs] with n hn
  exact (Set.ncard_le_ncard hn (hf.image _)).trans (Set.ncard_image_le hf)

theorem le_of_empty (h : IsUltraproduct U π) (hN : Tendsto N U atTop) (S : ∀ n, Set (σ → k n)) {α : ℝ}
    (hf : st U π S = ∅) : UltrafilterExponentLe U N (fun n => (S n).ncard) α := by
  have hs : ∀ᶠ n in (U : Filter ℕ), S n ⊆ ∅ := ev_subset h (by rw [hf]; exact Set.empty_subset _)
  refine (UltrafilterExponentLe.zero hN).of_le ?_
  filter_upwards [hs] with n hn
  simp [Set.subset_empty_iff.1 hn]

theorem big_fibre {A B : Type} [Nonempty B] (W : Set A) (hW : W.Finite) (f : A → B) :
    ∃ y, W.ncard ≤ (f '' W).ncard * {w ∈ W | f w = y}.ncard := by
  classical
  lift W to Finset A using hW
  rcases W.eq_empty_or_nonempty with rfl | hne
  · exact ⟨Classical.arbitrary B, by simp⟩
  obtain ⟨y, -, hy⟩ := Finset.exists_max_image (W.image f)
    (fun y => (W.filter fun w => f w = y).card) (hne.image f)
  refine ⟨y, ?_⟩
  have := Finset.card_le_mul_card_image W _ hy
  rw [← Finset.coe_image, Set.ncard_coe_finset, Set.ncard_coe_finset, mul_comm]
  convert this using 2
  rw [← Set.ncard_coe_finset, Finset.coe_filter]
  rfl

def Bd (U : Ultrafilter ℕ) (π : (∀ n, k n) →+* K) (N : ℕ → ℝ) (G : ∀ n, Set (σ → k n))
    (d : ℕ) (α : ℝ) : Prop :=
  ∀ S : ∀ n, Set (σ → k n), (∀ n, S n ⊆ G n) → DimLt (st U π S) d →
    UltrafilterExponentLe U N (fun n => (S n).ncard) α

structure Adm (π : (∀ n, k n) →+* K) (G : ∀ n, Set (σ → k n))
    (φ : σ → MvPolynomial (σ ⊕ σ) K) (f : ∀ n, (σ ⊕ σ → k n) → σ → k n) : Prop where
  lim : ∀ a, pmap φ (lv π a) = lv π fun n => f n (a n)
  maps : ∀ n, ∀ w ∈ productSet (G n) (G n), f n w ∈ G n
  inj : ∀ n, ∀ w ∈ productSet (G n) (G n), ∀ v ∈ productSet (G n) (G n), f n w = f n v →
    w ∘ Sum.inl = v ∘ Sum.inl → w = v

theorem productSet_finite {F : Type} {X Y : Set (σ → F)} (hX : X.Finite) (hY : Y.Finite) :
    (productSet X Y).Finite := by
  refine ((hX.prod hY).image fun p => Sum.elim p.1 p.2).subset fun w hw => ?_
  exact ⟨(w ∘ Sum.inl, w ∘ Sum.inr), hw, Sum.elim_comp_inl_inr w⟩

theorem ncard_productSet {F : Type} (X : Set (σ → F)) :
    (productSet X X).ncard = X.ncard * X.ncard := by
  rw [← Set.ncard_prod]
  refine Set.ncard_congr (fun w _ => (w ∘ Sum.inl, w ∘ Sum.inr)) (fun w hw => hw) ?_ ?_
  · intro a b _ _ e
    rw [← Sum.elim_comp_inl_inr a, ← Sum.elim_comp_inl_inr b, (Prod.mk.inj e).1, (Prod.mk.inj e).2]
  · intro p hp
    exact ⟨Sum.elim p.1 p.2, hp, rfl⟩

theorem internalSet_productSet (h : IsUltraproduct U π) (X : ∀ n, Set (σ → k n)) :
    st U π (fun n => productSet (X n) (X n)) = productSet (st U π X) (st U π X) := by
  ext y
  obtain ⟨a, rfl⟩ := ultralimitVec_surjective h y
  rw [mem_st h]
  change _ ↔ lv π (fun n => a n ∘ Sum.inl) ∈ _ ∧ lv π (fun n => a n ∘ Sum.inr) ∈ _
  rw [mem_st h, mem_st h, ← eventually_and]
  rfl

variable {G : ∀ n, Set (σ → k n)} {φ : σ → MvPolynomial (σ ⊕ σ) K}
  {f : ∀ n, (σ ⊕ σ → k n) → σ → k n}

theorem fibre (hG : Geo K) (h : IsUltraproduct U π) (hN : Tendsto N U atTop) (hf : ∀ n, (G n).Finite)
    (ad : Adm π G φ f) (W : ∀ n, Set (σ ⊕ σ → k n)) (hW : ∀ n, W n ⊆ productSet (G n) (G n))
    {i j : ℕ} {α β : ℝ} (h1 : DimLt (pmap φ '' st U π W) j) (h2 : Bd U π N G j α)
    (h3 : ∀ y, DimLt {w ∈ st U π W | pmap φ w = y} i) (h4 : Bd U π N G i β) :
    UltrafilterExponentLe U N (fun n => (W n).ncard) (α + β) := by
  choose y hy using fun n => big_fibre (W n) ((productSet_finite (hf n) (hf n)).subset (hW n)) (f n)
  have a1 : UltrafilterExponentLe U N (fun n => (f n '' W n).ncard) α := by
    refine h2 _ (fun n => ?_) (hG.mono ?_ le_rfl h1)
    · rintro _ ⟨w, hw, rfl⟩
      exact ad.maps n w (hW n hw)
    · intro x hx
      obtain ⟨b, hb, rfl⟩ := hx
      have : ∀ n, ∃ w : σ ⊕ σ → k n, b n ∈ f n '' W n → w ∈ W n ∧ f n w = b n := by
        intro n
        by_cases hc : b n ∈ f n '' W n
        · obtain ⟨w, hw⟩ := hc
          exact ⟨w, fun _ => hw⟩
        · exact ⟨0, fun x => (hc x).elim⟩
      choose w hw using this
      refine ⟨lv π w, (mem_st h _ _).2 (hb.mono fun n x => (hw n x).1), ?_⟩
      rw [ad.lim, ultralimitVec_eq_iff h]
      exact hb.mono fun n x => (hw n x).2
  have a2 : UltrafilterExponentLe U N (fun n => ((· ∘ Sum.inl) '' {w ∈ W n | f n w = y n}).ncard) β := by
    refine h4 _ (fun n => ?_)
      (hG.mono ?_ le_rfl ((hG.image fun s => X (Sum.inl s)).1 _ (h3 (lv π y))))
    · rintro _ ⟨w, hw, rfl⟩
      exact (hW n hw.1).1
    · intro x hx
      obtain ⟨b, hb, rfl⟩ := hx
      have : ∀ n, ∃ w : σ ⊕ σ → k n, b n ∈ (· ∘ Sum.inl) '' {w ∈ W n | f n w = y n} →
          (w ∈ W n ∧ f n w = y n) ∧ w ∘ Sum.inl = b n := by
        intro n
        by_cases hc : b n ∈ (· ∘ Sum.inl) '' {w ∈ W n | f n w = y n}
        · obtain ⟨w, hw⟩ := hc
          exact ⟨w, fun _ => hw⟩
        · exact ⟨0, fun x => (hc x).elim⟩
      choose w hw using this
      refine ⟨lv π w, ⟨(mem_st h _ _).2 (hb.mono fun n x => (hw n x).1.1), ?_⟩, ?_⟩
      · rw [ad.lim, ultralimitVec_eq_iff h]
        exact hb.mono fun n x => (hw n x).1.2
      · have : pmap (fun s => X (Sum.inl s)) (lv π w) = lv π fun n => w n ∘ Sum.inl := by
          funext s; simp [pmap, lv]
        rw [this, ultralimitVec_eq_iff h]
        exact hb.mono fun n x => (hw n x).2
  refine (a1.mul hN a2).of_le (Eventually.of_forall fun n => (hy n).trans (le_of_eq ?_))
  congr 1
  refine (Set.InjOn.ncard_image fun w hw v hv e => ?_).symm
  exact ad.inj n w (hW n hw.1) v (hW n hv.1) (hw.2.trans hv.2.symm) e

end LP
end
section

set_option linter.all false
open MvPolynomial Filter

namespace LP
variable {k : ℕ → Type} [∀ n, Field (k n)] {K : Type} [Field K] {σ : Type} [Fintype σ]
  {U : Ultrafilter ℕ} {π : (∀ n, k n) →+* K} {N : ℕ → ℝ}
  {G : ∀ n, Set (σ → k n)} {φ : σ → MvPolynomial (σ ⊕ σ) K}
  {f : ∀ n, (σ ⊕ σ → k n) → σ → k n}

theorem eval_comp {τ ρ : Type} (ψ : τ → MvPolynomial ρ K) (c : MvPolynomial τ K) (w : ρ → K) :
    eval w (bind₁ ψ c) = eval (pmap ψ w) c := by
  induction c using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP => simp [hP, pmap]

theorem step (hG : Geo K) (h : IsUltraproduct U π) (hN : Tendsto N U atTop) (hf : ∀ n, (G n).Finite)
    (ad : Adm π G φ f) (W : ∀ n, Set (σ ⊕ σ → k n)) (hW : ∀ n, W n ⊆ productSet (G n) (G n))
    {i j : ℕ} {α β γ δ : ℝ} (hi : Irr (st U π W)) (hd : DimLt (st U π W) (i + j + 1))
    (h0 : ¬ DimLt (pmap φ '' st U π W) j) (h1 : DimLt (pmap φ '' st U π W) (j + 1))
    (h2 : Bd U π N G (j + 1) α) (h4 : Bd U π N G (i + 1) β)
    (h5 : Bd U π N (fun n => productSet (G n) (G n)) (i + j) γ) (l1 : α + β ≤ δ) (l2 : γ ≤ δ) :
    UltrafilterExponentLe U N (fun n => (W n).ncard) δ := by
  obtain ⟨c, ⟨w0, hw0, hc0⟩, hc⟩ := hG.fib φ hi hd h0
  obtain ⟨z, hz⟩ := zero_int h (bind₁ φ c)
  have a1 : UltrafilterExponentLe U N (fun n => (W n ∩ z n).ncard) γ := by
    refine h5 _ (fun n => Set.inter_subset_left.trans (hW n))
      (hG.mono ?_ le_rfl (hG.cut (bind₁ φ c) hi hd ⟨w0, hw0, by rwa [eval_comp]⟩))
    intro y hy
    refine ⟨fun R hR => hR y (st_mono (fun n => Set.inter_subset_left) hy), ?_⟩
    obtain ⟨a, ha, rfl⟩ := hy
    exact (hz a).2 (ha.mono fun n x => x.2)
  have s2 : st U π (fun n => W n \ z n) ⊆ st U π W := st_mono fun n => Set.sdiff_subset
  have a2 : UltrafilterExponentLe U N (fun n => (W n \ z n).ncard) (α + β) := by
    refine fibre hG h hN hf ad _ (fun n => Set.sdiff_subset.trans (hW n))
      (hG.mono (Set.image_mono s2) le_rfl h1) h2 (fun y => ?_) h4
    by_cases hy : eval y c = 0
    · refine hG.mono (T := ∅) ?_ (Nat.zero_le _) (hG.zero.2 rfl)
      rintro _ ⟨⟨a, ha, rfl⟩, rfl⟩
      rw [← eval_comp, hz] at hy
      obtain ⟨n, e1, e2⟩ := (ha.and hy).exists
      exact e1.2 e2
    · refine hG.mono ?_ le_rfl (hc y hy)
      exact fun w hw => ⟨s2 hw.1, hw.2⟩
  refine ((a1.mono hN l2).add hN (a2.mono hN l1)).of_le (Eventually.of_forall fun n => ?_)
  exact (Set.ncard_inter_add_ncard_sdiff_eq_ncard _ _
    ((productSet_finite (hf n) (hf n)).subset (hW n))).ge

theorem exact_dim (hG : Geo K) {τ : Type} {S : Set (τ → K)} (hS : S.Nonempty) {e : ℕ}
    (he : DimLt S (e + 1)) : ∃ j ≤ e, ¬ DimLt S j ∧ DimLt S (j + 1) := by
  induction e with
  | zero => exact ⟨0, le_rfl, fun x => hS.ne_empty (hG.zero.1 x), he⟩
  | succ e ih =>
    by_cases hc : DimLt S (e + 1)
    · obtain ⟨j, h1, h2⟩ := ih hc
      exact ⟨j, h1.trans (Nat.le_succ e), h2⟩
    · exact ⟨e + 1, le_rfl, hc, he⟩

theorem adm_snd : Adm π G (fun s => X (Sum.inr s)) fun _ w => w ∘ Sum.inr where
  lim a := by funext s; simp [pmap, lv]
  maps _ _ hw := hw.2
  inj _ w _ v _ e1 e2 := by
    rw [← Sum.elim_comp_inl_inr w, ← Sum.elim_comp_inl_inr v, e1, e2]

theorem pair (hG : Geo K) (h : IsUltraproduct U π) (hN : Tendsto N U atTop) (hf : ∀ n, (G n).Finite)
    {M t : ℝ} (ht : 0 ≤ t) (H : ∀ d : ℕ, Bd U π N G (d + 1) (M + d * t)) (e : ℕ) :
    Bd U π N (fun n => productSet (G n) (G n)) e (2 * M + (e - 1) * t) := by
  induction e with
  | zero => exact fun S _ hS => le_of_empty h hN S (hG.zero.1 hS)
  | succ e ih =>
    intro S hS hd
    refine le_of_irr hG h hN S (fun n => (productSet_finite (hf n) (hf n)).subset (hS n))
      fun W hW hi => ?_
    have hd' := hG.mono (st_mono hW) le_rfl hd
    obtain ⟨j, hj, h0, h1⟩ := exact_dim hG (hi.1.image _)
      ((hG.image (fun s : σ => X (Sum.inr s))).1 _ hd')
    obtain ⟨i, rfl⟩ : ∃ i, e = i + j := ⟨e - j, by omega⟩
    refine step hG h hN hf adm_snd W (fun n => (hW n).trans (hS n)) hi hd' h0 h1 (H j) (H i) ih
      ?_ ?_
    · push_cast; linarith
    · push_cast; linarith

def AbstractEscape (U : Ultrafilter ℕ) (π : (∀ n, k n) →+* K) (G : ∀ n, Set (σ → k n)) (D : ℕ) : Prop :=
  ∀ (b : ℕ) (S : ∀ n, Set (σ → k n)), (∀ n, S n ⊆ G n) → Irr (st U π S) → ¬ DimLt (st U π S) b →
    DimLt (st U π S) (b + 1) → 0 < b → b < D → ∃ φ f, Adm π G φ f ∧
      ¬ DimLt (pmap φ '' productSet (st U π S) (st U π S)) (b + 1)

theorem Bd.mono (hN : Tendsto N U atTop) {d : ℕ} {α β : ℝ} (h : Bd U π N G d α) (l : α ≤ β) :
    Bd U π N G d β := fun S a b => (h S a b).mono hN l

theorem down (hG : Geo K) (h : IsUltraproduct U π) (hN : Tendsto N U atTop) (hf : ∀ n, (G n).Finite)
    {D : ℕ} (hE : AbstractEscape U π G D) {M t η : ℝ} (ht : 0 ≤ t) (hη : 0 ≤ η) (l1 : 2 * η ≤ t)
    (l2 : η ≤ M) (H : ∀ d : ℕ, Bd U π N G (d + 1) (M + d * t)) {b : ℕ} (hb : b < D)
    (H' : ∀ d : ℕ, b < d → Bd U π N G (d + 1) (M - 2 * η + d * t)) :
    Bd U π N G (b + 1) (M - η + b * t) := by
  intro S hS hd
  rcases b with _ | b
  · exact (le_of_finite h hN S (hG.one.1 hd)).mono hN (by simpa using l2)
  refine le_of_irr hG h hN S (fun n => (hf n).subset (hS n)) fun Y hY hi => ?_
  have hd' := hG.mono (st_mono hY) le_rfl hd
  have hYG := fun n => (hY n).trans (hS n)
  by_cases hc : DimLt (st U π Y) (b + 1)
  · exact (H b Y hYG hc).mono hN (by push_cast; linarith)
  obtain ⟨φ, f, ad, hφ⟩ := hE (b + 1) Y hYG hi hc hd' (by omega) hb
  have p1 := hG.prod.1 _ _ hd' hd'
  have p2 := hG.prod.2 hi hi
  rw [← internalSet_productSet h] at p1 p2 hφ
  obtain ⟨j, hj, h0, h1⟩ := exact_dim hG (p2.1.image _) ((hG.image φ).1 _ p1)
  have hbj : b + 1 < j := by
    by_contra hlt
    exact hφ (hG.mono le_rfl (by omega) h1)
  obtain ⟨i, hij⟩ : ∃ i, b + 1 + (b + 1) = i + j := ⟨b + 1 + (b + 1) - j, by omega⟩
  have hr : (b : ℝ) + 1 + (b + 1) = i + j := by exact_mod_cast hij
  rw [hij] at p1
  apply UltrafilterExponentLe.sq hN
  simp only [← ncard_productSet]
  refine step hG h hN hf ad (fun n => productSet (Y n) (Y n)) (fun n w hw => ⟨hYG n hw.1, hYG n hw.2⟩) p2 p1 h0 h1 (H' j hbj)
    (H i) (pair hG h hN hf ht H (i + j)) ?_ ?_
  · push_cast
    have : (i + j) * t = ((b : ℝ) + 1 + (b + 1)) * t := by rw [hr]
    linarith
  · push_cast
    rw [← hr]; linarith

theorem improve (hG : Geo K) (h : IsUltraproduct U π) (hN : Tendsto N U atTop) (hf : ∀ n, (G n).Finite)
    (hc : ∀ n, ((G n).ncard : ℝ) ≤ N n) {D : ℕ} (hE : AbstractEscape U π G D) {M t : ℝ} (ht : 0 < t)
    (hD : 1 ≤ D * t) (hM : 0 < M) (H : ∀ d : ℕ, Bd U π N G (d + 1) (M + d * t)) :
    ∃ η, 0 < η ∧ η ≤ M ∧ ∀ d : ℕ, Bd U π N G (d + 1) (M - η + d * t) := by
  have key : ∀ r b, b + r = D → ∃ η, 0 < η ∧ η ≤ M ∧ η ≤ t ∧
      ∀ d : ℕ, b ≤ d → Bd U π N G (d + 1) (M - η + d * t) := by
    intro r
    induction r with
    | zero =>
      intro b hb
      refine ⟨min M t, lt_min hM ht, min_le_left _ _, min_le_right _ _, fun d hd S hS _ => ?_⟩
      refine (UltrafilterExponentLe.one hN fun n => le_trans ?_ (hc n)).mono hN ?_
      · exact_mod_cast Set.ncard_le_ncard (hS n) (hf n)
      · have : (D : ℝ) ≤ d := by exact_mod_cast (by omega : D ≤ d)
        have := mul_le_mul_of_nonneg_right this ht.le
        linarith [min_le_left M t]
    | succ r ih =>
      intro b hb
      obtain ⟨η, e1, e2, e3, e4⟩ := ih (b + 1) (by omega)
      refine ⟨η / 2, by linarith, by linarith, by linarith, fun d hd => ?_⟩
      rcases hd.eq_or_lt with rfl | hd
      · exact down hG h hN hf hE ht.le (by linarith) (by linarith) (by linarith) H (by omega)
          fun d hd => (e4 d hd).mono hN (by linarith)
      · exact (e4 d hd).mono hN (by linarith)
  obtain ⟨η, e1, e2, -, e4⟩ := key D 0 (by omega)
  exact ⟨η, e1, e2, fun d => e4 d (Nat.zero_le d)⟩

theorem core (hG : Geo K) (h : IsUltraproduct U π) (hN : Tendsto N U atTop) (hf : ∀ n, (G n).Finite)
    (hc : ∀ n, ((G n).ncard : ℝ) ≤ N n) {D : ℕ} (hE : AbstractEscape U π G D) {t : ℝ} (ht : 0 < t)
    (hD : 1 ≤ D * t) (d : ℕ) : Bd U π N G (d + 1) (d * t) := by
  let A : Set ℝ := {M | 0 ≤ M ∧ ∀ d : ℕ, Bd U π N G (d + 1) (M + d * t)}
  have hb : BddBelow A := ⟨0, fun _ x => x.1⟩
  have h1 : A.Nonempty := by
    refine ⟨1, zero_le_one, fun d S hS _ => ?_⟩
    refine (UltrafilterExponentLe.one hN fun n => le_trans ?_ (hc n)).mono hN ?_
    · exact_mod_cast Set.ncard_le_ncard (hS n) (hf n)
    · have : 0 ≤ (d : ℝ) * t := by positivity
      linarith
  have h2 : ∀ d : ℕ, Bd U π N G (d + 1) (sInf A + d * t) := by
    intro d S hS hd
    refine UltrafilterExponentLe.closed fun β hβ => ?_
    obtain ⟨M, hM, l⟩ := exists_lt_of_csInf_lt h1 (show sInf A < β - d * t by linarith)
    exact (hM.2 d S hS hd).mono hN (by linarith)
  by_cases h0 : 0 < sInf A
  · obtain ⟨η, e1, e2, e3⟩ := improve hG h hN hf hc hE ht hD h0 h2
    have : sInf A ≤ sInf A - η := csInf_le hb ⟨by linarith, e3⟩
    linarith
  · exact (h2 d).mono hN (by linarith)

end LP
end

end Shared.Dim
