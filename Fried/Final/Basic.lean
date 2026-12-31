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

public import Fried.GeoContracts
public import Fried.Final.Orient

/-! Glue lemmas for the shared geometric definitions. -/

@[expose] public section

namespace Fried

open Set Filter Topology

section Top
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

@[simp] theorem toC_apply (f : X ≃ₜ Y) (x : X) : toC f x = f x := rfl

@[simp] theorem hpow_zero (f : X ≃ₜ X) (x : X) : hpow f 0 x = x := rfl
@[simp] theorem hpow_succ (f : X ≃ₜ X) (n : ℕ) (x : X) : hpow f (n + 1) x = f (hpow f n x) := rfl

theorem hpow_apply (f : X ≃ₜ X) (n : ℕ) (x : X) : hpow f n x = (f : X → X)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [hpow_succ, ih, Function.iterate_succ_apply']

theorem hpow_add_apply (f : X ≃ₜ X) (m n : ℕ) (x : X) : hpow f (m + n) x = hpow f n (hpow f m x) := by
  simp only [hpow_apply]; rw [add_comm, Function.iterate_add_apply]

theorem hpow_mul_apply (f : X ≃ₜ X) (m n : ℕ) (x : X) : hpow (hpow f m) n x = hpow f (m * n) x := by
  have : (hpow f m : X → X) = (f : X → X)^[m] := funext (hpow_apply f m)
  simp only [hpow_apply, this, Function.iterate_mul]

theorem hcomp_foldl (l : List (X ≃ₜ X)) (g : X ≃ₜ X) (x : X) :
    l.foldl (fun g h => g.trans h) g x = l.foldl (fun y h => h y) (g x) := by
  induction l generalizing g with
  | nil => rfl
  | cons h l ih => exact ih _

theorem hcomp_apply (l : List (X ≃ₜ X)) (x : X) : hcomp l x = l.foldl (fun y h => h y) x :=
  hcomp_foldl l _ x

@[simp] theorem hcomp_nil (x : X) : hcomp [] x = x := rfl
@[simp] theorem hcomp_cons (h : X ≃ₜ X) (l : List (X ≃ₜ X)) (x : X) :
    hcomp (h :: l) x = hcomp l (h x) := by simp [hcomp_apply]
theorem hcomp_append (l l' : List (X ≃ₜ X)) (x : X) : hcomp (l ++ l') x = hcomp l' (hcomp l x) := by
  simp [hcomp_apply]

@[simp] theorem Loop.map_apply (f : X ≃ₜ Y) (c : Loop X) (t) : Loop.map f c t = f (c t) := rfl
@[simp] theorem Loop.rev_apply (c : Loop X) (t) : Loop.rev c t = c (-t) := rfl
@[simp] theorem Loop.rev_rev (c : Loop X) : Loop.rev (Loop.rev c) = c := by ext t; simp
theorem Loop.range_rev (c : Loop X) : range (Loop.rev c) = range c :=
  (Equiv.neg UnitAddCircle).surjective.range_comp c
theorem Loop.range_map (f : X ≃ₜ Y) (c : Loop X) : range (Loop.map f c) = f '' range c :=
  range_comp f c

theorem homotopic_rev {c d : Loop X} (h : c.Homotopic d) : (Loop.rev c).Homotopic (Loop.rev d) :=
  h.comp (ContinuousMap.Homotopic.refl _)

theorem homotopic_map (f : X ≃ₜ Y) {c d : Loop X} (h : c.Homotopic d) :
    (Loop.map f c).Homotopic (Loop.map f d) := (ContinuousMap.Homotopic.refl _).comp h

theorem SameClass.refl (c : Loop X) : SameClass c c := Or.inl (.refl _)
theorem SameClass.of_homotopic {c d : Loop X} (h : c.Homotopic d) : SameClass c d := Or.inl h
theorem SameClass.symm {c d : Loop X} (h : SameClass c d) : SameClass d c := by
  rcases h with h | h
  · exact Or.inl h.symm
  · exact Or.inr (by simpa using (homotopic_rev h).symm)
theorem SameClass.trans {c d e : Loop X} (h : SameClass c d) (h' : SameClass d e) : SameClass c e := by
  rcases h with h | h <;> rcases h' with h' | h'
  · exact Or.inl (h.trans h')
  · exact Or.inr (h.trans h')
  · exact Or.inr (h.trans (homotopic_rev h'))
  · exact Or.inl (h.trans (by simpa using homotopic_rev h'))

theorem Loop.map_symm_map (f : X ≃ₜ Y) (c : Loop X) : Loop.map f.symm (Loop.map f c) = c := by
  ext t; simp
theorem Loop.map_map_symm (f : X ≃ₜ Y) (c : Loop Y) : Loop.map f (Loop.map f.symm c) = c := by
  ext t; simp

theorem IsEssential.map (f : X ≃ₜ Y) {c : Loop X} (h : IsEssential c) : IsEssential (Loop.map f c) := by
  refine ⟨f.injective.comp h.1, fun ⟨y, hy⟩ => h.2 ⟨f.symm y, ?_⟩⟩
  have := homotopic_map f.symm hy
  rwa [Loop.map_symm_map] at this

theorem crossings_eq_encard {c d : Loop X} (hc : Function.Injective c) (hd : Function.Injective d) :
    crossings c d = (range c ∩ range d).encard := by
  have : range c ∩ range d = (fun st : UnitAddCircle × UnitAddCircle => c st.1) ''
      {st | c st.1 = d st.2} := by
    ext x; constructor
    · rintro ⟨⟨s, rfl⟩, t, ht⟩; exact ⟨(s, t), ht.symm, rfl⟩
    · rintro ⟨⟨s, t⟩, h, rfl⟩; exact ⟨⟨s, rfl⟩, t, h.symm⟩
  rw [this, InjOn.encard_image]; · rfl
  rintro ⟨s, t⟩ h ⟨s', t'⟩ h' e
  obtain rfl := hc e
  exact Prod.ext rfl (hd (h.symm.trans h'))

theorem crossings_comm (c d : Loop X) : crossings c d = crossings d c := by
  unfold crossings
  rw [← (Equiv.prodComm UnitAddCircle UnitAddCircle).injective.encard_image]
  congr 1; ext ⟨s, t⟩; simp [eq_comm]

theorem crossings_eq_zero {c d : Loop X} (h : Disjoint (range c) (range d)) : crossings c d = 0 := by
  rw [crossings, encard_eq_zero, eq_empty_iff_forall_notMem]
  exact fun st e => disjoint_left.1 h ⟨st.1, rfl⟩ ⟨st.2, e.symm⟩

theorem intersectionNumber_le {c c' : Loop X} (d : Loop X) (h : c.Homotopic c') :
    intersectionNumber c d ≤ crossings c' d := iInf₂_le c' h

theorem le_intersectionNumber {c d : Loop X} {n : ℕ∞}
    (h : ∀ c' : Loop X, c.Homotopic c' → n ≤ crossings c' d) : n ≤ intersectionNumber c d :=
  le_iInf₂ h

theorem intersectionNumber_le_crossings (c d : Loop X) : intersectionNumber c d ≤ crossings c d :=
  intersectionNumber_le d (.refl _)

theorem exists_crossings_eq (c d : Loop X) :
    ∃ c' : Loop X, c.Homotopic c' ∧ crossings c' d = intersectionNumber c d := by
  have : Nonempty {c' : Loop X // c.Homotopic c'} := ⟨⟨c, .refl _⟩⟩
  obtain ⟨⟨c', h⟩, e⟩ := ENat.exists_eq_iInf fun c' : {c' : Loop X // c.Homotopic c'} => crossings c' d
  exact ⟨c', h, by rw [e, intersectionNumber, iInf_subtype']⟩

theorem intersectionNumber_congr {c c' : Loop X} (h : c.Homotopic c') (d : Loop X) :
    intersectionNumber c d = intersectionNumber c' d :=
  le_antisymm (le_intersectionNumber fun _ h' => intersectionNumber_le d (h.trans h'))
    (le_intersectionNumber fun _ h' => intersectionNumber_le d (h.symm.trans h'))

@[simp] theorem crossings_map (f : X ≃ₜ Y) (c d : Loop X) :
    crossings (Loop.map f c) (Loop.map f d) = crossings c d := by simp [crossings]

@[simp] theorem intersectionNumber_map (f : X ≃ₜ Y) (c d : Loop X) :
    intersectionNumber (Loop.map f c) (Loop.map f d) = intersectionNumber c d := by
  refine le_antisymm (le_intersectionNumber fun c' h => ?_) (le_intersectionNumber fun c' h => ?_)
  · simpa using intersectionNumber_le (Loop.map f d) (homotopic_map f h)
  · have := intersectionNumber_le d (c := c) (c' := Loop.map f.symm c')
      (by simpa [Loop.map_symm_map] using homotopic_map f.symm h)
    rwa [← crossings_map f, Loop.map_map_symm] at this

theorem homotopic_hpow {f g : X ≃ₜ X} (h : (toC f).Homotopic (toC g)) (n : ℕ) :
    (toC (hpow f n)).Homotopic (toC (hpow g n)) := by
  induction n with
  | zero => exact .refl _
  | succ n ih => exact h.comp ih

theorem totalInter_congr {V : Type} [Fintype V] {f g : X ≃ₜ X} (h : (toC f).Homotopic (toC g))
    (c : Loop X) (F : V → Loop X) : totalInter f c F = totalInter g c F := by
  funext n; unfold totalInter
  exact Finset.sum_congr rfl fun v _ => by
    rw [intersectionNumber_congr (c := Loop.map (hpow f n) c) (c' := Loop.map (hpow g n) c)
      ((homotopic_hpow h n).comp (.refl c))]

end Top

theorem Homotopic.refl {S : Surface} (f : S ≃ₜ S) : Homotopic f f := ContinuousMap.Homotopic.refl _
theorem Homotopic.symm {S : Surface} {f g : S ≃ₜ S} (h : Homotopic f g) : Homotopic g f :=
  ContinuousMap.Homotopic.symm h
theorem Homotopic.trans {S : Surface} {f g k : S ≃ₜ S} (h : Homotopic f g) (h' : Homotopic g k) :
    Homotopic f k := ContinuousMap.Homotopic.trans h h'
theorem Homotopic.comp {S : Surface} {f f' g g' : S ≃ₜ S} (h : Homotopic f f') (h' : Homotopic g g') :
    Homotopic (f.trans g) (f'.trans g') := ContinuousMap.Homotopic.comp h' h
theorem Homotopic.pow {S : Surface} {f g : S ≃ₜ S} (h : Homotopic f g) (n : ℕ) :
    Homotopic (hpow f n) (hpow g n) := homotopic_hpow h n
theorem homotopic_of_apply_eq {S : Surface} {f g : S ≃ₜ S} (h : ∀ x, f x = g x) : Homotopic f g := by
  rw [Homeomorph.ext h]; exact .refl _

/-! ### Growth rates -/

theorem le_of_pow_le_mul {ρ σ k K : ℝ} (_hρ : 0 < ρ) (hσ : 0 < σ) (hk : 0 < k)
    (h : ∀ᶠ n : ℕ in atTop, k * ρ ^ n ≤ K * σ ^ n) : ρ ≤ σ := by
  by_contra hlt
  have h1 : 1 < ρ / σ := (one_lt_div hσ).2 (not_le.1 hlt)
  obtain ⟨n, hn, hn'⟩ := (h.and ((tendsto_pow_atTop_atTop_of_one_lt h1).eventually_gt_atTop (K / k))).exists
  rw [div_pow, div_lt_div_iff₀ hk (by positivity)] at hn'
  linarith

theorem HasGrowthRate.unique {X V : Type} [TopologicalSpace X] [Fintype V] {f g : X ≃ₜ X}
    {F : V → Loop X} {ρ σ : ℝ} (hfg : (toC f).Homotopic (toC g)) (hρ : 0 < ρ) (hσ : 0 < σ)
    (h : HasGrowthRate f F ρ) (h' : HasGrowthRate g F σ) : ρ = σ := by
  have key : ∀ {ρ σ}, 0 < ρ → 0 < σ → ∀ c, InterGrowsGe f c F ρ → InterGrowsLe g c F σ → ρ ≤ σ := by
    rintro ρ σ hρ hσ c ⟨k, hk, h1⟩ ⟨K, h2⟩
    refine le_of_pow_le_mul (K := K) hρ hσ hk ?_
    filter_upwards [h1, h2] with n a b
    rw [← totalInter_congr hfg] at b
    exact a.trans b.2
  obtain ⟨c, hc⟩ := h.2
  obtain ⟨d, hd⟩ := h'.2
  refine le_antisymm (key hρ hσ c hc (h'.1 c)) ?_
  obtain ⟨k, hk, h1⟩ := hd
  obtain ⟨K, h2⟩ := h.1 d
  refine le_of_pow_le_mul (K := K) hσ hρ hk ?_
  filter_upwards [h1, h2] with n a b
  rw [totalInter_congr hfg] at b
  exact a.trans b.2

/-! ### Reindexing -/

/-- Reindex a filling pair. -/
def FillingPair.reindex {S : Surface} {A B A' B' : Type} (P : FillingPair S A B) (ea : A' ≃ A)
    (eb : B' ≃ B) : FillingPair S A' B' where
  curve v := P.curve (ea.sumCongr eb v)
  finite := have := P.finite; Finite.of_equiv _ (ea.sumCongr eb).symm
  essential _ := P.essential _
  disjoint v w h hs := P.disjoint _ _ (fun e => h ((ea.sumCongr eb).injective e)) (by simpa using hs)
  minimal _ _ := P.minimal _ _
  fills := by rw [(ea.sumCongr eb).surjective.iUnion_comp (g := fun v => range (P.curve v))]; exact P.fills

/-- Reindex a Penner map. -/
def PennerMap.reindex {S : Surface} {A B A' B' : Type} (P : PennerMap S A B) (ea : A' ≃ A)
    (eb : B' ≃ B) : PennerMap S A' B' where
  toFillingPair := P.toFillingPair.reindex ea eb
  twist v := P.twist (ea.sumCongr eb v)
  isTwist v := by simpa [FillingPair.reindex] using P.isTwist (ea.sumCongr eb v)
  word := P.word.map (ea.sumCongr eb).symm
  covers v := List.mem_map.2 ⟨_, P.covers _, (ea.sumCongr eb).symm_apply_apply v⟩

theorem arisesFromPenner_of {S : Surface} {A B : Type} (P : PennerMap S A B) {f : S ≃ₜ S}
    (h : Homotopic f P.prod) : ArisesFromPenner f := by
  have := P.finite
  have : Finite A := Finite.of_injective (Sum.inl : A → A ⊕ B) Sum.inl_injective
  have : Finite B := Finite.of_injective (Sum.inr : B → A ⊕ B) Sum.inr_injective
  obtain ⟨a, ⟨ea⟩⟩ := Finite.exists_equiv_fin A
  obtain ⟨b, ⟨eb⟩⟩ := Finite.exists_equiv_fin B
  refine ⟨a, b, P.reindex ea.symm eb.symm, ?_⟩
  have e : (P.reindex ea.symm eb.symm).prod = P.prod := by
    simp only [PennerMap.prod, PennerMap.reindex, List.map_map]
    congr 1
    exact List.map_congr_left fun v _ => by simp
  rwa [e]

end Fried
