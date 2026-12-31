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

public import Fried.Growth.Chain

/-! Substitution of walks, winding numbers of walks, and bounds on crossings. -/

@[expose] public section


set_option linter.unusedSectionVars false

namespace Fried.Growth

open Set Filter Topology

noncomputable section

lemma mem01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
lemma mem11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩

lemma sum_map_range {M : Type} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.range_succ, ih, Finset.sum_range_succ]

lemma flat_single {E : Type} (l : List E) (d : E) :
    flat l.length (fun i => [l.getD i d]) = l := by
  simpa using flat_range_map l d fun e => [e]

lemma sum_getD {E M : Type} [AddCommMonoid M] (l : List E) (d : E) (f : E → M) :
    ∑ i ∈ Finset.range l.length, f (l.getD i d) = (l.map f).sum := by
  conv_rhs => rw [← flat_single l d, sum_flat]
  simp

/-- A homotopy rel endpoints between two paths. -/
structure PathHom {X : Type} [TopologicalSpace X] (a b : ℝ → X) where
  H : ℝ → ℝ → X
  cont : Continuous fun z : ℝ × ℝ => H (cl z.1) (cl z.2)
  zero : ∀ u ∈ Icc (0 : ℝ) 1, H 0 u = a u
  one : ∀ u ∈ Icc (0 : ℝ) 1, H 1 u = b u
  left : ∀ r ∈ Icc (0 : ℝ) 1, H r 0 = a 0
  right : ∀ r ∈ Icc (0 : ℝ) 1, H r 1 = a 1

def PathHom.refl {X : Type} [TopologicalSpace X] {a b : ℝ → X} (ha : Continuous a)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, a u = b u) : PathHom a b :=
  ⟨fun _ u => a u, by fun_prop, fun _ _ => rfl, h, fun _ _ => rfl, fun _ _ => rfl⟩

def PathHom.symm' {X : Type} [TopologicalSpace X] {a b a' b' : ℝ → X} (P : PathHom a b)
    (ha : ∀ u ∈ Icc (0 : ℝ) 1, a' u = a (1 - u)) (hb : ∀ u ∈ Icc (0 : ℝ) 1, b' u = b (1 - u)) :
    PathHom a' b' where
  H r u := P.H r (1 - u)
  cont := by
    have := P.cont.comp (show Continuous fun z : ℝ × ℝ => (z.1, 1 - cl z.2) by fun_prop)
    refine this.congr fun z => ?_
    have := cl_mem z.2
    simp only [Function.comp]
    rw [cl_eq (show 1 - cl z.2 ∈ Icc (0 : ℝ) 1 from ⟨by linarith [this.2], by linarith [this.1]⟩)]
  zero u hu := by
    rw [ha u hu]; exact P.zero _ ⟨by linarith [hu.2], by linarith [hu.1]⟩
  one u hu := by
    rw [hb u hu]; exact P.one _ ⟨by linarith [hu.2], by linarith [hu.1]⟩
  left r hr := by rw [ha 0 mem01]; simpa using P.right r hr
  right r hr := by rw [ha 1 mem11]; simpa using P.left r hr

namespace Graph
variable {E X : Type} [TopologicalSpace X] (Γ : Graph E X)

lemma along_congr {l l' : List E} (e : l = l') (h : l ≠ []) (h' : l' ≠ []) :
    Γ.along l h = Γ.along l' h' := by subst e; rfl

lemma along_single (e : E) (h : [e] ≠ []) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    Γ.along [e] h u = Γ.path e u := by
  simp [along, cl_eq hu]

lemma along_zero (l : List E) (hl : l ≠ []) : Γ.along l hl 0 = Γ.src (l.head hl) := by
  have := Γ.along_apply l hl (List.length_pos_iff.2 hl) (left_mem_Ico.2 zero_lt_one)
  simpa [src, List.head_eq_getElem] using this

/-- Characterize `along` by its values on the slots. -/
lemma eq_along {l : List E} (hl : l ≠ []) {f : ℝ → X}
    (h : ∀ j (hj : j < l.length), ∀ u ∈ Icc (0 : ℝ) 1, f ((j + u) / l.length) = Γ.path l[j] u)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : f u = Γ.along l hl u := by
  have hp := List.length_pos_iff.2 hl
  refine eq_of_slots hp (fun j hj v hv => ?_) ?_ hu
  · rw [h j hj v ⟨hv.1, hv.2.le⟩, Γ.along_apply l hl hj hv]
  · have := h (l.length - 1) (by omega) 1 mem11
    rw [Nat.cast_sub hp, Nat.cast_one, sub_add_cancel,
      div_self (by exact_mod_cast hp.ne')] at this
    rw [this, along_one, List.getLast_eq_getElem, tgt]

lemma along_apply' (l : List E) (hl : l ≠ []) (hf : Γ.Fits l) {j : ℕ} (hj : j < l.length) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : Γ.along l hl ((j + u) / l.length) = Γ.path l[j] u := by
  rcases hu.2.lt_or_eq with h | rfl
  · exact Γ.along_apply l hl hj ⟨hu.1, h⟩
  by_cases hj' : j + 1 < l.length
  · have := Γ.along_apply l hl hj' (left_mem_Ico.2 zero_lt_one)
    rw [add_zero, Nat.cast_succ] at this
    rw [this]; exact (List.isChain_iff_getElem.1 hf j hj').symm
  · obtain rfl : j = l.length - 1 := by omega
    rw [Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel,
      div_self (by exact_mod_cast hl |> List.length_pos_iff.2 |>.ne'), along_one,
      List.getLast_eq_getElem, tgt]

lemma along_reverse {rev : E → E} (hr : ∀ e u, Γ.path (rev e) u = Γ.path e (1 - u))
    {l : List E} (hl : l ≠ []) (hf : Γ.Fits l) (hl' : l.reverse.map rev ≠ []) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    Γ.along (l.reverse.map rev) hl' u = Γ.along l hl (1 - u) := by
  have hp := List.length_pos_iff.2 hl
  have hN : (0 : ℝ) < l.length := by exact_mod_cast hp
  refine (Γ.eq_along hl' (f := fun u => Γ.along l hl (1 - u)) (fun j hj v hv => ?_) hu).symm
  simp only [List.length_map, List.length_reverse] at hj ⊢
  have hk : l.length - 1 - j < l.length := by omega
  have e : 1 - ((j : ℝ) + v) / l.length = (((l.length - 1 - j : ℕ) : ℝ) + (1 - v)) / l.length := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub hp]; push_cast; field_simp; ring
  rw [e]
  simp only [List.getElem_map, List.getElem_reverse, hr]
  have hv' : 1 - v ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hv.2], by linarith [hv.1]⟩
  exact Γ.along_apply' l hl hf hk hv'


lemma Closed.getD_join {l : List E} (h : Γ.Closed l) (d : E) {i : ℕ} (hi : i < l.length) :
    Γ.tgt (l.getD i d) = Γ.src (l.getD ((i + 1) % l.length) d) := by
  have := h.join i
  rw [cyc_nat l _ hi] at this
  have hm : (i + 1) % l.length < l.length := Nat.mod_lt _ (by omega)
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hm]
  exact this

lemma loop_slot {l : List E} (h : Γ.Closed l) (d : E) {i : ℕ} (hi : i < l.length) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    Γ.loop l h (((i + u) / l.length : ℝ) : UnitAddCircle) = Γ.path (l.getD i d) u := by
  have hN : (0 : ℝ) < l.length := by exact_mod_cast List.length_pos_iff.2 h.ne
  rw [loop_apply, mul_div_cancel₀ _ hN.ne', List.getD_eq_getElem _ _ hi, ← cyc_nat l h.ne hi]
  exact_mod_cast Γ.run_apply h i hu

/-- Substituting a walk for each edge. -/
theorem subst {l : List E} (h : Γ.Closed l) (f : C(X, X)) (σ : E → List E)
    (hσ : ∀ e, Γ.Joins (σ e) (f (Γ.src e)) (f (Γ.tgt e)))
    (H : ∀ e, PathHom (fun u => f (Γ.path e u)) (Γ.along (σ e) (hσ e).1)) :
    ∃ h' : Γ.Closed (l.flatMap σ), (f.comp (Γ.loop l h)).Homotopic (Γ.loop _ h') := by
  let d := l.head h.ne
  have hN := List.length_pos_iff.2 h.ne
  let m : ℕ → List E := fun i => σ (l.getD i d)
  have hm : l.flatMap σ = flat l.length m := (flat_range_map l d σ).symm
  suffices ∃ h' : Γ.Closed (flat l.length m),
      (f.comp (Γ.loop l h)).Homotopic (Γ.loop _ h') by
    revert this; rw [← hm]; exact id
  let x : ℕ → X := fun i => f (Γ.src (l.getD (i % l.length) d))
  have hx : ∀ i ≤ l.length - 1, Γ.Joins (m i) (x i) (x (i + 1)) := fun i hi => by
    have hi : i < l.length := by omega
    simp only [x, m, Nat.mod_eq_of_lt hi]
    rw [← h.getD_join Γ d hi]; exact hσ _
  have hc : Γ.Closed (flat l.length m) := by
    have := joins_flat (l.length - 1) hx
    rw [Nat.sub_add_cancel hN] at this
    simp only [x, Nat.mod_self, Nat.zero_mod] at this
    exact this.closed
  refine ⟨hc, Γ.homotopic_flat hN hc (fun i => (H (l.getD i d)).H) (fun i _ => (H _).cont)
    (fun i hi u hu => ?_) (fun i _ => (hσ _).1) (fun i _ => (H _).one) fun i hi r hr => ?_⟩
  · rw [(H _).zero u hu, ContinuousMap.comp_apply, Γ.loop_slot h d hi hu]
  · rw [(H _).right r hr, (H _).left r hr]
    exact congrArg f (h.getD_join Γ d hi)

/-! ### Winding -/

/-- The winding number of a walk is the sum of the increments along its edges. -/
theorem W_loop (φ : C(X, UnitAddCircle)) (δ : E → ℤ)
    (hδ : ∀ e, ∀ u ∈ Icc (0 : ℝ) 1, φ (Γ.path e u) = ((δ e * u : ℝ) : UnitAddCircle))
    {l : List E} (h : Γ.Closed l) : W φ (Γ.loop l h) = (l.map δ).sum := by
  let d := l.head h.ne
  have hN := List.length_pos_iff.2 h.ne
  have hNr : (0 : ℝ) < l.length := by exact_mod_cast hN
  -- signed offsets via two natural offsets
  let A : ℕ → ℕ := fun i => (δ (l.getD i d)).toNat
  let B : ℕ → ℕ := fun i => (-δ (l.getD i d)).toNat
  have hAB : ∀ i, (A i : ℝ) - B i = δ (l.getD i d) := fun i => by
    have : (A i : ℤ) - B i = δ (l.getD i d) := Int.toNat_sub_toNat_neg _
    exact_mod_cast this
  have hsum : ∀ n, (pre A n : ℝ) - pre B n = ∑ i ∈ Finset.range n, (δ (l.getD i d) : ℝ) := by
    intro n
    induction n with
    | zero => simp [pre]
    | succ n ih => rw [pre_succ, pre_succ, Finset.sum_range_succ, ← ih, ← hAB]; push_cast; ring
  have htot : (pre A l.length : ℝ) - pre B l.length = (l.map δ).sum := by
    rw [hsum, ← sum_getD l d]; push_cast; rfl
  refine IsLift.wind_eq (ℓ := fun t => spread l.length A (l.length * t) - spread l.length B (l.length * t))
    ⟨?_, fun t => ?_, fun t => ?_⟩
  · have := continuous_spread hN A; have := continuous_spread hN B; fun_prop
  · obtain ⟨k, u, hu, e⟩ := exists_int_add (l.length * t)
    obtain ⟨i, hi, -, ei⟩ := emod_cases hN k
    change _ = φ (Γ.loop l h t)
    rw [loop_apply, e, spread_apply hN _ _ hu, spread_apply hN _ _ hu, Γ.run_apply h k hu,
      hδ _ u hu]
    have hc : cyc l h.ne k = l.getD i d := by
      subst ei; rw [List.getD_eq_getElem _ _ hi]; rfl
    rw [hc, ei]
    refine coe_eq_coe.2 ⟨(k / l.length) * ((pre A l.length : ℤ) - pre B l.length) +
      ((pre A i : ℤ) - pre B i), ?_⟩
    unfold offs; rw [ei]; push_cast
    linear_combination u * hAB i
  · simp only [mul_add, mul_one, spread_add hN]
    rw [← htot]; ring

end Graph

/-! ### Crossings -/

lemma exists_level {γ : Loop UnitAddCircle} {ℓ : ℝ → ℝ} {n : ℤ} (h : IsLift γ ℓ n)
    {θ : ℝ} (k : ℕ) (hk : (k : ℤ) < n) :
    ∃ t ∈ Ico (0 : ℝ) 1, ℓ t = ⌈ℓ 0 - θ⌉ + k + θ := by
  set z : ℝ := ⌈ℓ 0 - θ⌉ + k + θ
  have h1 : ℓ 0 ≤ z := by have := Int.le_ceil (ℓ 0 - θ); simp only [z]; linarith [(k.cast_nonneg : (0:ℝ) ≤ k)]
  have h2 : z < ℓ 1 := by
    have := Int.ceil_lt_add_one (ℓ 0 - θ)
    have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
    have := h.add 0
    rw [zero_add] at this
    simp only [z]; linarith
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc zero_le_one h.cont.continuousOn ⟨h1, h2.le⟩
  exact ⟨t, ⟨ht.1, lt_of_le_of_ne ht.2 fun e' => by rw [e'] at e; linarith⟩, e⟩

lemma coe_inj_Ico {s t : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1)
    (h : (s : UnitAddCircle) = t) : s = t :=
  (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0) (by simpa using hs)
    (by simpa using ht)).1 h

/-- If every point at level `θ` of `φ` lies on `d`, the winding number bounds the number of
crossings from below. -/
theorem le_crossings_of_wind {X : Type} [TopologicalSpace X] (φ : C(X, UnitAddCircle)) (θ : ℝ)
    {c d : Loop X} (hd : ∀ x, φ x = θ → x ∈ range d) {n : ℕ} (hn : (n : ℤ) ≤ W φ c) :
    (n : ℕ∞) ≤ crossings c d := by
  have h := isLift_lift (φ.comp c)
  have hn' : (n : ℤ) ≤ wind (φ.comp c) := hn
  choose t ht e using fun k : Fin n => exists_level h (θ := θ) k (by omega)
  have hx : ∀ k, ∃ s, d s = c (t k) := fun k => hd _ (by
    change (φ.comp c) (t k) = _
    rw [← h.coe, e, AddCircle.coe_add]
    have : (((⌈lift (φ.comp c) 0 - θ⌉ : ℝ) + (k : ℕ) : ℝ) : UnitAddCircle) = 0 := by
      exact_mod_cast coe_int (⌈lift (φ.comp c) 0 - θ⌉ + (k : ℕ))
    rw [this, zero_add])
  choose s hs using hx
  let g : Fin n → UnitAddCircle × UnitAddCircle := fun k => ((t k : ℝ), s k)
  have hg : Function.Injective g := fun a b hab => by
    have := coe_inj_Ico (ht a) (ht b) (congrArg Prod.fst hab)
    have h2 := e a
    rw [this, e b] at h2
    exact Fin.ext (by exact_mod_cast (show ((a : ℕ) : ℝ) = (b : ℕ) by linarith))
  calc (n : ℕ∞) = (range g).encard := by
        rw [← image_univ, hg.encard_image]; simp
    _ ≤ _ := encard_le_encard (by rintro _ ⟨k, rfl⟩; exact (hs k).symm)

theorem le_intersectionNumber_of_wind {X : Type} [TopologicalSpace X] (φ : C(X, UnitAddCircle))
    (θ : ℝ) {c d : Loop X} (hd : ∀ x, φ x = θ → x ∈ range d) {n : ℕ} (hn : (n : ℤ) ≤ W φ c) :
    (n : ℕ∞) ≤ intersectionNumber c d :=
  le_iInf₂ fun _ hc' => le_crossings_of_wind φ θ hd (W_congr φ hc' ▸ hn)

/-- Upper bound on crossings with an injective curve. -/
theorem crossings_le {X : Type} [TopologicalSpace X] {c d : Loop X} (hd : Function.Injective d)
    (T : Finset UnitAddCircle) (h : ∀ t, c t ∈ range d → t ∈ T) :
    crossings c d ≤ T.card := by
  rw [← encard_coe_eq_coe_finsetCard, crossings,
    ← InjOn.encard_image (f := Prod.fst) (s := {st : UnitAddCircle × UnitAddCircle | c st.1 = d st.2})]
  · exact encard_le_encard (by rintro _ ⟨⟨t, s⟩, e, rfl⟩; exact h t ⟨s, e.symm⟩)
  · rintro ⟨t, s⟩ e ⟨t', s'⟩ e' (rfl : t = t')
    exact Prod.ext rfl (hd (e.symm.trans e'))

/-- Each edge `e` meets `d` at most at its midpoint, and only if `P e`. -/
theorem Graph.crossings_loop_le {E X : Type} [TopologicalSpace X] (Γ : Graph E X) {l : List E}
    (h : Γ.Closed l) {d : Loop X} (hd : Function.Injective d) (P : E → Prop) [DecidablePred P]
    (hP : ∀ e, ∀ u ∈ Ico (0 : ℝ) 1, Γ.path e u ∈ range d → P e ∧ u = 1 / 2) :
    crossings (Γ.loop l h) d ≤ ((l.map fun e => if P e then 1 else 0).sum : ℕ) := by
  classical
  let e0 := l.head h.ne
  let I := (Finset.range l.length).filter fun i => P (l.getD i e0)
  have hI : I.card = (l.map fun e => if P e then 1 else 0).sum := by
    rw [← sum_getD l e0, Finset.card_filter]
  rw [← hI]
  refine (crossings_le hd (I.image fun i : ℕ => (((i + 1 / 2) / l.length : ℝ) : UnitAddCircle))
    fun t ht => ?_).trans (by exact_mod_cast Finset.card_image_le)
  obtain ⟨i, hi, u, hu, rfl, e⟩ := Γ.loop_cases l h t
  rw [e] at ht
  obtain ⟨hp, rfl⟩ := hP _ u hu ht
  exact Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, by
    rwa [List.getD_eq_getElem _ _ hi]⟩, rfl⟩

end
end Fried.Growth
