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

public import HomologyGrowth.ReductionTheory.Model

@[expose] public section

/-!
# Brown's criterion from a labelled convex set

Let `G` act linearly on a convex set `C`, and let `near x g` be an equivariant relation
between points of `C` and elements of `G` such that every point is near some element and
the elements near neighbouring points differ boundedly. Then `G` satisfies Brown's
criterion: cycles in `G` are realized by straight simplices in `C`, subdivided until
small, and pushed back to `G`.

The recursion, subdivision and homotopy operators, the barycenter and the mesh estimate
are adapted from
`ArtinConjecture/SolubleLayers/LinearMethod/ZetaOperator/FiniteDomination/Chains.lean`, and
`cob_mem`, `cob_congr` from
`ArtinConjecture/SolubleLayers/ZetaCocycles/KroneckerCocycle/Coboundary.lean`, of
https://github.com/constantterm/gln (anonymous, Apache-2.0). Changes: the operators are
restated over the boundary map `bd` and the chains `chains` used here, and some proofs are
rewritten. The Rips filtrations and the labelled convex sets that use them are new.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace AcyclicityTheory.Iso

open ReductionTheory Shared Filter Topology Set

noncomputable section

section Chains

variable {I J A B : Type} [AddCommGroup A] [AddCommGroup B]

theorem cob_mem {S : Submodule ℤ A} {c : List I → A} {s : List I}
    (h : ∀ t, t ⊆ s → t.length + 1 = s.length → c t ∈ S) : cob c s ∈ S := by
  induction s generalizing c with
  | nil => exact zero_mem _
  | cons x s ih => exact sub_mem (h _ (by simp) rfl) (ih fun t ht e => h _ (List.cons_subset_cons _ ht) (by simpa))

theorem cob_congr {c c' : List I → A} {s : List I}
    (h : ∀ t, t ⊆ s → t.length + 1 = s.length → c t = c' t) : cob c s = cob c' s := by
  rw [← sub_eq_zero, ← cob_sub]
  exact cob_mem (S := (⊥ : Submodule ℤ A)) fun t ht e => sub_eq_zero.2 (h t ht e)

@[simp] theorem cob_cob {c : List I → A} {s : List I} : cob (cob c) s = 0 := by
  induction s generalizing c with
  | nil => rfl
  | cons x s ih =>
    change cob c s - cob (fun t => c t - cob (fun t => c (x :: t)) t) s = 0
    simp only [cob_sub, ih]; simp

theorem faces {P : List I → Prop} (nil : P [])
    (cons : ∀ s, s ≠ [] → (∀ t : List I, t.length + 1 = s.length → P t) → P s) (s : List I) : P s := by
  induction h : s.length generalizing s with
  | zero => rwa [List.length_eq_zero_iff.1 h]
  | succ n ih => exact cons s (by grind) fun t e => ih t (by omega)

def rc (z : A) (φ : List I → A → A) (s : List I) : A := (fun F s => φ s (cob F s))^[s.length] (fun _ => z) s

theorem rc_eq {z : A} {φ : List I → A → A} {s : List I} (h : s ≠ []) : rc z φ s = φ s (cob (rc z φ) s) := by
  obtain ⟨x, s, rfl⟩ := List.exists_cons_of_ne_nil h
  rw [rc, List.length_cons, Function.iterate_succ_apply']
  exact congrArg _ (cob_congr fun t _ e => by rw [rc, Nat.succ_injective e])

variable {s : List I} {z : Ch I} {P Q : Set (List I)} {n : ℕ} {x : I} {f : I → J}

@[simp] theorem bd_dl : bd I (dl s) = cob dl s := by rw [bd_eq, ex_dl]
@[simp] theorem mp_dl : mp f (dl s) = dl (s.map f) := ex_dl _ _
@[simp] theorem cone_dl : cone x (dl s) = dl (x :: s) := ex_dl _ _

theorem ex_sub (f g : List I → A) (z : Ch I) : ex (fun s => f s - g s) z = ex f z - ex g z :=
  ch_ext _ (ex f - ex g) (by simp) z
theorem ex_id (z : Ch I) : ex dl z = z := ch_ext _ .id (by simp) z
theorem map_ex (e : A →ₗ[ℤ] B) (f : List I → A) (z : Ch I) : e (ex f z) = ex (fun s => e (f s)) z :=
  ch_ext (e ∘ₗ ex f) _ (by simp) z
theorem ex_bd (f : List I → A) (z : Ch I) : ex f (bd I z) = ex (cob f) z := by
  rw [bd_eq]; exact ch_ext (ex f ∘ₗ ex (cob dl)) _ (by simp [map_cob]) z
theorem bd_ex {F : List I → Ch J} (h : ∀ s, bd J (F s) = cob F s) (z : Ch I) :
    bd J (ex F z) = ex F (bd I z) := by simp only [map_ex (bd J), h, ex_bd]

theorem ch_mono (hz : z ∈ chains P n) (h : ∀ t ∈ P, t ∈ Q) : z ∈ chains Q n :=
  fun t k => ⟨h t (hz k).1, (hz k).2⟩

/-- Chains on lists with all vertices in `K`. -/
abbrev inK (K : Set I) (n : ℕ) : Submodule ℤ (Ch I) := chains {t | ∀ y ∈ t, y ∈ K} n

theorem cone_mem {K : Set I} (hx : x ∈ K) (hz : z ∈ inK K n) : cone x z ∈ inK K (n + 1) :=
  ex_mem hz fun _ h l => dl_mem (List.forall_mem_cons.2 ⟨hx, h⟩) (by simp [l])

theorem mp_mem {K : Set I} {L : Set J} (hf : ∀ y ∈ K, f y ∈ L) (hz : z ∈ inK K n) :
    mp f z ∈ inK L n :=
  ex_mem hz fun _ h l => dl_mem (List.forall_mem_map.2 fun y m => hf y (h y m)) (by simpa using l)

def sd (c : List I → J) : List I → Ch J := rc (dl []) fun s => cone (c s)

variable {c : List I → J}

theorem sd_eq (h : s ≠ []) : sd c s = cone (c s) (cob (sd c) s) := rc_eq h

theorem bd_sd (s : List I) : bd J (sd c s) = cob (sd c) s := by
  induction s using faces with
  | nil => exact bd_dl
  | cons s n ih => rw [sd_eq n, bd_cone]; rw [map_cob, cob_congr fun t _ => ih t]; exact cob_cob

theorem sd_mem (s : List I) : sd c s ∈ chains {t : List J | t = [] ∨
    ∃ x ∈ s, ∀ y ∈ t, ∃ f ⊆ s, x ∈ f ∧ f.length ≤ s.length ∧ c f = y} s.length := by
  induction s using faces with
  | nil => exact dl_mem (.inl rfl) rfl
  | cons s n ih =>
    rw [sd_eq n, map_cob]
    refine cob_mem fun t sub l => ex_mem (ih t l) fun r h l' => dl_mem (.inr ?_) (by grind)
    obtain rfl | ⟨x, hx, h⟩ := h
    · exact (List.exists_mem_of_ne_nil s n).imp fun x hx =>
        ⟨hx, List.forall_mem_singleton.2 ⟨s, by simp, hx, le_rfl, rfl⟩⟩
    · exact ⟨x, sub hx, List.forall_mem_cons.2 ⟨⟨s, by simp, sub hx, le_rfl, rfl⟩,
        fun y hy => (h y hy).imp (by grind)⟩⟩

theorem sd_mem' {K : Set J} (h : ∀ f ⊆ s, f ≠ [] → c f ∈ K) : sd c s ∈ inK K s.length :=
  ch_mono (sd_mem s) (by
    rintro t (rfl | ⟨x, -, k⟩) y hy
    · simp at hy
    · obtain ⟨f, a, b, -, rfl⟩ := k y hy; exact h f a (by grind))

def ht (F : List I → Ch I) : List I → Ch I :=
  rc 0 fun s z => s.head?.elim 0 fun x => cone x (dl s - F s - z)

variable {F : List I → Ch I}

theorem ht_eq (h : s ≠ []) : ht F s = cone (s.head h) (dl s - F s - cob (ht F) s) :=
  (rc_eq h).trans (by rw [List.head?_eq_some_head h]; rfl)

theorem bd_ht (h0 : F [] = dl []) (h : ∀ s, bd I (F s) = cob F s) (s : List I) :
    bd I (ht F s) = dl s - F s - cob (ht F) s := by
  induction s using faces with
  | nil => simp [h0, show ht F [] = 0 from rfl, cob]
  | cons s n ih => rw [ht_eq n, bd_cone]; rw [map_sub, map_cob, cob_congr fun t _ => ih t]; simp [cob_sub, h]

theorem bd_ex_ht (h0 : F [] = dl []) (h : ∀ s, bd I (F s) = cob F s) (hz : bd I z = 0) :
    bd I (ex (ht F) z) = z - ex F z := by
  rw [map_ex (bd I), funext (bd_ht h0 h), ex_sub, ex_sub, ← ex_bd, hz, map_zero, sub_zero, ex_id]

theorem ht_mem {K : Set I} (h : ∀ t : List I, t ⊆ s → F t ∈ inK K t.length)
    (hs : ∀ y ∈ s, y ∈ K) : ht F s ∈ inK K (s.length + 1) := by
  induction s using faces with
  | nil => exact zero_mem _
  | cons s n ih =>
    rw [ht_eq n]
    exact cone_mem (hs _ (s.head_mem n)) (sub_mem (sub_mem (dl_mem hs rfl) (h s (by simp)))
      (cob_mem fun t a l => l ▸ ih t l (fun u b => h u (List.Subset.trans b a)) fun y m => hs y (a m)))

end Chains

/-! ### Barycentric subdivision -/

section Bary

variable {V : Type} [SeminormedAddCommGroup V] [NormedSpace ℝ V] {C K : Set V} {n : ℕ}

def bary (s : List V) : V := (s.length : ℝ)⁻¹ • s.sum

open Pointwise in
theorem bary_eq (h : Convex ℝ K) {s : List V} (hs : ∀ y ∈ s, y ∈ K) {x : V} (hx : x ∈ s) {r : ℝ}
    (hr : r ≤ (s.length : ℝ)⁻¹) : ∃ y ∈ K, r • x + (1 - r) • y = bary s := by
  classical
  have sum (t : List V) (ht : ∀ y ∈ t, y ∈ K) : t.sum ∈ (t.length : ℝ) • K := by
    induction t with
    | nil => exact ⟨x, hs x hx, by simp⟩
    | cons y t ih =>
      rw [List.length_cons, Nat.cast_succ, add_comm, h.add_smul zero_le_one (by positivity), one_smul]
      exact add_mem_add (ht y (by simp)) (ih (by grind))
  obtain ⟨w, hw, e⟩ := sum (s.erase x) fun y m => hs y (List.mem_of_mem_erase m)
  have l : (s.length : ℝ) = (s.erase x).length + 1 := mod_cast (List.length_erase_add_one hx).symm
  obtain ⟨y, hy, k⟩ := h.exists_mem_add_smul_eq (hs x hx) hw (sub_nonneg.2 hr)
    (by positivity : 0 ≤ (s.length : ℝ)⁻¹ * (s.erase x).length)
  rw [show (s.length : ℝ)⁻¹ - r + (s.length : ℝ)⁻¹ * (s.erase x).length = 1 - r by
    rw [l]; field_simp; ring] at k
  exact ⟨y, hy, by rw [k, bary, ← List.sum_erase hx, ← e]; module⟩

def Small (C : Set V) (S : Set V → Prop) : Set (List V) :=
  {t | ∃ K ⊆ C, Convex ℝ K ∧ S K ∧ ∀ y ∈ t, y ∈ K}

theorem sd_convex (h : Convex ℝ K) (s : List V) (hs : ∀ y ∈ s, y ∈ K) :
    sd bary s ∈ inK K s.length :=
  sd_mem' fun f a n => by
    simpa using bary_eq h (fun y m => hs y (a m)) (f.head_mem n) (r := 0) (by positivity)

theorem mesh {z : Ch V} {d : ℝ}
    (h : z ∈ chains (Small C fun K => ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ d) (n + 1)) :
    ex (sd bary) z ∈
      chains (Small C fun K => ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ (1 - (n + 1 : ℝ)⁻¹) * d) (n + 1) := by
  refine ex_mem h fun s ⟨K, KC, cv, dm, hs⟩ l t m => ?_
  obtain ⟨rfl | ⟨x, hx, k⟩, l'⟩ := sd_mem s m
  · simp [l] at l'
  have r0 : 0 ≤ 1 - (n + 1 : ℝ)⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ (by simp))
  refine ⟨⟨_, ?_, cv.affinity ((n + 1 : ℝ)⁻¹ • x) (1 - (n + 1 : ℝ)⁻¹), ?_, fun y hy => ?_⟩,
    l'.trans l⟩
  · exact image_subset_iff.2 fun y hy => KC (cv (hs x hx) hy (by positivity) r0 (by simp))
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [dist_add_left, dist_smul₀, Real.norm_of_nonneg r0]
    exact mul_le_mul_of_nonneg_left (dm a ha b hb) r0
  · obtain ⟨f, a, b, c, rfl⟩ := k y hy
    exact bary_eq cv (fun y m => hs y (a m)) b
      (inv_anti₀ (mod_cast List.length_pos_of_mem b) (mod_cast l ▸ c))

/-- The `j`-fold barycentric subdivision. -/
def sdj : ℕ → Ch V →ₗ[ℤ] Ch V
  | 0 => .id
  | j + 1 => ex (sd bary) ∘ₗ sdj j

theorem bd_sdj (j : ℕ) (z : Ch V) : bd V (sdj j z) = sdj j (bd V z) := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [sdj, LinearMap.comp_apply, bd_ex bd_sd, ih]

theorem sdj_nil (j : ℕ) : sdj j (dl ([] : List V)) = dl [] := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [sdj, LinearMap.comp_apply, ih, ex_dl]; rfl

theorem sdj_mem (h : Convex ℝ K) (j : ℕ) {z : Ch V} (hz : z ∈ inK K n) : sdj j z ∈ inK K n := by
  induction j with
  | zero => exact hz
  | succ j ih => exact ex_mem ih fun t a l => l ▸ sd_convex h t a

def hull (t : List V) : Set V := convexHull ℝ {x | x ∈ t}

theorem hull_compact (t : List V) : IsCompact (hull t) := t.finite_toSet.isCompact_convexHull ℝ

theorem hull_sub (cv : Convex ℝ C) {t : List V} (h : ∀ y ∈ t, y ∈ C) : hull t ⊆ C :=
  convexHull_min h cv

theorem mem_hull {t : List V} {y : V} (h : y ∈ t) : y ∈ hull t := subset_convexHull _ _ h

/-- Sufficiently fine subdivisions of a simplex are small. -/
theorem eventually_small {S : Set V → Prop}
    (h : ∀ x ∈ C, ∃ W ∈ 𝓝 x, ∀ K ⊆ W, K ⊆ C → S K) {t : List V} (ht : ∀ y ∈ t, y ∈ C)
    (cv : Convex ℝ C) (hl : t.length = n + 1) :
    ∀ᶠ j : ℕ in atTop, sdj j (dl t) ∈ chains (Small C S) (n + 1) := by
  have cp := hull_compact t
  have sub := hull_sub cv ht
  choose W nb sm using h
  obtain ⟨δ, δ0, leb⟩ := lebesgue_number_lemma_of_metric cp (c := fun x : C => interior (W x x.2))
    (fun _ => isOpen_interior)
    fun x hx => mem_iUnion.2 ⟨⟨x, sub hx⟩, mem_interior_iff_mem_nhds.2 (nb _ _)⟩
  obtain ⟨d, hd⟩ := Metric.isBounded_iff.1 cp.isBounded
  have it (j : ℕ) : sdj j (dl t) ∈ chains (Small (hull t) fun K =>
      ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ (1 - (n + 1 : ℝ)⁻¹) ^ j * d) (n + 1) := by
    induction j with
    | zero => exact dl_mem ⟨_, le_rfl, convex_convexHull _ _, by simpa using hd,
        fun y m => mem_hull m⟩ hl
    | succ j ih => rw [pow_succ', mul_assoc]; exact mesh ih
  filter_upwards [((tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 - (n + 1 : ℝ)⁻¹)
    (sub_nonneg.2 (inv_le_one_of_one_le₀ (by simp)))
    (sub_lt_self _ (by positivity))).mul_const d).eventually_lt_const (u := δ) (by simpa)]
    with j lt s m
  obtain ⟨⟨K, a, b, dm, hs⟩, l⟩ := it j m
  obtain ⟨x, hx⟩ := List.exists_mem_of_length_eq_add_one l
  obtain ⟨i, hi⟩ := leb x (a (hs x hx))
  exact ⟨⟨K, a.trans sub, b, sm i i.2 K
    (fun y hy => interior_subset (hi ((dm y hy x (hs x hx)).trans_lt lt))) (a.trans sub), hs⟩, l⟩

end Bary

/-! ### Rips filtrations -/

section Rips

variable {G : Type} [Group G]

/-- Cycles of bounded size bound at a larger bounded scale. -/
def RipsFilt (b : Born G) : Prop :=
  ∀ i r : ℕ, ∃ j, ∀ z ∈ chains (b.rips i) r, bd G z = 0 →
    ∃ c ∈ chains (b.rips j) (r + 1), bd G c = z

theorem RipsFilt.barFilt {b : Born G} (h : RipsFilt b) : BarFilt G := by
  refine ⟨b.rips, b.rips_mono, by simp [Born.rips], ?_, ?_, b.cocompact, h⟩
  · intro i l hl k _ x hx y hy
    exact hl x (List.mem_of_mem_eraseIdx hx) y (List.mem_of_mem_eraseIdx hy)
  · intro i g l hl x hx y hy
    obtain ⟨x, hx', rfl⟩ := List.mem_map.1 hx
    obtain ⟨y, hy', rfl⟩ := List.mem_map.1 hy
    simpa [mul_assoc] using hl x hx' y hy'

/-- Some bornology on a countable group. -/
theorem nonempty_born [Countable G] : Nonempty (Born G) := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat G
  have fin : ∀ r, {g | e g ≤ r}.Finite := fun r => (Set.finite_le_nat r).preimage he.injOn
  have bdd : ∀ S : Set G, S.Finite → ∃ r, ∀ g ∈ S, e g ≤ r := fun S hS =>
    (hS.image e).bddAbove.imp fun r hr g hg => hr ⟨g, hg, rfl⟩
  exact ⟨⟨fun r => {g | e g ≤ r}, fun _ _ h _ hg => le_trans hg h, fin, fun g => ⟨e g, le_refl (e g)⟩,
    fun r => (bdd _ ((fin r).image (·⁻¹))).imp fun s h g hg => h _ ⟨g, hg, rfl⟩,
    fun r => (bdd _ (Set.Finite.image2 (· * ·) (fin r) (fin r))).imp
      fun s h g hg k hk => h _ ⟨g, hg, k, hk, rfl⟩⟩⟩

/-- A finite set of group elements has bounded diameter. -/
theorem exists_diam (b : Born G) {S : Set G} (hS : S.Finite) :
    ∃ j, ∀ x ∈ S, ∀ y ∈ S, x⁻¹ * y ∈ b.N j :=
  (b.bdd (Set.Finite.image2 (fun x y => x⁻¹ * y) hS hS)).imp fun _ h x hx y hy =>
    h ⟨x, hx, y, hy, rfl⟩

/-- Uniform bound over a finite family. -/
theorem exists_bound {α : Type*} (R : Finset α) {P : α → ℕ → Prop}
    (mono : ∀ a i j, i ≤ j → P a i → P a j) (h : ∀ a ∈ R, ∃ j, P a j) : ∃ j, ∀ a ∈ R, P a j := by
  classical
  induction R using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a R _ ih =>
    obtain ⟨i, hi⟩ := h a (by simp)
    obtain ⟨j, hj⟩ := ih fun a ha => h a (by simp [ha])
    refine ⟨max i j, fun c hc => ?_⟩
    rcases Finset.mem_insert.1 hc with rfl | hc
    · exact mono _ _ _ (le_max_left _ _) hi
    · exact mono _ _ _ (le_max_right _ _) (hj c hc)

/-- Transfer of `RipsFilt` to a coarse retract. -/
theorem RipsFilt.retract {K : Type} [Group K] {b : Born G} (h : RipsFilt b) (i : K →* G)
    (hi : Function.Injective i) (ρ : G → K) (hρ : ∀ k, ρ (i k) = k)
    (hlip : ∀ r, ∃ s, ∀ g g', g⁻¹ * g' ∈ b.N r → i ((ρ g)⁻¹ * ρ g') ∈ b.N s) :
    RipsFilt (b.comap i hi) := by
  intro r n
  obtain ⟨j, hj⟩ := h r n
  obtain ⟨s, hs⟩ := hlip j
  refine ⟨s, fun z hz h0 => ?_⟩
  obtain ⟨c, hc, e⟩ := hj (mp i z) (ex_mem hz fun l hl e => dl_mem (fun x hx y hy => by
    obtain ⟨x, hx', rfl⟩ := List.mem_map.1 hx
    obtain ⟨y, hy', rfl⟩ := List.mem_map.1 hy
    simpa [Born.comap] using hl x hx' y hy') (by simpa using e)) (by rw [bd_mp, h0, map_zero])
  refine ⟨mp ρ c, ex_mem hc fun l hl e => dl_mem (fun x hx y hy => ?_) (by simpa using e), ?_⟩
  · obtain ⟨x, hx', rfl⟩ := List.mem_map.1 hx
    obtain ⟨y, hy', rfl⟩ := List.mem_map.1 hy
    exact hs x y (hl x hx' y hy')
  · rw [bd_mp, e, mp_mp]; simp [hρ, mp_id]

/-- A group with `RipsFilt` is finitely generated. -/
theorem RipsFilt.fg {b : Born G} (h : RipsFilt b) : Group.FG G := by
  obtain ⟨s, -, o, -⟩ := b.absorb 0
  obtain ⟨j, hj⟩ := h s 1
  refine Group.fg_iff.2 ⟨b.N j, eq_top_iff.2 fun g _ => ?_, b.fin j⟩
  classical
  let H := Subgroup.closure (b.N j)
  let χ : G → ℤ := fun x => if x ∈ H then 1 else 0
  let φ : Ch G →ₗ[ℤ] ℤ := ex fun l => (l.map χ).sum
  have one : ∀ x : G, dl [x] ∈ chains (b.rips s) 1 := fun x =>
    dl_mem (by simpa [Born.rips] using o) rfl
  obtain ⟨c, hc, e⟩ := hj (dl [g] - dl [1]) (sub_mem (one g) (one 1)) (by simp [cob])
  have z0 : φ (bd G c) = 0 := by
    rw [← Submodule.mem_bot ℤ, bd_eq, map_ex]
    refine ex_mem hc fun l hl e => ?_
    obtain ⟨x, y, rfl⟩ : ∃ x y, l = [x, y] := by
      match l, e with | [x, y], _ => exact ⟨x, y, rfl⟩
    have m : x⁻¹ * y ∈ H := Subgroup.subset_closure (hl x (by simp) y (by simp))
    have : x ∈ H ↔ y ∈ H := ⟨fun a => by simpa using mul_mem a m,
      fun a => by simpa using mul_mem a (inv_mem m)⟩
    simp [φ, cob, χ, this]
  rw [e] at z0
  by_contra hg
  have hg' : g ∉ H := hg
  simp [φ, χ, hg'] at z0

end Rips

/-! ### Labelled convex sets -/

/-- An equivariant, locally controlled labelling of a convex set by group elements. -/
structure Labeled (G V : Type) [Group G] [SeminormedAddCommGroup V] [NormedSpace ℝ V] where
  C : Set V
  cv : Convex ℝ C
  act : G → V →ₗ[ℝ] V
  x0 : V
  mem : ∀ g, act g x0 ∈ C
  mul : ∀ g h, act (g * h) x0 = act g (act h x0)
  near : V → G → Prop
  eqv : ∀ γ x g, x ∈ C → (near (act γ x) (γ * g) ↔ near x g)
  cov : ∀ x ∈ C, ∃ g, near x g
  D : Set G
  fin : D.Finite
  loc : ∀ x ∈ C, ∃ W ∈ 𝓝 x, ∀ y ∈ W, y ∈ C → ∀ g h, near x g → near y h → g⁻¹ * h ∈ D

namespace Labeled

variable {G V : Type} [Group G] [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  (L : Labeled G V)

def pt (g : G) : V := L.act g L.x0

def lab (x : V) : G := Classical.epsilon (L.near x)

theorem lab_near {x : V} (hx : x ∈ L.C) : L.near x (L.lab x) := Classical.epsilon_spec (L.cov x hx)

/-- All labels of points of `K`. -/
def labs (K : Set V) : Set G := {g | ∃ x ∈ K, L.near x g}

theorem labs_finite {K : Set V} (hK : IsCompact K) (sub : K ⊆ L.C) : (L.labs K).Finite := by
  have : (L.labs (K ∩ L.C)).Finite := by
    refine hK.induction_on (p := fun K => (L.labs (K ∩ L.C)).Finite) (by simp [labs])
      (fun s t hst ih => ih.subset fun g ⟨x, hx, n⟩ => ⟨x, ⟨hst hx.1, hx.2⟩, n⟩)
      (fun s t i1 i2 => (i1.union i2).subset fun g ⟨x, hx, n⟩ =>
        hx.1.imp (fun h => ⟨x, ⟨h, hx.2⟩, n⟩) fun h => ⟨x, ⟨h, hx.2⟩, n⟩) (fun x hx => ?_)
    obtain ⟨W, hW, H⟩ := L.loc x (sub hx)
    refine ⟨W, mem_nhdsWithin_of_mem_nhds hW, (L.fin.image (L.lab x * ·)).subset ?_⟩
    rintro g ⟨y, hy, n⟩
    exact ⟨_, H y hy.1 hy.2 _ _ (L.lab_near (sub hx)) n, by simp⟩
  rwa [inter_eq_left.2 sub] at this

/-- The carrier of a simplex of group elements. -/
def car (s : List G) : Set G := {g | g ∈ s} ∪ L.labs (hull (s.map L.pt))

theorem pt_mem (s : List G) : ∀ y ∈ s.map L.pt, y ∈ L.C :=
  List.forall_mem_map.2 fun g _ => L.mem g

theorem car_finite (s : List G) : (L.car s).Finite :=
  s.finite_toSet.union (L.labs_finite (hull_compact _) (hull_sub L.cv (L.pt_mem s)))

theorem car_map {γ : G} {s : List G} {g : G} (h : g ∈ L.car (s.map (γ * ·))) : γ⁻¹ * g ∈ L.car s := by
  rcases h with h | ⟨x, hx, n⟩
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 h
    exact .inl (by simpa using hg)
  · have : hull ((s.map (γ * ·)).map L.pt) ⊆ L.act γ '' hull (s.map L.pt) := by
      refine hull_sub ((convex_convexHull _ _).linear_image _) fun y hy => ?_
      simp only [List.map_map, List.mem_map] at hy
      obtain ⟨k, hk, rfl⟩ := hy
      exact ⟨L.pt k, mem_hull (List.mem_map_of_mem hk), (L.mul γ k).symm⟩
    obtain ⟨y, hy, rfl⟩ := this hx
    refine .inr ⟨y, hy, (L.eqv γ y _ (hull_sub L.cv (L.pt_mem s) hy)).1 ?_⟩
    simpa using n

theorem exists_car_bound (b : Born G) (i r : ℕ) :
    ∃ j, ∀ s ∈ b.rips i, s.length = r → ∀ x ∈ L.car s, ∀ y ∈ L.car s, x⁻¹ * y ∈ b.N j := by
  obtain ⟨R, hR⟩ := b.cocompact i r
  obtain ⟨j, hj⟩ := exists_bound R (P := fun s j => ∀ x ∈ L.car s, ∀ y ∈ L.car s, x⁻¹ * y ∈ b.N j)
    (fun _ _ _ h H x hx y hy => b.mono h (H x hx y hy)) fun s _ => exists_diam b (L.car_finite s)
  refine ⟨j, fun s hs e x hx y hy => ?_⟩
  obtain ⟨γ, hγ⟩ := hR s hs e
  have m : ∀ x ∈ L.car s, γ * x ∈ L.car (s.map (γ * ·)) := fun x hx => by
    have := L.car_map (γ := γ⁻¹) (s := s.map (γ * ·)) (g := x) (by simpa [Function.comp_def] using hx)
    simpa using this
  simpa [mul_assoc] using hj _ hγ _ (m x hx) _ (m y hy)

/-- Realization of a simplex of group elements. -/
def real (j : ℕ) (s : List G) : Ch G := mp L.lab (sdj j (dl (s.map L.pt)))

theorem real_nil (j : ℕ) : L.real j [] = dl [] := by simp [real, sdj_nil]

theorem bd_real (j : ℕ) (s : List G) : bd G (L.real j s) = cob (L.real j) s := by
  rw [real, bd_mp, bd_sdj, bd_dl, cob_map, map_cob, map_cob]; rfl

theorem ex_real (j : ℕ) (z : Ch G) : ex (L.real j) z = mp L.lab (sdj j (mp L.pt z)) := by
  exact (ch_ext (mp L.lab ∘ₗ sdj j ∘ₗ mp L.pt) _ (by simp [real]) z).symm

theorem real_mem (j : ℕ) {s t : List G} (h : t ⊆ s) : L.real j t ∈ inK (L.car s) t.length := by
  have sub : hull (s.map L.pt) ⊆ L.C := hull_sub L.cv (L.pt_mem s)
  refine mp_mem (fun y hy => .inr ⟨y, hy, L.lab_near (sub hy)⟩) (sdj_mem (convex_convexHull _ _) j
    (dl_mem (List.forall_mem_map.2 fun g m => mem_hull (List.mem_map_of_mem (h m))) (by simp)))

theorem ripsFilt (L : Labeled G V) (b : Born G) : RipsFilt b := by
  obtain ⟨d, hd⟩ := exists_diam b L.fin
  let S : Set V → Prop := fun K => ∀ x ∈ K, ∀ y ∈ K, (L.lab x)⁻¹ * L.lab y ∈ b.N d
  have hS : ∀ x ∈ L.C, ∃ W ∈ 𝓝 x, ∀ K ⊆ W, K ⊆ L.C → S K := fun x hx => by
    obtain ⟨W, hW, H⟩ := L.loc x hx
    refine ⟨W, hW, fun K kW kC y hy y' hy' => ?_⟩
    simpa [mul_assoc] using hd _ (H y (kW hy) (kC hy) _ _ (L.lab_near hx) (L.lab_near (kC hy))) _
      (H y' (kW hy') (kC hy') _ _ (L.lab_near hx) (L.lab_near (kC hy')))
  intro i r
  obtain ⟨j0, hj0⟩ := L.exists_car_bound b i r
  refine ⟨max j0 d, fun z hz h0 => ?_⟩
  have hw : cone (L.pt 1) (mp L.pt z) ∈ inK L.C (r + 1) :=
    cone_mem (L.mem 1) (mp_mem (fun g _ => L.mem g) (ch_mono hz fun _ _ _ _ => mem_univ _))
  have e := bd_cone (L.pt 1) (z := mp L.pt z) (by rw [bd_mp, h0, map_zero])
  generalize cone (L.pt 1) (mp L.pt z) = w at hw e
  obtain ⟨j, hj⟩ := (w.support.eventually_all.2 fun t m =>
    eventually_small hS (hw m).1 L.cv (hw m).2).exists
  have hj' : sdj j w ∈ chains (Small L.C S) (r + 1) := by
    rw [ch_ext (sdj j) (ex fun t => sdj j (dl t)) (by simp) w]
    exact Submodule.sum_mem _ fun t m => Submodule.smul_mem _ _ (hj t m)
  refine ⟨mp L.lab (sdj j w) + ex (ht (L.real j)) z, add_mem ?_ ?_, ?_⟩
  · exact ex_mem hj' fun t ⟨K, _, _, sm, ht⟩ l => dl_mem (fun x hx y hy => by
      obtain ⟨x, hx', rfl⟩ := List.mem_map.1 hx
      obtain ⟨y, hy', rfl⟩ := List.mem_map.1 hy
      exact b.mono (le_max_right _ _) (sm x (ht x hx') y (ht y hy'))) (by simpa using l)
  · refine ex_mem hz fun s hs l => ?_
    subst l
    exact ch_mono (ht_mem (fun t h => L.real_mem j h) fun y m => .inl m)
      fun t ht x hx y hy => b.mono (le_max_left _ _) (hj0 s hs rfl x (ht x hx) y (ht y hy))
  · rw [map_add, bd_mp, bd_sdj, e, bd_ex_ht (L.real_nil j) (L.bd_real j) h0, ex_real]; abel

theorem barFilt (L : Labeled G V) [Countable G] : BarFilt G := (L.ripsFilt nonempty_born.some).barFilt

end Labeled

end

end AcyclicityTheory.Iso
