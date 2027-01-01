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

public import Mathlib

/-!
# Displacement ranks and the commutator bound

Abstract form of Lemma 20(d). `disp ρ Y g` is the image `(g - 1) Y`. If a subgroup `N` is
generated, modulo elements acting trivially on `Y`, by at most `M` commutators `[s, z]`,
and `Y` is spanned modulo `(N - 1) Y` by `A` vectors, then
`dim Y ≤ 2 M rank((s - 1)|Y) + A`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace AbelianLayer

open Module Submodule Finset

variable {F V G : Type*} [Field F] [AddCommGroup V] [Module F V] [Group G]

theorem rep_mul (ρ : Representation F G V) (g h : G) (x : V) : ρ (g * h) x = ρ g (ρ h x) := by
  rw [map_mul]; rfl

theorem rep_inj (ρ : Representation F G V) (g : G) : Function.Injective (ρ g) :=
  Function.LeftInverse.injective (ρ.inv_self_apply g)

/-- The commutator `s z s⁻¹ z⁻¹`. -/
def comm (s z : G) : G := s * z * s⁻¹ * z⁻¹

/-- The stabilizer of a vector. -/
def stab (ρ : Representation F G V) (x : V) : Subgroup G where
  carrier := {g | ρ g x = x}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    change ρ (g * h) x = x
    rw [rep_mul, show ρ h x = x from hh]; exact hg
  inv_mem' {g} hg := by
    change ρ g⁻¹ x = x
    conv_lhs => rw [← show ρ g x = x from hg]
    exact ρ.inv_self_apply g x

theorem mem_stab {ρ : Representation F G V} {x : V} {g : G} : g ∈ stab ρ x ↔ ρ g x = x := Iff.rfl

/-- The vectors fixed by `g`. -/
def fixedBy (ρ : Representation F G V) (g : G) : Submodule F V := LinearMap.ker (ρ g - 1)

theorem mem_fixedBy {ρ : Representation F G V} {g : G} {x : V} : x ∈ fixedBy ρ g ↔ ρ g x = x := by
  simp [fixedBy, sub_eq_zero]

/-- The span of `{g w : g ∈ S}`. -/
def spanOf (ρ : Representation F G V) (S : Set G) (w : V) : Submodule F V :=
  span F ((fun g => ρ g w) '' S)

variable {ρ : Representation F G V}

theorem mem_spanOf {S : Set G} {w : V} {g : G} (hg : g ∈ S) : ρ g w ∈ spanOf ρ S w :=
  subset_span ⟨g, hg, rfl⟩

theorem spanOf_le {S : Set G} {w : V} {Z : Submodule F V} (h : ∀ g ∈ S, ρ g w ∈ Z) :
    spanOf ρ S w ≤ Z :=
  span_le.2 (by rintro _ ⟨g, hg, rfl⟩; exact h g hg)

theorem spanOf_mono {S T : Set G} {w : V} (h : S ⊆ T) : spanOf ρ S w ≤ spanOf ρ T w :=
  span_mono (Set.image_mono h)

theorem map_spanOf_le {S : Set G} {w : V} {g : G} {Z : Submodule F V}
    (h : ∀ k ∈ S, ρ (g * k) w ∈ Z) : (spanOf ρ S w).map (ρ g) ≤ Z :=
  map_le_iff_le_comap.2 (spanOf_le fun k hk => by rw [mem_comap, ← rep_mul]; exact h k hk)

/-- `Y` is stable under `K`. -/
def Stable (ρ : Representation F G V) (K : Subgroup G) (Y : Submodule F V) : Prop :=
  ∀ g ∈ K, ∀ x ∈ Y, ρ g x ∈ Y

theorem stable_spanOf {K : Subgroup G} {S : Set G} {w : V} (h : ∀ g ∈ K, ∀ k ∈ S, g * k ∈ S) :
    Stable ρ K (spanOf ρ S w) :=
  fun g hg x hx => map_spanOf_le (fun k hk => mem_spanOf (h g hg k hk)) ⟨x, hx, rfl⟩

theorem finrank_spanOf_le {S : Set G} {w : V} (T : Finset V) (h : ∀ g ∈ S, ρ g w ∈ T) :
    FiniteDimensional F (spanOf ρ S w) ∧ finrank F (spanOf ρ S w) ≤ T.card := by
  have hle : spanOf ρ S w ≤ span F (T : Set V) := spanOf_le fun g hg => subset_span (h g hg)
  exact ⟨Submodule.finiteDimensional_of_le hle,
    (Submodule.finrank_mono hle).trans (finrank_span_finset_le_card T)⟩

theorem finrank_sup_le {ι : Type*} (s : Finset ι) (Z : ι → Submodule F V)
    [∀ i, FiniteDimensional F (Z i)] :
    FiniteDimensional F ↥(s.sup Z) ∧ finrank F ↥(s.sup Z) ≤ ∑ i ∈ s, finrank F (Z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty]; exact ⟨inferInstance, by simp⟩
  | insert a s ha ih =>
    obtain ⟨_, ih⟩ := ih
    rw [Finset.sup_insert, sum_insert ha]
    exact ⟨inferInstance, (finrank_add_le_finrank_add_finrank _ _).trans (by omega)⟩

/-! ## Displacement -/

/-- The image `(g - 1) Y`. -/
abbrev disp (ρ : Representation F G V) (Y : Submodule F V) (g : G) : Submodule F V :=
  Y.map (ρ g - 1)

/-- The rank of `(g - 1)` on `Y`. -/
noncomputable def dispRank (ρ : Representation F G V) (Y : Submodule F V) (g : G) : ℕ :=
  finrank F (disp ρ Y g)

variable {K : Subgroup G} {Y J : Submodule F V}

theorem sub_mem_disp {g : G} {x : V} (hx : x ∈ Y) : ρ g x - x ∈ disp ρ Y g := ⟨x, hx, rfl⟩

theorem disp_le {g : G} (h : ∀ x ∈ Y, ρ g x - x ∈ J) : disp ρ Y g ≤ J := by
  rintro _ ⟨x, hx, rfl⟩; exact h x hx

theorem disp_le_self (hY : Stable ρ K Y) {g : G} (hg : g ∈ K) : disp ρ Y g ≤ Y :=
  disp_le fun x hx => Y.sub_mem (hY g hg x hx) hx

theorem dispRank_mono [FiniteDimensional F J] (h : Y ≤ J) (g : G) :
    dispRank ρ Y g ≤ dispRank ρ J g :=
  Submodule.finrank_mono (map_mono h)

/-- The elements of `K` acting trivially on `Y` modulo `J`. -/
def trivMod (hY : Stable ρ K Y) (J : Submodule F V) : Subgroup G where
  carrier := {g | g ∈ K ∧ ∀ x ∈ Y, ρ g x - x ∈ J}
  one_mem' := ⟨K.one_mem, fun x _ => by simp⟩
  mul_mem' {g h} hg hh := ⟨K.mul_mem hg.1 hh.1, fun x hx => by
    rw [rep_mul, ← sub_add_sub_cancel]
    exact J.add_mem (hg.2 _ (hY h hh.1 x hx)) (hh.2 x hx)⟩
  inv_mem' {g} hg := ⟨K.inv_mem hg.1, fun x hx => by
    have := J.neg_mem (hg.2 _ (hY _ (K.inv_mem hg.1) x hx))
    rwa [ρ.self_inv_apply, neg_sub] at this⟩

theorem mem_trivMod {hY : Stable ρ K Y} {g : G} :
    g ∈ trivMod hY J ↔ g ∈ K ∧ ∀ x ∈ Y, ρ g x - x ∈ J := Iff.rfl

theorem disp_inv_le (hY : Stable ρ K Y) {g : G} (hg : g ∈ K) : disp ρ Y g⁻¹ ≤ disp ρ Y g :=
  disp_le ((trivMod hY (disp ρ Y g)).inv_mem ⟨hg, fun _ hx => sub_mem_disp hx⟩).2

theorem dispRank_inv [FiniteDimensional F Y] (hY : Stable ρ K Y) {g : G} (hg : g ∈ K) :
    dispRank ρ Y g⁻¹ = dispRank ρ Y g := by
  refine le_antisymm (Submodule.finrank_mono (disp_inv_le hY hg)) (Submodule.finrank_mono ?_)
  simpa using disp_inv_le hY (K.inv_mem hg)

theorem disp_conj_le (hY : Stable ρ K Y) {k : G} (hk : k ∈ K) (g : G) :
    disp ρ Y (k * g * k⁻¹) ≤ (disp ρ Y g).map (ρ k) :=
  disp_le fun x hx => ⟨_, sub_mem_disp (hY _ (K.inv_mem hk) x hx), by
    rw [map_sub, ρ.self_inv_apply, rep_mul, rep_mul]⟩

theorem dispRank_conj [FiniteDimensional F Y] (hY : Stable ρ K Y) {k : G} (hk : k ∈ K)
    (g : G) : dispRank ρ Y (k * g * k⁻¹) = dispRank ρ Y g := by
  have key : ∀ k ∈ K, ∀ g, dispRank ρ Y (k * g * k⁻¹) ≤ dispRank ρ Y g := fun k hk g =>
    (Submodule.finrank_mono (disp_conj_le hY hk g)).trans (finrank_map_le _ _)
  refine le_antisymm (key k hk g) ?_
  have := key _ (K.inv_mem hk) (k * g * k⁻¹)
  rwa [show k⁻¹ * (k * g * k⁻¹) * k⁻¹⁻¹ = g by group] at this

/-- A commutator `[s, z]` displaces at most twice as much as `s`. -/
theorem dispRank_comm_le [FiniteDimensional F Y] (hY : Stable ρ K Y) {s z : G} (hs : s ∈ K)
    (hz : z ∈ K) : dispRank ρ Y (comm s z) ≤ 2 * dispRank ρ Y s := by
  have h1 : z * s⁻¹ * z⁻¹ ∈ K := K.mul_mem (K.mul_mem hz (K.inv_mem hs)) (K.inv_mem hz)
  have hle : disp ρ Y (comm s z) ≤ disp ρ Y s ⊔ disp ρ Y (z * s⁻¹ * z⁻¹) := by
    have : s * (z * s⁻¹ * z⁻¹) ∈ trivMod hY (disp ρ Y s ⊔ disp ρ Y (z * s⁻¹ * z⁻¹)) :=
      mul_mem ⟨hs, fun _ hx => mem_sup_left (sub_mem_disp hx)⟩
        ⟨h1, fun _ hx => mem_sup_right (sub_mem_disp hx)⟩
    rw [show comm s z = s * (z * s⁻¹ * z⁻¹) by unfold comm; group]
    exact disp_le this.2
  refine (Submodule.finrank_mono hle).trans
    ((finrank_add_le_finrank_add_finrank _ _).trans ?_)
  change dispRank ρ Y s + dispRank ρ Y _ ≤ _
  rw [dispRank_conj hY hz, dispRank_inv hY hs, two_mul]

/-- The span of all `(g - 1) Y` for `g ∈ N`. -/
def aug (ρ : Representation F G V) (Y : Submodule F V) (N : Subgroup G) : Submodule F V :=
  ⨆ g ∈ N, disp ρ Y g

theorem sub_mem_aug {N : Subgroup G} {g : G} (hg : g ∈ N) {x : V} (hx : x ∈ Y) :
    ρ g x - x ∈ aug ρ Y N :=
  (le_iSup₂ (f := fun g _ => disp ρ Y g) g hg : _ ≤ aug ρ Y N) (sub_mem_disp hx)

/-- **The commutator bound.** -/
theorem finrank_le_of_comm [FiniteDimensional F Y] (hY : Stable ρ K Y) {s : G} (hs : s ∈ K)
    (Zs : Finset G) (hZs : ∀ z ∈ Zs, z ∈ K) {N : Subgroup G}
    (hgen : ∀ L : Subgroup G, (∀ g ∈ K, (∀ x ∈ Y, ρ g x = x) → g ∈ L) →
      (∀ z ∈ Zs, comm s z ∈ L) → N ≤ L)
    (A : Finset V) (hA : Y ≤ aug ρ Y N ⊔ span F (A : Set V)) :
    finrank F Y ≤ 2 * Zs.card * dispRank ρ Y s + A.card := by
  obtain ⟨_, hJ⟩ := finrank_sup_le Zs fun z => disp ρ Y (comm s z)
  set J := Zs.sup fun z => disp ρ Y (comm s z)
  have hN : N ≤ trivMod hY J := hgen _ (fun g hg h => ⟨hg, fun x hx => by simp [h x hx]⟩)
    fun z hz => ⟨K.mul_mem (K.mul_mem (K.mul_mem hs (hZs z hz)) (K.inv_mem hs))
      (K.inv_mem (hZs z hz)), fun x hx =>
        (Finset.le_sup (f := fun z => disp ρ Y (comm s z)) hz : _ ≤ J) (sub_mem_disp hx)⟩
  have haug : aug ρ Y N ≤ J := iSup₂_le fun g hg => disp_le (hN hg).2
  have h1 : finrank F J ≤ 2 * Zs.card * dispRank ρ Y s := by
    refine hJ.trans ?_
    calc ∑ z ∈ Zs, finrank F (disp ρ Y (comm s z)) ≤ ∑ _z ∈ Zs, 2 * dispRank ρ Y s :=
          sum_le_sum fun z hz => dispRank_comm_le hY hs (hZs z hz)
      _ = _ := by rw [sum_const, smul_eq_mul]; ring
  have h2 := (Submodule.finrank_mono (hA.trans (sup_le_sup_right haug _))).trans
    (finrank_add_le_finrank_add_finrank _ _)
  have h3 := finrank_span_finset_le_card (R := F) A
  change finrank F (span F (A : Set V)) ≤ _ at h3
  omega

/-- `k` vectors of `Y` with linearly independent displacements. -/
theorem exists_indep_disp {g : G} {k : ℕ} (hk : k ≤ dispRank ρ Y g) :
    ∃ y : Fin k → V, (∀ i, y i ∈ Y) ∧ LinearIndependent F fun i => ρ g (y i) - y i := by
  obtain ⟨w, hw⟩ := exists_linearIndependent_of_le_finrank hk
  choose y hy hyw using fun i => mem_map.1 (w i).2
  refine ⟨y, hy, ?_⟩
  have : (fun i => ρ g (y i) - y i) = fun i => (w i : V) := funext hyw
  rw [this]
  exact hw.map' (disp ρ Y g).subtype (ker_subtype _)

end AbelianLayer
