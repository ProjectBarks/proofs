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

public import HomologyGrowth.ReductionTheory.Coarse

@[expose] public section

/-!
# Combings from model spaces, and transfer to subgroups
-/

set_option autoImplicit false

namespace ReductionTheory

noncomputable section

variable {Γ : Type} [Group Γ]

/-- A group carrying a coarse combing. -/
def Combed (Γ : Type) [Group Γ] : Prop := ∃ b : Born Γ, Nonempty (Comb b)

theorem Combed.barFilt (h : Combed Γ) : Shared.BarFilt Γ := h.elim fun _ c => c.some.barFilt

/-- A space with a bornology `near`, an orbit map `pt`, and for each `g` a path `cl t g`
from the base point to `pt g`. -/
structure Model (Γ X : Type) [Group Γ] where
  near : ℕ → X → X → Prop
  pt : Γ → X
  cl : ℕ → Γ → X
  mono : ∀ {r s : ℕ} {x y : X}, r ≤ s → near r x y → near s x y
  refl : ∀ x, near 0 x x
  symm : ∀ {r : ℕ} {x y : X}, near r x y → near r y x
  trans : ∀ {r s : ℕ} {x y z : X}, near r x y → near s y z → near (r + s) x z
  inv : ∀ {r : ℕ} (g h k : Γ), near r (pt h) (pt k) → near r (pt (g * h)) (pt (g * k))
  fin : ∀ r, {g | near r (pt 1) (pt g)}.Finite
  exh : ∀ g, ∃ r, near r (pt 1) (pt g)
  base : ∃ r, ∀ g, near r (cl 0 g) (pt 1)
  stop : ∀ g, ∃ t, ∀ t' ≥ t, cl t' g = pt g
  lip : ∀ r, ∃ s, ∀ t g h, near r (pt g) (pt h) → near s (cl t g) (cl t h)
  step : ∃ r, ∀ t g, near r (cl t g) (cl (t + 1) g)
  cob : ∃ r, ∀ t g, ∃ h, near r (cl t g) (pt h)

namespace Model

variable {X : Type} (M : Model Γ X)

def born : Born Γ where
  N r := {g | M.near r (M.pt 1) (M.pt g)}
  mono _ _ h _ hg := M.mono h hg
  fin := M.fin
  exh := M.exh
  inv r := ⟨r, fun g hg => by simpa using M.inv g⁻¹ _ _ (M.symm hg)⟩
  mul r := ⟨r + r, fun g hg h hh => M.trans hg (by simpa using M.inv g _ _ hh)⟩

theorem near_iff {r : ℕ} {g h : Γ} : M.near r (M.pt g) (M.pt h) ↔ g⁻¹ * h ∈ M.born.N r :=
  ⟨fun H => by simpa [born] using M.inv g⁻¹ _ _ H,
    fun H => by simpa using M.inv g _ _ (show M.near r _ _ from H)⟩

include M in
theorem combed : Combed Γ := by
  classical
  obtain ⟨r0, h0⟩ := M.base
  obtain ⟨r1, h1⟩ := M.step
  obtain ⟨r2, h2⟩ := M.cob
  choose p hp using h2
  let ψ : ℕ → Γ → Γ := fun t g => if t = 0 then 1 else if M.cl t g = M.pt g then g else p t g
  have hψ : ∀ t g, M.near (r0 + r2) (M.cl t g) (M.pt (ψ t g)) := by
    intro t g
    simp only [ψ]
    split_ifs with a b
    · subst a; exact M.mono (by omega) (h0 g)
    · rw [b]; exact M.mono (Nat.zero_le _) (M.refl _)
    · exact M.mono (by omega) (hp _ g)
  have two : ∀ {r t u g h}, M.near r (M.cl t g) (M.cl u h) →
      (ψ t g)⁻¹ * ψ u h ∈ M.born.N (r0 + r2 + r + (r0 + r2)) :=
    fun b => M.near_iff.1 (M.trans (M.trans (M.symm (hψ _ _)) b) (hψ _ _))
  refine ⟨M.born, ⟨⟨ψ, fun g => by simp [ψ], fun g => ?_, fun r => ?_, ⟨_, fun t g => two (h1 t g)⟩⟩⟩⟩
  · obtain ⟨t, ht⟩ := M.stop g
    exact ⟨t + 1, fun t' h => by simp [ψ, show t' ≠ 0 by omega, ht t' (by omega)]⟩
  · obtain ⟨s, hs⟩ := M.lip r
    exact ⟨_, fun t g h H => two (hs t g h (M.near_iff.2 H))⟩

end Model

/-! ### Transfer -/

/-- A finite set is bounded. -/
theorem Born.bdd (b : Born Γ) {S : Set Γ} (hS : S.Finite) : ∃ r, S ⊆ b.N r := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨0, Set.empty_subset _⟩
  | insert _ _ ih =>
    obtain ⟨r, hr⟩ := ih
    obtain ⟨s, hs⟩ := b.exh ‹_›
    exact ⟨max r s, Set.insert_subset (b.mono (le_max_right _ _) hs)
      (hr.trans (b.mono (le_max_left _ _)))⟩

/-- Pull back a bornology along an injective homomorphism. -/
def Born.comap {K : Type} [Group K] (b : Born Γ) (i : K →* Γ) (hi : Function.Injective i) :
    Born K where
  N r := i ⁻¹' b.N r
  mono _ _ h := Set.preimage_mono (b.mono h)
  fin r := (b.fin r).preimage hi.injOn
  exh k := b.exh (i k)
  inv r := (b.inv r).imp fun _ h k hk => by simpa using h _ hk
  mul r := (b.mul r).imp fun _ h k hk l hl => by simpa using h _ hk _ hl

/-- Combings pass to coarse retracts: `ρ` is a retraction of `i` such that nearby elements
have nearby images. -/
theorem Combed.retract {K : Type} [Group K] (h : Combed Γ) (i : K →* Γ)
    (hi : Function.Injective i) (ρ : Γ → K) (hρ : ∀ k, ρ (i k) = k)
    (hlip : ∀ D : Set Γ, D.Finite → ∃ S : Set Γ, S.Finite ∧
      ∀ g g', g⁻¹ * g' ∈ D → i ((ρ g)⁻¹ * ρ g') ∈ S) : Combed K := by
  obtain ⟨b, ⟨c⟩⟩ := h
  have lip : ∀ s, ∃ u, ∀ g g', g⁻¹ * g' ∈ b.N s → i ((ρ g)⁻¹ * ρ g') ∈ b.N u := fun s => by
    obtain ⟨S, hS, H⟩ := hlip _ (b.fin s)
    obtain ⟨u, hu⟩ := b.bdd hS
    exact ⟨u, fun g g' hg => hu (H g g' hg)⟩
  refine ⟨b.comap i hi, ⟨⟨fun t k => ρ (c.ψ t (i k)), fun k => ?_, fun k => ?_,
    fun r => ?_, ?_⟩⟩⟩
  · simp only [c.start]; simpa using hρ 1
  · obtain ⟨t, ht⟩ := c.stop (i k)
    exact ⟨t, fun t' h' => by simp [ht t' h', hρ]⟩
  · obtain ⟨s, hs⟩ := c.lip r
    obtain ⟨u, hu⟩ := lip s
    exact ⟨u, fun t k l H => hu _ _ (hs t _ _ (by simpa [Born.comap] using H))⟩
  · obtain ⟨s, hs⟩ := c.step
    obtain ⟨u, hu⟩ := lip s
    exact ⟨u, fun t k => hu _ _ (hs t _)⟩

/-- Transfer along a correction `g ↦ g * s g` on the right. -/
theorem Combed.of_corr {K : Type} [Group K] (h : Combed Γ) (i : K →* Γ)
    (hi : Function.Injective i) (s : Γ → Γ) (hs : ∀ g, g * s g ∈ i.range)
    (hs1 : ∀ k, s (i k) = 1)
    (hfin : ∀ D : Set Γ, D.Finite → ∃ S : Set Γ, S.Finite ∧
      ∀ g g', g⁻¹ * g' ∈ D → (s g)⁻¹ * (g⁻¹ * g') * s g' ∈ S) : Combed K := by
  choose ρ hρ using hs
  refine h.retract i hi ρ (fun k => hi (by simp [hρ, hs1])) fun D hD => ?_
  obtain ⟨S, hS, H⟩ := hfin D hD
  exact ⟨S, hS, fun g g' hg => by simpa [hρ, mul_assoc] using H g g' hg⟩

/-- Combings pass to finite index subgroups. -/
theorem Combed.of_finiteIndex {K : Type} [Group K] (h : Combed Γ) (i : K →* Γ)
    (hi : Function.Injective i) [i.range.FiniteIndex] : Combed K := by
  classical
  -- representatives of right cosets `i.range * g`
  let q : Γ → Γ ⧸ i.range := fun g => ((g⁻¹ : Γ) : Γ ⧸ i.range)
  let s : Γ → Γ := fun g => if g ∈ i.range then 1 else (q g).out
  have hq : ∀ g, g * s g ∈ i.range := by
    intro g
    simp only [s]
    split_ifs with hg
    · simpa using hg
    · have := QuotientGroup.eq.1 (QuotientGroup.out_eq' (q g)).symm
      simpa using this
  refine h.of_corr i hi s hq (fun k => by simp [s]) fun D hD => ?_
  let F : Set Γ := insert 1 (Set.range fun c : Γ ⧸ i.range => c.out)
  have hF : F.Finite := (Set.finite_range _).insert _
  have hsF : ∀ g, s g ∈ F := fun g => by
    simp only [s]; split_ifs
    · exact Or.inl rfl
    · exact Or.inr ⟨_, rfl⟩
  exact ⟨_, ((hF.prod hD).prod hF).image fun x => x.1.1⁻¹ * x.1.2 * x.2,
    fun g g' hg => ⟨((s g, _), s g'), ⟨⟨hsF g, hg⟩, hsF g'⟩, rfl⟩⟩

theorem Combed.subgroup (h : Combed Γ) (H : Subgroup Γ) [H.FiniteIndex] : Combed H :=
  have : H.subtype.range.FiniteIndex := by rwa [Subgroup.range_subtype]
  h.of_finiteIndex H.subtype H.subtype_injective

/-- A combed group is finitely generated. -/
theorem Combed.fg (h : Combed Γ) : Group.FG Γ := by
  obtain ⟨b, ⟨c⟩⟩ := h
  obtain ⟨s, hs⟩ := c.step
  refine Group.fg_iff.2 ⟨b.N s, eq_top_iff.2 fun g _ => ?_, b.fin s⟩
  have : ∀ t, c.ψ t g ∈ Subgroup.closure (b.N s) := by
    intro t
    induction t with
    | zero => rw [c.start]; exact one_mem _
    | succ t ih => simpa using mul_mem ih (Subgroup.subset_closure (hs t g))
  obtain ⟨t, ht⟩ := c.stop g
  exact ht t le_rfl ▸ this t

/-- In a finitely generated group, the preimage of a subgroup of an abelian group has finite
index once every element has a positive power in it. -/
theorem finiteIndex_comap_of_pow {A : Type} [CommGroup A] [Group.FG Γ] (χ : Γ →* A)
    (B : Subgroup A) (hB : ∀ g, ∃ n ≠ 0, χ g ^ n ∈ B) : (B.comap χ).FiniteIndex := by
  have : Group.FG χ.range := Group.fg_of_surjective χ.rangeRestrict_surjective
  have : Finite (χ.range ⧸ B.subgroupOf χ.range) := by
    refine CommGroup.finite_of_fg_isMulTorsion _ fun x => ?_
    induction x using QuotientGroup.induction_on with | H x => ?_
    obtain ⟨_, g, rfl⟩ := x
    obtain ⟨n, hn, hg⟩ := hB g
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨n, Nat.pos_of_ne_zero hn, ?_⟩
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact hg
  have := Subgroup.finiteIndex_of_finite_quotient (H := B.subgroupOf χ.range)
  exact (inferInstance : ((B.subgroupOf χ.range).comap χ.rangeRestrict).FiniteIndex)

/-- The kernel of a homomorphism to an abelian group inherits a combing when a central
subgroup `C` meets the kernel in a finite group and its image is cotorsion. -/
theorem Combed.ker {A : Type} [CommGroup A] (h : Combed Γ) (χ : Γ →* A) (C : Subgroup Γ)
    (hC : ∀ c ∈ C, ∀ g, c * g = g * c) (hfin : {c | c ∈ C ∧ χ c = 1}.Finite)
    (hpow : ∀ g, ∃ n ≠ 0, χ g ^ n ∈ C.map χ) : Combed χ.ker := by
  classical
  have := h.fg
  have := finiteIndex_comap_of_pow χ (C.map χ) hpow
  set H := (C.map χ).comap χ
  have hH : Combed H := h.subgroup H
  let i : χ.ker →* H := Subgroup.inclusion fun k hk => by
    change χ k ∈ C.map χ; rw [MonoidHom.mem_ker.1 hk]; exact one_mem _
  -- a central correction depending only on `χ g`
  have hex : ∀ a : A, ∃ c : Γ, c ∈ C ∧ (a ∈ C.map χ → χ c = a⁻¹) ∧ (a = 1 → c = 1) := by
    intro a
    by_cases ha : a = 1
    · exact ⟨1, one_mem _, by simp [ha], by simp⟩
    by_cases hb : a ∈ C.map χ
    · obtain ⟨c, hc, e⟩ := inv_mem hb
      exact ⟨c, hc, fun _ => e, fun e => absurd e ha⟩
    · exact ⟨1, one_mem _, fun e => absurd e hb, fun e => absurd e ha⟩
  choose s hsC hsχ hs1 using hex
  refine hH.of_corr i (Subgroup.inclusion_injective _)
    (fun g => ⟨s (χ g), ⟨_, hsC _, rfl⟩⟩) (fun g => ⟨⟨g * s (χ g), ?_⟩, rfl⟩)
    (fun k => Subtype.ext (hs1 _ k.2)) fun D hD => ?_
  · change χ (g * s (χ g)) = 1
    rw [map_mul, hsχ _ g.2, mul_inv_cancel]
  · -- corrections for a fixed difference lie in finitely many fibres
    let F : Γ → Set Γ := fun d => {c | c ∈ C ∧ χ c = (χ d)⁻¹}
    have hF : ∀ d, (F d).Finite := fun d => by
      rcases (F d).eq_empty_or_nonempty with e | ⟨c0, hc0, e0⟩
      · rw [e]; exact Set.finite_empty
      · refine (hfin.image (c0 * ·)).subset fun c ⟨hc, e⟩ => ⟨c0⁻¹ * c, ⟨?_, ?_⟩, by simp⟩
        · exact mul_mem (inv_mem hc0) hc
        · rw [map_mul, map_inv, e, e0, inv_mul_cancel]
    refine ⟨Subtype.val ⁻¹' ((fun x : H × Γ => (x.1 : Γ) * x.2) ''
      (D ×ˢ ⋃ d ∈ D, F d)), ?_, fun g g' hg => ?_⟩
    · exact ((hD.prod (hD.biUnion fun d _ => hF d)).image _).preimage
        Subtype.val_injective.injOn
    · refine ⟨(g⁻¹ * g', (s (χ g))⁻¹ * s (χ g')), ⟨hg, Set.mem_biUnion hg ⟨?_, ?_⟩⟩, ?_⟩
      · exact mul_mem (inv_mem (hsC _)) (hsC _)
      · rw [map_mul, map_inv, hsχ _ g.2, hsχ _ g'.2]; simp [mul_comm]
      · simp only [Subgroup.coe_mul, Subgroup.coe_inv]
        rw [hC _ (inv_mem (hsC (χ g))) ((g : Γ)⁻¹ * g'), mul_assoc _ _ (s (χ g')),
          hC _ (inv_mem (hsC (χ g))) (s (χ g'))]

end

end ReductionTheory
