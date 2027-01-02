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

public import SuperApproximation.Expansion.CongruenceTower

/-!
# The expansion machine for families of kernels

Translation between the definitions of `SuperApproximation.Shared.Definitions` and the abstract tower of
`SuperApproximation.Expansion.Tower`.
-/

@[expose] public section

set_option linter.all false

namespace Expansion

open SuperApproximation Finset Module
open Shared (walk wordProd ball cardAt sizeAt OnLevel atLevel fiberSum Mult)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

theorem walk_eq_walkMass {G : Type*} [Group G] (Ω : Finset G) (n : ℕ) (P : G → Prop) :
    walk Ω n P = walkMass Ω n {g | P g} := by
  classical
  unfold walk walkMass
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 3

variable {q₀ q r d : ℕ} {Ω : Finset (GL (Fin d) ℚ)}

/-- The walk on `Γ` is the walk on the ambient group. -/
theorem walkMass_gens (n : ℕ) (P : GL (Fin d) ℚ → Prop) :
    walkMass (gens Ω) n {g | P g} = walk Ω n P := by
  rw [walk_eq_walkMass]
  unfold walkMass
  rw [card_gens]
  let e : gens Ω ≃ Ω :=
    ⟨fun s => ⟨s.1.1, mem_gens.1 s.2⟩,
      fun s => ⟨⟨s.1, Subgroup.subset_closure s.2⟩, mem_gens.2 s.2⟩, fun _ => rfl, fun _ => rfl⟩
  congr 2
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.piCongrRight fun _ => e) fun v => ?_)
  change P (wprod v : gen Ω) ↔ P (wprod (Ω := Ω) fun i => e (v i))
  have : ((wprod v : gen Ω) : GL (Fin d) ℚ) = wprod (Ω := Ω) fun i => e (v i) := by
    unfold wprod
    rw [show ∀ l : List (gen Ω), ((l.prod : gen Ω) : GL (Fin d) ℚ) = (l.map (gen Ω).subtype).prod
      from fun l => map_list_prod (gen Ω).subtype l, List.map_ofFn]
    rfl
  rw [this]

/-! ### Towers given by normal subgroups -/

/-- The quotient by a normal subgroup of finite index. -/
def quotBy {Γ : Type} [Group Γ] (K : Subgroup Γ) [K.Normal] [K.FiniteIndex] : FQuot Γ :=
  { G := Γ ⧸ K
    fin := Fintype.ofFinite _
    dec := Classical.decEq _
    π := QuotientGroup.mk' K
    surj := QuotientGroup.mk'_surjective K }

/-- The tower of quotients by a family of normal subgroups. -/
def kerTower {Γ : Type} [Group Γ] (F : Set ℕ) (hpos : ∀ q ∈ F, 0 < q)
    (hcl : ∀ q ∈ F, ∀ r, r ∣ q → r ∈ F) (K : ℕ → Subgroup Γ) [∀ q, (K q).Normal]
    [∀ q, (K q).FiniteIndex] (hK : ∀ q ∈ F, ∀ r, r ∣ q → K q ≤ K r) : Tower Γ where
  mods := F
  pos := hpos
  dvd_mem := hcl
  quot q := quotBy (K q)
  ker_le q hq r hr := by
    change (QuotientGroup.mk' (K q)).ker ≤ (QuotientGroup.mk' (K r)).ker
    rw [QuotientGroup.ker_mk', QuotientGroup.ker_mk']
    exact hK q hq r hr

section Ker

variable {Γ : Type} [Group Γ] {K K' : Subgroup Γ} [K.Normal] [K'.Normal] [K.FiniteIndex]
  [K'.FiniteIndex]

theorem mk_mem_map (h : K ≤ K') (g : Γ) :
    QuotientGroup.mk' K g ∈ K'.map (QuotientGroup.mk' K) ↔ g ∈ K' := by
  rw [← Subgroup.mem_comap, QuotientGroup.comap_map_mk', sup_eq_right.2 h]

end Ker

/-! ### Congruence kernels -/

variable (hΩ : ∀ g ∈ Ω, InGL q₀ g)

/-- `Γ[q]`, or all of `Γ` when `q` is not an admissible modulus. -/
def cker (q : ℕ) : Subgroup (gen Ω) :=
  if h : 0 < q ∧ q.Coprime q₀ then (redHom (gen_le hΩ) h.2).ker else ⊤

theorem cker_eq (h : 0 < q ∧ q.Coprime q₀) : cker hΩ q = (redHom (gen_le hΩ) h.2).ker :=
  dite_eq_left h

instance (q : ℕ) : (cker hΩ q).Normal := by
  unfold cker; split_ifs <;> infer_instance

instance (q : ℕ) : (cker hΩ q).FiniteIndex := by
  unfold cker
  split_ifs with h
  · have : NeZero q := ⟨h.1.ne'⟩
    infer_instance
  · infer_instance

variable {hΩ}

theorem mem_cker (h : 0 < q ∧ q.Coprime q₀) (g : gen Ω) :
    g ∈ cker hΩ q ↔ red q (g : GL (Fin d) ℚ) = 1 := by
  rw [cker_eq hΩ h]; exact redHom_eq_one_iff _ _ g

theorem red_eq_iff (h : 0 < q ∧ q.Coprime q₀) (g g' : gen Ω) :
    red q (g : GL (Fin d) ℚ) = red q (g' : GL (Fin d) ℚ) ↔ g * g'⁻¹ ∈ cker hΩ q := by
  rw [cker_eq hΩ h, MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one, Units.ext_iff]
  rfl

theorem cker_le (h : 0 < q ∧ q.Coprime q₀) (hr : r ∣ q) : cker hΩ q ≤ cker hΩ r := fun g hg =>
  (mem_cker ⟨Nat.pos_of_dvd_of_pos hr h.1, Nat.Coprime.coprime_dvd_left hr h.2⟩ g).2
    (red_eq_one_of_dvd h.2 hr (gen_le hΩ g.2) ((mem_cker h g).1 hg))

/-- The quotient `Γ ⧸ Γ[q]`. -/
abbrev KQ (hΩ : ∀ g ∈ Ω, InGL q₀ g) (q : ℕ) : Type := gen Ω ⧸ cker hΩ q

instance (q : ℕ) : Fintype (KQ hΩ q) := (quotBy (cker hΩ q)).fin
instance (q : ℕ) : DecidableEq (KQ hΩ q) := (quotBy (cker hΩ q)).dec

/-- The projection `Γ → Γ ⧸ Γ[q]`. -/
abbrev kproj (hΩ : ∀ g ∈ Ω, InGL q₀ g) (q : ℕ) : gen Ω →* KQ hΩ q := QuotientGroup.mk' _

/-- The matrix of a point of `Γ ⧸ Γ[q]`. -/
def kmat (x : KQ hΩ q) : Matrix (Fin d) (Fin d) (ZMod q) :=
  red q ((Function.surjInv (QuotientGroup.mk'_surjective (cker hΩ q)) x : gen Ω) :
    GL (Fin d) ℚ)

theorem kproj_eq_iff (h : 0 < q ∧ q.Coprime q₀) (g g' : gen Ω) :
    kproj hΩ q g = kproj hΩ q g' ↔ red q (g : GL (Fin d) ℚ) = red q (g' : GL (Fin d) ℚ) := by
  rw [red_eq_iff h, ← mul_inv_eq_one, ← map_inv, ← map_mul]
  exact QuotientGroup.eq_one_iff _

theorem kmat_kproj (h : 0 < q ∧ q.Coprime q₀) (g : gen Ω) :
    kmat (kproj hΩ q g) = red q (g : GL (Fin d) ℚ) :=
  (kproj_eq_iff h _ _).1 (Function.surjInv_eq _ _)

theorem kmat_injective (h : 0 < q ∧ q.Coprime q₀) : Function.Injective (kmat (hΩ := hΩ) (q := q)) := by
  intro x y e
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ x
  obtain ⟨g', rfl⟩ := QuotientGroup.mk'_surjective _ y
  rw [kmat_kproj h, kmat_kproj h] at e
  exact (kproj_eq_iff h _ _).2 e

theorem kmat_image (h : 0 < q ∧ q.Coprime q₀) (A : Set (gen Ω)) :
    kmat '' (kproj hΩ q '' A) = red q '' (Subtype.val '' A) := by
  rw [Set.image_image, Set.image_image]
  exact Set.image_congr fun g _ => kmat_kproj h g

theorem card_KQ (h : 0 < q ∧ q.Coprime q₀) : (Fintype.card (KQ hΩ q) : ℝ) = sizeAt Ω q := by
  unfold sizeAt
  rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ,
    ← Set.ncard_image_of_injective _ (kmat_injective h)]
  have := kmat_image (hΩ := hΩ) h Set.univ
  rw [Set.image_univ_of_surjective (QuotientGroup.mk'_surjective _)] at this
  rw [this]
  simp [vertices]

theorem image_ball (A : Set (gen Ω)) (C : ℕ) :
    Subtype.val '' Calculus.wordBall A C = ball (Subtype.val '' A) C := by
  ext x
  constructor
  · rintro ⟨_, ⟨l, hl, hmem, rfl⟩, rfl⟩
    refine ⟨l.map (gen Ω).subtype, by simpa using hl, fun b hb => ?_,
      (map_list_prod (gen Ω).subtype l).symm⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
    exact (hmem a ha).imp (fun h => ⟨a, h, rfl⟩) fun h => ⟨a⁻¹, h, rfl⟩
  · rintro ⟨l, hl, hmem, rfl⟩
    have hΓ : ∀ a ∈ l, a ∈ gen Ω := fun a ha => by
      rcases hmem a ha with ⟨b, -, rfl⟩ | ⟨b, -, hb⟩
      · exact b.2
      · rw [← inv_inv a, ← hb]; exact (gen Ω).inv_mem b.2
    let l' : List (gen Ω) := l.pmap Subtype.mk hΓ
    have hl' : l'.map (gen Ω).subtype = l := by simp [l', List.map_pmap]
    refine ⟨l'.prod, ⟨l', by simpa [l'] using hl, fun a ha => ?_, rfl⟩, ?_⟩
    · have := hmem a (hl' ▸ List.mem_map_of_mem ha)
      exact this.imp Subtype.val_injective.mem_set_image.1 fun ⟨b, hb, e⟩ =>
        (Subtype.ext e : b = a⁻¹) ▸ hb
    · change (gen Ω).subtype l'.prod = _
      rw [map_list_prod, hl']

theorem atLevel_kproj (h : 0 < q ∧ q.Coprime q₀) (f : KQ hΩ q → ℝ) (g : gen Ω) :
    atLevel q (fun g' => f (kproj hΩ q g')) (red q (g : GL (Fin d) ℚ)) = f (kproj hΩ q g) := by
  have := Classical.epsilon_spec (p := fun g' : gen Ω =>
    red q (g' : GL (Fin d) ℚ) = red q (g : GL (Fin d) ℚ)) ⟨g, rfl⟩
  exact congrArg f ((kproj_eq_iff h _ _).2 this)

/-- New functions pull back to new functions. -/
theorem isNew_pullback (h : 0 < q ∧ q.Coprime q₀) (f : KQ hΩ q → ℝ)
    (hf : ∀ r, r ∣ q → r ≠ q → CosetNull ((cker hΩ r).map (kproj hΩ q)) f) :
    Shared.IsNew q fun g => f (kproj hΩ q g) := by
  refine ⟨fun g g' e => congrArg f ((kproj_eq_iff h _ _).2 e), fun r hr g => ?_⟩
  obtain ⟨hrd, hrlt⟩ := Nat.mem_properDivisors.1 hr
  have hr' : 0 < r ∧ r.Coprime q₀ :=
    ⟨Nat.pos_of_dvd_of_pos hrd h.1, Nat.Coprime.coprime_dvd_left hrd h.2⟩
  have hmem := mk_mem_map (cker_le (hΩ := hΩ) h hrd)
  rw [← hf r hrd hrlt.ne (kproj hΩ q g)]
  unfold fiberSum
  have himg : red q '' {x : GL (Fin d) ℚ | x ∈ gen Ω ∧ red r x = red r (g : GL (Fin d) ℚ)} =
      (fun s => kmat (s * kproj hΩ q g)) '' (elts ((cker hΩ r).map (kproj hΩ q)) : Set _) := by
    ext x
    constructor
    · rintro ⟨y, ⟨hy, e⟩, rfl⟩
      refine ⟨kproj hΩ q (⟨y, hy⟩ * g⁻¹), mem_elts.2 ((hmem _).2
        ((red_eq_iff hr' ⟨y, hy⟩ g).1 e)), ?_⟩
      simp only [← map_mul, inv_mul_cancel_right, kmat_kproj h]
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨k, rfl⟩ := QuotientGroup.mk'_surjective _ s
      refine ⟨(k * g : gen Ω), ⟨(k * g).2, ?_⟩, ?_⟩
      · rw [red_eq_iff (hΩ := hΩ) hr', mul_inv_cancel_right]
        exact (hmem k).1 (mem_elts.1 hs)
      · simp only [← map_mul, kmat_kproj h]
  rw [himg, finsum_mem_image (g := fun s => kmat (s * kproj hΩ q g))
    ((kmat_injective h).comp (mul_left_injective _)).injOn, finsum_mem_coe_finset]
  refine sum_congr rfl fun s _ => ?_
  obtain ⟨k, rfl⟩ := QuotientGroup.mk'_surjective _ s
  simp only [← map_mul, kmat_kproj h]
  exact atLevel_kproj h f _

/-- The multiplicity bound transports to functions on the quotient. -/
theorem mult_transport {m : ℝ} (H : Mult Ω q m) (E : Submodule ℝ (KQ hΩ q → ℝ)) (hne : E ≠ ⊥)
    (hR : RInv E) (hnew : ∀ f ∈ E, Shared.IsNew q fun g => f (kproj hΩ q g)) :
    m ≤ finrank ℝ E := by
  let L : (KQ hΩ q → ℝ) →ₗ[ℝ] (gen Ω → ℝ) := LinearMap.funLeft ℝ ℝ (kproj hΩ q)
  have hL : Function.Injective L :=
    LinearMap.funLeft_injective_of_surjective _ _ _ (QuotientGroup.mk'_surjective _)
  rw [(Submodule.equivMapOfInjective L hL E).finrank_eq]
  refine H _ ?_ ?_ ?_
  · intro h
    obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have : L f ∈ E.map L := ⟨f, hf, rfl⟩
    rw [h, Submodule.mem_bot] at this
    exact hf0 (hL (this.trans (map_zero L).symm))
  · rintro _ ⟨f, hf, rfl⟩; exact hnew f hf
  · rintro _ ⟨f, hf, rfl⟩ s
    exact ⟨rtr (kproj hΩ q s) f, hR _ f hf, funext fun g => by
      change f (kproj hΩ q g * kproj hΩ q s) = f (kproj hΩ q (g * s)); rw [map_mul]⟩

theorem exists_lift {Γ G H : Type*} [Group Γ] [Group G] [Group H] (π : Γ →* G)
    (hπ : Function.Surjective π) (σ : Γ →* H) (h : π.ker ≤ σ.ker) :
    ∃ φ : G →* H, φ.comp π = σ := by
  let φ : G →* H := π.liftOfSurjective hπ ⟨σ, h⟩
  have hφ : ∀ g, φ (π g) = σ g := fun g => MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ g
  exact ⟨φ, MonoidHom.ext hφ⟩

/-- A gap on `Γ ⧸ Γ[q]` gives a gap on `π_q(Γ)`. -/
theorem gap_qlaw_of_ker [NeZero q] (hq : q.Coprime q₀) (hne : (gens Ω).Nonempty) {c : ℝ}
    (H : Gap (push (gens Ω) (kproj hΩ q)) c) : Gap (qlaw hΩ hq) c := by
  have h : 0 < q ∧ q.Coprime q₀ := ⟨NeZero.pos q, hq⟩
  have hle : (proj hΩ hq).ker ≤ (kproj hΩ q).ker := fun g hg => by
    rw [QuotientGroup.ker_mk', cker_eq hΩ h]
    exact congrArg Subtype.val hg
  obtain ⟨φ, hφ⟩ := exists_lift (proj hΩ hq) (proj_surjective hΩ hq) (kproj hΩ q) hle
  have hsurj : Function.Surjective φ := fun y => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ y
    exact ⟨proj hΩ hq g, DFunLike.congr_fun hφ g⟩
  have hker : ∀ s ∈ φ.ker, s = 1 := fun s hs => by
    obtain ⟨g, rfl⟩ := proj_surjective hΩ hq s
    have : g ∈ (kproj hΩ q).ker := (DFunLike.congr_fun hφ g).symm.trans hs
    rw [QuotientGroup.ker_mk', cker_eq hΩ h] at this
    exact Subtype.ext this
  intro f hf
  have := bound_of_quot hne (proj hΩ hq) φ hsurj (by rw [hφ]; exact H) f
    (avg_haar_of_inv fun s hs x => by rw [hker s hs, one_mul]) hf
  rwa [qlaw, (isProb_push hne _).sum_eq]

theorem expandsOn_of_empty (F : Set ℕ) :
    Shared.ExpandsOn (∅ : Finset (GL (Fin d) ℚ)) F := by
  refine ⟨1, one_pos, fun q hq A _ hA hc => ?_⟩
  have h1 : (vertices (∅ : Finset (GL (Fin d) ℚ)) q).ncard = 1 := by
    rw [vertices, Set.ncard_eq_one]
    exact ⟨red q 1, by simp [gen]⟩
  have := hA.card_pos
  omega

/-- Growth and multiplicity give expansion. -/
theorem machine : Shared.MachineC := by
  intro q₀ d Ω F ⟨_, hΩ, hs⟩ hF hcl hgrow ⟨κ, hκ, N₁, hmult⟩
  rcases Ω.eq_empty_or_nonempty with rfl | hne
  · exact expandsOn_of_empty F
  have hne' : (gens Ω).Nonempty := card_pos.1 (card_gens (Ω := Ω) ▸ hne.card_pos)
  let T := kerTower F (fun q h => (hF h).1) hcl (cker hΩ) fun q h r hr => cker_le (hF h) hr
  have hG : T.Growth (gens Ω) := by
    intro τ hτ
    obtain ⟨ε, hε, C, N₀, H⟩ := hgrow τ hτ
    refine ⟨ε, hε, C, N₀, fun q h hN A n hA hn hmass => ?_⟩
    have hmem : ∀ a : gen Ω, (a : GL (Fin d) ℚ) ∈ A.image Subtype.val ↔ a ∈ A := fun a =>
      Subtype.val_injective.mem_finset_image
    have := H q h hN n hn (A.image Subtype.val) (fun a ha => by
      obtain ⟨b, hb, rfl⟩ := mem_image.1 ha
      exact ⟨b.2, (hmem b⁻¹).2 (hA b hb)⟩) (by
      rw [← walkMass_gens]
      rwa [walkMass_congr _ _ fun a _ => hmem a])
    change _ * (Fintype.card (KQ hΩ q) : ℝ) ≤
      ((kproj hΩ q '' Calculus.wordBall (A : Set (gen Ω)) C).ncard : ℝ)
    rw [card_KQ (hF h), ← Set.ncard_image_of_injective _ (kmat_injective (hF h)),
      kmat_image (hF h), image_ball, ← coe_image]
    exact this
  have hM : T.MultBound (κ * κ) := by
    refine ⟨N₁, fun q h hN E hne hR hE => ?_⟩
    obtain ⟨h1, h2⟩ := hmult q h hN
    have hq0 : (0 : ℝ) < q := Nat.cast_pos.2 (hF h).1
    refine le_trans ?_ (mult_transport (hΩ := hΩ) h2 E hne hR fun f hf =>
      isNew_pullback (hF h) f fun r hr hrq => by
        have := (hE f hf).2 r hr hrq
        change CosetNull ((kproj hΩ r).ker.map (kproj hΩ q)) f at this
        rwa [QuotientGroup.ker_mk'] at this)
    rw [Real.rpow_mul hq0.le]
    exact Real.rpow_le_rpow (by positivity) h1 hκ.le
  have hcard : ∀ q ∈ T.mods, Fintype.card (T.quot q).G ≤ q ^ (d * d) := fun q h => by
    have : NeZero q := ⟨(hF h).1.ne'⟩
    have := Fintype.card_le_of_injective (fun (x : KQ hΩ q) (i j : Fin d) => kmat x i j)
      (kmat_injective (hF h))
    change Fintype.card (KQ hΩ q) ≤ _
    simpa [pow_mul] using this
  obtain ⟨c, hc, H⟩ := Tower.gap_of_growth hne' (inv_mem_gens hs) closure_gens
    (mul_pos hκ hκ) hM _ hcard hG
  refine ⟨c / 2, by positivity, fun q h => ?_⟩
  have : NeZero q := ⟨(hF h).1.ne'⟩
  exact (cayleyExpands_iff hΩ (hF h).2 _).1
    (expands_of_gap_push hne' _ hc.le (gap_qlaw_of_ker (hF h).2 hne' (H q h)))

end

end Expansion
