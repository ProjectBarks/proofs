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

public import ThinPart.LieArith.OrderLat
public import ThinPart.LieArith.SumBr
public import ThinPart.LieArith.FullLat
public import ThinPart.LieArith.IsoIndex

@[expose] public section

set_option linter.all false

/-!
# The image of a congruence subgroup has finite index in every discrete overgroup
-/

set_option autoImplicit false
set_option linter.all false

namespace LieArith

open Module Finset Matrix ThinPart NumberField Filter Topology
open NormedSpace (exp)

noncomputable section

variable {k : Type} [Field k] [NumberField k] {D n n' m : ℕ} {ck : Bracket D k}
  {c : Bracket n ℝ} {c' : Bracket n' ℝ} {φ : Vec D k →+ Vec n ℝ} {ψ : Vec D k →+ Vec n' ℝ}

/-- The full realization. -/
def fullMap (φ : Vec D k →+ Vec n ℝ) (ψ : Vec D k →+ Vec n' ℝ) : Vec D k →+ Vec (n + n') ℝ :=
  (spl n n').symm.toLinearMap.toAddMonoidHom.comp (φ.prod ψ)

theorem spl_fullMap (x : Vec D k) : spl n n' (fullMap φ ψ x) = (φ x, ψ x) :=
  (spl n n').apply_symm_apply _

theorem proj_fullMap (hc : IsAbsSimple ck) (h1 : ∀ x y, φ (br ck x y) = br c (φ x) (φ y))
    (h2 : ∀ x y, ψ (br ck x y) = br c' (ψ x) (ψ y))
    (h3 : Submodule.span ℝ (Set.range fun x => (φ x, ψ x)) = ⊤) :
    Proj ck (sumBr c c') (fullMap φ ψ) := by
  refine ⟨hc, fun x y => (spl n n').injective (by simp only [spl_fullMap, spl_br, h1, h2]), ?_⟩
  have := congrArg (Submodule.map (spl n n').symm.toLinearMap) h3
  rwa [Submodule.map_span, Submodule.map_top, LinearEquiv.range, ← Set.range_comp] at this

/-- The first block of a matrix. -/
def blk1 (X : Mat (n + n') ℝ) : Mat n ℝ :=
  LinearMap.toMatrix' (fstB n n' ∘ₗ toLin' X ∘ₗ (spl n n').symm.toLinearMap ∘ₗ
    LinearMap.inl ℝ (Vec n ℝ) (Vec n' ℝ))

theorem Over.blk1_eq {X : Mat (n + n') ℝ} {A : Mat n ℝ} (h : Over X A) : blk1 X = A := by
  apply toLin'.injective
  rw [blk1, toLin'_toMatrix']
  refine LinearMap.ext fun x => ?_
  change fstB n n' (X *ᵥ (spl n n').symm (x, 0)) = A *ᵥ x
  rw [h, fstB_apply, LinearEquiv.apply_symm_apply]

theorem continuous_blk1 : Continuous (blk1 (n := n) (n' := n')) := by
  let f : Mat (n + n') ℝ →ₗ[ℝ] Mat n ℝ :=
    { toFun := blk1
      map_add' := fun X Y => by simp [blk1, LinearMap.comp_add, LinearMap.add_comp]
      map_smul' := fun r X => by simp [blk1, LinearMap.comp_smul, LinearMap.smul_comp] }
  exact f.continuous_of_finiteDimensional

theorem over_one : Over (1 : Mat (n + n') ℝ) (1 : Mat n ℝ) := fun v => by
  rw [one_mulVec, one_mulVec]

/-- The image of a group of rational matrices in the adjoint group. -/
def Proj.imgG (P : Proj ck c φ) (H : Subgroup (Mat D k)ˣ) : Subgroup (AdjointGroup c) :=
  (H.map (Units.map P.real.toMonoidHom)).comap (AdjointGroup c).subtype

theorem Proj.mem_imgG (P : Proj ck c φ) {H : Subgroup (Mat D k)ˣ} {g : AdjointGroup c} :
    g ∈ P.imgG H ↔ ∃ a ∈ H, P.real a = mat g :=
  ⟨fun ⟨a, ha, e⟩ => ⟨a, ha, congrArg Units.val e⟩, fun ⟨a, ha, e⟩ => ⟨a, ha, Units.ext e⟩⟩

section Full

variable (P : Proj ck c φ) (P' : Proj ck c' ψ) (Q : Proj ck (sumBr c c') (fullMap φ ψ))

include P P' Q in
theorem real_full (a : Mat D k) : Q.real a = bdg n n' (P.real a, P'.real a) :=
  Q.real_eq fun x => (spl n n').injective (by
    rw [spl_bdg, spl_fullMap, spl_fullMap, P.real_mulVec, P'.real_mulVec])

include P P' Q in
theorem over_real_full (a : Mat D k) : Over (Q.real a) (P.real a) := by
  rw [real_full P P' Q]; exact over_bdg _ _

/-- `k`-linear automorphisms of the sum lying over the adjoint group. -/
def overG : Subgroup (autGroup (sumBr c c')) where
  carrier := {g | (∀ r, Commute (mat g) (Q.scal r)) ∧ ∃ u : AdjointGroup c, Over (mat g) (mat u)}
  one_mem' := ⟨fun _ => Commute.one_left _, 1, over_one⟩
  mul_mem' := fun ⟨h1, u, hu⟩ ⟨h2, w, hw⟩ => ⟨fun r => (h1 r).mul_left (h2 r), u * w, hu.mul hw⟩
  inv_mem' := fun ⟨h1, u, hu⟩ => ⟨fun r => (h1 r).units_inv_left, u⁻¹, Over.inv hu⟩

/-- The projection. -/
def overπ : overG Q →* AdjointGroup c where
  toFun g := g.2.2.choose
  map_one' := OrbitGeom.mat_injective ((1 : overG Q).2.2.choose_spec.unique over_one)
  map_mul' g h := OrbitGeom.mat_injective
    ((g * h).2.2.choose_spec.unique (g.2.2.choose_spec.mul h.2.2.choose_spec))

theorem over_overπ (g : overG Q) : Over (mat g.1) (mat (overπ Q g)) := g.2.2.choose_spec

theorem continuous_overπ (hc : IsSemisimple c) : Continuous (overπ Q) := by
  rw [(OrbitGeom.isClosedEmbedding_mat hc).isInducing.continuous_iff]
  have : (mat ∘ overπ Q) = fun g : overG Q => blk1 (mat g.1) :=
    funext fun g => (over_overπ Q g).blk1_eq.symm
  rw [this]
  exact continuous_blk1.comp (Units.continuous_val.comp
    (continuous_subtype_val.comp continuous_subtype_val))

include P P' Q in
theorem overπ_surj : Function.Surjective (overπ Q) := fun u => by
  let X : GL (Fin (n + n')) ℝ := Units.map ((bdg n n').toMonoidHom.comp
    ((MonoidHom.id _).prod 1)) (u : GL (Fin n) ℝ)
  have hX : (X : Mat (n + n') ℝ) = bdg n n' (mat u, 1) := rfl
  have ho : Over (X : Mat (n + n') ℝ) (mat u) := over_bdg _ _
  refine ⟨⟨⟨X, preserves_bdg (preserves_of_mem_adjointGroup u.2) preserves_one⟩,
    fun r => ?_, u, ho⟩, OrbitGeom.mat_injective ((over_overπ Q _).unique ho)⟩
  change Commute (X : Mat (n + n') ℝ) _
  rw [hX, Proj.scal_apply, real_full P P' Q]
  refine Commute.map (Prod.ext ?_ ?_) (bdg n n')
  · have := (P.commute_scal u.2 r).eq
    rwa [Proj.scal_apply] at this
  · simp

theorem isOpen_overG (hc : IsSemisimple c) (hc' : IsSemisimple c') :
    IsOpen (overG Q : Set (autGroup (sumBr c c'))) := by
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  have hcont : Continuous fun g : autGroup (sumBr c c') => mat g :=
    Units.continuous_val.comp continuous_subtype_val
  filter_upwards [(hcont.tendsto 1).eventually
    (GapTheory.eventually_exists_mexp (isSemisimple_sumBr hc hc'))] with g hg
  obtain ⟨z, hz⟩ := hg g.2
  refine ⟨fun r => ?_, GapTheory.expG hc (fstB n n' z), ?_⟩
  · rw [hz]; exact (GapTheory.mul_mexp_eq (Q.commute_scal_ad r z).eq).symm
  · rw [hz, GapTheory.mat_expG]
    exact Over.mexp (by rw [ad_sumBr]; exact over_bdg _ _)

/-- Rationality of elements of `overG` preserving a lattice. -/
theorem exists_real_of_overG {L : Submodule (𝓞 k) (Vec D k)}
    (hL : ∀ x, ∃ d : ℕ, 0 < d ∧ (d : k) • x ∈ L) (g : overG Q)
    (hg : g.1 ∈ ordStab _ (imgLat (fullMap φ ψ) L)) : ∃ a, Q.real a = mat g.1 := by
  refine Q.exists_real_eq g.2.1 fun x => ?_
  obtain ⟨d, hd, h⟩ := hL x
  obtain ⟨y, -, hy⟩ := mem_imgLat.1 ((mem_ordStab.1 hg (fullMap φ ψ _)).2 ⟨_, h, rfl⟩)
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  refine ⟨(d : k)⁻¹ • y, smul_right_injective _ hd' ?_⟩
  change (d : ℝ) • _ = (d : ℝ) • _
  rw [← mulVec_smul, ← map_nat_smul, ← map_nat_smul, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 hd.ne'), one_smul, hy]

theorem exists_latStab_of_overG (hn : 0 < n + n') {L : Submodule (𝓞 k) (Vec D k)}
    (hL : ∀ x, ∃ d : ℕ, 0 < d ∧ (d : k) • x ∈ L) (g : overG Q)
    (hg : g.1 ∈ ordStab _ (imgLat (fullMap φ ψ) L)) :
    ∃ a ∈ latStab ck L, Q.real a = mat g.1 := by
  obtain ⟨a, ha⟩ := exists_real_of_overG Q hL g hg
  obtain ⟨b, hb⟩ := exists_real_of_overG Q hL g⁻¹ (inv_mem hg)
  have hb' : Q.real b = ((g.1.1⁻¹ : GL (Fin (n + n')) ℝ) : Mat (n + n') ℝ) := hb
  let u : (Mat D k)ˣ := ⟨a, b, Q.real_injective hn (by rw [map_mul, ha, hb', map_one, Units.mul_inv]),
    Q.real_injective hn (by rw [map_mul, ha, hb', map_one, Units.inv_mul])⟩
  have key : ∀ (a : Mat D k) (g : autGroup (sumBr c c')), Q.real a = mat g →
      g ∈ ordStab _ (imgLat (fullMap φ ψ) L) → ∀ x ∈ L, a *ᵥ x ∈ L := fun a g ha hg x hx => by
    obtain ⟨y, hy, e⟩ := mem_imgLat.1 ((mem_ordStab.1 hg (fullMap φ ψ x)).2 ⟨x, hx, rfl⟩)
    rw [← ha, Q.real_mulVec] at e
    rwa [← Q.injective hn e]
  exact ⟨u, ⟨Q.preserves_of_real hn (ha ▸ g.1.2), key a _ ha hg, key b _ hb (inv_mem hg)⟩, ha⟩

include P P' Q in
/-- **Commensurability.** -/
theorem finiteIndex_imgG_of_full (hn : 0 < n) (hc : IsSemisimple c) (hc' : IsSemisimple c')
    (hdim : n + n' = D * finrank ℚ k) {ρ : Vec D k →ₗ[k] Mat m k} (hρ : IsFaithfulRep ck ρ)
    {N : ℕ} (hN : 0 < N) (Γ : Subgroup (AdjointGroup c)) [DiscreteTopology Γ]
    (hΓ : P.imgG (imgK ρ (congF ρ N)) ≤ Γ) :
    ((P.imgG (imgK ρ (congF ρ N))).subgroupOf Γ).FiniteIndex := by
  classical
  have hn' : 0 < n + n' := by omega
  have := Q.discrete_imgLat hdim (fg_congLat hρ.1)
  have : IsZLattice ℝ (imgLat (fullMap φ ψ) (congLat ρ)) :=
    ⟨Q.span_imgLat exists_nat_smul_mem_congLat⟩
  have hpack := packing_ordStab (isSemisimple_sumBr hc hc') (imgLat (fullMap φ ψ) (congLat ρ))
    (by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact ⟨_, br_mem_congLat hρ hx hy, Q.br_eq x y⟩)
  have hπ : ∀ (g : overG Q) (a : Mat D k), Q.real a = mat g.1 → P.real a = mat (overπ Q g) :=
    fun g a ha => (over_real_full P P' Q a).unique (ha ▸ over_overπ Q g)
  let S : Set (Mat D k)ˣ := {a | a ∈ latStab ck (congLat ρ) ∧
    ∃ g : overG Q, Q.real a = mat g.1}
  obtain ⟨T, hT, hcov⟩ := ((finCov_congK P.simple.2.1 hρ hN).mono
    (fun a (ha : a ∈ S) => ha.1) le_rfl).inside
  choose! t ht using fun a (ha : a ∈ T) => (hT a ha).2
  refine hpack.finiteIndex (overG Q) (isOpen_overG Q hc hc') (overπ Q) (continuous_overπ Q hc) Γ
    (fun g _ => overπ_surj P P' Q g) _ (fun g hg h1 => ?_) (T.image t) fun g hg => ?_
  · obtain ⟨a, -, ha⟩ := exists_latStab_of_overG Q hn' exists_nat_smul_mem_congLat g hg
    have h2 := hπ g a ha
    rw [h1] at h2
    have h3 : (a : Mat D k) = 1 := P.real_injective hn (h2.trans (map_one _).symm)
    rw [h3, map_one] at ha
    exact Subtype.ext (Subtype.ext (Units.ext ha.symm))
  · obtain ⟨a, ha, e⟩ := exists_latStab_of_overG Q hn' exists_nat_smul_mem_congLat g hg
    obtain ⟨s, hs, hsa⟩ := hcov a ⟨ha, g, e⟩
    have h2 : P.real ((s⁻¹ * a : (Mat D k)ˣ) : Mat D k) = mat (overπ Q ((t s)⁻¹ * g)) := by
      refine hπ _ _ ?_
      have h3 : Q.real ((s⁻¹ : (Mat D k)ˣ) : Mat D k) =
          (((t s).1.1⁻¹ : GL (Fin (n + n')) ℝ) : Mat (n + n') ℝ) :=
        (Units.inv_eq_of_mul_eq_one_right (show mat (t s).1 * _ = 1 by rw [← ht s hs, ← map_mul, Units.mul_inv,
          map_one])).symm
      rw [Units.val_mul, map_mul, h3, e]; rfl
    have hmem : overπ Q ((t s)⁻¹ * g) ∈ P.imgG (imgK ρ (congF ρ N)) :=
      (P.mem_imgG).2 ⟨_, hsa, h2⟩
    exact ⟨t s, mem_image_of_mem _ hs, ⟨_, hΓ hmem⟩, hmem, rfl⟩

end Full

end

end LieArith
