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

public import ThinPart.OrbitGeom.RichFam
public import ThinPart.OrbitGeom.Cosets
public import ThinPart.OrbitGeom.TraceConj
public import ThinPart.LieArith.Multiplicity
public import ThinPart.LieArith.Unfold

@[expose] public section

set_option linter.all false

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.openClassical false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace OrbitGeom

open Matrix Finset ThinPart Module LieArith Shared
open scoped Classical ENNReal

noncomputable section

/-! # The orbit bound on the adjoint group

`normz r` is the group of elements of `G` realized by automorphisms over `k` that normalize the
order `𝓞 k [Γ]`. The points moved by at most `R` by some rich family in a conjugation-invariant
class `W` have volume at most `m exp (C (R + d))` in `Γ\G`, where `m` bounds the number of
cosets in `normz r / Γ` fixed by one such family. -/

open Real MeasureTheory NumberField

/-! ### Conjugation of families -/

section Conj

variable {D N : ℕ} {F Γ : Type} [Field F] [Group Γ] {c : Bracket D F} {ρ : Γ →* Mat D F}

/-- Conjugation of a family. -/
def conjF {ι : Type} (γ : Γ) (t : ι → Γ) : ι → Γ := fun i => γ * t i * γ⁻¹

theorem conjF_mul {ι : Type} (γ δ : Γ) (t : ι → Γ) : conjF (γ * δ) t = conjF γ (conjF δ t) :=
  funext fun i => by simp only [conjF]; group

theorem conjF_one {ι : Type} (t : ι → Γ) : conjF 1 t = t := funext fun i => by simp [conjF]

theorem conjF_inv {ι : Type} (γ : Γ) (t : ι → Γ) : conjF γ⁻¹ (conjF γ t) = t := by
  rw [← conjF_mul, inv_mul_cancel, conjF_one]

theorem trace_conjF (ρ : Γ →* Mat D F) (γ g h : Γ) :
    (ρ (γ * g * γ⁻¹) * ρ (γ * h * γ⁻¹)).trace = (ρ g * ρ h).trace := by
  rw [← map_mul, ← map_mul, show γ * g * γ⁻¹ * (γ * h * γ⁻¹) = γ * (g * h) * γ⁻¹ by group,
    map_mul, map_mul, trace_mul_cycle, ← map_mul, inv_mul_cancel, map_one, one_mul]

theorem derTab_conj (hρ : ∀ g, PreservesBracket c (ρ g)) (γ : Γ) (z : Vec D F) :
    conjTab ρ γ * derTab (ad c z) * conjTab ρ γ⁻¹ = derTab (ad c (ρ γ *ᵥ z)) := by
  rw [← conj_ad (hρ γ)]
  refine LinearMap.ext fun X => ?_
  have h1 : ρ γ⁻¹ * ρ γ = 1 := by rw [← map_mul]; simp
  have h2 : ∀ Y : Mat D F, ρ γ⁻¹ * (ρ γ * Y) = Y := fun Y => by rw [← mul_assoc, h1, one_mul]
  have h3 : ρ γ * ρ γ⁻¹ = 1 := by rw [← map_mul]; simp
  simp only [Module.End.mul_apply, conjTab_apply, derTab_apply, inv_inv, mul_sub, sub_mul,
    mul_assoc, h2, h3, mul_one, ← mul_assoc (ρ γ) (ρ γ⁻¹), h3, one_mul]

theorem RichFam.conj (hρ : ∀ g, PreservesBracket c (ρ g)) {t : EFam D N Γ}
    (h : RichFam c ρ t) (γ : Γ) : RichFam c ρ (conjF γ t) := by
  have hd : disc (baseMat ρ (conjF γ t)) = disc (baseMat ρ t) := by
    unfold disc; congr 1; ext i j
    exact trace_conjF ρ γ _ _
  have hd' : disc (baseMat ρ (conjF γ t)) ≠ 0 := hd ▸ h.1
  refine ⟨hd', eq_top_iff.2 ((span_of_disc_ne_zero hd') ▸ Submodule.span_mono ?_),
    fun z => ?_⟩
  · rintro _ ⟨i, rfl⟩; exact ⟨_, ⟨.inl i, rfl⟩, rfl⟩
  · have hz : z = ρ γ *ᵥ (ρ γ⁻¹ *ᵥ z) := by
      rw [mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one, one_mulVec]
    rw [hz, ← derTab_conj hρ]
    let L : Tab D F →ₗ[F] Tab D F :=
      LinearMap.mulRight F (conjTab ρ γ⁻¹) ∘ₗ LinearMap.mulLeft F (conjTab ρ γ)
    refine (?_ : (Submodule.span F (conjTab ρ '' Set.range t)).map L ≤ _)
      (Submodule.mem_map_of_mem (f := L) (h.2.2 (ρ γ⁻¹ *ᵥ z)))
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨_, ⟨i, rfl⟩, by simp [conjF, L]⟩

/-- An element commuting with a basis is scalar, so it conjugates trivially. -/
theorem cju_eq_self_of_basis {b : Fin D × Fin D → Mat D F} (hb : disc b ≠ 0) {a : (Mat D F)ˣ}
    (h : ∀ i, cju a (b i) = b i) (M : Mat D F) : cju a M = M := by
  obtain ⟨s, hs⟩ := exists_smul_one_of_span (span_of_disc_ne_zero hb) (T := (a : Mat D F))
    (by rintro _ ⟨i, rfl⟩; exact (cju_eq_self a).1 (h i))
  rw [cju_eq_self, hs]
  exact (Commute.one_left M).smul_left s

end Conj

/-! ### The normalizer of the order -/

variable {A : Amb} {P : Arith A} {N : ℕ}

theorem realizes_rat (r : Rat P) (γ : P.Γ) : P.Realizes (r.σ γ) γ := ⟨r.aut γ, r.real_eq γ⟩

theorem σ_injective (r : Rat P) : Function.Injective r.σ := fun γ δ h =>
  Subtype.ext (Subtype.ext (Units.ext (show mat (γ : A.G) = mat (δ : A.G) by rw [← r.real_eq, ← r.real_eq, h])))

theorem cju_toHomUnits (r : Rat P) (γ : P.Γ) (M : Mat P.D P.k) :
    cju (r.σ.toHomUnits γ) M = r.σ γ * M * r.σ γ⁻¹ := rfl

theorem conj_mem_repLat (r : Rat P) (γ : P.Γ) {M : Mat P.D P.k} (hM : M ∈ repLat r.σ) :
    cju (r.σ.toHomUnits γ) M ∈ repLat r.σ := by
  induction hM using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨δ, rfl⟩ := hx
    rw [cju_toHomUnits, ← map_mul, ← map_mul]; exact mem_repLat _ _
  | zero => rw [cju_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [cju_add]; exact add_mem hx hy
  | smul s x _ hx =>
    rw [← algebraMap_smul P.k s, cju_smul, algebraMap_smul]; exact Submodule.smul_mem _ s hx

/-- `a` is an automorphism realized by `g` and normalizing the order `𝓞 k [Γ]`. -/
def IsNormz (r : Rat P) (a : (Mat P.D P.k)ˣ) (g : A.G) : Prop :=
  P.Realizes a g ∧ ∀ M, cju a M ∈ repLat r.σ ↔ M ∈ repLat r.σ

theorem IsNormz.mul {r : Rat P} {a b : (Mat P.D P.k)ˣ} {g h : A.G} (ha : IsNormz r a g)
    (hb : IsNormz r b h) : IsNormz r (a * b) (g * h) :=
  ⟨⟨preserves_mul ha.1.1 hb.1.1, by rw [Units.val_mul, map_mul, ha.1.2, hb.1.2, mat_mul]⟩,
    fun M => by rw [cju_mul_left, ha.2, hb.2]⟩

theorem real_inv_eq {a : (Mat P.D P.k)ˣ} {g : A.G} (h : P.pr.real a = mat g) :
    P.pr.real ((a⁻¹ : (Mat P.D P.k)ˣ) : Mat P.D P.k) = mat g⁻¹ := by
  rw [← one_mul (P.pr.real _), ← mat_inv_mul g, mul_assoc, ← h, ← map_mul, Units.mul_inv,
    map_one, mul_one]

theorem IsNormz.inv {r : Rat P} {a : (Mat P.D P.k)ˣ} {g : A.G} (ha : IsNormz r a g) :
    IsNormz r a⁻¹ g⁻¹ :=
  ⟨⟨preserves_inv ha.1.1, real_inv_eq ha.1.2⟩, fun M => by rw [← ha.2, cju_cju_inv]⟩

theorem isNormz_rat (r : Rat P) (γ : P.Γ) : IsNormz r (r.σ.toHomUnits γ) γ :=
  ⟨realizes_rat r γ, fun M => ⟨fun h => by
    have := conj_mem_repLat r γ⁻¹ h
    rwa [map_inv, cju_inv_cju] at this, conj_mem_repLat r γ⟩⟩

/-- The normalizer in `G` of the order `𝓞 k [Γ]`. -/
def normz (r : Rat P) : Subgroup A.G where
  carrier := {g | ∃ a, IsNormz r a g}
  one_mem' := ⟨_, (isNormz_rat r 1 : IsNormz r _ 1)⟩
  mul_mem' := fun ⟨_, ha⟩ ⟨_, hb⟩ => ⟨_, ha.mul hb⟩
  inv_mem' := fun ⟨_, ha⟩ => ⟨_, ha.inv⟩

theorem le_normz (r : Rat P) : P.Γ ≤ normz r := fun g hg => ⟨_, isNormz_rat r ⟨g, hg⟩⟩

/-- `δ` conjugates the family `s` to the family `t`. -/
def ConjBy {ι : Type} (δ : A.G) (s t : ι → P.Γ) : Prop := ∀ i, δ * s i * δ⁻¹ = t i

theorem ConjBy.inv {ι : Type} {δ : A.G} {s t : ι → P.Γ} (h : ConjBy δ s t) : ConjBy δ⁻¹ t s :=
  fun i => by rw [← h i]; group

theorem ConjBy.trans {ι : Type} {δ ε : A.G} {s t u : ι → P.Γ} (h : ConjBy δ s t)
    (h' : ConjBy ε t u) : ConjBy (ε * δ) s u := fun i => by rw [← h' i, ← h i]; group

theorem conjBy_conjF {ι : Type} (γ : P.Γ) (t : ι → P.Γ) : ConjBy (γ : A.G) t (conjF γ t) :=
  fun _ => rfl

/-- The elements `δ` of the normalizer such that the coset `δ Γ` is fixed by `t`. -/
def fixSet {ι : Type} (r : Rat P) (t : ι → P.Γ) : Set A.G :=
  {δ | δ ∈ normz r ∧ ∀ i, δ⁻¹ * t i * δ ∈ P.Γ}

/-- At most `m` cosets `δ Γ` in `normz r` are fixed by the family `t`. -/
def FixLe {ι : Type} (r : Rat P) (t : ι → P.Γ) (m : ℝ) : Prop :=
  ∀ H : Finset A.G, (∀ δ ∈ H, δ ∈ fixSet r t) →
    (∀ δ ∈ H, ∀ ε ∈ H, δ⁻¹ * ε ∈ P.Γ → δ = ε) → (H.card : ℝ) ≤ m

/-- Inside one orbit of the normalizer, the number of `Γ`-orbits is at most the number of
fixed cosets. -/
theorem FixLe.card_le {ι : Type} {r : Rat P} {t₀ : ι → P.Γ} {m : ℝ} (h : FixLe r t₀ m)
    (H : Finset (ι → P.Γ)) (hsep : ∀ s ∈ H, ∀ t ∈ H, ∀ γ, conjF γ s = t → s = t)
    (hc : ∀ t ∈ H, ∃ δ ∈ normz r, ConjBy δ t₀ t) : (H.card : ℝ) ≤ m := by
  choose δ hδ hδc using fun t : H => hc t t.2
  have key : ∀ s t : H, δ t * (δ s)⁻¹ ∈ P.Γ → s = t := fun s t hst =>
    Subtype.ext (hsep _ s.2 _ t.2 ⟨_, hst⟩ (funext fun i => Subtype.ext
      (((hδc s).inv.trans (hδc t)) i)))
  have hinj : Function.Injective fun t : H => (δ t)⁻¹ := fun s t e =>
    key s t (by simp only [_root_.inv_inj] at e; rw [e, mul_inv_cancel]; exact one_mem _)
  rw [← card_attach, ← card_image_of_injective _ hinj]
  refine h _ (fun x hx => ?_) fun x hx y hy hxy => ?_
  · obtain ⟨t, -, rfl⟩ := mem_image.1 hx
    exact ⟨inv_mem (hδ t), fun i => by rw [inv_inv, hδc t i]; exact (t.1 i).2⟩
  · obtain ⟨s, -, rfl⟩ := mem_image.1 hx
    obtain ⟨t, -, rfl⟩ := mem_image.1 hy
    rw [inv_inv] at hxy
    rw [key t s hxy]

/-! ### Conjugators between families -/

/-- `f` is an automorphism over `k` normalizing the order and conjugating `s` to `t`. -/
structure Link {ι : Type} (r : Rat P) (s t : ι → P.Γ) (f : (Mat P.D P.k)ˣ) : Prop where
  aut : PreservesBracket P.ck (f : Mat P.D P.k)
  conj : ∀ i, cju f (r.σ (s i)) = r.σ (t i)
  norm : ∀ M, cju f M ∈ repLat r.σ ↔ M ∈ repLat r.σ

theorem Link.inv {ι : Type} {r : Rat P} {s t : ι → P.Γ} {f : (Mat P.D P.k)ˣ}
    (h : Link r s t f) : Link r t s f⁻¹ :=
  ⟨preserves_inv h.aut, fun i => by rw [← h.conj, cju_inv_cju],
    fun M => by rw [← h.norm, cju_cju_inv]⟩

theorem Link.trans {ι : Type} {r : Rat P} {s t u : ι → P.Γ} {f g : (Mat P.D P.k)ˣ}
    (h : Link r s t f) (h' : Link r t u g) : Link r s u (g * f) :=
  ⟨preserves_mul h'.aut h.aut, fun i => by rw [cju_mul_left, h.conj, h'.conj],
    fun M => by rw [cju_mul_left, h'.norm, h.norm]⟩

/-- The realization of a link. -/
def Link.k {ι : Type} {r : Rat P} {s t : ι → P.Γ} {f : (Mat P.D P.k)ˣ} (h : Link r s t f) :
    kAut P.pr := kAut.ofK P.pr f h.aut

theorem Link.mul_eq {ι : Type} {r : Rat P} {s t : ι → P.Γ} {f : (Mat P.D P.k)ˣ}
    (h : Link r s t f) (i : ι) : h.k * kAut.ofG P.pr (s i) = kAut.ofG P.pr (t i) * h.k := by
  refine Subtype.ext (Units.ext ?_)
  change P.pr.real f * mat (s i : A.G) = mat (t i : A.G) * P.pr.real f
  rw [← r.real_eq, ← r.real_eq, ← map_mul, ← map_mul, (cju_eq_iff f).1 (h.conj i)]

/-- A link realized in the adjoint group gives a conjugator in the normalizer. -/
theorem Link.exists_normz {ι : Type} {r : Rat P} {s t : ι → P.Γ} {f : (Mat P.D P.k)ˣ}
    (h : Link r s t f) (hf : (h.k : GL (Fin A.n) ℝ) ∈ AdjointGroup A.c) :
    ∃ δ ∈ normz r, ConjBy δ s t :=
  ⟨⟨_, hf⟩, ⟨f, ⟨h.aut, rfl⟩, h.norm⟩, fun i => by
    rw [mul_inv_eq_iff_eq_mul]
    exact Subtype.ext (congrArg (fun g : kAut P.pr => (g : GL (Fin A.n) ℝ)) (h.mul_eq i))⟩

/-- The pairings of the further members of a family with its basis part. -/
def extCode (r : Rat P) (t : EFam P.D N P.Γ) : Ext P.D N × (Fin P.D × Fin P.D) → 𝓞 P.k :=
  fun p => toInt (r.σ (t (.inr p.1) * t (.inl p.2))).trace

/-- A conjugator of the basis parts between families with the same pairings, normalizing the
order, is realized by an automorphism. -/
theorem exists_link (r : Rat P) {s t : EFam P.D N P.Γ} (hs : RichFam P.ck r.σ s)
    {a : (Mat P.D P.k)ˣ} (ha : ∀ i, cj a (baseMat r.σ s i) = baseMat r.σ t i)
    (hn : ∀ M, cj a M ∈ repLat r.σ ↔ M ∈ repLat r.σ) (hc : extCode r s = extCode r t) :
    ∃ f, Link r s t f := by
  have hall : ∀ i, cju a (r.σ (s i)) = r.σ (t i) := by
    rintro (i | j)
    · exact ha i
    · refine (eq_conj_of_trace hs.1 a (fun i => (ha i).symm) fun i => ?_).symm
      have e := congrArg (fun z : 𝓞 P.k => (z : P.k)) (congrFun hc (j, i))
      simp only [extCode, coe_toInt (r.integral _)] at e
      rw [map_mul, map_mul] at e
      rw [trace_mul_comm, trace_mul_comm (baseMat r.σ t i)]; exact e
  obtain ⟨f, hf, hfa⟩ := exists_aut_of_rich P.simple r.aut hs.2 a (by
    rintro _ ⟨i, rfl⟩; rw [hall]; exact r.aut _)
  exact ⟨f, hf, fun i => (hfa _).trans (hall i), fun M => by rw [hfa]; exact hn M⟩

end

end OrbitGeom
