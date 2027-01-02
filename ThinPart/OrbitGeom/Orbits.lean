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

public import ThinPart.OrbitGeom.Normz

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

Let `W` be any class of rich families of elements of `Γ`. If each family of `W` that moves
some point by at most `R` fixes at most `m` cosets `δ Γ` in the normalizer `normz r` of the
order `𝓞 k [Γ]`, then the points moved by at most `R` by some family of `W` have volume at
most `m exp (C (R + d))` in `Γ\G`. -/

open Real MeasureTheory NumberField

variable {A : Amb} {P : Arith A} {N : ℕ}

/-! ### Geometry of one family -/

/-- Points moved by at most `R` by every member of `t`. -/
def famSet {ι : Type} (t : ι → P.Γ) (R : ℝ) : Set A.G := {x | ∀ i, displ (t i : A.G) x ≤ R}

theorem displ_conj (γ g x : A.G) : displ (γ * g * γ⁻¹) (γ * x) = displ g x := by
  unfold displ; congr 1; group

theorem mem_famSet_conjF {ι : Type} (γ : P.Γ) (t : ι → P.Γ) (R : ℝ) (x : A.G) :
    (γ : A.G) * x ∈ famSet (conjF γ t) R ↔ x ∈ famSet t R :=
  forall_congr' fun i => Iff.of_eq (congrArg (· ≤ R) (displ_conj (γ : A.G) (t i) x))

theorem measurableSet_famSet {ι : Type} [Countable ι] (t : ι → P.Γ) (R : ℝ) :
    MeasurableSet (famSet t R) := by
  rw [famSet, Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_le (GapTheory.measurable_disp _) measurable_const

theorem int_mul (r : Rat P) (γ δ : P.Γ) : IsIntegral ℤ (r.σ γ * r.σ δ).trace := by
  rw [← map_mul]; exact r.integral _

/-- The basis part of a family in `G`. -/
def baseG (t : EFam P.D N P.Γ) : Fin P.D × Fin P.D → A.G := fun i => t (.inl i)

theorem tr_le_of (Q : Compl P.pr) (r : Rat P) {g : P.Γ} {x : A.G} {R : ℝ}
    (h : displ (g : A.G) x ≤ R) (σ : P.k →+* ℂ) : ‖σ (r.σ g).trace‖ ≤ exp (trProf P.pr R σ) :=
  Q.tr_le A.adm.1 (r.aut g) (r.real_eq g) h σ

theorem displ_mul2 {g h : P.Γ} {x : A.G} {R S : ℝ} (hg : displ (g : A.G) x ≤ R)
    (hh : displ (h : A.G) x ≤ S) : displ ((g * h : P.Γ) : A.G) x ≤ R + S :=
  (displ_mul_le _ _ _).trans (add_le_add hg hh)

/-! ### Exponents -/

/-- The height bound for traces of products of three elements of displacement `R`. -/
def htB (n : ℕ) (d R : ℝ) : ℝ := 2 * (n * d + n * (R + R + R))

theorem small_of_prof (Q : Compl P.pr) {ι : Type} {z : ι → 𝓞 P.k} {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ i σ, ‖σ (z i)‖ ≤ exp (trProf P.pr (R + R + R) σ)) : Small (htB A.n P.deg R) z := by
  have h3 : 0 ≤ R + R + R := by positivity
  exact (small_of_emb _ (trProf_nonneg P.pr h3) h).mono
    (mul_le_mul_of_nonneg_left (sum_trProf_le Q.free h3) zero_le_two)

theorem small_fam (Q : Compl P.pr) (r : Rat P) {t : EFam P.D N P.Γ} {R : ℝ} (hR : 0 ≤ R)
    {x : A.G} (hx : x ∈ famSet t R) :
    Small (htB A.n P.deg R) (code (baseMat r.σ t)) ∧ Small (htB A.n P.deg R) (extCode r t) := by
  have h3 : 0 ≤ R + R + R := by positivity
  have h2 : ∀ i j, displ ((t i * t j : P.Γ) : A.G) x ≤ R + R + R := fun i j =>
    (displ_mul2 (hx i) (hx j)).trans (by linarith)
  refine ⟨(small_code r.σ r.integral (fun i => t (.inl i)) _ (trProf_nonneg P.pr h3)
    (fun i j => tr_le_of Q r (h2 _ _)) fun i j k =>
      tr_le_of Q r (displ_mul2 (displ_mul2 (hx _) (hx _)) (hx _))).mono
    (mul_le_mul_of_nonneg_left (sum_trProf_le Q.free h3) zero_le_two),
    small_of_prof Q hR fun p σ => ?_⟩
  rw [extCode, coe_toInt (r.integral _)]
  exact tr_le_of Q r (h2 _ _) σ

/-- `cntExp` for a real degree. -/
def cntE (K : ℕ) (d H : ℝ) : ℝ := (2 * K + 1) * H + (6 * K + 1) * d

/-- The exponent in the bound for the number of orbits under the normalizer. -/
def orbExp (n D N : ℕ) (M C d R : ℝ) : ℝ :=
  (D * D * (D * D) : ℕ) * ((D * D : ℕ) * (htB n d R + (D * D : ℕ) * d)) +
    cntE (nInv (Fin D)) d (htB n d R) +
    cntE (Fintype.card (Ext D N × (Fin D × Fin D))) d (htB n d R) +
    C * (diamExp n D M d R + 1)

theorem orbExp_le (n D N : ℕ) {M C d R : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C) (hd : 1 ≤ d)
    (hR : 0 ≤ R) :
    orbExp n D N M C d R ≤ (orbExp n D N M C 1 0 + orbExp n D N M C 0 1) * (R + d) := by
  have := logSlope_nonneg (n := Fin D)
  have := diamExp_nonneg n D hM (le_refl (0 : ℝ)) (le_refl (0 : ℝ))
  refine affine_le (f := orbExp n D N M C)
    (fun d R => by unfold orbExp cntE htB diamExp; ring) ?_ ?_ ?_ hd hR <;>
    unfold orbExp cntE htB diamExp
  · have := logConst_nonneg (n := Fin D) (K := 1) le_rfl
    positivity
  all_goals gcongr <;> norm_num

/-! ### Counting orbits -/

/-- Some point moved by `t`. -/
def ptOf {ι : Type} (t : ι → P.Γ) (R : ℝ) : A.G :=
  if h : (famSet t R).Nonempty then h.some else 1

theorem ptOf_mem {ι : Type} {t : ι → P.Γ} {R : ℝ} (h : (famSet t R).Nonempty) :
    ptOf t R ∈ famSet t R := by rw [ptOf, dite_eq_left h]; exact h.some_mem

/-- Some link from `s` to `t`. -/
def linkOf {ι : Type} (r : Rat P) (s t : ι → P.Γ) : (Mat P.D P.k)ˣ :=
  if h : ∃ f, Link r s t f then h.choose else 1

theorem link_linkOf {ι : Type} {r : Rat P} {s t : ι → P.Γ} (h : ∃ f, Link r s t f) :
    Link r s t (linkOf r s t) := by rw [linkOf, dite_eq_left h]; exact h.choose_spec

/-- The realization of an automorphism over `k`, or `1`. -/
def kOf (f : (Mat P.D P.k)ˣ) : kAut P.pr :=
  if h : PreservesBracket P.ck (f : Mat P.D P.k) then kAut.ofK P.pr f h else 1

theorem kOf_eq {f : (Mat P.D P.k)ˣ} (h : PreservesBracket P.ck (f : Mat P.D P.k)) :
    kOf f = kAut.ofK P.pr f h := dite_eq_left h

theorem kOf_mul_inv {f g : (Mat P.D P.k)ˣ} (hf : PreservesBracket P.ck (f : Mat P.D P.k))
    (hg : PreservesBracket P.ck (g : Mat P.D P.k)) : kOf (g * f⁻¹) = kOf g * (kOf f)⁻¹ := by
  rw [kOf_eq hf, kOf_eq hg, kOf_eq (preserves_mul hg (preserves_inv hf))]
  refine Subtype.ext ?_
  change Units.map P.pr.real.toMonoidHom (g * f⁻¹) = _
  rw [map_mul, map_inv]; rfl

/-- The conjugator from `s` to `t` read in the frames of their points. -/
def frameOf {ι : Type} (r : Rat P) (R : ℝ) (s t : ι → P.Γ) : kAut P.pr :=
  (kAut.ofG P.pr (ptOf t R))⁻¹ * kOf (linkOf r s t) * kAut.ofG P.pr (ptOf s R)

theorem exists_normz_of_frame {ι : Type} {r : Rat P} {R : ℝ} {s t u : ι → P.Γ}
    (ht : Link r s t (linkOf r s t)) (hu : Link r s u (linkOf r s u))
    (h : ((frameOf r R s t)⁻¹ * frameOf r R s u : kAut P.pr).1 ∈ AdjointGroup A.c) :
    ∃ δ ∈ normz r, ConjBy δ t u := by
  refine (ht.inv.trans hu).exists_normz ?_
  let g : kAut P.pr := kOf (linkOf r s t) * kAut.ofG P.pr (ptOf s R)
  have := conj_mem_adjointGroup (f := (g : GL (Fin A.n) ℝ)) g.2.1 h
  have e : g * ((frameOf r R s t)⁻¹ * frameOf r R s u) * g⁻¹ =
      kAut.ofG P.pr (ptOf t R * (ptOf u R)⁻¹) * kOf (linkOf r s u * (linkOf r s t)⁻¹) := by
    rw [kOf_mul_inv ht.aut hu.aut, map_mul, map_inv]; unfold frameOf g; group
  simp only [← Subgroup.coe_mul, ← Subgroup.coe_inv, e] at this
  rw [Subgroup.coe_mul, kOf_eq (preserves_mul hu.aut (preserves_inv ht.aut))] at this
  replace this := (mul_mem_cancel_left (ptOf t R * (ptOf u R)⁻¹).2).1 this
  exact this

section Count

variable (Q : Compl P.pr) {M : ℝ} (hM : 0 ≤ M) (hMe : ∀ e ∈ centIdem A.c, ∀ z, ‖e *ᵥ z‖ ≤ M * ‖z‖)
include Q hM hMe

theorem entLe_link (r : Rat P) {s t : EFam P.D N P.Γ} (hs : RichFam P.ck r.σ s)
    {f : (Mat P.D P.k)ˣ} (hf : Link r s t f) {R : ℝ} (hR : 0 ≤ R) {x y : A.G}
    (hx : x ∈ famSet s R) (hy : y ∈ famSet t R) :
    EntLe (mat ((kAut.ofG P.pr y)⁻¹ * kOf f * kAut.ofG P.pr x))
      (exp (diamExp A.n P.D M P.deg R)) := by
  rw [kOf_eq hf.aut]
  exact Q.entLe_of_conj A.adm.1 A.adm.2.1 hM hMe (a := baseMat r.σ s) (g := baseG s)
    (g' := baseG t) (fun i => realizes_rat r _) (fun i j => int_mul r _ _) hf.k
    (fun i => hf.mul_eq _) hs.1 hR (fun i => hx _) (fun i => hy _)

/-- The hypothesis of `exists_card_cosets_le` for the constant `C`. -/
def CosetCount (A : Amb) (C : ℝ) : Prop :=
  ∀ {α : Type} (S : Finset α) (w : α → GL (Fin A.n) ℝ) (r m : ℝ), 0 ≤ r →
      0 ≤ m → (∀ a ∈ S, w a ∈ autGroup A.c ∧ EntLe (w a : Mat A.n ℝ) (exp r) ∧
        EntLe (((w a)⁻¹ : GL (Fin A.n) ℝ) : Mat A.n ℝ) (exp r)) →
      (∀ T : Finset α, T ⊆ S → (∀ a ∈ T, ∀ b ∈ T, (w a)⁻¹ * w b ∈ AdjointGroup A.c) →
        (T.card : ℝ) ≤ m) → (S.card : ℝ) ≤ m * exp (C * (r + 1))

/-- **Counting orbits of rich families.** -/
theorem card_fam_le {C : ℝ} (hC : CosetCount A C) (r : Rat P) {R m : ℝ} (hR : 0 ≤ R)
    (hm0 : 0 ≤ m) (F : Finset (EFam P.D N P.Γ))
    (hF : ∀ t ∈ F, RichFam P.ck r.σ t ∧ (famSet t R).Nonempty)
    (hm : ∀ H ⊆ F, (∀ s ∈ H, ∀ t ∈ H, ∃ δ ∈ normz r, ConjBy δ s t) → (H.card : ℝ) ≤ m) :
    (F.card : ℝ) ≤ m * exp (orbExp A.n P.D N M C P.deg R) := by
  have hdeg : 0 ≤ P.deg := Nat.cast_nonneg _
  have hdiam := diamExp_nonneg A.n P.D hM hdeg hR
  have hsm := fun t (ht : t ∈ F) => small_fam Q r hR (ptOf_mem (hF t ht).2)
  set e₁ := cntE (Fintype.card (Ext P.D N × (Fin P.D × Fin P.D))) P.deg (htB A.n P.deg R)
  set e₂ := C * (diamExp A.n P.D M P.deg R + 1)
  have := card_orbits_le F (baseMat r.σ) (m := m * exp e₂ * exp e₁)
    (fun t ht => good_of_rep r.σ r.integral (hF t ht).1.1) (fun t ht => (hsm t ht).1)
    (intLat_repLat r.σ r.integral) (fun t _ i => mem_repLat _ _) (by positivity)
    fun G hG hc => card_of_code_le G (extCode r) (fun t ht => (hsm t (hG ht)).2)
      fun G' hG' he => ?_
  · refine this.trans (le_of_eq ?_)
    simp only [orbExp, mul_assoc, ← exp_add, Fintype.card_prod, Fintype.card_fin]
    congr 2
    simp only [e₁, e₂, cntE, cntExp, Fintype.card_prod, Fintype.card_fin]
    change _ = _ + _ + _ + _
    unfold Arith.deg; ring
  rcases G'.eq_empty_or_nonempty with rfl | ⟨t₀, h₀⟩
  · rw [card_empty, Nat.cast_zero]; positivity
  have hGF : G' ⊆ F := hG'.trans hG
  have hl : ∀ t ∈ G', Link r t₀ t (linkOf r t₀ t) := fun t ht => link_linkOf (by
    obtain ⟨a, ha, hn⟩ := hc t₀ (hG' h₀) t (hG' ht)
    exact exists_link r (hF t₀ (hGF h₀)).1 ha hn (he t₀ h₀ t ht))
  refine hC G' (fun t => frameOf r R t₀ t) _ m hdiam hm0 (fun t ht => ⟨(frameOf r R t₀ t).2.1,
    entLe_link Q hM hMe r (hF t₀ (hGF h₀)).1 (hl t ht) hR (ptOf_mem (hF t₀ (hGF h₀)).2)
      (ptOf_mem (hF t (hGF ht)).2), ?_⟩) fun H hH hw =>
    hm H (hH.trans hGF) fun s hs t ht =>
      exists_normz_of_frame (hl s (hH hs)) (hl t (hH ht)) (hw s hs t ht)
  have := entLe_link Q hM hMe r (hF t (hGF ht)).1 (hl t ht).inv hR
    (ptOf_mem (hF t (hGF ht)).2) (ptOf_mem (hF t₀ (hGF h₀)).2)
  have e : kOf (linkOf r t₀ t)⁻¹ = (kOf (linkOf r t₀ t))⁻¹ := by
    rw [kOf_eq (hl t ht).aut, kOf_eq (hl t ht).inv.aut]
    exact Subtype.ext (map_inv (Units.map P.pr.real.toMonoidHom) _)
  rw [e] at this
  rw [← Subgroup.coe_inv, show (frameOf r R t₀ t)⁻¹ = (kAut.ofG P.pr (ptOf t₀ R))⁻¹ *
    (kOf (linkOf r t₀ t))⁻¹ * kAut.ofG P.pr (ptOf t R) by unfold frameOf; group]
  exact this

end Count


/-! ### The volume bound -/

/-- Families under the conjugation action. -/
@[ext] structure Lab (D N : ℕ) (Γ : Type) where
  val : EFam D N Γ

instance {D : ℕ} {Γ : Type} [Group Γ] : MulAction Γ (Lab D N Γ) where
  smul γ t := ⟨conjF γ t.val⟩
  one_smul t := Lab.ext (conjF_one t.val)
  mul_smul γ δ t := Lab.ext (conjF_mul γ δ t.val)

instance {D : ℕ} {Γ : Type} [Countable Γ] : Countable (Lab D N Γ) :=
  Function.Injective.countable (f := Lab.val) fun _ _ => Lab.ext

/-- The points moved by at most `R` by some rich family in the class `W`. -/
def richSet (r : Rat P) (W : EFam P.D N P.Γ → Prop) (R : ℝ) : Set A.G :=
  {x | ∃ t, W t ∧ RichFam P.ck r.σ t ∧ x ∈ famSet t R}

/-- Inside one orbit of the normalizer there are at most `m` orbits of `Γ` among the rich
families of `W` moving some point by at most `R`. -/
def OrbLe (r : Rat P) (W : EFam P.D N P.Γ → Prop) (R m : ℝ) : Prop :=
  ∀ H : Finset (EFam P.D N P.Γ), (∀ t ∈ H, W t ∧ RichFam P.ck r.σ t ∧ (famSet t R).Nonempty) →
    (∀ s ∈ H, ∀ t ∈ H, ∀ γ, conjF γ s = t → s = t) →
    (∀ s ∈ H, ∀ t ∈ H, ∃ δ ∈ normz r, ConjBy δ s t) → (H.card : ℝ) ≤ m

theorem OrbLe.of_fixLe {r : Rat P} {W : EFam P.D N P.Γ → Prop} {R m : ℝ} (hm0 : 0 ≤ m)
    (h : ∀ t, W t → RichFam P.ck r.σ t → (famSet t R).Nonempty → FixLe r t m) :
    OrbLe r W R m := fun H hH hsep hc => by
  rcases H.eq_empty_or_nonempty with rfl | ⟨t, ht⟩
  · simpa using hm0
  obtain ⟨h1, h2, h3⟩ := hH t ht
  exact (h t h1 h2 h3).card_le H hsep (hc t ht)

theorem OrbLe.mono {r : Rat P} {W W' : EFam P.D N P.Γ → Prop} {R R' m m' : ℝ}
    (h : OrbLe r W R m) (hW : ∀ t, W' t → W t) (hR : R' ≤ R) (hm : m ≤ m') :
    OrbLe r W' R' m' := fun H hH hsep hc => (h H (fun t ht =>
  ⟨hW t (hH t ht).1, (hH t ht).2.1, (hH t ht).2.2.mono fun _ hx i => (hx i).trans hR⟩)
  hsep hc).trans hm

/-- A conjugate of `t` lying in `W`. -/
def repOf (W : EFam P.D N P.Γ → Prop) (t : EFam P.D N P.Γ) : P.Γ :=
  if h : ∃ γ, W (conjF γ t) then h.choose else 1

/-- The set attached to a label. -/
def labSet (r : Rat P) (W : EFam P.D N P.Γ → Prop) (R : ℝ) (t : EFam P.D N P.Γ) : Set A.G :=
  {x | (∃ γ, W (conjF γ t)) ∧ RichFam P.ck r.σ t ∧ x ∈ famSet t R}

theorem mem_labSet (r : Rat P) (W : EFam P.D N P.Γ → Prop) (R : ℝ) (γ : P.Γ)
    (t : EFam P.D N P.Γ) (x : A.G) :
    (γ : A.G) * x ∈ labSet r W R (conjF γ t) ↔ x ∈ labSet r W R t := by
  refine and_congr ⟨fun ⟨δ, h⟩ => ⟨δ * γ, by rwa [conjF_mul]⟩, fun ⟨δ, h⟩ => ⟨δ * γ⁻¹, ?_⟩⟩
    (and_congr ⟨fun h => ?_, fun h => h.conj r.aut γ⟩ (mem_famSet_conjF γ t R x))
  · rwa [← conjF_mul, inv_mul_cancel_right]
  · have := h.conj r.aut γ⁻¹; rwa [conjF_inv] at this

/-- **The orbit bound.** The points moved by at most `R` by some rich family of a class `W`
have volume at most `m exp (C (R + d))` in `Γ\G`, where `m` bounds the number of `Γ`-orbits
of such families inside one orbit of the normalizer of the order. -/
theorem exists_meas_richSet_le (A : Amb) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Arith A) (r : Rat P) (W : EFam P.D N P.Γ → Prop) (R m : ℝ),
      0 ≤ R → 0 ≤ m → OrbLe r W R m →
      P.meas (richSet r W R) ≤ ENNReal.ofReal (m * exp (C * (R + P.deg))) := by
  have := A.haar.1
  obtain ⟨M, hM, hMe⟩ := exists_centIdem_le A.c
  obtain ⟨K, hK, hcount⟩ := exists_card_cosets_le A.adm.2.1
  obtain ⟨V, hV, hvol⟩ := tupleVol A
  obtain ⟨C, hC, hCD⟩ := exists_forall_le A.n fun D =>
    orbExp A.n D N M K 1 0 + orbExp A.n D N M K 0 1
  refine ⟨C + V, by positivity, fun P r W R m hR hm0 hm => ?_⟩
  have := GapTheory.countable_lat P.toLat
  obtain ⟨Q⟩ := nonempty_compl P.simple P.proj
  have hdeg : 1 ≤ P.deg := one_le_deg P.k
  let Y : Lab P.D N P.Γ → Set A.G := fun t => labSet r W R t.val
  have hmeas : MeasurableSet (⋃ t, Y t) := MeasurableSet.iUnion fun t => by
    by_cases h : (∃ γ, W (conjF γ t.val)) ∧ RichFam P.ck r.σ t.val
    · convert measurableSet_famSet t.val R using 1
      ext x; exact ⟨fun hx => hx.2.2, fun hx => ⟨h.1, h.2, hx⟩⟩
    · convert MeasurableSet.empty using 1
      exact Set.eq_empty_of_forall_notMem fun x hx => h ⟨hx.1, hx.2.1⟩
  have hsub : richSet r W R ⊆ ⋃ t, Y t := fun x ⟨t, hW, ht, hx⟩ =>
    Set.mem_iUnion.2 ⟨⟨t⟩, ⟨1, by rwa [conjF_one]⟩, ht, hx⟩
  refine (measure_mono hsub).trans ?_
  change A.μ.restrict P.F _ ≤ _
  rw [Measure.restrict_apply hmeas, add_mul,
    exp_add, ← mul_assoc, ENNReal.ofReal_mul (by positivity)]
  refine measure_iUnion_inter_le (Γ := P.Γ) (N := m * exp (C * (R + P.deg))) P.dom Y (fun γ t x => mem_labSet r W R γ t.val x)
    (fun t => ?_) fun F hF hsep => ?_
  · rcases (Y t).eq_empty_or_nonempty with h | ⟨_, -, ht, -⟩
    · rw [h, measure_empty]; exact zero_le
    refine le_trans (measure_mono ?_) (hvol P (baseMat r.σ t.val) (baseG t.val)
      (fun i => realizes_rat r _) (fun i j => int_mul r _ _) ht.1 R hR).2
    exact fun x hx i => hx.2.2 (.inl i)
  · let f : Lab P.D N P.Γ → EFam P.D N P.Γ := fun t => conjF (repOf W t.val) t.val
    have hf : ∀ t ∈ F, W (f t) ∧ RichFam P.ck r.σ (f t) ∧ (famSet (f t) R).Nonempty :=
      fun t ht => by
        obtain ⟨x, h1, h2, h3⟩ := hF t ht
        refine ⟨?_, h2.conj r.aut _, _, (mem_famSet_conjF _ t.val R x).2 h3⟩
        simp only [f, repOf, dite_eq_left h1]; exact h1.choose_spec
    have hback : ∀ s ∈ F, ∀ t ∈ F, ∀ γ, conjF γ (f s) = f t → s = t := fun s hs t ht γ e =>
      hsep s hs t ht ((repOf W t.val)⁻¹ * γ * repOf W s.val) (Lab.ext (by
        change conjF _ s.val = t.val
        rw [conjF_mul, conjF_mul, show conjF γ (conjF (repOf W s.val) s.val) = f t from e]
        exact conjF_inv _ _))
    rw [← card_image_of_injOn (f := f) fun s hs t ht e =>
      hback s hs t ht 1 (by rw [conjF_one, e])]
    have hF' : ∀ u ∈ F.image f, W u ∧ RichFam P.ck r.σ u ∧ (famSet u R).Nonempty :=
      forall_mem_image.2 hf
    refine (card_fam_le Q hM hMe (C := K) hcount r hR hm0 _ (fun u hu => (hF' u hu).2)
      fun H hH hc => hm H (fun u hu => hF' u (hH hu)) (fun u hu v hv => ?_) hc).trans ?_
    · obtain ⟨s, hs, rfl⟩ := mem_image.1 (hH hu)
      obtain ⟨t, ht, rfl⟩ := mem_image.1 (hH hv)
      exact fun γ e => congrArg f (hback s hs t ht γ e)
    · gcongr
      exact (orbExp_le _ _ _ hM hK hdeg hR).trans
        (mul_le_mul_of_nonneg_right (hCD _ (dim_le Q.free A.adm.1)) (by linarith))

/-- **The orbit bound for good points.** For `q ≥ 2`, if every rich family moving some point
by at most `C (R + d)` fixes at most `m` cosets in `normz r / Γ`, then `good q R` has volume
at most `m exp (C (R + d))`. -/
theorem exists_meas_good_le (A : Amb) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Arith A) (r : Rat P) (q : ℕ), 2 ≤ q → ∀ R m : ℝ, 0 ≤ R → 0 ≤ m →
      (∀ t : EFam P.D 0 P.Γ, RichFam P.ck r.σ t → (famSet t (C * (R + P.deg))).Nonempty →
        FixLe r t m) →
      P.meas (r.good q R) ≤ ENNReal.ofReal (m * exp (C * (R + P.deg))) := by
  obtain ⟨C, hC, h⟩ := exists_meas_richSet_le A 0
  have hL : (0 : ℝ) ≤ richLen A.n := Nat.cast_nonneg _
  refine ⟨richLen A.n + C * (richLen A.n + 1), by positivity,
    fun P r q hq R m hR hm0 hm => ?_⟩
  have hdeg : 1 ≤ P.deg := one_le_deg P.k
  have hpos : 0 ≤ R + P.deg := by linarith
  have hlen : (richLen P.D : ℝ) ≤ richLen A.n := by
    have := GapTheory.dim_le_n P
    exact_mod_cast (by unfold richLen; gcongr : richLen P.D ≤ richLen A.n)
  have h1 : (richLen P.D : ℝ) * R ≤ richLen A.n * R := mul_le_mul_of_nonneg_right hlen hR
  have h2 : (richLen A.n : ℝ) * R + P.deg ≤ (richLen A.n + 1) * (R + P.deg) := by nlinarith
  have h3 := mul_le_mul_of_nonneg_left h2 hC
  have h4 : 0 ≤ C * (richLen A.n * R + P.deg) := by positivity
  have h5 : 0 ≤ (richLen A.n : ℝ) * P.deg := by positivity
  refine (measure_mono ?_).trans ((h P r (fun _ => True) (richLen A.n * R) m (by positivity)
    hm0 (OrbLe.of_fixLe hm0 fun t _ ht ⟨x, hx⟩ => hm t ht ⟨x, fun i => (hx i).trans
      (by nlinarith)⟩)).trans (ENNReal.ofReal_le_ofReal ?_))
  · intro x hx
    obtain ⟨t, ht, -, hx⟩ := exists_richFam r (N := 0) hq hR hx
    exact ⟨t, trivial, ht, fun i => (hx i).trans h1⟩
  · exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by nlinarith)) hm0

end

end OrbitGeom
