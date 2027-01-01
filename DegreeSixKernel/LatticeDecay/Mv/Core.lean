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

public import DegreeSixKernel.Imports
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-!
# Prasad–Rapinchuk, Proposition 2.5, over abstract data

`θ : E →* A` is an extension with compact kernel `C`, and `A` splits as the direct product
of the range and the kernel of an idempotent endomorphism `pr`.
-/

set_option autoImplicit false
set_option linter.all false

namespace LatticeDecay.Mv

open Filter Topology

/-- The commutator `a b a⁻¹ b⁻¹`. -/
def cm {G : Type} [Group G] (a b : G) : G := a * b * a⁻¹ * b⁻¹

/-- If finitely many left cosets of `Z` cover the image of `f`, the preimage has finite index. -/
theorem finiteIndex_of_cover {G A : Type*} [Group G] [Group A] (f : G →* A) (Z : Subgroup A)
    (T : Finset A) (hT : ∀ g, ∃ t ∈ T, t⁻¹ * f g ∈ Z) : (Z.comap f).FiniteIndex := by
  classical
  let φ : G ⧸ Z.comap f → T := fun q => ⟨(hT q.out).choose, (hT q.out).choose_spec.1⟩
  have hφ : Function.Injective φ := by
    intro q r h
    have h1 := (hT q.out).choose_spec.2
    have h2 := (hT r.out).choose_spec.2
    have e : (hT q.out).choose = (hT r.out).choose := congrArg Subtype.val h
    rw [e] at h1
    rw [← q.out_eq', ← r.out_eq', QuotientGroup.eq, Subgroup.mem_comap, map_mul, map_inv]
    simpa using mul_mem (inv_mem h1) h2
  have := Finite.of_injective φ hφ
  exact Subgroup.finiteIndex_of_finite_quotient

/-- A compact set is covered by finitely many cosets of an open subgroup. -/
theorem exists_finite_cover {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {S : Set G} (hS : IsCompact S) {U : Subgroup G} (hU : IsOpen (U : Set G)) :
    ∃ T : Finset G, ∀ s ∈ S, ∃ t ∈ T, t⁻¹ * s ∈ U := by
  obtain ⟨T, hT⟩ := hS.elim_finite_subcover (fun x : G => {y | x⁻¹ * y ∈ U})
    (fun x => hU.preimage (continuous_const.mul continuous_id))
    fun s _ => Set.mem_iUnion.2 ⟨s, by simp⟩
  refine ⟨T, fun s hs => ?_⟩
  obtain ⟨t, ht, h⟩ := Set.mem_iUnion₂.1 (hT hs)
  exact ⟨t, ht, h⟩

section Abstract

variable {E Q : Type} [Group E] [Group Q] (q : E →* Q)

theorem comm_mem_ker {a b : E} : cm a b ∈ q.ker ↔ Commute (q a) (q b) := by
  rw [MonoidHom.mem_ker, cm]
  simp only [map_mul, map_inv]
  rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
  rfl

/-- The elements commuting with `S` modulo `ker q`. -/
def cen (S : Set E) : Subgroup E := (Subgroup.centralizer (q '' S)).comap q

variable {q}

theorem mem_cen {S : Set E} {x : E} : x ∈ cen q S ↔ ∀ s ∈ S, Commute (q s) (q x) := by
  simp [cen, Subgroup.mem_centralizer_iff, Commute, SemiconjBy]

theorem ker_le_cen (S : Set E) : q.ker ≤ cen q S := fun x hx =>
  mem_cen.2 fun s _ => by rw [MonoidHom.mem_ker.1 hx]; exact Commute.one_right _

theorem isClosed_cen [TopologicalSpace E] [IsTopologicalGroup E]
    (hq : IsClosed (q.ker : Set E)) (S : Set E) : IsClosed (cen q S : Set E) := by
  have : (cen q S : Set E) = ⋂ s ∈ S, (fun x => cm s x) ⁻¹' (q.ker : Set E) := by
    ext x; simp only [SetLike.mem_coe, mem_cen, Set.mem_iInter, Set.mem_preimage, comm_mem_ker]
  rw [this]
  exact isClosed_biInter fun s _ => hq.preimage (by unfold cm; fun_prop)

/-- **Prasad–Rapinchuk, Lemma 2.6.** -/
def commHom (C P : Subgroup E) (a : E) (hC : ∀ x ∈ P, cm a x ∈ C)
    (hP : ∀ x ∈ P, x ∈ cen q C) : P →* Q where
  toFun x := q (cm a x)
  map_one' := by simp [cm]
  map_mul' x y := by
    have h := mem_cen.1 (hP x x.2) _ (hC y y.2)
    have e : cm a ((x * y : P) : E) = cm a x * (x * cm a y * (x : E)⁻¹) := by
      simp only [cm, Subgroup.coe_mul]; group
    rw [e, map_mul]
    congr 1
    rw [map_mul, map_mul, map_inv, ← h.eq, mul_inv_cancel_right]

/-- If a homomorphism `γ` on `P` lifts to a map into a set covered by finitely many cosets of
`M ⊇ ker q`, the preimage of `M` has finite index. -/
theorem finiteIndex_comap_map {P : Type} [Group P] (γ : P →* Q) (f : P → E)
    (hf : ∀ x, γ x = q (f x)) (M : Subgroup E) (T : Finset E)
    (hT : ∀ x, ∃ t ∈ T, t⁻¹ * f x ∈ M) : ((M.map q).comap γ).FiniteIndex := by
  classical
  refine finiteIndex_of_cover γ _ (T.image q) fun x => ?_
  obtain ⟨t, ht, h⟩ := hT x
  exact ⟨q t, Finset.mem_image_of_mem _ ht, _, h, by simp [hf]⟩

theorem mem_map_iff {M : Subgroup E} (hM : q.ker ≤ M) {x : E} : q x ∈ M.map q ↔ x ∈ M := by
  rw [← Subgroup.mem_comap, Subgroup.comap_map_eq, sup_eq_left.2 hM]

end Abstract

/-- The data of Proposition 2.5: an extension `θ : E →* A` with compact kernel, a direct
factor `pr(A)` of `A` generated topologically by the factors `incl i`, and a global group
`ΓW` integral outside that direct factor. -/
structure P25 (E A I G : Type) (L : I → Type) [Group E] [TopologicalSpace E] [Group A]
    [TopologicalSpace A] [Group G] [∀ i, Group (L i)] where
  θ : E →* A
  surjective_θ : Function.Surjective θ
  compact_C : IsCompact (θ.ker : Set E)
  basisE : ∀ U ∈ 𝓝 (1 : E), ∃ H : Subgroup E, IsOpen (H : Set E) ∧ (H : Set E) ⊆ U
  /-- The projection onto the direct factor. -/
  pr : A →* A
  pr_pr : ∀ a, pr (pr a) = pr a
  commute : ∀ a b, Commute (pr a) ((pr b)⁻¹ * b)
  incl : ∀ i, L i →* A
  retr : ∀ i, A →* L i
  retr_incl : ∀ i g, retr i (incl i g) = g
  pr_incl : ∀ i g, pr (incl i g) = incl i g
  gen : ∀ H : Subgroup A, IsClosed (θ ⁻¹' (H : Set A)) → (∀ i g, incl i g ∈ H) → ∀ a, pr a ∈ H
  nofin : ∀ i (H : Subgroup (L i)), H.FiniteIndex → H = ⊤
  ι : G →* E
  dense_ι : DenseRange ι

namespace P25

variable {E A I G Q : Type} {L : I → Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] [Group A] [TopologicalSpace A] [Group G] [∀ i, Group (L i)] [Group Q]
  (X : P25 E A I G L)

include X in
/-- A closed subgroup is the intersection of the open subgroups containing it. -/
theorem exists_open_sep {H : Subgroup E} [H.Normal]
    (hH : IsClosed (H : Set E)) {c : E} (hc : c ∉ H) :
    ∃ U : Subgroup E, IsOpen (U : Set E) ∧ c ∉ H ⊔ U := by
  have hU : {e : E | c * e⁻¹ ∉ H} ∈ 𝓝 (1 : E) :=
    (hH.isOpen_compl.preimage (by fun_prop : Continuous fun e : E => c * e⁻¹)).mem_nhds
      (by simpa using hc)
  obtain ⟨U, hUo, hsub⟩ := X.basisE _ hU
  refine ⟨U, hUo, fun h => ?_⟩
  obtain ⟨n, hn, e, he, hne⟩ := Subgroup.mem_sup_of_normal_left.1 h
  exact hsub he (show c * e⁻¹ ∈ H by rw [← hne]; simpa using hn)

include X in
theorem mem_of_forall_sup {H : Subgroup E} [H.Normal]
    (hH : IsClosed (H : Set E)) {c : E}
    (h : ∀ U : Subgroup E, IsOpen (U : Set E) → c ∈ H ⊔ U) : c ∈ H := by
  by_contra hc
  obtain ⟨U, hU, hcU⟩ := X.exists_open_sep hH hc
  exact hcU (h U hU)

theorem isCompact_fiber (x : A) : IsCompact (X.θ ⁻¹' {x}) := by
  obtain ⟨g, rfl⟩ := X.surjective_θ x
  convert X.compact_C.image (continuous_const_mul g) using 1
  ext h
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_image, SetLike.mem_coe,
    MonoidHom.mem_ker]
  constructor
  · intro hh
    exact ⟨g⁻¹ * h, by simp [hh], by simp⟩
  · rintro ⟨c, hc, rfl⟩
    simp [hc]

/-- The direct factor `pr(A)`. -/
def onW : Subgroup A := X.pr.eqLocus (MonoidHom.id A)

/-- Elements over the complementary factor. -/
def H1 : Subgroup E := X.pr.ker.comap X.θ

variable (q : E →* Q)

/-- Elements over the direct factor centralizing `C` modulo `ker q`. -/
def H' : Subgroup E := X.onW.comap X.θ ⊓ cen q X.θ.ker

/-- Elements commuting modulo `ker q` with `C` and with `H1`. -/
def H2 : Subgroup E := cen q X.θ.ker ⊓ cen q X.H1

/-- Every element of every factor has a lift centralizing `C` modulo `ker q`. -/
def Lifts : Prop := ∀ i (g : L i), ∃ e : E, X.θ e = X.incl i g ∧ ∀ c ∈ X.θ.ker, cm e c ∈ q.ker

variable {X q}

theorem ker_le_H2 : q.ker ≤ X.H2 q := fun _ hc => ⟨ker_le_cen _ hc, ker_le_cen _ hc⟩

theorem isClosed_H2 (hcl : IsClosed (q.ker : Set E)) : IsClosed (X.H2 q : Set E) :=
  (isClosed_cen hcl _).inter (isClosed_cen hcl _)

open Pointwise in
theorem isClosed_preimage_map {H : Subgroup E} (hH : IsClosed (H : Set E)) :
    IsClosed (X.θ ⁻¹' (H.map X.θ : Set A)) := by
  convert hH.mul_right_of_isCompact X.compact_C using 1
  ext e
  simp only [Set.mem_preimage, SetLike.mem_coe, Subgroup.mem_map, Set.mem_mul,
    MonoidHom.mem_ker]
  constructor
  · rintro ⟨h, hh, he⟩
    exact ⟨h, hh, h⁻¹ * e, by rw [map_mul, map_inv, he, inv_mul_cancel], mul_inv_cancel_left _ _⟩
  · rintro ⟨h, hh, c, hc, rfl⟩
    exact ⟨h, hh, by rw [map_mul, hc, mul_one]⟩

theorem comm_mem_C {a x : E} (ha : a ∈ X.H1) (hx : x ∈ X.H' q) : cm a x ∈ X.θ.ker := by
  have h1 : X.pr (X.θ a) = 1 := ha
  have h2 : X.pr (X.θ x) = X.θ x := hx.1
  have h := X.commute (X.θ x) (X.θ a)
  rw [h1, h2, inv_one, one_mul] at h
  rw [MonoidHom.mem_ker, cm]
  simp only [map_mul, map_inv]
  rw [h.eq.symm, mul_inv_cancel_right, mul_inv_cancel]

/-- Every element of a factor has a lift in `H2`. -/
theorem exists_lift (hcl : IsClosed (q.ker : Set E)) (hZ : X.Lifts q) (i : I) (g : L i) :
    ∃ x ∈ X.H2 q, X.θ x = X.incl i g := by
  let P : Subgroup E := X.H' q ⊓ (X.incl i).range.comap X.θ
  let π : P →* L i := (X.retr i).comp (X.θ.comp P.subtype)
  have hπ : ∀ x : P, X.θ x = X.incl i (π x) := fun ⟨x, _, k, hk⟩ => by
    change X.θ x = X.incl i (X.retr i (X.θ x))
    rw [← hk, X.retr_incl]
  have hsurj : Function.Surjective π := fun k => by
    obtain ⟨e, he, hc⟩ := hZ i k
    refine ⟨⟨e, ⟨?_, mem_cen.2 fun c hcc => ((comm_mem_ker q).1 (hc c hcc)).symm⟩, k, he.symm⟩, ?_⟩
    · change X.pr (X.θ e) = X.θ e
      rw [he]; exact X.pr_incl i k
    · change X.retr i (X.θ e) = k
      rw [he, X.retr_incl]
  let J := X.H1 × {U : Subgroup E // IsOpen (U : Set E)}
  let F : J → Set E := fun j => (fun x => cm (j.1 : E) x) ⁻¹' ((q.ker ⊔ j.2.1 : Subgroup E))
  have hF : ∀ j, IsClosed (F j) := fun j =>
    (Subgroup.isClosed_of_isOpen _ (Subgroup.isOpen_mono le_sup_right j.2.2)).preimage
      (by unfold cm; fun_prop)
  have hK : IsCompact (X.θ ⁻¹' {X.incl i g} ∩ (cen q X.θ.ker : Set E)) :=
    (X.isCompact_fiber _).inter_right (isClosed_cen hcl _)
  obtain ⟨x, ⟨hx, hx'⟩, hxF⟩ := hK.inter_iInter_nonempty F hF fun T => by
    let M : T → Subgroup P := fun j => ((q.ker ⊔ j.1.2.1).map q).comap
      (commHom X.θ.ker P j.1.1 (fun _ h => comm_mem_C j.1.1.2 h.1) fun _ h => h.1.2)
    have hM : ∀ j, (M j).FiniteIndex := fun j => by
      obtain ⟨S, hS⟩ := exists_finite_cover X.compact_C j.1.2.2
      refine finiteIndex_comap_map _ (fun x : P => cm (j.1.1 : E) x) (fun _ => rfl) _ S
        fun x => ?_
      obtain ⟨t, ht, h⟩ := hS _ (comm_mem_C j.1.1.2 x.2.1)
      exact ⟨t, ht, Subgroup.mem_sup_right h⟩
    have := Subgroup.finiteIndex_iInf hM
    have hfi : ((⨅ j, M j).map π).FiniteIndex := ⟨fun h0 => by
      have h1 := Subgroup.index_map_dvd (⨅ j, M j) hsurj
      rw [h0, zero_dvd_iff] at h1
      exact Subgroup.FiniteIndex.index_ne_zero h1⟩
    obtain ⟨x, hxL, hxg⟩ : g ∈ (⨅ j, M j).map π :=
      (X.nofin i _ hfi) ▸ Subgroup.mem_top g
    refine ⟨x, ⟨(hπ x).trans (by rw [hxg]), x.2.1.2⟩, Set.mem_iInter₂.2 fun j hj => ?_⟩
    exact (mem_map_iff le_sup_left).1 (Subgroup.mem_iInf.1 hxL ⟨j, hj⟩)
  exact ⟨x, ⟨hx', mem_cen.2 fun a ha => (comm_mem_ker q).1
    (X.mem_of_forall_sup hcl fun U hU => Set.mem_iInter.1 hxF (⟨a, ha⟩, ⟨U, hU⟩))⟩, hx⟩

section

variable (hcl : IsClosed (q.ker : Set E)) (hW : X.Lifts q)
include hcl hW

theorem pr_mem_map (a : A) : X.pr a ∈ (X.H2 q).map X.θ :=
  X.gen _ (isClosed_preimage_map (isClosed_H2 hcl)) (exists_lift hcl hW) a

theorem exists_decomp (e : E) : ∃ h ∈ X.H2 q, h⁻¹ * e ∈ X.H1 := by
  obtain ⟨h, hh, he⟩ := pr_mem_map hcl hW (X.θ e)
  refine ⟨h, hh, ?_⟩
  change X.pr (X.θ (h⁻¹ * e)) = 1
  rw [map_mul, map_inv, he, map_mul, map_inv, X.pr_pr, inv_mul_cancel]

theorem normal_H2 : (X.H2 q).Normal := by
  refine ⟨fun x hx e => ?_⟩
  obtain ⟨h, hh, ha⟩ := exists_decomp hcl hW e
  have h1 : cm (h⁻¹ * e) x ∈ X.H2 q := ker_le_H2 ((comm_mem_ker q).2 (mem_cen.1 hx.2 _ ha))
  have h2 := mul_mem (mul_mem hh (mul_mem h1 hx)) (inv_mem hh)
  convert h2 using 1
  unfold cm; group

/-- Every finite-index normal subgroup of `G` contains the elements in some open
neighbourhood of `C`. -/
def Csp (X : P25 E A I G L) : Prop := ∀ N : Subgroup G, N.Normal → N.FiniteIndex →
    ∃ B : Set E, IsOpen B ∧ (X.θ.ker : Set E) ⊆ B ∧ ∀ g, X.ι g ∈ B → g ∈ N

variable {K : Set A} (hK : IsCompact (X.θ ⁻¹' K))
  (hmem : ∀ g, (X.pr (X.θ (X.ι g)))⁻¹ * X.θ (X.ι g) ∈ K) (hcsp : X.Csp)
include hK hmem hcsp

/-- If the congruence kernel after inverting the direct factor is trivial, then `C ⊆ H2`. -/
theorem C_le_H2 : X.θ.ker ≤ X.H2 q := by
  intro c hc
  have := normal_H2 hcl hW
  by_contra hn
  obtain ⟨U, hU, hcU⟩ := X.exists_open_sep (isClosed_H2 hcl) hn
  let V : Subgroup E := X.H2 q ⊔ U
  have hV : IsOpen (V : Set E) := Subgroup.isOpen_mono le_sup_right hU
  let ι : G →* E := X.ι
  obtain ⟨T, hT⟩ := exists_finite_cover hK hV
  have : (V.comap ι).FiniteIndex := finiteIndex_of_cover ι V T fun g => by
    obtain ⟨h, hh, he⟩ := pr_mem_map hcl hW (X.θ (ι g))
    have hb : h⁻¹ * ι g ∈ X.θ ⁻¹' K := by
      rw [Set.mem_preimage, map_mul, map_inv, he]; exact hmem g
    obtain ⟨t, ht, hte⟩ := hT _ hb
    refine ⟨t, ht, ?_⟩
    have h3 : t⁻¹ * h * t⁻¹⁻¹ ∈ V := Subgroup.mem_sup_left (‹(X.H2 q).Normal›.conj_mem h hh t⁻¹)
    convert mul_mem h3 hte using 1
    group
  obtain ⟨B, hB, hcB, hBL⟩ := hcsp (V.comap ι).normalCore inferInstance inferInstance
  refine hcU (closure_minimal ?_ (V.isClosed_of_isOpen hV)
    (X.dense_ι.open_subset_closure_inter hB (hcB hc)))
  rintro _ ⟨hg, g, rfl⟩
  exact (V.comap ι).normalCore_le (hBL g hg)

theorem central_of : ∀ c ∈ X.θ.ker, ∀ e : E, cm e c ∈ q.ker := by
  intro c hc e
  have hc2 := C_le_H2 hcl hW hK hmem hcsp hc
  obtain ⟨h, hh, ha⟩ := exists_decomp hcl hW e
  rw [comm_mem_ker]
  have h1 := (mem_cen.1 hh.1 c hc).symm
  have h2 := mem_cen.1 hc2.2 _ ha
  have := h1.mul_left h2
  rwa [← map_mul, mul_inv_cancel_left] at this

end

/-- **Prasad–Rapinchuk, Proposition 2.5.** -/
theorem central (X : P25 E A I G L) {N : Subgroup E} [N.Normal]
    (hcl : IsClosed (N : Set E))
    (hW : ∀ i (g : L i), ∃ e : E, X.θ e = X.incl i g ∧ ∀ c ∈ X.θ.ker, cm e c ∈ N)
    {K : Set A} (hK : IsCompact (X.θ ⁻¹' K))
    (hmem : ∀ g, (X.pr (X.θ (X.ι g)))⁻¹ * X.θ (X.ι g) ∈ K) (hcsp : X.Csp) :
    ∀ c ∈ X.θ.ker, ∀ e : E, cm e c ∈ N := by
  have hk : (QuotientGroup.mk' N).ker = N := QuotientGroup.ker_mk' N
  rw [← hk] at hcl hW ⊢
  exact central_of hcl hW hK hmem hcsp

end P25

end LatticeDecay.Mv
end
