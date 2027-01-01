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

public import FunctionFieldKernel.Detect.Core

/-!
# The subgroups `H1` and `H2` of Proposition 2.5

The first half of `KernelCore.Detect.P25`, without the hypothesis that the congruence kernel
over the complementary factor is trivial.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Centrality

open Filter Topology KernelCore.Detect

/-- An extension `θ : E →* A` with compact kernel and a direct factor `pr(A)` of `A`
generated topologically by the factors `incl i`. -/
structure P25 (E A I : Type) (L : I → Type) [Group E] [TopologicalSpace E] [Group A]
    [TopologicalSpace A] [∀ i, Group (L i)] where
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

namespace P25

variable {E A I Q : Type} {L : I → Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] [Group A] [TopologicalSpace A] [∀ i, Group (L i)] [Group Q]
  (X : P25 E A I L)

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

end

end P25

end Centrality
