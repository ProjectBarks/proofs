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
public import DegreeSixKernel.LatticeDecay.Mv.Core
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-!
# Prasad–Rapinchuk, Proposition 2.2, and the limit step of Theorem 3.1(ii)

Everything is phrased over the data `LatticeDecay.Mv.P25` and modulo the kernel of `q`.
-/

set_option autoImplicit false
set_option linter.all false

set_option autoImplicit false
set_option linter.all false

namespace LatticeDecay.Mv

open Filter Topology P25

variable {E A I G Q : Type} {L : I → Type} [Group G] [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] [Group A] [TopologicalSpace A] [∀ i, Group (L i)] [Group Q]
  (X : P25 E A I G L) (q : E →* Q)

/-- The elements of `A` having, for each `c ∈ C`, a lift commuting with `c` modulo `ker q`. -/
def good : Subgroup A where
  carrier := {a | ∀ c ∈ X.θ.ker, ∃ e, X.θ e = a ∧ Commute (q c) (q e)}
  one_mem' _ _ := ⟨1, map_one _, by rw [map_one]; exact Commute.one_right _⟩
  mul_mem' ha hb c hc := by
    obtain ⟨e, rfl, he⟩ := ha c hc
    obtain ⟨f, rfl, hf⟩ := hb c hc
    exact ⟨e * f, map_mul _ _ _, by rw [map_mul]; exact he.mul_right hf⟩
  inv_mem' ha c hc := by
    obtain ⟨e, rfl, he⟩ := ha c hc
    exact ⟨e⁻¹, map_inv _ _, by rw [map_inv]; exact he.inv_right⟩

theorem normal_good : (good X q).Normal := by
  refine ⟨fun a ha b c hc => ?_⟩
  obtain ⟨f, rfl⟩ := X.surjective_θ b
  have hc' : f⁻¹ * c * f⁻¹⁻¹ ∈ X.θ.ker := X.θ.normal_ker.conj_mem _ hc _
  obtain ⟨e, rfl, he⟩ := ha _ hc'
  refine ⟨f * e * f⁻¹, by simp, ?_⟩
  have h := (he.map (MulAut.conj (q f)))
  simp only [MulAut.conj_apply, map_mul, map_inv, inv_inv] at h ⊢
  convert h using 1
  group

/-- The largest subgroup of `V ⊓ C` normalized by `C`. -/
def ncore (C V : Subgroup E) : Subgroup E where
  carrier := {x | x ∈ C ∧ ∀ d ∈ C, d * x * d⁻¹ ∈ V}
  one_mem' := ⟨one_mem _, fun d _ => by simp⟩
  mul_mem' {x y} hx hy := ⟨mul_mem hx.1 hy.1, fun d hd => by
    rw [← conj_mul]; exact mul_mem (hx.2 d hd) (hy.2 d hd)⟩
  inv_mem' {x} hx := ⟨inv_mem hx.1, fun d hd => by
    rw [← conj_inv]; exact inv_mem (hx.2 d hd)⟩

variable {X q}

theorem core_le {C V : Subgroup E} : ncore C V ≤ V := fun x hx => by simpa using hx.2 1 (one_mem _)

theorem conj_mem_core {C V : Subgroup E} {x d : E} (hx : x ∈ ncore C V) (hd : d ∈ C) :
    d * x * d⁻¹ ∈ ncore C V :=
  ⟨mul_mem (mul_mem hd hx.1) (inv_mem hd), fun d' hd' => by
    convert hx.2 _ (mul_mem hd' hd) using 1; group⟩

theorem mem_of_q_eq {V : Subgroup E} (hV : q.ker ≤ V) {x y : E} (h : q x = q y) (hx : x ∈ V) :
    y ∈ V := (mem_map_iff hV).1 (h ▸ (mem_map_iff hV).2 hx)

/-- A finite cover of `C` by cosets of `ncore C V`, with representatives in `C`. -/
theorem exists_cover_core {V : Subgroup E} (hV : IsOpen (V : Set E)) :
    ∃ T : Finset E, (∀ t ∈ T, t ∈ X.θ.ker) ∧
      ∀ x ∈ X.θ.ker, ∃ t ∈ T, t⁻¹ * x ∈ ncore X.θ.ker V := by
  classical
  obtain ⟨T, hT⟩ := exists_finite_cover X.compact_C hV
  have : (V.comap X.θ.ker.subtype).FiniteIndex := finiteIndex_of_cover _ _ T fun c => hT c c.2
  have := Fintype.ofFinite (X.θ.ker ⧸ (V.comap X.θ.ker.subtype).normalCore)
  refine ⟨Finset.univ.image fun r : X.θ.ker ⧸ (V.comap X.θ.ker.subtype).normalCore =>
    ((r.out : X.θ.ker) : E), fun t ht => ?_, fun x hx => ?_⟩
  · obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 ht
    exact r.out.2
  · let r : X.θ.ker ⧸ (V.comap X.θ.ker.subtype).normalCore := QuotientGroup.mk ⟨x, hx⟩
    have h : r.out⁻¹ * ⟨x, hx⟩ ∈ (V.comap X.θ.ker.subtype).normalCore :=
      QuotientGroup.eq.1 (QuotientGroup.out_eq' r)
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ r),
      mul_mem (inv_mem r.out.2) hx, fun d hd => h ⟨d, hd⟩⟩

/-- Elements over `good` normalize `ncore C V`. -/
theorem conj_mem_core_of_good {V : Subgroup E} (hV : q.ker ≤ V) {e x : E}
    (he : X.θ e ∈ good X q) (hx : x ∈ ncore X.θ.ker V) : e * x * e⁻¹ ∈ ncore X.θ.ker V := by
  obtain ⟨f, hf, hc⟩ := he x hx.1
  have hd : e * f⁻¹ ∈ X.θ.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, hf, mul_inv_cancel]
  refine ⟨X.θ.normal_ker.conj_mem _ hx.1 e, fun d hd' =>
    mem_of_q_eq hV ?_ ((conj_mem_core hx hd).2 d hd')⟩
  have h2 : q (e * x * e⁻¹) = q (e * f⁻¹ * x * (e * f⁻¹)⁻¹) := by
    have h3 : q f * q x * (q f)⁻¹ = q x := by rw [← hc.eq, mul_inv_cancel_right]
    calc q (e * x * e⁻¹) = q (e * f⁻¹) * (q f * q x * (q f)⁻¹) * (q (e * f⁻¹))⁻¹ := by
          simp only [map_mul, map_inv]; group
      _ = _ := by rw [h3]; simp only [map_mul, map_inv]
  simp only [map_mul q d, map_mul q (d * _), h2]

/-- The elements of `P` commuting with `c` modulo `M`. -/
def stab (P M : Subgroup E) (hM : ∀ e ∈ P, ∀ x ∈ M, e * x * e⁻¹ ∈ M) (c : E) : Subgroup P where
  carrier := {e | c⁻¹ * e * c * (e : E)⁻¹ ∈ M}
  one_mem' := by simp
  mul_mem' {e f} he hf := by
    have h : c⁻¹ * ((e * f : P) : E) * c * ((e * f : P) : E)⁻¹ =
        c⁻¹ * e * c * (e : E)⁻¹ * (e * (c⁻¹ * f * c * (f : E)⁻¹) * (e : E)⁻¹) := by
      simp only [Subgroup.coe_mul]; group
    rw [Set.mem_ofPred_eq, h]; exact mul_mem he (hM e e.2 _ hf)
  inv_mem' {e} he := by
    have h : c⁻¹ * ((e⁻¹ : P) : E) * c * ((e⁻¹ : P) : E)⁻¹ =
        (e : E)⁻¹ * (c⁻¹ * e * c * (e : E)⁻¹)⁻¹ * (e : E)⁻¹⁻¹ := by
      simp only [Subgroup.coe_inv]; group
    rw [Set.mem_ofPred_eq, h]; exact hM _ (inv_mem e.2) _ (inv_mem he)

theorem finiteIndex_stab {P M : Subgroup E} (hM : ∀ e ∈ P, ∀ x ∈ M, e * x * e⁻¹ ∈ M) {c : E}
    (hc : c ∈ X.θ.ker) (T : Finset E) (hT : ∀ x ∈ X.θ.ker, ∃ t ∈ T, t⁻¹ * x ∈ M) :
    (stab P M hM c).FiniteIndex := by
  classical
  have h : ∀ e : P, ∃ t ∈ T, t⁻¹ * ((e : E) * c * (e : E)⁻¹) ∈ M := fun e =>
    hT _ (X.θ.normal_ker.conj_mem _ hc e)
  let φ : P ⧸ stab P M hM c → T := fun r => ⟨(h r.out).choose, (h r.out).choose_spec.1⟩
  have hφ : Function.Injective φ := by
    intro r s hrs
    have h1 := (h r.out).choose_spec.2
    have h2 := (h s.out).choose_spec.2
    have e : (h r.out).choose = (h s.out).choose := congrArg Subtype.val hrs
    rw [e] at h1
    generalize (h s.out).choose = t at h1 h2
    rw [← r.out_eq', ← s.out_eq', QuotientGroup.eq]
    change c⁻¹ * ((r.out⁻¹ * s.out : P) : E) * c * ((r.out⁻¹ * s.out : P) : E)⁻¹ ∈ M
    convert hM _ (inv_mem r.out.2) _ (mul_mem (inv_mem h1) h2) using 1
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group
  have := Finite.of_injective φ hφ
  exact Subgroup.finiteIndex_of_finite_quotient

/-- **Prasad–Rapinchuk, Proposition 2.2.** If every element of a direct factor `incl : L →* A`
without proper finite-index subgroups lies in `good`, then every element of the factor has a
single lift centralizing `C` modulo `ker q`. -/
theorem exists_lift_of_good {L' : Type} [Group L'] (hcl : IsClosed (q.ker : Set E))
    (incl : L' →* A) (retr : A →* L') (hri : ∀ g, retr (incl g) = g)
    (hnofin : ∀ H : Subgroup L', H.FiniteIndex → H = ⊤) (hgood : ∀ g, incl g ∈ good X q)
    (g : L') : ∃ e : E, X.θ e = incl g ∧ ∀ c ∈ X.θ.ker, cm e c ∈ q.ker := by
  let P : Subgroup E := incl.range.comap X.θ
  let π : P →* L' := retr.comp (X.θ.comp P.subtype)
  have hπ : ∀ x : P, X.θ x = incl (π x) := fun ⟨x, k, hk⟩ => by
    change X.θ x = incl (retr (X.θ x))
    rw [← hk, hri]
  have hsurj : Function.Surjective π := fun k => by
    obtain ⟨e, he⟩ := X.surjective_θ (incl k)
    exact ⟨⟨e, k, he.symm⟩, by change retr (X.θ e) = k; rw [he, hri]⟩
  let J := X.θ.ker × {U : Subgroup E // IsOpen (U : Set E)}
  let F : J → Set E := fun j => (fun x => cm x (j.1 : E)) ⁻¹' ((q.ker ⊔ j.2.1 : Subgroup E))
  have hF : ∀ j, IsClosed (F j) := fun j =>
    (Subgroup.isClosed_of_isOpen _ (Subgroup.isOpen_mono le_sup_right j.2.2)).preimage
      (by unfold cm; fun_prop)
  obtain ⟨x, hx, hxF⟩ := (X.isCompact_fiber (incl g)).inter_iInter_nonempty F hF fun T => by
    let V : Subgroup E := q.ker ⊔ ⨅ j : T, j.1.2.1
    have hV : IsOpen (V : Set E) := Subgroup.isOpen_mono le_sup_right (by
      rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite fun j => j.1.2.2)
    have hM : ∀ e ∈ P, ∀ x ∈ ncore X.θ.ker V, e * x * e⁻¹ ∈ ncore X.θ.ker V := by
      rintro e ⟨k, hk⟩ x hx
      exact conj_mem_core_of_good le_sup_left (hk ▸ hgood k) hx
    obtain ⟨S, hS, hcov⟩ := exists_cover_core (X := X) hV
    let M : S → Subgroup P := fun t => stab P _ hM t
    have := Subgroup.finiteIndex_iInf (f := M) fun t => finiteIndex_stab hM (hS t t.2) S hcov
    have hfi : ((⨅ t, M t).map π).FiniteIndex := ⟨fun h0 => by
      have h1 := Subgroup.index_map_dvd (⨅ t, M t) hsurj
      rw [h0, zero_dvd_iff] at h1
      exact Subgroup.FiniteIndex.index_ne_zero h1⟩
    obtain ⟨x, hxL, hxg⟩ : g ∈ (⨅ t, M t).map π := (hnofin _ hfi) ▸ Subgroup.mem_top g
    refine ⟨x, (hπ x).trans (by rw [hxg]), Set.mem_iInter₂.2 fun j hj => ?_⟩
    obtain ⟨t, ht, htc⟩ := hcov j.1 j.1.2
    have h1 : t⁻¹ * x * t * (x : E)⁻¹ ∈ ncore X.θ.ker V := Subgroup.mem_iInf.1 hxL ⟨t, ht⟩
    have h2 := conj_mem_core (mul_mem (mul_mem h1 (hM x x.2 _ htc)) (inv_mem htc)) (hS t ht)
    have h3 : cm (x : E) j.1 ∈ V := core_le (by
      convert h2 using 1
      simp only [cm]; group)
    exact (sup_le_sup_left (iInf_le _ (⟨j, hj⟩ : T)) _ : V ≤ q.ker ⊔ j.2.1) h3
  exact ⟨x, hx, fun c hc => X.mem_of_forall_sup hcl fun U hU =>
    Set.mem_iInter.1 hxF (⟨c, hc⟩, ⟨U, hU⟩)⟩

/-- The limit step in the proof of Theorem 3.1(ii). -/
theorem exists_lift_of_approx (hcl : IsClosed (q.ker : Set E))
    (hC : ∀ x, (∀ U : Subgroup E, IsOpen (U : Set E) → x ∈ X.θ.ker ⊔ U) → x ∈ X.θ.ker)
    {Δ : Set E} (hΔ : IsCompact Δ) (a : A) (c : E)
    (h : ∀ U : Subgroup E, IsOpen (U : Set E) →
      ∃ e ∈ Δ, a⁻¹ * X.θ e ∈ U.map X.θ ∧ cm c e ∈ q.ker ⊔ U) :
    ∃ e, X.θ e = a ∧ Commute (q c) (q e) := by
  obtain ⟨e0, rfl⟩ := X.surjective_θ a
  let J := {U : Subgroup E // IsOpen (U : Set E)}
  let F : J → Set E := fun U =>
    (fun e => e0⁻¹ * e) ⁻¹' ((X.θ.ker ⊔ U.1 : Subgroup E)) ∩ (fun e => cm c e) ⁻¹' ((q.ker ⊔ U.1 : Subgroup E))
  have hF : ∀ U, IsClosed (F U) := fun U =>
    ((Subgroup.isClosed_of_isOpen _ (Subgroup.isOpen_mono le_sup_right U.2)).preimage
      (by fun_prop)).inter ((Subgroup.isClosed_of_isOpen (q.ker ⊔ U.1)
      (Subgroup.isOpen_mono le_sup_right U.2)).preimage (by unfold cm; fun_prop))
  have hmem : ∀ (U : Subgroup E) e, e0⁻¹ * e ∈ X.θ.ker ⊔ U ↔ (X.θ e0)⁻¹ * X.θ e ∈ U.map X.θ :=
    fun U e => by rw [← map_inv, ← map_mul, ← Subgroup.mem_comap, Subgroup.comap_map_eq, sup_comm]
  obtain ⟨e, -, he⟩ := hΔ.inter_iInter_nonempty F hF fun T => by
    obtain ⟨e, he, h1, h2⟩ := h (⨅ U : T, U.1.1) (by
      rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite fun U => U.1.2)
    exact ⟨e, he, Set.mem_iInter₂.2 fun U hU =>
      ⟨(hmem _ e).2 (Subgroup.map_mono (iInf_le _ (⟨U, hU⟩ : T)) h1),
        (sup_le_sup_left (iInf_le (fun U : T => U.1.1) ⟨U, hU⟩) q.ker :
          q.ker ⊔ (⨅ U : T, U.1.1) ≤ q.ker ⊔ U.1) h2⟩⟩
  refine ⟨e, ?_, (comm_mem_ker q).1 (X.mem_of_forall_sup hcl fun U hU =>
    (Set.mem_iInter.1 he ⟨U, hU⟩).2)⟩
  have := hC (e0⁻¹ * e) fun U hU => (Set.mem_iInter.1 he ⟨U, hU⟩).1
  rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at this
  exact this.symm

/-- Near `c`, commuting with `t` implies commuting with `c` modulo an open subgroup,
uniformly on a compact set. -/
theorem exists_nhds_comm (X : P25 E A I G L) {Δ : Set E} (hΔ : IsCompact Δ) {U : Subgroup E}
    (hU : IsOpen (U : Set E)) (c : E) :
    ∃ R : Subgroup E, IsOpen (R : Set E) ∧
      ∀ t, c⁻¹ * t ∈ R → ∀ e ∈ Δ, cm t e ∈ U → cm c e ∈ U := by
  have h : ∀ᶠ r in 𝓝 (1 : E), ∀ e ∈ Δ, (cm (c * r) e)⁻¹ * cm c e ∈ U := by
    refine hΔ.eventually_forall_of_forall_eventually (P := fun r e =>
      (cm (c * r) e)⁻¹ * cm c e ∈ U) fun e _ => ?_
    have hc : Continuous fun z : E × E => (cm (c * z.1) z.2)⁻¹ * cm c z.2 := by
      unfold cm; fun_prop
    exact (hU.preimage hc).mem_nhds (by simp)
  obtain ⟨R, hR, hsub⟩ := X.basisE _ h
  refine ⟨R, hR, fun t ht e he hte => ?_⟩
  have h1 : (cm (c * (c⁻¹ * t)) e)⁻¹ * cm c e ∈ U := hsub ht e he
  rw [mul_inv_cancel_left] at h1
  simpa using mul_mem hte h1

/-- Descent from `H2` to `ker q`: if every element of a direct factor in the complementary
part has a lift centralizing `C` modulo `H2`, then it has one centralizing `C` modulo
`ker q`. -/
theorem exists_lift_of_H2 {L' Q' : Type} [Group L'] [Group Q'] {q' : E →* Q'}
    (hq' : q'.ker = X.H2 q) (hcl : IsClosed (q.ker : Set E))
    (incl : L' →* A) (retr : A →* L') (hri : ∀ g, retr (incl g) = g)
    (hpr : ∀ g, X.pr (incl g) = 1)
    (hnofin : ∀ H : Subgroup L', H.FiniteIndex → H = ⊤)
    (hlift : ∀ g, ∃ e : E, X.θ e = incl g ∧ ∀ c ∈ X.θ.ker, cm e c ∈ q'.ker)
    (g : L') : ∃ e : E, X.θ e = incl g ∧ ∀ c ∈ X.θ.ker, cm e c ∈ q.ker := by
  let P : Subgroup E := incl.range.comap X.θ ⊓ cen q' X.θ.ker
  let π : P →* L' := retr.comp (X.θ.comp P.subtype)
  have hπ : ∀ x : P, X.θ x = incl (π x) := fun ⟨x, ⟨k, hk⟩, _⟩ => by
    change X.θ x = incl (retr (X.θ x))
    rw [← hk, hri]
  have hsurj : Function.Surjective π := fun k => by
    obtain ⟨e, he, hc⟩ := hlift k
    exact ⟨⟨e, ⟨k, he.symm⟩, mem_cen.2 fun c hcc => ((comm_mem_ker q').1 (hc c hcc)).symm⟩,
      by change retr (X.θ e) = k; rw [he, hri]⟩
  have hH1 : ∀ x ∈ P, x ∈ X.H1 := fun x ⟨⟨k, hk⟩, _⟩ => by
    change X.pr (X.θ x) = 1; rw [← hk, hpr]
  have hcm : ∀ c ∈ X.θ.ker, ∀ x ∈ P, cm c x ∈ X.H2 q := fun c hc x hx =>
    hq' ▸ (comm_mem_ker q').2 (mem_cen.1 hx.2 c hc)
  have hcmC : ∀ c ∈ X.θ.ker, ∀ x : E, cm c x ∈ X.θ.ker := fun c hc x => by
    have := mul_mem hc (X.θ.normal_ker.conj_mem _ (inv_mem hc) x)
    simpa [cm, mul_assoc] using this
  have hcen : ∀ x ∈ P, x ∈ cen q (X.H2 q) := fun x hx =>
    mem_cen.2 fun s hs => (mem_cen.1 hs.2 x (hH1 x hx)).symm
  let J := X.θ.ker × {U : Subgroup E // IsOpen (U : Set E)}
  let F : J → Set E := fun j => (fun x => cm (j.1 : E) x) ⁻¹' ((q.ker ⊔ j.2.1 : Subgroup E))
  have hF : ∀ j, IsClosed (F j) := fun j =>
    (Subgroup.isClosed_of_isOpen _ (Subgroup.isOpen_mono le_sup_right j.2.2)).preimage
      (by unfold cm; fun_prop)
  obtain ⟨x, hx, hxF⟩ := (X.isCompact_fiber (incl g)).inter_iInter_nonempty F hF fun T => by
    let M : T → Subgroup P := fun j => ((q.ker ⊔ j.1.2.1).map q).comap
      (commHom (X.H2 q) P j.1.1 (hcm _ j.1.1.2) hcen)
    have hM : ∀ j, (M j).FiniteIndex := fun j => by
      obtain ⟨S, hS⟩ := exists_finite_cover X.compact_C j.1.2.2
      refine finiteIndex_comap_map _ (fun x : P => cm (j.1.1 : E) x) (fun _ => rfl) _ S
        fun x => ?_
      obtain ⟨t, ht, h⟩ := hS _ (hcmC _ j.1.1.2 x)
      exact ⟨t, ht, Subgroup.mem_sup_right h⟩
    have := Subgroup.finiteIndex_iInf hM
    have hfi : ((⨅ j, M j).map π).FiniteIndex := ⟨fun h0 => by
      have h1 := Subgroup.index_map_dvd (⨅ j, M j) hsurj
      rw [h0, zero_dvd_iff] at h1
      exact Subgroup.FiniteIndex.index_ne_zero h1⟩
    obtain ⟨x, hxL, hxg⟩ : g ∈ (⨅ j, M j).map π := (hnofin _ hfi) ▸ Subgroup.mem_top g
    refine ⟨x, (hπ x).trans (by rw [hxg]), Set.mem_iInter₂.2 fun j hj => ?_⟩
    exact (mem_map_iff le_sup_left).1 (Subgroup.mem_iInf.1 hxL ⟨j, hj⟩)
  exact ⟨x, hx, fun c hc => (comm_mem_ker q).2 ((comm_mem_ker q).1
    (X.mem_of_forall_sup hcl fun U hU => Set.mem_iInter.1 hxF (⟨c, hc⟩, ⟨U, hU⟩))).symm⟩

end LatticeDecay.Mv
end
