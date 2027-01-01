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
public import DegreeSixKernel.KernelCore.Br.Dual
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Every class of the metaplectic kernel comes from an equivariant cochain -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace KernelCore.Br

open Filter Topology

noncomputable section

open KernelCore.Gr.Abs DegreeSixKernel.Cohomology

namespace Cov

variable {G A E : Type} [Group G] [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {X : Cov G A E}

/-- The core of surjectivity, for a cocycle vanishing on `K × K`. -/
theorem exists_eqv_of_zero (hfin : X.Fin) {f : A × A → I} (hf : Continuous f) (hc : IsCoc f)
    {b : G → I} (hb : ∀ g h, f (X.d g, X.d h) = b g + b h - b (g * h)) {K : Subgroup A}
    (hK : IsOpen (K : Set A)) (hKK : K ≤ X.K) (h0 : ∀ x ∈ K, ∀ y ∈ K, f (x, y) = 0) :
    ∃ β, X.Eqv β ∧ X.Dft β f := by
  have h11 : f (1, 1) = 0 := h0 1 K.one_mem 1 K.one_mem
  let H := K.comap X.d
  have hH : HomOn H b := fun g hg h hh ↦ by
    have := hb g h
    rw [h0 _ hg _ hh] at this
    exact (sub_eq_zero.1 this.symm).symm
  have hle : H ≤ X.Γ := fun g hg ↦ hKK hg
  have hfi : (H.subgroupOf X.Γ).FiniteIndex :=
    finiteIndex_comap_of_compact (X.d.comp X.Γ.subtype) X.isCompact_K (fun g : X.Γ ↦ g.2) hK
  have := hH.fin (hfin H hle hfi b hH)
  have hfi2 : (hH.ker.subgroupOf X.Γ).FiniteIndex := by
    have h1 : hH.ker.relIndex H ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
    have h2 : H.relIndex X.Γ ≠ 0 := hfi.index_ne_zero
    exact ⟨by
      change hH.ker.relIndex X.Γ ≠ 0
      rw [← Subgroup.relIndex_mul_relIndex _ _ _ (fun _ h ↦ h.1 : hH.ker ≤ H) hle]
      exact mul_ne_zero h1 h2⟩
  obtain ⟨U, hU, -, hUi⟩ := X.exists_open_of_fin _ hfi2
  let V := U ⊓ K.comap X.θ
  have hV : IsOpen (V : Set E) := hU.inter (hK.preimage X.cont)
  let B : G → E → I := fun g e ↦ b g - f (X.d g, (X.d g)⁻¹ * X.θ e)
  have hB : ∀ g g' e, (X.ι g)⁻¹ * e ∈ V → (X.ι g')⁻¹ * e ∈ V → B g e = B g' e := by
    intro g g' e h1 h2
    obtain ⟨h, rfl⟩ : ∃ h, g' = g * h := ⟨g⁻¹ * g', by group⟩
    have hh : h ∈ hH.ker := ((hUi h).1 (by
      simpa using U.mul_mem h1.1 (U.inv_mem h2.1))).2
    have hx : (X.d (g * h))⁻¹ * X.θ e ∈ K := by simpa using h2.2
    have e1 := hc (X.d g) (X.d h) ((X.d (g * h))⁻¹ * X.θ e)
    rw [h0 _ hh.1 _ hx, zero_add, map_mul,
      show X.d h * ((X.d g * X.d h)⁻¹ * X.θ e) = (X.d g)⁻¹ * X.θ e by group] at e1
    have e2 := hb g h
    rw [hh.2, add_zero] at e2
    simp only [B, map_mul]
    rw [← e1, e2]; abel
  choose g hg using exists_near X.dense hV
  let β : E → I := fun e ↦ B (g e) e
  have hβ : ∀ g e, (X.ι g)⁻¹ * e ∈ V → β e = B g e := fun g' e h ↦ hB _ _ _ (hg e) h
  have hcont : Continuous β := continuous_iff_continuousAt.2 fun e ↦ by
    have : Continuous (B (g e)) := continuous_const.sub (hf.comp (continuous_const.prodMk
      (continuous_const.mul X.cont)))
    exact this.continuousAt.congr (mem_of_superset (coset_mem_nhds hV e) fun e' he' ↦
      (hβ (g e) e' (by simpa using mul_mem (hg e) he')).symm)
  have hβi : ∀ g, β (X.ι g) = b g := fun g ↦ by
    rw [hβ g _ (by simp)]
    simp [B, hc.one_right, h11]
  have hd : X.Dft β f := by
    have : (fun p : E × E ↦ f (X.θ p.1, X.θ p.2)) = cb β := by
      refine (X.dense.prodMap X.dense).equalizer (hf.comp (X.cont.prodMap X.cont))
        (((hcont.comp continuous_fst).add (hcont.comp continuous_snd)).sub
          (hcont.comp (continuous_fst.mul continuous_snd))) (funext fun p ↦ ?_)
      simp only [Function.comp, Prod.map, cb, ← map_mul, hβi]
      exact hb _ _
    exact fun x y ↦ congrFun this (x, y)
  refine ⟨β, ⟨hcont, fun c hcC e ↦ ?_⟩, hd⟩
  have := hd c e
  rw [MonoidHom.mem_ker.1 hcC, hc.one_left, h11] at this
  exact (sub_eq_zero.1 this.symm).symm

/-- Surjectivity. -/
theorem exists_eqv_of_coc [FirstCountableTopology A] (hfin : X.Fin) {f : A × A → I}
    (hf : Continuous f) (hc : IsCoc f) {b : G → I}
    (hb : ∀ g h, f (X.d g, X.d h) = b g + b h - b (g * h)) :
    ∃ β γ, X.Eqv β ∧ Continuous γ ∧ X.Dft β fun p ↦ f p - cb γ p := by
  let c0 := f (1, 1)
  have hW : {p : A × A | ‖f p - c0‖ < 1 / 8} ∈ 𝓝 ((1 : A), (1 : A)) :=
    (isOpen_lt (hf.sub continuous_const).norm continuous_const).mem_nhds (by simp [c0])
  obtain ⟨K, hK, hs⟩ := exists_prod_basis X.basisA hW
  have hK' : IsOpen ((K ⊓ X.K : Subgroup A) : Set A) := hK.inter X.isOpen_K
  have hc' : IsCoc fun p ↦ f p - c0 := fun g h j ↦ by
    simp only
    rw [sub_add_sub_comm, hc g h j, sub_add_sub_comm]
  obtain ⟨γ, hγ, hγf⟩ := exists_triv (fun p ↦ f p - c0) (hf.sub continuous_const) hc' _
    hK' (X.isCompact_K.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ hK')
      Set.inter_subset_right) fun x hx y hy ↦ hs x hx.1 y hy.1
  let γ' : A → I := fun a ↦ γ a + c0
  have hγ' : Continuous γ' := hγ.add continuous_const
  have e : ∀ x y, f (x, y) - cb γ' (x, y) = f (x, y) - c0 - (γ x + γ y - γ (x * y)) := by
    intro x y; simp only [cb, γ']; abel
  obtain ⟨β, h1, h2⟩ := exists_eqv_of_zero hfin (f := fun p ↦ f p - cb γ' p)
    (hf.sub (((hγ'.comp continuous_fst).add (hγ'.comp continuous_snd)).sub
      (hγ'.comp (continuous_fst.mul continuous_snd))))
    (fun g h j ↦ by
      simp only
      rw [sub_add_sub_comm, hc g h j, isCoc_cb γ' g h j, sub_add_sub_comm])
    (b := fun g ↦ b g - γ' (X.d g)) (fun g h ↦ by simp only [hb, cb, map_mul]; abel)
    hK' inf_le_right fun x hx y hy ↦ by simp only [e, hγf x hx y hy, sub_self]
  exact ⟨β, γ', h1, hγ', h2⟩

/-! ## The metaplectic kernel -/

variable (X) in
/-- The metaplectic kernel. -/
abbrev Mk : AddSubgroup (H2 A) :=
  (restrict (B := Discrete G) X.d continuous_of_discreteTopology).ker

/-- The class of a cocycle. -/
def cls (f : A × A → I) (hf : Continuous f) (hc : IsCoc f) : H2 A :=
  QuotientAddGroup.mk ⟨f, hf, hc⟩

theorem cls_eq_iff {f f' : A × A → I} {a b c d} :
    cls f a b = cls f' c d ↔ ∃ γ : A → I, Continuous γ ∧ ∀ p, f p - f' p = cb γ p := by
  rw [cls, cls, QuotientAddGroup.eq_iff_sub_mem]
  exact exists_congr fun γ ↦ and_congr_right fun _ ↦ funext_iff

theorem cls_zero_iff {f : A × A → I} {a b} :
    cls f a b = 0 ↔ ∃ γ : A → I, Continuous γ ∧ ∀ p, f p = cb γ p := by
  rw [cls, QuotientAddGroup.eq_zero_iff]
  exact exists_congr fun γ ↦ and_congr_right fun _ ↦ funext_iff

theorem cls_nsmul {f : A × A → I} {a b} (j : ℕ) {c d} :
    cls (fun p ↦ j • f p) c d = j • cls f a b := by
  rw [cls, cls, ← QuotientAddGroup.mk_nsmul]; rfl

theorem cls_mem {β : E → I} {f : A × A → I} (h : X.Dft β f) (hβ : X.Eqv β) :
    cls f (h.cont hβ.cont) h.coc ∈ X.Mk :=
  AddMonoidHom.mem_ker.2 ((QuotientAddGroup.eq_zero_iff _).2
    ⟨fun g : G ↦ β (X.ι g), continuous_of_discreteTopology, funext fun p ↦ by
      have key : ∀ x y : G, f (X.θ (X.ι x), X.θ (X.ι y)) =
          β (X.ι x) + β (X.ι y) - β (X.ι (x * y)) := fun x y ↦ by rw [h, map_mul]; rfl
      exact key p.1 p.2⟩)

theorem exists_of_mem [FirstCountableTopology A] (hfin : X.Fin) {m : H2 A} (hm : m ∈ X.Mk) :
    ∃ β f, ∃ (hβ : X.Eqv β) (h : X.Dft β f), m = cls f (h.cont hβ.cont) h.coc := by
  obtain ⟨⟨f, hf, hc⟩, rfl⟩ := QuotientAddGroup.mk_surjective m
  obtain ⟨b, -, hb⟩ := (QuotientAddGroup.eq_zero_iff _).1 (AddMonoidHom.mem_ker.1 hm)
  obtain ⟨β, γ, hβ, hγ, h⟩ := exists_eqv_of_coc (X := X) hfin hf hc (b := b)
    fun g h ↦ congrFun hb (g, h)
  exact ⟨β, _, hβ, h, (cls_eq_iff (a := hf) (b := hc)).2 ⟨γ, hγ, fun p ↦ sub_sub_cancel _ _⟩⟩

/-- `C/D` is cyclic of order `r`, generated by `c`. -/
structure Cyc (X : Cov G A E) where
  c : E
  hc : c ∈ X.C
  r : ℕ
  hr : 0 < r
  gen : ∀ d ∈ X.C, ∃ i : ℕ, (c ^ i)⁻¹ * d ∈ X.D
  ord : ∀ i : ℕ, c ^ i ∈ X.D ↔ r ∣ i

namespace Cyc

variable [T2Space A] (Z : X.Cyc)

theorem ext {χ χ' : E → I} (h : HomOn X.C χ) (hc : ContinuousOn χ X.C) (h' : HomOn X.C χ')
    (hc' : ContinuousOn χ' X.C) (e : χ Z.c = χ' Z.c) : ∀ d ∈ X.C, χ d = χ' d := fun d hd ↦ by
  obtain ⟨i, hi⟩ := Z.gen d hd
  have key : ∀ {χ : E → I}, HomOn X.C χ → ContinuousOn χ X.C → χ d = i • χ Z.c :=
    fun {χ} h hc ↦ by
      have := h _ (pow_mem Z.hc i) _ (X.D_le_C hi)
      rwa [mul_inv_cancel_left, d_zero h hc hi, add_zero, h.pow Z.hc] at this
  rw [key h hc, key h' hc', e]

theorem tor {χ : E → I} (h : HomOn X.C χ) (hc : ContinuousOn χ X.C) : Z.r • χ Z.c = 0 := by
  rw [← h.pow Z.hc]; exact d_zero h hc ((Z.ord _).2 dvd_rfl)

open Classical in
/-- The index of `d` modulo `D`. -/
def idx (d : E) : ℕ := if hd : d ∈ X.C then (Z.gen d hd).choose else 0

theorem idx_spec {d : E} (hd : d ∈ X.C) : (Z.c ^ Z.idx d)⁻¹ * d ∈ X.D := by
  rw [idx, dite_eq_left hd]; exact (Z.gen d hd).choose_spec

/-- A faithful character of `C/D`. -/
def χ (d : E) : I := Z.idx d • Br.gen Z.r

theorem χ_eq {d : E} (hd : d ∈ X.C) {i : ℕ} (hi : (Z.c ^ i)⁻¹ * d ∈ X.D) :
    Z.χ d = i • Br.gen Z.r := by
  have key : ∀ i j, (Z.c ^ i)⁻¹ * d ∈ X.D → (Z.c ^ j)⁻¹ * d ∈ X.D → i ≤ j →
      i • Br.gen Z.r = j • Br.gen Z.r := fun i j hi hj hij ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
    have : Z.c ^ k ∈ X.D := by
      have := mul_mem hi (inv_mem hj)
      rwa [show (Z.c ^ i)⁻¹ * d * ((Z.c ^ (i + k))⁻¹ * d)⁻¹ = Z.c ^ k by
        rw [pow_add]; group] at this
    rw [add_nsmul, (gen_nsmul_eq_zero Z.hr k).2 ((Z.ord k).1 this), add_zero]
  rcases le_total (Z.idx d) i with h | h
  exacts [key _ _ (Z.idx_spec hd) hi h, (key _ _ hi (Z.idx_spec hd) h).symm]

theorem χ_pow (i : ℕ) : Z.χ (Z.c ^ i) = i • Br.gen Z.r :=
  Z.χ_eq (pow_mem Z.hc i) (by simp)

theorem χ_c : Z.χ Z.c = Br.gen Z.r := by simpa using Z.χ_pow 1

theorem hom : HomOn X.C Z.χ := fun a ha b hb ↦ by
  have : (Z.c ^ (Z.idx a + Z.idx b))⁻¹ * (a * b) ∈ X.D := by
    have := (Subgroup.is_normal_topologicalClosure ⁅X.C, X.C⁆).conj_mem _ (Z.idx_spec ha)
      (Z.c ^ Z.idx b)⁻¹
    convert mul_mem this (Z.idx_spec hb) using 1
    rw [pow_add]; group
  rw [Z.χ_eq (mul_mem ha hb) this, add_nsmul]; rfl

theorem cont : ContinuousOn Z.χ X.C := by
  have hcl : ∀ i : ℕ, IsClosed {d : E | (Z.c ^ i)⁻¹ * d ∈ X.D} := fun i ↦
    (Subgroup.isClosed_topologicalClosure _).preimage (continuous_const.mul continuous_id)
  have hmod : ∀ d ∈ X.C, ∃ i < Z.r, (Z.c ^ i)⁻¹ * d ∈ X.D := fun d hd ↦ by
    obtain ⟨i, hi⟩ := Z.gen d hd
    refine ⟨i % Z.r, Nat.mod_lt _ Z.hr, ?_⟩
    have := mul_mem ((Z.ord (Z.r * (i / Z.r))).2 (dvd_mul_right _ _)) hi
    have e : Z.c ^ i = Z.c ^ (i % Z.r) * Z.c ^ (Z.r * (i / Z.r)) := by
      rw [← pow_add, Nat.mod_add_div]
    rw [e] at this
    convert this using 1
    group

  rw [continuousOn_iff_isClosed]
  intro T _
  refine ⟨⋃ i ∈ {i : ℕ | i < Z.r ∧ i • Br.gen Z.r ∈ T}, {d : E | (Z.c ^ i)⁻¹ * d ∈ X.D},
    (Set.Finite.isClosed_biUnion (s := {i : ℕ | i < Z.r ∧ i • Br.gen Z.r ∈ T}) ((Set.finite_lt_nat Z.r).subset fun _ h ↦ h.1) fun i _ ↦ hcl i), ?_⟩
  ext d
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq]
  refine and_congr_left fun hd ↦ ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨i, hi, h'⟩ := hmod d hd
    exact ⟨i, ⟨hi, Z.χ_eq hd h' ▸ h⟩, h'⟩
  · rintro ⟨i, ⟨-, h⟩, h'⟩
    rwa [Z.χ_eq hd h']

/-- The metaplectic kernel is cyclic of order `r`. -/
theorem exists_gen [FirstCountableTopology A] (hcen : X.Cen) (hfin : X.Fin) (hinj : X.Inj) :
    ∃ m ∈ X.Mk, (∀ j : ℕ, j • m = 0 ↔ Z.r ∣ j) ∧ ∀ m' ∈ X.Mk, ∃ j : ℕ, j • m = m' := by
  obtain ⟨β, hβ, hχ⟩ := exists_eqv hcen Z.hom Z.cont
  obtain ⟨f, h⟩ := exists_dft hcen hβ
  refine ⟨_, cls_mem h hβ, fun j ↦ ?_, fun m' hm' ↦ ?_⟩
  · rw [← cls_nsmul j (c := (h.nsmul j).cont (hβ.nsmul j).cont) (d := (h.nsmul j).coc),
      cls_zero_iff, ← gen_nsmul_eq_zero Z.hr, ← Z.χ_c, ← hχ _ Z.hc]
    constructor
    · rintro ⟨γ, hγ, e⟩
      exact (h.nsmul j).zero hinj (hβ.nsmul j) hγ (funext e) _ Z.hc
    · intro e
      obtain ⟨γ, hγ, e'⟩ := (h.nsmul j).cob (hβ.nsmul j)
        (Z.ext (χ' := fun _ ↦ 0) (hβ.nsmul j).hom (hβ.nsmul j).cont.continuousOn
          (fun _ _ _ _ ↦ (add_zero 0).symm) continuousOn_const e)
      exact ⟨γ, hγ, congrFun e'⟩
  · obtain ⟨β', f', hβ', h', rfl⟩ := exists_of_mem hfin hm'
    obtain ⟨j, hj⟩ := exists_nsmul_gen Z.hr (Z.tor hβ'.hom hβ'.cont.continuousOn)
    refine ⟨j, ?_⟩
    rw [← cls_nsmul j (c := (h.nsmul j).cont (hβ.nsmul j).cont) (d := (h.nsmul j).coc),
      cls_eq_iff]
    obtain ⟨γ, hγ, e'⟩ := ((h.nsmul j).sub h').cob ((hβ.nsmul j).sub hβ') fun d hd ↦
      sub_eq_zero.2 (Z.ext (hβ.nsmul j).hom (hβ.nsmul j).cont.continuousOn hβ'.hom
        hβ'.cont.continuousOn (by simp only [hχ _ Z.hc, Z.χ_c, hj]) d hd)
    exact ⟨γ, hγ, congrFun e'⟩

end Cyc

end Cov

end

end KernelCore.Br
end
