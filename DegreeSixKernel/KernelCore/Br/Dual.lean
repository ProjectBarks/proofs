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
public import DegreeSixKernel.KernelCore.Br.Avg
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Equivariant cochains on a completion and the metaplectic kernel -/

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

/-- The coboundary. -/
def cb {A : Type} [Group A] (b : A → I) (p : A × A) : I := b p.1 + b p.2 - b (p.1 * p.2)

/-- The cocycle identity. -/
def IsCoc {A : Type} [Group A] (f : A × A → I) : Prop :=
  ∀ g h j, f (g * h, j) + f (g, h) = f (h, j) + f (g, h * j)

theorem isCoc_cb {A : Type} [Group A] (b : A → I) : IsCoc (cb b) := fun g h j ↦ by
  simp only [cb, mul_assoc]; abel

theorem IsCoc.one_left {A : Type} [Group A] {f : A × A → I} (h : IsCoc f) (a : A) :
    f (1, a) = f (1, 1) := by simpa using (h 1 1 a).symm

theorem IsCoc.one_right {A : Type} [Group A] {f : A × A → I} (h : IsCoc f) (a : A) :
    f (a, 1) = f (1, 1) := by simpa using h a 1 1

/-- `χ` is a homomorphism on `H`. -/
def HomOn {E : Type} [Group E] (H : Subgroup E) (χ : E → I) : Prop :=
  ∀ a ∈ H, ∀ b ∈ H, χ (a * b) = χ a + χ b

namespace HomOn

variable {E : Type} [Group E] {H : Subgroup E} {χ : E → I} (h : HomOn H χ)
include h

theorem one : χ 1 = 0 := by simpa using h 1 H.one_mem 1 H.one_mem

theorem inv {a : E} (ha : a ∈ H) : χ a⁻¹ = -χ a := by
  have := h _ (inv_mem ha) _ ha
  rw [inv_mul_cancel, h.one] at this
  exact eq_neg_of_add_eq_zero_left this.symm

theorem pow {a : E} (ha : a ∈ H) (n : ℕ) : χ (a ^ n) = n • χ a := by
  induction n with
  | zero => simpa using h.one
  | succ n ih => rw [pow_succ, h _ (pow_mem ha n) _ ha, ih, succ_nsmul]

/-- The kernel. -/
def ker : Subgroup E where
  carrier := {a | a ∈ H ∧ χ a = 0}
  one_mem' := ⟨H.one_mem, h.one⟩
  mul_mem' ha hb := ⟨mul_mem ha.1 hb.1, by rw [h _ ha.1 _ hb.1, ha.2, hb.2, add_zero]⟩
  inv_mem' ha := ⟨inv_mem ha.1, by rw [h.inv ha.1, ha.2, neg_zero]⟩

theorem fin (hf : (χ '' H).Finite) : (h.ker.subgroupOf H).FiniteIndex := by
  classical
  choose! t ht hte using fun x (hx : x ∈ χ '' H) ↦ hx
  refine finiteIndex_of_cover H.subtype h.ker (hf.toFinset.image t) fun g ↦
    ⟨t (χ g), Finset.mem_image_of_mem _ (hf.mem_toFinset.2 ⟨g, g.2, rfl⟩), ?_⟩
  have h1 : χ g ∈ χ '' H := ⟨g, g.2, rfl⟩
  refine ⟨mul_mem (inv_mem (ht _ h1)) g.2, ?_⟩
  change χ (_ * (g : E)) = 0
  rw [h _ (inv_mem (ht _ h1)) _ g.2, h.inv (ht _ h1), hte _ h1, neg_add_cancel]

end HomOn

theorem exists_prod_basis {A : Type} [Group A] [TopologicalSpace A] (hb : HasBasis A)
    {W : Set (A × A)} (hW : W ∈ 𝓝 ((1 : A), (1 : A))) :
    ∃ K : Subgroup A, IsOpen (K : Set A) ∧ ∀ a ∈ K, ∀ b ∈ K, (a, b) ∈ W := by
  obtain ⟨U, hU, V, hV, h⟩ := mem_nhds_prod_iff.1 hW
  obtain ⟨K, hK, hs⟩ := hb _ (inter_mem hU hV)
  exact ⟨K, hK, fun a ha b hb ↦ h ⟨(hs ha).1, (hs hb).2⟩⟩

namespace Cov

variable {G A E : Type} [Group G] [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (X : Cov G A E)

/-- Centrality of `C/D`. -/
def Cen : Prop := ∀ e, ∀ c ∈ X.C, e * c * e⁻¹ * c⁻¹ ∈ X.D

/-- Characters of finite-index subgroups of `Γ` have finite image. -/
def Fin : Prop := ∀ H : Subgroup G, H ≤ X.Γ → (H.subgroupOf X.Γ).FiniteIndex →
  ∀ χ : G → I, HomOn H χ → (χ '' H).Finite

/-- Continuous characters of `E` vanish on `C`. -/
def Inj : Prop := ∀ ψ : E → I, Continuous ψ → (∀ a b, ψ (a * b) = ψ a + ψ b) →
  ∀ c ∈ X.C, ψ c = 0

/-- An equivariant cochain. -/
structure Eqv (β : E → I) : Prop where
  cont : Continuous β
  mul : ∀ c ∈ X.C, ∀ e, β (c * e) = β c + β e

/-- `f` is the defect of `β`. -/
def Dft (β : E → I) (f : A × A → I) : Prop := ∀ x y, f (X.θ x, X.θ y) = cb β (x, y)

/-- A section of `θ`. -/
def sec (a : A) : E := (X.surj a).choose

@[simp] theorem θ_sec (a : A) : X.θ (X.sec a) = a := (X.surj a).choose_spec

theorem quot : IsQuotientMap X.θ := X.isOpenMap.isQuotientMap X.cont X.surj

variable {X} {β β' : E → I} {f f' : A × A → I}

theorem Eqv.hom (h : X.Eqv β) : HomOn X.C β := fun a ha b _ ↦ h.mul a ha b

theorem Dft.ext (h : X.Dft β f) (h' : X.Dft β f') : f = f' := by
  funext ⟨a, b⟩
  obtain ⟨x, rfl⟩ := X.surj a
  obtain ⟨y, rfl⟩ := X.surj b
  rw [h, h']

theorem Dft.cont (h : X.Dft β f) (hβ : Continuous β) : Continuous f := by
  refine ((X.isOpenMap.prodMap X.isOpenMap).isQuotientMap (X.cont.prodMap X.cont)
    (X.surj.prodMap X.surj)).continuous_iff.2 ?_
  have : f ∘ Prod.map X.θ X.θ = cb β := funext fun p ↦ h p.1 p.2
  rw [this]
  exact ((hβ.comp continuous_fst).add (hβ.comp continuous_snd)).sub
    (hβ.comp (continuous_fst.mul continuous_snd))

theorem Dft.coc (h : X.Dft β f) : IsCoc f := fun a b c ↦ by
  obtain ⟨x, rfl⟩ := X.surj a
  obtain ⟨y, rfl⟩ := X.surj b
  obtain ⟨z, rfl⟩ := X.surj c
  rw [← map_mul, ← map_mul, h, h, h, h]
  exact isCoc_cb β x y z

/-- A continuous character of `C` vanishes on `D`. -/
theorem d_zero [T2Space A] {χ : E → I} (h : HomOn X.C χ) (hc : ContinuousOn χ X.C) {d : E}
    (hd : d ∈ X.D) : χ d = 0 := by
  have h1 : ⁅X.C, X.C⁆ ≤ h.ker := Subgroup.commutator_le.2 fun a ha b hb ↦ by
    rw [commutatorElement_def]
    refine ⟨mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb), ?_⟩
    rw [h _ (mul_mem (mul_mem ha hb) (inv_mem ha)) _ (inv_mem hb),
      h _ (mul_mem ha hb) _ (inv_mem ha), h _ ha _ hb, h.inv ha, h.inv hb]
    abel
  have hcl : IsClosed (X.C ∩ χ ⁻¹' {0}) :=
    hc.preimage_isClosed_of_isClosed X.isClosed_C isClosed_singleton
  exact (closure_minimal (t := X.C ∩ χ ⁻¹' {0}) (fun x hx ↦ h1 hx) hcl hd).2

theorem conj_mem' (e : E) {c : E} (hc : c ∈ X.C) : e * c * e⁻¹ ∈ X.C :=
  X.θ.normal_ker.conj_mem _ hc e

theorem conj_eq [T2Space A] (hcen : X.Cen) {χ : E → I} (h : HomOn X.C χ)
    (hc : ContinuousOn χ X.C) (e : E) {c : E} (hcc : c ∈ X.C) : χ (e * c * e⁻¹) = χ c := by
  have := d_zero h hc (hcen e c hcc)
  rw [h _ (conj_mem' e hcc) _ (inv_mem hcc), h.inv hcc] at this
  exact add_neg_eq_zero.1 this

theorem exists_dft [T2Space A] (hcen : X.Cen) (h : X.Eqv β) : ∃ f, X.Dft β f := by
  have key : ∀ x x' y y', X.θ x = X.θ x' → X.θ y = X.θ y' → cb β (x, y) = cb β (x', y') := by
    intro x x' y y' hx hy
    have h1 : x' * x⁻¹ ∈ X.C := by simp [hx]
    have h2 : y' * y⁻¹ ∈ X.C := by simp [hy]
    obtain ⟨c, hc, rfl⟩ : ∃ c ∈ X.C, x' = c * x := ⟨_, h1, by group⟩
    obtain ⟨d, hd, rfl⟩ : ∃ d ∈ X.C, y' = d * y := ⟨_, h2, by group⟩
    simp only [cb]
    rw [show c * x * (d * y) = c * ((x * d * x⁻¹) * (x * y)) by group, h.mul c hc, h.mul c hc,
      h.mul d hd, h.mul _ (conj_mem' x hd), conj_eq hcen h.hom h.cont.continuousOn x hd]
    abel
  exact ⟨fun p ↦ cb β (X.sec p.1, X.sec p.2), fun x y ↦ key _ _ _ _ (X.θ_sec _) (X.θ_sec _)⟩

theorem Eqv.sub (h : X.Eqv β) (h' : X.Eqv β') : X.Eqv fun e ↦ β e - β' e :=
  ⟨h.cont.sub h'.cont, fun c hc e ↦ by rw [h.mul c hc, h'.mul c hc]; abel⟩

theorem Eqv.nsmul (h : X.Eqv β) (j : ℕ) : X.Eqv fun e ↦ j • β e :=
  ⟨h.cont.const_smul j, fun c hc e ↦ by rw [h.mul c hc, smul_add]⟩

theorem Dft.sub (h : X.Dft β f) (h' : X.Dft β' f') :
    X.Dft (fun e ↦ β e - β' e) fun p ↦ f p - f' p := fun x y ↦ by
  simp only [h x y, h' x y, cb]; abel

theorem Dft.nsmul (h : X.Dft β f) (j : ℕ) : X.Dft (fun e ↦ j • β e) fun p ↦ j • f p :=
  fun x y ↦ by simp only [h x y, cb, smul_sub, smul_add]

/-- If `β` vanishes on `C`, its defect is a coboundary. -/
theorem Dft.cob (h : X.Dft β f) (hβ : X.Eqv β) (h0 : ∀ c ∈ X.C, β c = 0) :
    ∃ b : A → I, Continuous b ∧ f = cb b := by
  have key : ∀ x, β (X.sec (X.θ x)) = β x := fun x ↦ by
    have hc : X.sec (X.θ x) * x⁻¹ ∈ X.C := by simp
    have := hβ.mul _ hc x
    rwa [inv_mul_cancel_right, h0 _ hc, zero_add] at this
  refine ⟨fun a ↦ β (X.sec a), X.quot.continuous_iff.2 ?_, h.ext fun x y ↦ ?_⟩
  · convert hβ.cont using 1; exact funext key
  · simp only [cb, ← map_mul, key]

/-- If the defect is a coboundary, `β` vanishes on `C`. -/
theorem Dft.zero (hinj : X.Inj) (h : X.Dft β f) (hβ : X.Eqv β) {b : A → I}
    (hb : Continuous b) (e : f = cb b) : ∀ c ∈ X.C, β c = 0 := by
  subst e
  have h1 : b 1 = 0 := by simpa [cb, hβ.hom.one] using h 1 1
  intro c hc
  have := hinj (fun e ↦ β e - b (X.θ e)) (hβ.cont.sub (hb.comp X.cont)) (fun x y ↦ by
    have := h x y
    simp only [cb] at this
    simp only [map_mul]
    rw [← sub_eq_zero] at this ⊢
    rw [← this]; abel) c hc
  simpa [MonoidHom.mem_ker.1 hc, h1] using this

/-- A continuous character of `C` has open kernel. -/
theorem exists_open_ker {χ : E → I} (h : HomOn X.C χ) (hc : ContinuousOn χ X.C) :
    ∃ U : Subgroup E, IsOpen (U : Set E) ∧ U ≤ X.Kh ∧ ∀ c ∈ X.C, c ∈ U → χ c = 0 := by
  obtain ⟨W, hW, e⟩ := continuousOn_iff'.1 hc _ isOpen_small
  have h1 : (1 : E) ∈ W := (e.le (show (1 : E) ∈ χ ⁻¹' {x | ‖x‖ < 1 / 4} ∩ X.C from
      ⟨by simp [h.one], one_mem _⟩)).1
  have hWχ : ∀ c ∈ X.C, c ∈ W → ‖χ c‖ < 1 / 4 := fun c hc hcw ↦ (e.ge ⟨hcw, hc⟩).1
  obtain ⟨U, hU, hle, hsub⟩ := X.exists_open_le (hW.mem_nhds h1) X.isOpen_Kh
  exact ⟨U, hU, hle, fun c hc hcU ↦ eq_zero_of_small_on χ (H := X.C ⊓ U)
    (fun a ha b hb ↦ h a ha.1 b hb.1) (fun a ha ↦ hWχ a ha.1 (hsub ha.2)) ⟨hc, hcU⟩⟩

/-- Every continuous character of `C` extends to an equivariant cochain. -/
theorem exists_eqv [T2Space A] (hcen : X.Cen) {χ : E → I} (h : HomOn X.C χ)
    (hc : ContinuousOn χ X.C) : ∃ β, X.Eqv β ∧ ∀ c ∈ X.C, β c = χ c := by
  obtain ⟨U, hU, -, hχ⟩ := exists_open_ker h hc
  let r : A → E := fun a ↦ X.sec (QuotientGroup.mk (s := U.map X.θ) a).out
  have hr : ∀ e, ∃ u ∈ U, e * (r (X.θ e) * u)⁻¹ ∈ X.C := fun e ↦ by
    obtain ⟨u, hu, hue⟩ := QuotientGroup.eq.1 (QuotientGroup.out_eq'
      (QuotientGroup.mk (s := U.map X.θ) (X.θ e)))
    refine ⟨u, hu, ?_⟩
    simp only [r, MonoidHom.mem_ker, map_mul, map_inv, θ_sec, hue, mul_inv_cancel_left,
      mul_inv_cancel]
  have hru : ∀ e, ∀ v ∈ U, r (X.θ (e * v)) = r (X.θ e) := fun e v hv ↦ by
    simp only [r]
    rw [QuotientGroup.eq.2 (show (X.θ (e * v))⁻¹ * X.θ e ∈ U.map X.θ from
      ⟨v⁻¹, inv_mem hv, by simp⟩)]
  choose u hu hcu using hr
  let β : E → I := fun e ↦ χ (e * (r (X.θ e) * u e)⁻¹)
  have hβ : ∀ e, ∀ v ∈ U, e * (r (X.θ e) * v)⁻¹ ∈ X.C → β e = χ (e * (r (X.θ e) * v)⁻¹) := by
    intro e v hv hcv
    have hd : u e * v⁻¹ ∈ X.C := by
      rw [MonoidHom.mem_ker, map_mul, map_inv]
      have e1 : X.θ (u e) = X.θ v := by
        have a1 := MonoidHom.mem_ker.1 (hcu e)
        have a2 := MonoidHom.mem_ker.1 hcv
        simp only [map_mul, map_inv, mul_inv_eq_one] at a1 a2
        exact mul_left_cancel (a1.symm.trans a2)
      rw [e1, mul_inv_cancel]
    have := conj_eq hcen h hc (r (X.θ e)) hd
    rw [hχ _ hd (mul_mem (hu e) (inv_mem hv))] at this
    change χ _ = _
    rw [← add_zero (χ (e * (r (X.θ e) * u e)⁻¹)), ← this, ← h _ (hcu e) _ (conj_mem' _ hd)]
    congr 1; group
  have hmul : ∀ c ∈ X.C, ∀ e, β (c * e) = χ c + β e := fun c hc e ↦ by
    have hθ : X.θ (c * e) = X.θ e := by rw [map_mul, MonoidHom.mem_ker.1 hc, one_mul]
    have := mul_mem hc (hcu e)
    rw [← mul_assoc] at this
    rw [hβ (c * e) (u e) (hu e) (by rwa [hθ]), hθ, mul_assoc, h c hc _ (hcu e)]
  have hcont : Continuous β := continuous_iff_continuousAt.2 fun e ↦
    (continuousAt_const (y := β e)).congr (mem_of_superset (coset_mem_nhds hU e) fun e' he' ↦ by
      obtain ⟨v, hv, rfl⟩ : ∃ v ∈ U, e' = e * v := ⟨_, he', by group⟩
      have := hcu e
      rw [show e * (r (X.θ e) * u e)⁻¹ = e * v * (r (X.θ e) * (u e * v))⁻¹ by group] at this
      change β e = β (e * v)
      rw [hβ (e * v)
 (u e * v) (mul_mem (hu e) hv) (by rwa [hru e v hv]), hru e v hv]
      change χ _ = χ _
      congr 1; group)
  have h2 : ∀ c ∈ X.C, β c - β 1 = χ c := fun c hc ↦ by
    have := hmul c hc 1
    rw [mul_one] at this
    rw [this, add_sub_cancel_right]
  exact ⟨fun e ↦ β e - β 1, ⟨hcont.sub continuous_const, fun c hc e ↦ by
    rw [h2 c hc, hmul c hc, add_sub_assoc]⟩, h2⟩

end Cov

end

end KernelCore.Br
end
