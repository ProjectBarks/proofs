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

public import ThinPart.LieArith.FamCount
public import ThinPart.LieArith.IntTrace

@[expose] public section

set_option linter.all false

/-!
# Overgroups of finite index preserve a common lattice

The argument of Ramanathan and Borel (J. reine angew. Math. 224 (1966), Theorem 5). Let
`ρ : Γ →* Matrix n n K` be a representation over a number field whose image spans the full
matrix algebra. If every element of `Γ` has a positive power whose image is integral over `ℤ`
(for instance, if a subgroup of finite index preserves a lattice), then all traces are
integral, the `𝓞 K`-span of `ρ(Γ)` is finitely generated, and `Γ` preserves a lattice in `K^n`.
-/

set_option autoImplicit false
set_option linter.all false

namespace LieArith

open NumberField Module Finset Matrix

noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : Type*} [Fintype n] [DecidableEq n]
  {Γ : Type*} [Group Γ] (ρ : Γ →* Matrix n n K)

/-- If a positive power of a matrix is integral, its trace is integral. -/
theorem isIntegral_trace_of_pow {M : Matrix n n K} {r : ℕ} (hr : 0 < r)
    (h : IsIntegral ℤ (M ^ r)) : IsIntegral ℤ M.trace :=
  isIntegral_trace_of_isIntegral (IsIntegral.of_pow hr h)

/-- A matrix preserving a lattice over `𝓞 K` is integral over `ℤ`. -/
theorem isIntegral_int_of_preserves {L : Submodule (𝓞 K) (n → K)} (hL : L.FG)
    (hspan : Submodule.span K (L : Set (n → K)) = ⊤) {M : Matrix n n K}
    (hM : ∀ v ∈ L, M *ᵥ v ∈ L) : IsIntegral ℤ M :=
  isIntegral_trans _ (isIntegral_of_preserves hL hspan hM)

/-- Every element has a positive power in a subgroup of finite index. -/
theorem exists_pow_mem_of_finiteIndex (H : Subgroup Γ) [H.FiniteIndex] (γ : Γ) :
    ∃ r : ℕ, 0 < r ∧ γ ^ r ∈ H :=
  let ⟨r, hr, _, h⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (Subgroup.FiniteIndex.index_ne_zero (H := H)) γ
  ⟨r, hr, h⟩

theorem repLat_mul_mem {x y : Matrix n n K} (hx : x ∈ repLat ρ) (hy : y ∈ repLat ρ) :
    x * y ∈ repLat ρ := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨γ, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨δ, rfl⟩ := hy; rw [← map_mul]; exact mem_repLat ρ _
    | zero => rw [mul_zero]; exact zero_mem _
    | add y z _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
    | smul c y _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h
  | zero => rw [zero_mul]; exact zero_mem _
  | add x z _ _ h1 h2 => rw [add_mul]; exact add_mem h1 h2
  | smul c x _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h

theorem one_mem_repLat : (1 : Matrix n n K) ∈ repLat ρ := map_one ρ ▸ mem_repLat ρ 1

variable {ρ}

/-- A spanning family inside the image of `ρ`. -/
theorem exists_good_family (hρ : ∀ γ, IsIntegral ℤ (ρ γ).trace)
    (hspan : Submodule.span K (Set.range ρ) = ⊤) :
    ∃ g : n × n → Γ, Good fun i => ρ (g i) := by
  obtain ⟨b, hb, hd⟩ := OrbitGeom.exists_disc_ne_zero hspan
  choose g hg using hb
  obtain rfl : (fun i => ρ (g i)) = b := funext hg
  exact ⟨g, good_of_rep ρ hρ hd⟩

/-- A fixed multiple of the lattice spanned by `ρ(Γ)` lies in the span of a spanning
family. -/
theorem det_smul_repLat_mem (hρ : ∀ γ, IsIntegral ℤ (ρ γ).trace) {b : n × n → Matrix n n K}
    (hb : Good b) (hmem : ∀ i, b i ∈ repLat ρ) {x : Matrix n n K} (hx : x ∈ repLat ρ) :
    (igram b).det • x ∈ Submodule.span (𝓞 K) (Set.range b) := by
  have := det_smul_mem_span (β := mtrForm) (fbasis hb.1) (igram b)
    (by rw [coe_fbasis]; exact map_igram hb) (x := x) fun k =>
      ⟨⟨_, intLat_repLat ρ hρ x hx (b k) (hmem k)⟩, by rw [coe_fbasis]; rfl⟩
  rwa [coe_fbasis] at this

/-- **The order spanned by an irreducible group with integral traces is finitely
generated.** -/
theorem fg_repLat (hρ : ∀ γ, IsIntegral ℤ (ρ γ).trace)
    (hspan : Submodule.span K (Set.range ρ) = ⊤) : (repLat ρ).FG := by
  obtain ⟨g, hg⟩ := exists_good_family hρ hspan
  let f : Matrix n n K →ₗ[𝓞 K] Matrix n n K :=
    DistribSMul.toLinearMap (𝓞 K) (Matrix n n K) (igram fun i => ρ (g i)).det
  have hf : Function.Injective f := fun x y h => by
    have h' : (igram fun i => ρ (g i)).det • x = (igram fun i => ρ (g i)).det • y := h
    rw [← algebraMap_smul K _ x, ← algebraMap_smul K _ y] at h'
    have : algebraMap (𝓞 K) K (igram fun i => ρ (g i)).det = _ := coe_det_igram hg
    rw [this] at h'
    exact smul_right_injective _ hg.1 h'
  refine Submodule.fg_of_fg_map_injective f hf ?_
  have hfg : (Submodule.span (𝓞 K) (Set.range fun i => ρ (g i))).FG :=
    Submodule.fg_span (Set.finite_range _)
  refine hfg.of_le ?_
  rintro _ ⟨x, hx, rfl⟩
  exact det_smul_repLat_mem hρ hg (fun i => mem_repLat ρ _) hx

variable (ρ) in
/-- The lattice in `K^n` generated by the standard basis under `ρ(Γ)`. -/
def vecLat : Submodule (𝓞 K) (n → K) :=
  ⨆ j : n, (repLat ρ).map
    ((LinearMap.applyₗ (R := K) (Pi.single j (1 : K)) ∘ₗ
      (Matrix.toLin' : Matrix n n K ≃ₗ[K] _).toLinearMap).restrictScalars (𝓞 K))

theorem mulVec_single_mem_vecLat {x : Matrix n n K} (hx : x ∈ repLat ρ) (j : n) :
    x *ᵥ Pi.single j 1 ∈ vecLat ρ :=
  Submodule.mem_iSup_of_mem j ⟨x, hx, rfl⟩

theorem fg_vecLat (h : (repLat ρ).FG) : (vecLat ρ).FG :=
  Submodule.fg_iSup _ fun _ => h.map _

theorem mulVec_mem_vecLat (γ : Γ) {v : n → K} (hv : v ∈ vecLat ρ) : ρ γ *ᵥ v ∈ vecLat ρ := by
  have : vecLat ρ ≤ (vecLat ρ).comap ((toLin' (ρ γ)).restrictScalars (𝓞 K)) := by
    refine iSup_le fun j => ?_
    rintro _ ⟨x, hx, rfl⟩
    change ρ γ *ᵥ (x *ᵥ Pi.single j 1) ∈ vecLat ρ
    rw [mulVec_mulVec]
    exact mulVec_single_mem_vecLat (repLat_mul_mem ρ (mem_repLat ρ γ) hx) j
  exact this hv

theorem single_mem_vecLat (j : n) : (Pi.single j 1 : n → K) ∈ vecLat ρ := by
  have := mulVec_single_mem_vecLat (one_mem_repLat ρ) j
  rwa [one_mulVec] at this

theorem span_vecLat : Submodule.span K (vecLat ρ : Set (n → K)) = ⊤ := by
  rw [eq_top_iff, ← (Pi.basisFun K n).span_eq]
  refine Submodule.span_mono ?_
  rintro _ ⟨j, rfl⟩
  simpa using single_mem_vecLat (ρ := ρ) j

/-- **An irreducible group in which every element has an integral power preserves a
lattice.** -/
theorem exists_lattice_of_pow (hspan : Submodule.span K (Set.range ρ) = ⊤)
    (hpow : ∀ γ, ∃ r : ℕ, 0 < r ∧ IsIntegral ℤ (ρ γ ^ r)) :
    (∀ γ, IsIntegral ℤ (ρ γ).trace) ∧ (repLat ρ).FG ∧
      ∃ L : Submodule (𝓞 K) (n → K), L.FG ∧ Submodule.span K (L : Set (n → K)) = ⊤ ∧
        ∀ γ, ∀ v ∈ L, ρ γ *ᵥ v ∈ L := by
  have hρ : ∀ γ, IsIntegral ℤ (ρ γ).trace := fun γ =>
    let ⟨_, hr, h⟩ := hpow γ; isIntegral_trace_of_pow hr h
  have hfg := fg_repLat hρ hspan
  exact ⟨hρ, hfg, vecLat ρ, fg_vecLat hfg, span_vecLat, fun γ _ hv => mulVec_mem_vecLat γ hv⟩

/-- **Ramanathan–Borel.** If a subgroup `H` of finite index in `Γ` preserves a lattice and
`ρ(Γ)` spans the full matrix algebra, then all traces of `ρ(Γ)` are integral and `Γ` preserves
a lattice. -/
theorem exists_lattice_of_finiteIndex (hspan : Submodule.span K (Set.range ρ) = ⊤)
    (H : Subgroup Γ) [H.FiniteIndex] {L₀ : Submodule (𝓞 K) (n → K)} (hL : L₀.FG)
    (hL₀ : Submodule.span K (L₀ : Set (n → K)) = ⊤) (hH : ∀ h ∈ H, ∀ v ∈ L₀, ρ h *ᵥ v ∈ L₀) :
    (∀ γ, IsIntegral ℤ (ρ γ).trace) ∧ (repLat ρ).FG ∧
      ∃ L : Submodule (𝓞 K) (n → K), L.FG ∧ Submodule.span K (L : Set (n → K)) = ⊤ ∧
        ∀ γ, ∀ v ∈ L, ρ γ *ᵥ v ∈ L :=
  exists_lattice_of_pow hspan fun γ =>
    let ⟨r, hr, h⟩ := exists_pow_mem_of_finiteIndex H γ
    ⟨r, hr, by rw [← map_pow]; exact isIntegral_int_of_preserves hL hL₀ (hH _ h)⟩

end

end LieArith
