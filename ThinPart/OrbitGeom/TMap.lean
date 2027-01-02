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

public import ThinPart.OrbitGeom.TNrm

@[expose] public section

set_option linter.all false

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option autoImplicit false
set_option linter.style.openClassical false

namespace OrbitGeom.Tor

open Module
open scoped Classical

noncomputable section

open AddSubgroup

variable {G M X Y W : Type} [Group G] [Fintype G] [AddCommGroup M] [Module.Free ℤ M]
  [Module.Finite ℤ M] [MulAction G X] [Fintype X] [MulAction G Y] [Fintype Y]
  [MulAction G W] [Fintype W]

/-- The map `φ ⊗ M`. -/
def lmap (φ : (X → ℤ) →+ (Y → ℤ)) : (X → M) →+ (Y → M) where
  toFun f := ∑ j, pure (φ (ctr (co (bas M) j) f)) (bas M j)
  map_zero' := by ext y; simp [pure]
  map_add' f g := by ext y; simp [pure, add_smul, Finset.sum_add_distrib]

theorem ctr_pure (l : M →+ ℤ) (z : X → ℤ) (m : M) : ctr l (pure z m) = l m • z := by
  ext x; simp [ctr_app, pure, mul_comm]

theorem pure_sum {κ : Type} (s : Finset κ) (z : κ → X → ℤ) (m : M) :
    pure (∑ i ∈ s, z i) m = ∑ i ∈ s, pure (z i) m := by
  ext x; simp [pure, Finset.sum_smul]

theorem lmap_pure (φ : (X → ℤ) →+ (Y → ℤ)) (z : X → ℤ) (m : M) :
    lmap φ (pure z m) = pure (φ z) m := by
  change ∑ j, pure (φ (ctr (co (bas M) j) (pure z m))) (bas M j) = _
  conv_rhs => rw [← (bas M).sum_repr m]
  ext y
  simp only [ctr_pure, map_zsmul, pure, Finset.sum_apply, Finset.smul_sum, Pi.smul_apply,
    smul_eq_mul, mul_smul]
  exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

theorem ctr_lmap (φ : (X → ℤ) →+ (Y → ℤ)) (l : M →+ ℤ) (f : X → M) :
    ctr l (lmap φ f) = φ (ctr l f) := by
  conv_rhs => rw [expand (bas M) f]
  change ctr l (∑ j, pure (φ (ctr (co (bas M) j) f)) (bas M j)) = _
  simp only [map_sum, ctr_pure, map_zsmul]

theorem ext_ctr {f g : X → M} (h : ∀ l, ctr l f = ctr l g) : f = g := by
  rw [expand (bas M) f, expand (bas M) g]; simp only [h]

theorem lmap_mem {φ : (X → ℤ) →+ (Y → ℤ)} {Z : AddSubgroup (X → ℤ)} {Z' : AddSubgroup (Y → ℤ)}
    (h : ∀ z ∈ Z, φ z ∈ Z') {f : X → M} (hf : f ∈ ten Z M) : lmap φ f ∈ ten Z' M := fun l => by
  rw [ctr_lmap]; exact h _ (hf l)

theorem lmap_congr {φ ψ : (X → ℤ) →+ (Y → ℤ)} {Z : AddSubgroup (X → ℤ)}
    (h : ∀ z ∈ Z, φ z = ψ z) {f : X → M} (hf : f ∈ ten Z M) : lmap φ f = lmap ψ f :=
  ext_ctr fun l => by rw [ctr_lmap, ctr_lmap, h _ (hf l)]

theorem lmap_comp (φ : (X → ℤ) →+ (Y → ℤ)) (ψ : (Y → ℤ) →+ (W → ℤ)) (f : X → M) :
    lmap (ψ.comp φ) f = lmap ψ (lmap φ f) := ext_ctr fun l => by simp only [ctr_lmap]; rfl

theorem lmap_id (f : X → M) : lmap (AddMonoidHom.id _) f = f := ext_ctr fun l => ctr_lmap _ _ _

theorem lmap_nsmul (n : ℕ) (f : X → M) : lmap (nsmulAddMonoidHom n) f = n • f :=
  ext_ctr fun l => by rw [ctr_lmap, map_nsmul]; rfl

theorem lmap_add (φ ψ : (X → ℤ) →+ (Y → ℤ)) (f : X → M) : lmap (φ + ψ) f = lmap φ f + lmap ψ f :=
  ext_ctr fun l => by rw [map_add, ctr_lmap, ctr_lmap, ctr_lmap]; rfl

theorem lmap_tmap {N : Type} [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
    (φ : (X → ℤ) →+ (Y → ℤ)) (j : M →+ N) (f : X → M) :
    lmap φ (tmap j f) = tmap j (lmap φ f) := ext_ctr fun l => by
  rw [ctr_lmap]; exact (ctr_lmap φ (l.comp j) f).symm

theorem ctr_diag (a : Act G M) (l : M →+ ℤ) (g : G) (f : X → M) :
    ctr l (a.diag X g f) = pact G X ℤ g (ctr (l.comp (a g)) f) := rfl

/-- Equivariance of `φ` on `Z`. -/
def LHom (G : Type) [Group G] [MulAction G X] [MulAction G Y] (Z : AddSubgroup (X → ℤ))
    (φ : (X → ℤ) →+ (Y → ℤ)) : Prop :=
  ∀ g, ∀ z ∈ Z, φ (pact G X ℤ g z) = pact G Y ℤ g (φ z)

theorem LHom.diag {φ : (X → ℤ) →+ (Y → ℤ)} {Z : AddSubgroup (X → ℤ)} (h : LHom G Z φ)
    (a : Act G M) (g : G) {f : X → M} (hf : f ∈ ten Z M) :
    lmap φ (a.diag X g f) = a.diag Y g (lmap φ f) := ext_ctr fun l => by
  rw [ctr_lmap, ctr_diag, ctr_diag, ctr_lmap, h g _ (hf _)]

theorem LHom.nrm {φ : (X → ℤ) →+ (Y → ℤ)} {Z : AddSubgroup (X → ℤ)} (h : LHom G Z φ)
    (a : Act G M) {f : X → M} (hf : f ∈ ten Z M) :
    lmap φ ((a.diag X).nrm ⊤ f) = (a.diag Y).nrm ⊤ (lmap φ f) := by
  rw [Act.nrm_app, Act.nrm_app, map_sum]; exact Finset.sum_congr rfl fun g _ => h.diag a g hf

theorem LHom.tinv_mem {φ : (X → ℤ) →+ (Y → ℤ)} {Z : AddSubgroup (X → ℤ)}
    {Z' : AddSubgroup (Y → ℤ)} (h : LHom G Z φ) (h' : ∀ z ∈ Z, φ z ∈ Z') (a : Act G M)
    {f : X → M} (hf : f ∈ tinv a Z) : lmap φ f ∈ tinv a Z' :=
  ⟨lmap_mem h' hf.1, fun g hg => by rw [← h.diag a g hf.1, hf.2 g hg]⟩

theorem LHom.tnrm_mem {φ : (X → ℤ) →+ (Y → ℤ)} {Z : AddSubgroup (X → ℤ)}
    {Z' : AddSubgroup (Y → ℤ)} (h : LHom G Z φ) (h' : ∀ z ∈ Z, φ z ∈ Z') (a : Act G M)
    {f : X → M} (hf : f ∈ tnrm a Z) : lmap φ f ∈ tnrm a Z' := by
  obtain ⟨f, hf, rfl⟩ := hf; exact ⟨_, lmap_mem h' hf, (h.nrm a hf).symm⟩

/-- An isogeny between lattices in possibly different ambient spaces. -/
structure Iso (G : Type) [Group G] [MulAction G X] [MulAction G Y] (Z : AddSubgroup (X → ℤ))
    (Z' : AddSubgroup (Y → ℤ)) (n : ℕ) where
  f : (X → ℤ) →+ (Y → ℤ)
  b : (Y → ℤ) →+ (X → ℤ)
  hf : LHom G Z f
  hb : LHom G Z' b
  mf : ∀ z ∈ Z, f z ∈ Z'
  mb : ∀ z ∈ Z', b z ∈ Z
  bf : ∀ z ∈ Z, b (f z) = n • z
  fb : ∀ z ∈ Z', f (b z) = n • z

namespace Iso
variable {Z : AddSubgroup (X → ℤ)} {Z' : AddSubgroup (Y → ℤ)} {n : ℕ} (I : Iso G Z Z' n)

theorem lbf {f : X → M} (hf : f ∈ ten Z M) : lmap I.b (lmap I.f f) = n • f := by
  rw [← lmap_comp, ← lmap_nsmul]; exact lmap_congr I.bf hf

theorem lfb {f : Y → M} (hf : f ∈ ten Z' M) : lmap I.f (lmap I.b f) = n • f := by
  rw [← lmap_comp, ← lmap_nsmul]; exact lmap_congr I.fb hf

def symm : Iso G Z' Z n := ⟨I.b, I.f, I.hb, I.hf, I.mb, I.mf, I.fb, I.bf⟩

theorem inj (hn : n ≠ 0) {z : X → ℤ} (hz : z ∈ Z) (e : I.f z = 0) : z = 0 :=
  nsmul_cancel' hn (by rw [← I.bf z hz, e, map_zero, smul_zero])

theorem linj (hn : n ≠ 0) {f : X → M} (hf : f ∈ ten Z M) (e : lmap I.f f = 0) : f = 0 :=
  nsmul_cancel' hn (by rw [← I.lbf hf, e, map_zero, smul_zero])

theorem stable_map (hZ : (pact G X ℤ).Stable Z) : (pact G Y ℤ).Stable (Z.map I.f) := by
  rintro g _ ⟨z, hz, rfl⟩; exact ⟨_, hZ g z hz, I.hf g z hz⟩

theorem map_le : Z.map I.f ≤ Z' := map_le_iff_le_comap.2 I.mf

theorem idx_le (hn : n ≠ 0) : IdxLe (Z.map I.f) Z' (n ^ finrank ℤ Z') :=
  (idxLe_of_nsmul hn fun z hz => ⟨_, I.mb z hz, I.fb z hz⟩)

theorem map_ten : (ten Z M).map (lmap I.f) = ten (Z.map I.f) M := by
  refine le_antisymm (map_le_iff_le_comap.2 fun f hf => lmap_mem (Z' := Z.map I.f) (fun z hz => ⟨z, hz, rfl⟩) hf)
    fun f hf => ?_
  choose z hz e using fun j => hf (co (bas M) j)
  refine ⟨∑ j, pure (z j) (bas M j), sum_mem fun j _ => pure_mem (hz j) _, ?_⟩
  rw [expand (bas M) f, map_sum]
  simp only [lmap_pure, e]

theorem map_tinv (a : Act G M) (hn : n ≠ 0) :
    (tinv a Z).map (lmap I.f) = tinv a (Z.map I.f) := by
  refine le_antisymm (map_le_iff_le_comap.2 fun f hf =>
    I.hf.tinv_mem (Z' := Z.map I.f) (fun z hz => ⟨z, hz, rfl⟩) a hf) fun f hf => ?_
  obtain ⟨g, hg, rfl⟩ : f ∈ (ten Z M).map (lmap I.f) := by rw [I.map_ten]; exact hf.1
  refine ⟨g, ⟨hg, fun s hs => nsmul_cancel' hn ?_⟩, rfl⟩
  rw [← map_nsmul, ← I.lbf hg, ← I.hb.diag a s (lmap_mem I.mf hg), hf.2 s hs]

theorem idx_map (a : Act G M) (hn : n ≠ 0) {Z₀ : AddSubgroup (X → ℤ)} (h : Z₀ ≤ Z) :
    (tinv a (Z₀.map I.f)).relIndex (tinv a (Z.map I.f)) = (tinv a Z₀).relIndex (tinv a Z) := by
  let I₀ : Iso G Z₀ (Z₀.map I.f) n :=
    ⟨I.f, I.b, fun g z hz => I.hf g z (h hz), by rintro g _ ⟨z, hz, rfl⟩; exact I.hb g _ (I.mf z (h hz)),
      fun z hz => ⟨z, hz, rfl⟩, by rintro _ ⟨z, hz, rfl⟩; rw [I.bf z (h hz)]; exact nsmul_mem hz _,
      fun z hz => I.bf z (h hz), by rintro _ ⟨z, hz, rfl⟩; exact I.fb _ (I.mf z (h hz))⟩
  rw [← I.map_tinv a hn, ← I₀.map_tinv a hn]
  exact idx_map_of_inj _ (tinv_mono a h) fun f hf => I.linj hn hf.1

end Iso

theorem mem_ten_inf {Z Z' : AddSubgroup (X → ℤ)} {f : X → M} :
    f ∈ ten (Z ⊓ Z') M ↔ f ∈ ten Z M ∧ f ∈ ten Z' M :=
  ⟨fun h => ⟨ten_mono inf_le_left h, ten_mono inf_le_right h⟩, fun h l => ⟨h.1 l, h.2 l⟩⟩

theorem mem_ten_comap {φ : (X → ℤ) →+ (Y → ℤ)} {Z' : AddSubgroup (Y → ℤ)} {f : X → M} :
    f ∈ ten (Z'.comap φ) M ↔ lmap φ f ∈ ten Z' M :=
  ⟨lmap_mem fun _ h => h, fun h l => by rw [mem_comap, ← ctr_lmap]; exact h l⟩

end

end OrbitGeom.Tor
