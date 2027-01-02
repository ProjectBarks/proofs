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

public import ThinPart.OrbitGeom.TEmb
public import ThinPart.OrbitGeom.TMap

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

variable {G M X Y ι : Type} [Group G] [Fintype G] [AddCommGroup M] [Module.Free ℤ M]
  [Module.Finite ℤ M] [MulAction G X] [Fintype X] [MulAction G Y] [Fintype Y] [Fintype ι]

/-- The upper lattice `(Z ⊗ ℤ[G]^t)^G`. -/
abbrev up (G ι : Type) [Group G] [Fintype G] [MulAction G X] (Z : AddSubgroup (X → ℤ)) :
    AddSubgroup (X → ι → G → ℤ) := tinv (fact G ι) Z

namespace Emb
variable {a : Act G M} (E : Emb a ι) {Z Z₁ : AddSubgroup (X → ℤ)} {W W₁ : AddSubgroup (Y → ℤ)}

theorem lmap_lo {φ : (X → ℤ) →+ (Y → ℤ)} (h : LHom G Z φ) (h' : ∀ z ∈ Z, φ z ∈ W) :
    (E.lo Z).map (lmap φ) ≤ E.lo W := by
  rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩; exact ⟨_, h.tinv_mem h' a hf, (lmap_tmap φ E.j f).symm⟩

theorem lmap_nlo {φ : (X → ℤ) →+ (Y → ℤ)} (h : LHom G Z φ) (h' : ∀ z ∈ Z, φ z ∈ W) :
    (E.nlo Z).map (lmap φ) ≤ E.nlo W := by
  rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩; exact ⟨_, h.tnrm_mem h' a hf, (lmap_tmap φ E.j f).symm⟩

theorem lo_map {n : ℕ} (I : Iso G Z W n) (hn : n ≠ 0) :
    E.lo (Z.map I.f) = (E.lo Z).map (lmap I.f) := by
  rw [lo, lo, ← I.map_tinv a hn, map_map, map_map]
  congr 1; exact AddMonoidHom.ext fun f => (lmap_tmap I.f E.j f).symm

theorem h_map {n : ℕ} (I : Iso G Z W n) (hn : n ≠ 0) : E.h (Z.map I.f) = E.h Z := by
  rw [Emb.h, Emb.h, lo_map E I hn, ← I.map_tinv _ hn]
  exact idx_map_of_inj _ (E.lo_le Z) fun f hf => I.linj hn hf.1

/-- Isogeny invariance across ambient spaces. -/
theorem h_iso {c n : ℕ} (ha : Good a (Fintype.card ι) c) (I : Iso G Z W n) (hn : n ≠ 0)
    (hZ : (pact G X ℤ).Stable Z) (hW : (pact G Y ℤ).Stable W) :
    E.h W ≤ E.h Z * (n ^ finrank ℤ W) ^ kloss G c ∧
      E.h Z ≤ E.h W * (n ^ finrank ℤ W) ^ kloss G c := by
  obtain ⟨i1, i2⟩ := I.idx_le hn
  obtain ⟨c1, c2⟩ := E.h_cmp ha hW (I.stable_map hZ) I.map_le i1
  rw [E.h_map I hn] at c1 c2
  have := Nat.pow_le_pow_left i2 (kloss G c)
  exact ⟨c1.trans (Nat.mul_le_mul_left _ this), c2.trans (Nat.mul_le_mul_left _ this)⟩

/-- The number of classes of `Z₁`-valued divisors modulo `Z`-valued principal divisors. -/
def h₁ (Z Z₁ : AddSubgroup (X → ℤ)) : ℕ := (E.lo Z).relIndex (up G ι Z₁)

theorem h₁_ne_zero (hle : Z₁ ≤ Z) : E.h₁ Z Z₁ ≠ 0 :=
  fun h => E.h_ne_zero Z (relIndex_eq_zero_of_le_right (tinv_mono (fact G ι) hle) h)

/-- **Loss bound.** If `Z₁` is the preimage of `W₁` under `φ : Z → W` and `W = φ Z + W₁`,
the classes lost in passing from `Z` to `Z₁` are controlled by `W`. -/
theorem h_le_h₁_mul {φ : (X → ℤ) →+ (Y → ℤ)} (h : LHom G Z φ) (h' : ∀ z ∈ Z, φ z ∈ W)
    (hZ : (pact G X ℤ).Stable Z) (hW : (pact G Y ℤ).Stable W) (hW₁ : (pact G Y ℤ).Stable W₁)
    (hs : ∀ w ∈ W, ∃ z ∈ Z, w - φ z ∈ W₁) (hle : Z₁ ≤ Z) (hk : ∀ z ∈ Z, φ z ∈ W₁ → z ∈ Z₁) :
    E.h Z ≤ E.h₁ Z Z₁ * (up G ι W₁ ⊔ E.nlo W).relIndex (up G ι W) := by
  rw [Emb.h, h₁, ← relIndex_mul_relIndex (E.lo Z) (up G ι Z₁ ⊔ E.lo Z) _
    le_sup_right (sup_le (tinv_mono (fact G ι) hle) (E.lo_le Z)), relIndex_sup_right]
  refine Nat.mul_le_mul_left _ ?_
  have h0 : (E.nlo W).relIndex (up G ι W) ≠ 0 := by
    rw [← relIndex_mul_relIndex _ _ _ (E.nlo_le hW) (E.lo_le W), nlo, lo,
      relIndex_map_map_of_injective _ _ (tmap_inj E.inj)]
    exact mul_ne_zero (idx_tnrm_ne_zero a W) (E.h_ne_zero W)
  have lift : ∀ v ∈ ten W M, ∃ w ∈ ten Z M, v - lmap φ w ∈ ten W₁ M := fun v hv =>
    ten_ind (fun v => ∃ w ∈ ten Z M, v - lmap φ w ∈ ten W₁ M) ⟨0, zero_mem _, by simp⟩
      (fun z hz m => by
        obtain ⟨z', hz', e⟩ := hs z hz
        exact ⟨_, pure_mem hz' m, by
          rw [lmap_pure, show pure z m - pure (φ z') m = pure (z - φ z') m by
            ext; simp [pure, sub_smul]]
          exact pure_mem e m⟩)
      (fun v v' ⟨w, hw, e⟩ ⟨w', hw', e'⟩ => ⟨_, add_mem hw hw', by
        rw [map_add, add_sub_add_comm]; exact add_mem e e'⟩) hv
  refine (IdxLe.of_map (n := (up G ι W₁ ⊔ E.nlo W).relIndex (up G ι W)) (lmap φ)
    ⟨fun h => h0 (relIndex_eq_zero_of_le_left le_sup_right h), le_rfl⟩
    (fun f hf => h.tinv_mem h' _ hf) fun f hf e => ?_).2
  obtain ⟨u, hu, _, ⟨_, ⟨v, hv, rfl⟩, rfl⟩, e⟩ := mem_sup.1 e
  obtain ⟨w, hw, e'⟩ := lift v hv
  have g1 := nrm_mem_tinv a hZ hw
  have g2 := E.hom.tinv_mem g1
  have g3 := sub_mem hf g2
  have g4 : lmap φ (f - tmap E.j ((a.diag X).nrm ⊤ w)) ∈ ten W₁ _ := by
    have := (nrm_mem_tinv (fact G ι) hW₁ (tmap_mem E.j e')).1
    rw [map_sub, map_sub, ← E.hom.diag.nrm, ← E.hom.diag.nrm, ← h.nrm a hw, ← lmap_tmap] at this
    rw [map_sub, ← e, add_sub_assoc]
    exact add_mem hu.1 this
  exact mem_sup.2 ⟨_, ⟨fun l => hk _ (g3.1 l) (mem_ten_comap.2 g4 l), g3.2⟩, _, ⟨_, g1, rfl⟩,
    sub_add_cancel _ _⟩

end Emb

end

end OrbitGeom.Tor
