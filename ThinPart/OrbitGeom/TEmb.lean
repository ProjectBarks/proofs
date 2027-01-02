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
public import ThinPart.OrbitGeom.TCls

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

variable {G M N X ι : Type} [Group G] [Fintype G] [AddCommGroup M] [Module.Free ℤ M]
  [Module.Finite ℤ M] [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
  [MulAction G X] [Fintype X] [Fintype ι]

/-- Equivariance of a homomorphism. -/
def Hom (a : Act G M) (b : Act G N) (j : M →+ N) : Prop := ∀ g x, j (a g x) = b g (j x)

theorem Hom.diag {a : Act G M} {b : Act G N} {j : M →+ N} (h : Hom a b j) :
    Hom (a.diag X) (b.diag X) (tmap j) := fun g f => funext fun x => h g _

theorem Hom.nrm {a : Act G M} {b : Act G N} {j : M →+ N} (h : Hom a b j) (H : Subgroup G)
    (x : M) : j (a.nrm H x) = b.nrm H (j x) := by
  rw [Act.nrm_app, Act.nrm_app, map_sum]; exact Finset.sum_congr rfl fun g _ => h g x

theorem Hom.tinv_mem {a : Act G M} {b : Act G N} {j : M →+ N} (h : Hom a b j)
    {Z : AddSubgroup (X → ℤ)} {f : X → M} (hf : f ∈ tinv a Z) : tmap j f ∈ tinv b Z :=
  ⟨tmap_mem j hf.1, fun g hg => by rw [← h.diag g f, hf.2 g hg]⟩

theorem Hom.map_tnrm {a : Act G M} {b : Act G N} {j : M →+ N} (h : Hom a b j)
    {Z : AddSubgroup (X → ℤ)} {f : X → M} (hf : f ∈ tnrm a Z) : tmap j f ∈ tnrm b Z := by
  obtain ⟨f, hf, rfl⟩ := hf; exact ⟨_, tmap_mem j hf, (h.diag.nrm ⊤ f).symm⟩

theorem tmap_inj {j : M →+ N} (hj : Function.Injective j) : Function.Injective (tmap (X := X) j) :=
  fun _ _ e => funext fun x => hj (congrFun e x)

/-- Evaluation at the identity. -/
def ev (G ι X : Type) [Group G] : (X → ι → G → ℤ) →+ (ι → X → ℤ) where
  toFun f i x := f x i 1
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The invariant tensor with given values at the identity. -/
def ext1 (z : ι → X → ℤ) : X → ι → G → ℤ := fun x i g => z i (g⁻¹ • x)

theorem ev_ext1 (z : ι → X → ℤ) : ev G ι X (ext1 z) = z := by
  ext i x; simp [ev, ext1]

theorem ext1_ev {f : X → ι → G → ℤ} (hf : f ∈ ((fact G ι).diag X).inv) :
    ext1 (ev G ι X f) = f := by
  ext x i g
  conv_rhs => rw [← hf g trivial]
  simp [ext1, ev, Act.diag_app, fact_app]

theorem ev_mem {Z : AddSubgroup (X → ℤ)} {f : X → ι → G → ℤ} (hf : f ∈ ten Z _) (i : ι) :
    ev G ι X f i ∈ Z :=
  hf { toFun := fun d => d i 1, map_zero' := rfl, map_add' := fun _ _ => rfl }

theorem ext1_mem {Z : AddSubgroup (X → ℤ)} (hZ : (pact G X ℤ).Stable Z) {z : ι → X → ℤ}
    (hz : ∀ i, z i ∈ Z) : ext1 z ∈ tinv (fact G ι) Z := by
  refine ⟨?_, fun g _ => ?_⟩
  · have : ext1 (G := G) z = ∑ i, ∑ g : G, pure (pact G X ℤ g (z i)) (Pi.single i (Pi.single g 1)) := by
      ext x i g
      simp only [Finset.sum_apply, pure, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i, Finset.sum_eq_single g]
      · simp [ext1, pact_app]
      · intro h _ hh; simp [hh.symm]
      · simp
      · intro i' _ hi; simp [hi.symm]
      · simp
    rw [this]
    exact sum_mem fun i _ => sum_mem fun g _ => pure_mem (hZ g _ (hz i)) _
  · ext x i h; simp [ext1, Act.diag_app, fact_app, mul_smul]

theorem idx_pi {A : Type} [AddCommGroup A] (T S : AddSubgroup A) :
    (pi Set.univ fun _ : ι => T).relIndex (pi Set.univ fun _ : ι => S) =
      T.relIndex S ^ Fintype.card ι := by
  let q : (pi Set.univ fun _ : ι => S) →+ (ι → S ⧸ T.addSubgroupOf S) :=
    { toFun := fun f i => QuotientAddGroup.mk ⟨f.1 i, f.2 i trivial⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  rw [relIndex_eq_card _ _ q fun f => ⟨fun h i _ =>
      (QuotientAddGroup.eq_zero_iff (N := T.addSubgroupOf S) ⟨f.1 i, f.2 i trivial⟩).1 (congrFun h i),
    fun h => funext fun i => (QuotientAddGroup.eq_zero_iff _).2 ((mem_pi _).1 h i trivial)⟩]
  rw [AddMonoidHom.range_eq_top.2 fun c => ⟨⟨fun i => ((c i).out : S), fun i _ => ((c i).out : S).2⟩,
    funext fun i => QuotientAddGroup.out_eq' _⟩, card_top, Nat.card_fun, Nat.card_eq_fintype_card (α := ι)]
  rfl

theorem map_ev {Z : AddSubgroup (X → ℤ)} (hZ : (pact G X ℤ).Stable Z) :
    (tinv (fact G ι) Z).map (ev G ι X) = pi Set.univ fun _ => Z := by
  ext z
  exact ⟨fun ⟨f, hf, e⟩ => e ▸ fun i _ => ev_mem hf.1 i,
    fun h => ⟨_, ext1_mem hZ fun i => h i trivial, ev_ext1 z⟩⟩

/-- `[(Z ⊗ ℤ[G]^t)^G : (Z' ⊗ ℤ[G]^t)^G] = [Z : Z']^t`. -/
theorem idx_free {Z Z' : AddSubgroup (X → ℤ)} (hZ : (pact G X ℤ).Stable Z)
    (hZ' : (pact G X ℤ).Stable Z') (hle : Z' ≤ Z) :
    (tinv (fact G ι) Z').relIndex (tinv (fact G ι) Z) = Z'.relIndex Z ^ Fintype.card ι := by
  rw [← idx_map_of_inj (ev G ι X) (tinv_mono _ hle) fun f hf e => ?_, map_ev hZ, map_ev hZ', idx_pi]
  rw [← ext1_ev hf.2, e]; rfl

/-- A coefficient lattice embedded with finite index in a free `ℤ[G]`-module. -/
structure Emb (a : Act G M) (ι : Type) where
  j : M →+ (ι → G → ℤ)
  hom : Hom a (fact G ι) j
  inj : Function.Injective j
  fin : j.range.index ≠ 0

namespace Emb
variable {a : Act G M} (E : Emb a ι)

/-- The image of `(Z ⊗ M)^G`. -/
def lo (Z : AddSubgroup (X → ℤ)) : AddSubgroup (X → ι → G → ℤ) := (tinv a Z).map (tmap E.j)

/-- The image of the norms. -/
def nlo (Z : AddSubgroup (X → ℤ)) : AddSubgroup (X → ι → G → ℤ) := (tnrm a Z).map (tmap E.j)

/-- The class number. -/
def h (Z : AddSubgroup (X → ℤ)) : ℕ := (E.lo Z).relIndex (tinv (fact G ι) Z)

theorem lo_le (Z : AddSubgroup (X → ℤ)) : E.lo Z ≤ tinv (fact G ι) Z := by
  rintro _ ⟨f, hf, rfl⟩; exact E.hom.tinv_mem hf

theorem lo_mono {Z Z' : AddSubgroup (X → ℤ)} (h : Z' ≤ Z) : E.lo Z' ≤ E.lo Z :=
  map_mono (tinv_mono a h)

theorem nlo_le {Z : AddSubgroup (X → ℤ)} (hZ : (pact G X ℤ).Stable Z) : E.nlo Z ≤ E.lo Z :=
  map_mono (tnrm_le a hZ)

/-- The inverse isogeny. -/
def back : (ι → G → ℤ) →+ M :=
  (AddMonoidHom.ofInjective E.inj).symm.toAddMonoidHom.comp
    ((nsmulAddMonoidHom E.j.range.index).codRestrict E.j.range fun x => nsmul_index_mem _ x)

theorem j_back (x : ι → G → ℤ) : E.j (E.back x) = E.j.range.index • x :=
  congrArg Subtype.val ((AddMonoidHom.ofInjective E.inj).apply_symm_apply _)

theorem hom_back : Hom (fact G ι) a E.back := fun g x => E.inj (by
  rw [E.hom, j_back, j_back, map_nsmul])

theorem h_ne_zero (Z : AddSubgroup (X → ℤ)) : E.h Z ≠ 0 :=
  relIndex_ne_zero_of_nsmul E.fin fun f hf =>
    ⟨_, E.hom_back.tinv_mem hf, funext fun x => E.j_back _⟩

theorem idx_lo (Z Z' : AddSubgroup (X → ℤ)) :
    (E.lo Z').relIndex (E.lo Z) = (tinv a Z').relIndex (tinv a Z) :=
  relIndex_map_map_of_injective _ _ (tmap_inj E.inj)

/-- Isogeny invariance of the class number up to `n ^ kloss G c`. -/
theorem h_cmp {c : ℕ} (ha : Good a (Fintype.card ι) c) {Z Z' : AddSubgroup (X → ℤ)}
    (hZ : (pact G X ℤ).Stable Z) (hZ' : (pact G X ℤ).Stable Z') (hle : Z' ≤ Z)
    (hn : Z'.relIndex Z ≠ 0) :
    E.h Z ≤ E.h Z' * Z'.relIndex Z ^ kloss G c ∧ E.h Z' ≤ E.h Z * Z'.relIndex Z ^ kloss G c := by
  have e := idx_diamond (E.lo_mono hle) (E.lo_le Z') (E.lo_le Z) (tinv_mono _ hle)
  rw [idx_lo, idx_free hZ hZ' hle] at e
  obtain ⟨c1, c2⟩ := ha.chain hZ _ hZ' hle rfl hn
  have hp : 0 < Z'.relIndex Z ^ Fintype.card ι := pow_pos hn.bot_lt _
  change _ * E.h Z = E.h Z' * _ at e
  constructor
  · refine Nat.le_of_mul_le_mul_left ?_ hp
    calc _ ≤ (tinv a Z').relIndex (tinv a Z) * Z'.relIndex Z ^ kloss G c * E.h Z :=
          Nat.mul_le_mul_right _ c2
      _ = _ := by rw [mul_right_comm, e]; ring
  · refine Nat.le_of_mul_le_mul_left ?_ hp
    calc _ = _ := (mul_comm _ _).trans e.symm
      _ ≤ _ * E.h Z := Nat.mul_le_mul_right _ c1
      _ = _ := by ring

theorem nlo_idx {c : ℕ} (ha : Good a (Fintype.card ι) c) {Z : AddSubgroup (X → ℤ)}
    (hZ : (pact G X ℤ).Stable Z) :
    IdxLe (E.nlo Z) (tinv (fact G ι) Z)
      (Fintype.card G ^ (finrank ℤ Z * kloss G c) * E.h Z) :=
  IdxLe.trans ((ha.nrm_idx_le hZ).map _) ⟨E.h_ne_zero Z, le_rfl⟩

end Emb

end

end OrbitGeom.Tor
