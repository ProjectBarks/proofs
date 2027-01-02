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

public import ThinPart.OrbitGeom.TVol3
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

variable {G M N X Y Ω : Type} [Group G] [Fintype G] [AddCommGroup M] [Module.Free ℤ M]
  [Module.Finite ℤ M] [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N] [MulAction G X]
  [Fintype X] [MulAction G Y] [Fintype Y] [MulAction G Ω] [Fintype Ω]

/-- A `G`-lattice realized as a full lattice in `Ω → ℝ`. -/
structure Rz (G Ω M : Type) [Group G] [MulAction G Ω] [AddCommGroup M] where
  a : Act G M
  e : M →+ (Ω → ℝ)
  hom : Hom a (pact G Ω ℝ) e
  emb : Emb' e
  full : Submodule.span ℝ (Set.range e) = ⊤

/-- Casting integer vectors to real vectors. -/
def cst (Ω : Type) : (Ω → ℤ) →+ (Ω → ℝ) := (Int.castAddHom ℝ).compLeft Ω

theorem cst_app (z : Ω → ℤ) (w : Ω) : cst Ω z w = z w := rfl

theorem emb_cst : Emb' (cst Ω) := Emb'.of_basis (Pi.basisFun ℤ Ω) LinearMap.id fun i => by
  ext j; simp [cst_app, std, Pi.single_apply, eq_comm]

variable (G Ω) in
/-- The reference lattice `ℤ^Ω`. -/
def rz0 : Rz G Ω (Ω → ℤ) where
  a := pact G Ω ℤ
  e := cst Ω
  hom _ _ := rfl
  emb := emb_cst
  full := eq_top_iff.2 fun u _ => by
    rw [← Finset.univ_sum_single u]
    refine Submodule.sum_mem _ fun w _ => ?_
    have : (Pi.single w (u w) : Ω → ℝ) = u w • cst Ω (Pi.single w 1) := by
      ext v; by_cases h : v = w <;> simp [cst_app, h]
    rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

theorem Emb'.tmap {e : M →+ (Ω → ℝ)} (h : Emb' e) : Emb' (tmap (X := X) e) := fun l => by
  choose L hL using fun x : X => h (l.comp (AddMonoidHom.single (fun _ : X => M) x))
  refine ⟨∑ x, L x ∘ₗ LinearMap.proj x, fun f => ?_⟩
  conv_rhs => rw [← Finset.univ_sum_single f, map_sum]
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, tmap_app, hL,
    Int.cast_sum]; rfl

/-- The real pure tensor. -/
def rpure (z : X → ℤ) : (Ω → ℝ) →ₗ[ℝ] (X → Ω → ℝ) := LinearMap.pi fun x => (z x : ℝ) • LinearMap.id

theorem tmap_pure (e : M →+ (Ω → ℝ)) (z : X → ℤ) (m : M) : tmap e (pure z m) = rpure z (e m) := by
  ext x w; simp [tmap_app, pure, rpure]

variable (G Ω) in
/-- The real norm. -/
def rnrm : (X → Ω → ℝ) →ₗ[ℝ] (X → Ω → ℝ) :=
  ∑ g : (⊤ : Subgroup G), LinearMap.pi fun x => LinearMap.funLeft ℝ ℝ (fun w : Ω => (g : G)⁻¹ • w) ∘ₗ
    LinearMap.proj ((g : G)⁻¹ • x)

variable (G Ω) in
/-- The real span of `(Z ⊗ ℝ^Ω)^G`. -/
def rsp (Z : AddSubgroup (X → ℤ)) : Submodule ℝ (X → Ω → ℝ) :=
  Submodule.span ℝ {v | ∃ z ∈ Z, ∃ u, v = rnrm G Ω (rpure z u)}

/-- The real extension of `φ ⊗ 1`. -/
def rmap (φ : (X → ℤ) →+ (Y → ℤ)) : (X → Ω → ℝ) →ₗ[ℝ] (Y → Ω → ℝ) :=
  LinearMap.pi fun y => ∑ x, (φ (Pi.single x 1) y : ℝ) • LinearMap.proj x

theorem rmap_app (φ : (X → ℤ) →+ (Y → ℤ)) (f : X → Ω → ℝ) (y : Y) :
    rmap φ f y = ∑ x, (φ (Pi.single x 1) y : ℝ) • f x := by
  simp [rmap, LinearMap.sum_apply]

theorem hom_expand (φ : (X → ℤ) →+ (Y → ℤ)) (z : X → ℤ) (y : Y) :
    φ z y = ∑ x, φ (Pi.single x 1) y * z x := by
  conv_lhs => rw [← Finset.univ_sum_single z, map_sum]
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [show (Pi.single x (z x) : X → ℤ) = z x • Pi.single x 1 by rw [← Pi.single_smul]; simp,
    map_zsmul, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem rmap_rpure (φ : (X → ℤ) →+ (Y → ℤ)) (z : X → ℤ) (u : Ω → ℝ) :
    rmap φ (rpure z u) = rpure (φ z) u := by
  ext y w
  rw [rmap_app]
  simp only [rpure, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.id_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, hom_expand φ z y, Int.cast_sum, Int.cast_mul, Finset.sum_mul, mul_assoc]

theorem rmap_tmap (e : M →+ (Ω → ℝ)) (φ : (X → ℤ) →+ (Y → ℤ)) (f : X → M) :
    tmap e (lmap φ f) = rmap φ (tmap e f) := by
  rw [expand (bas M) f]
  simp only [map_sum, lmap_pure, tmap_pure, rmap_rpure]

namespace Rz
variable (R : Rz G Ω M) {Z Z' : AddSubgroup (X → ℤ)}

theorem tmap_nrm (f : X → M) : tmap R.e ((R.a.diag X).nrm ⊤ f) = rnrm G Ω (tmap R.e f) := by
  rw [rnrm, Act.nrm_app, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun g _ => funext fun x => R.hom g _

theorem dsc (S : AddSubgroup (X → M)) : Dsc (tmap R.e) S := R.emb.tmap.dsc S

theorem spn_eq (hZ : (pact G X ℤ).Stable Z) : spn (tmap R.e) (tinv R.a Z) = rsp G Ω Z := by
  rw [← spn_idx _ (tnrm_le R.a hZ) (idx_tnrm_ne_zero R.a Z)]
  refine le_antisymm (spn_le ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨f, hf, rfl⟩
    rw [R.tmap_nrm]
    refine ten_ind (fun f => rnrm G Ω (tmap R.e f) ∈ rsp G Ω Z) (by simp) (fun z hz m => ?_)
      (fun f g h h' => by rw [map_add, map_add]; exact add_mem h h') hf
    rw [tmap_pure]; exact Submodule.subset_span ⟨z, hz, _, rfl⟩
  · rintro _ ⟨z, hz, u, rfl⟩
    have : (⊤ : Submodule ℝ (Ω → ℝ)) ≤ (spn (tmap R.e) (tnrm R.a Z)).comap (rnrm G Ω ∘ₗ rpure z) := by
      rw [← R.full, Submodule.span_le]
      rintro _ ⟨m, rfl⟩
      change rnrm G Ω (rpure z (R.e m)) ∈ spn _ _
      rw [← tmap_pure, ← R.tmap_nrm]; exact mem_spn _ ⟨_, pure_mem hz m, rfl⟩
    exact this Submodule.mem_top

theorem rank_le (Z : AddSubgroup (X → ℤ)) :
    finrank ℤ (tinv R.a Z) ≤ finrank ℤ Z * finrank ℤ M := by
  let f : tinv R.a Z →+ (Fin (finrank ℤ M) → Z) :=
    AddMonoidHom.mk' (fun x j => ⟨ctr (co (bas M) j) x, x.2.1 _⟩) fun x y => by ext; simp
  have hf : Function.Injective f := fun x y h => Subtype.ext (by
    rw [expand (bas M) x.1, expand (bas M) y.1]
    exact Finset.sum_congr rfl fun j _ => congrArg (pure · _) (congrArg Subtype.val (congrFun h j)))
  have := LinearMap.finrank_le_finrank_of_injective (f := f.toIntLinearMap) hf
  rwa [finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_comm] at this

theorem idx_le {n : ℕ} (hn : n ≠ 0) (h : ∀ z ∈ Z, n • z ∈ Z') :
    IdxLe (tinv R.a Z') (tinv R.a Z) (n ^ (finrank ℤ Z * finrank ℤ M)) :=
  (idxLe_of_nsmul (T := tinv R.a Z') (S := tinv R.a Z) hn fun f hf => ⟨fun l => by rw [map_nsmul]; exact h _ (hf.1 l),
    nsmul_mem hf.2 _⟩).mono (Nat.pow_le_pow_right hn.bot_lt (R.rank_le Z))

end Rz

/-- The regulator of `Z`: the covolume of `(Z ⊗ R)^G` relative to `(Z ⊗ ℤ^Ω)^G`. -/
def reg (R : Rz G Ω M) (Z : AddSubgroup (X → ℤ)) : ℝ :=
  rv (tmap (cst Ω)) (tinv (pact G Ω ℤ) Z) (tmap R.e) (tinv R.a Z)

namespace Rz
variable (R : Rz G Ω M) {Z Z' : AddSubgroup (X → ℤ)}

theorem cmp (hZ : (pact G X ℤ).Stable Z) :
    Cmp (tmap (cst Ω)) (tinv (pact G Ω ℤ) Z) (tmap R.e) (tinv R.a Z) :=
  ⟨emb_cst.tmap.dsc _, R.dsc _, (R.spn_eq hZ).trans ((rz0 G Ω).spn_eq hZ).symm⟩

theorem reg_pos (hZ : (pact G X ℤ).Stable Z) : 0 < reg R Z := (R.cmp hZ).pos

theorem reg_idx (hZ : (pact G X ℤ).Stable Z) (hle : Z' ≤ Z) (h0 : Z'.relIndex Z ≠ 0) :
    ((tinv (pact G Ω ℤ) Z').relIndex (tinv (pact G Ω ℤ) Z) : ℝ) * reg R Z' =
      (tinv R.a Z').relIndex (tinv R.a Z) * reg R Z := by
  have h1 := idx_tinv_ne_zero R.a h0
  have h2 := idx_tinv_ne_zero (pact G Ω ℤ) h0
  rw [reg, reg, ← rv_idx_right (tinv_mono _ hle) h1]
  exact rv_idx_left (S' := tinv (pact G Ω ℤ) Z') (T := tinv R.a Z') ⟨(R.cmp hZ).d, R.dsc _,
    (spn_idx _ (tinv_mono _ hle) h1).trans (R.cmp hZ).eq⟩ (tinv_mono _ hle) h2

theorem reg_map {W : AddSubgroup (Y → ℤ)} {n : ℕ} (I : Iso G Z W n) (hn : n ≠ 0)
    (hZ : (pact G X ℤ).Stable Z) : reg R (Z.map I.f) = reg R Z :=
  (R.cmp hZ).map (R.cmp (I.stable_map hZ)) (rmap I.f) _ _ (I.map_tinv _ hn) (I.map_tinv _ hn)
    (fun _ hf => I.linj hn hf.1) (fun _ hf => I.linj hn hf.1) (fun f _ => rmap_tmap _ _ f)
    fun f _ => rmap_tmap _ _ f

end Rz

end

end OrbitGeom.Tor
