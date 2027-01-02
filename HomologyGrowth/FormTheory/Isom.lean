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

public import HomologyGrowth.FormTheory.Form

@[expose] public section

/-!
# Isometries, the central torus of a flag stabilizer, and absence of unipotents
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace FormTheory

open Module Submodule

namespace Form

variable {D V : Type*} [DivisionRing D] [AddCommGroup V] [Module D V] (F : Form D V)

/-- The group `U(V, h)` of `D`-linear isometries. -/
def isom : Subgroup (V ≃ₗ[D] V) where
  carrier := {g | ∀ x y, F.h (g x) (g y) = F.h x y}
  one_mem' _ _ := rfl
  mul_mem' {g k} hg hk x y := (hg (k x) (k y)).trans (hk x y)
  inv_mem' {g} hg x y := by
    have := hg (g.symm x) (g.symm y)
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at this
    exact this.symm

@[simp] theorem mem_isom {g : V ≃ₗ[D] V} : g ∈ F.isom ↔ ∀ x y, F.h (g x) (g y) = F.h x y :=
  Iff.rfl

variable {F}

/-- The image of a subspace under an automorphism. -/
abbrev act (g : V ≃ₗ[D] V) (W : Submodule D V) : Submodule D V := W.map (g : V →ₗ[D] V)

theorem mem_act {g : V ≃ₗ[D] V} {W : Submodule D V} {x : V} : g x ∈ act g W ↔ x ∈ W := by
  simp [act]

theorem act_mul (g k : V ≃ₗ[D] V) (W : Submodule D V) : act (g * k) W = act g (act k W) := by
  simp only [act, ← Submodule.map_comp]; rfl

theorem act_one (W : Submodule D V) : act (1 : V ≃ₗ[D] V) W = W := Submodule.map_id W

theorem act_inv_act (g : V ≃ₗ[D] V) (W : Submodule D V) : act g⁻¹ (act g W) = W := by
  rw [← act_mul, inv_mul_cancel, act_one]

theorem act_act_inv (g : V ≃ₗ[D] V) (W : Submodule D V) : act g (act g⁻¹ W) = W := by
  rw [← act_mul, mul_inv_cancel, act_one]

theorem act_eq_iff [Module.Finite D V] {g : V ≃ₗ[D] V} {W : Submodule D V} :
    act g W = W ↔ ∀ x ∈ W, g x ∈ W := by
  constructor
  · intro h x hx; rw [← h]; exact mem_act.mpr hx
  · intro h
    refine Submodule.eq_of_le_of_finrank_eq ?_ (g.finrank_map_eq W)
    rintro _ ⟨x, hx, rfl⟩; exact h x hx

theorem perp_act {g : V ≃ₗ[D] V} (hg : g ∈ F.isom) (W : Submodule D V) :
    F.perp (act g W) = act g (F.perp W) := by
  ext x
  obtain ⟨x, rfl⟩ := g.surjective x
  rw [mem_act]
  constructor
  · intro h w hw; rw [← hg x w]; exact h _ (mem_act.mpr hw)
  · rintro h _ ⟨w, hw, rfl⟩; exact (hg x w).trans (h w hw)

theorem act_inf (g : V ≃ₗ[D] V) (A B : Submodule D V) : act g (A ⊓ B) = act g A ⊓ act g B :=
  Submodule.map_inf _ g.injective

theorem Nondeg.act {g : V ≃ₗ[D] V} (hg : g ∈ F.isom) {W : Submodule D V} (hW : F.Nondeg W) :
    F.Nondeg (Form.act g W) := by
  unfold Nondeg
  rw [perp_act hg, disjoint_iff, ← act_inf, Disjoint.eq_bot hW]; exact Submodule.map_bot _

theorem act_perp {g : V ≃ₗ[D] V} (hg : g ∈ F.isom) {W : Submodule D V} (h : act g W = W) :
    act g (F.perp W) = F.perp W := by rw [← perp_act hg, h]

/-! ### Blocks of a flag -/

variable (F) in
/-- The block `B ∩ Aᗮ` of the orthogonal decomposition attached to a step `A ≤ B` of a flag. -/
def block (A B : Submodule D V) : Submodule D V := B ⊓ F.perp A

theorem block_le_perp {A B C E : Submodule D V} (h : B ≤ C) :
    F.block C E ≤ F.perp (F.block A B) :=
  inf_le_right.trans (F.perp_anti (inf_le_left.trans h))

theorem block_ne_bot [Module.Finite D V] {A B : Submodule D V} (hA : F.Nondeg A) (h : A < B) :
    F.block A B ≠ ⊥ := by
  intro h0
  have := hA.sup_inf_perp h.le
  rw [← block, h0, sup_bot_eq] at this
  exact h.ne this

theorem finrank_block [Module.Finite D V] {A B : Submodule D V} (hA : F.Nondeg A) (h : A ≤ B) :
    finrank D (F.block A B) = finrank D B - finrank D A := by
  have := hA.finrank_add h
  rw [block]; omega

theorem act_block {g : V ≃ₗ[D] V} (hg : g ∈ F.isom) {A B : Submodule D V} (hA : act g A = A)
    (hB : act g B = B) : act g (F.block A B) = F.block A B := by
  rw [block, act_inf, hB, act_perp hg hA]

/-! ### The central torus element of the stabilizer of a subspace -/

section Torus

variable {E : Type*} [Field E] [Algebra E D] [Module E V] [IsScalarTower E D V]

theorem h_smul_left (c : E) (x y : V) : F.h (c • x) y = algebraMap E D c * F.h x y := by
  rw [← algebraMap_smul D c x, F.smul_left]

theorem h_smul_right (c : E) (x y : V) : F.h x (c • y) = F.h x y * F.σ (algebraMap E D c) := by
  rw [← algebraMap_smul D c y, F.smul_right]

variable (E) in
/-- The map acting by `a` on `W` and by `b` on `Wᗮ`. -/
noncomputable def splitMap {W : Submodule D V} (hW : IsCompl W (F.perp W)) (a b : E) :
    V →ₗ[D] V :=
  a • W.projection (F.perp W) hW + b • (F.perp W).projection W hW.symm

variable {W : Submodule D V} (hW : IsCompl W (F.perp W))

theorem splitMap_left (a b : E) {x : V} (hx : x ∈ W) : splitMap E hW a b x = a • x := by
  simp [splitMap, projection_apply_of_mem_left hW hx,
    (projection_apply_eq_zero_iff hW.symm).mpr hx]

theorem splitMap_right (a b : E) {x : V} (hx : x ∈ F.perp W) : splitMap E hW a b x = b • x := by
  simp [splitMap, projection_apply_of_mem_left hW.symm hx,
    (projection_apply_eq_zero_iff hW).mpr hx]

include hW in
theorem exists_split (x : V) : ∃ u ∈ W, ∃ v ∈ F.perp W, u + v = x :=
  mem_sup.mp (hW.sup_eq_top ▸ mem_top)

theorem splitMap_comp (a b c d : E) :
    splitMap E hW a b ∘ₗ splitMap E hW c d = splitMap E hW (a * c) (b * d) := by
  ext x
  obtain ⟨u, hu, v, hv, rfl⟩ := exists_split hW x
  simp only [LinearMap.comp_apply, map_add, LinearMap.map_smul_of_tower, splitMap_left hW _ _ hu,
    splitMap_right hW _ _ hv, smul_smul, mul_comm]

theorem splitMap_one : splitMap E hW 1 1 = LinearMap.id := by
  simp [splitMap, projection_add_projection_eq_id]

/-- The automorphism acting by `a` on `W` and by `b` on `Wᗮ`. -/
noncomputable def splitAut (a b : Eˣ) : V ≃ₗ[D] V :=
  LinearEquiv.ofLinearMap (splitMap E hW a b) (splitMap E hW ↑a⁻¹ ↑b⁻¹)
    (by rw [splitMap_comp, Units.mul_inv, Units.mul_inv, splitMap_one])
    (by rw [splitMap_comp, Units.inv_mul, Units.inv_mul, splitMap_one])

theorem splitAut_apply (a b : Eˣ) (x : V) : splitAut hW a b x = splitMap E hW a b x := rfl

theorem splitAut_mul (a b c d : Eˣ) :
    splitAut hW (a * c) (b * d) = splitAut hW a b * splitAut hW c d :=
  LinearEquiv.toLinearMap_injective (splitMap_comp hW (a : E) b c d).symm

theorem splitAut_one : splitAut hW (1 : Eˣ) 1 = 1 :=
  LinearEquiv.toLinearMap_injective (splitMap_one (E := E) hW)

theorem splitAut_mem_isom {a b : Eˣ}
    (ha : algebraMap E D a * F.σ (algebraMap E D a) = 1)
    (hb : algebraMap E D b * F.σ (algebraMap E D b) = 1) : splitAut hW a b ∈ F.isom := by
  have key : ∀ (c : Eˣ), algebraMap E D c * F.σ (algebraMap E D c) = 1 →
      ∀ x y, F.h ((c : E) • x) ((c : E) • y) = F.h x y := by
    intro c hc x y
    rw [h_smul_left, h_smul_right, Algebra.commutes, mul_assoc, ← Algebra.commutes, hc, mul_one]
  intro x y
  obtain ⟨u, hu, v, hv, rfl⟩ := exists_split hW x
  obtain ⟨u', hu', v', hv', rfl⟩ := exists_split hW y
  simp only [splitAut_apply, map_add, splitMap_left hW _ _ hu, splitMap_left hW _ _ hu',
    splitMap_right hW _ _ hv, splitMap_right hW _ _ hv', F.add_left, F.add_right,
    key a ha, key b hb]
  have e1 : F.h v u' = 0 := hv u' hu'
  have e2 : F.h u v' = 0 := F.comm_zero.mp (hv' u hu)
  simp [h_smul_left, h_smul_right, e1, e2]

/-- `splitAut` commutes with every isometry preserving `W`. -/
theorem splitAut_commute (a b : Eˣ) {g : V ≃ₗ[D] V} (hg : g ∈ F.isom) (hgW : act g W = W) :
    g * splitAut hW a b = splitAut hW a b * g := by
  ext x
  obtain ⟨u, hu, v, hv, rfl⟩ := exists_split hW x
  have hu' : g u ∈ W := hgW ▸ mem_act.mpr hu
  have hv' : g v ∈ F.perp W := act_perp hg hgW ▸ mem_act.mpr hv
  change g (splitMap E hW a b _) = splitMap E hW a b (g _)
  simp only [map_add, splitMap_left hW _ _ hu, splitMap_left hW _ _ hu',
    splitMap_right hW _ _ hv, splitMap_right hW _ _ hv']
  rw [← algebraMap_smul D (a : E) u, ← algebraMap_smul D (b : E) v, map_smul, map_smul,
    algebraMap_smul, algebraMap_smul]

/-- `splitAut` preserves every subspace comparable with `W`. -/
theorem act_splitAut [Module.Finite D V] (a b : Eˣ) {U : Submodule D V} (hU : W ≤ U) :
    act (splitAut hW a b) U = U := by
  rw [act_eq_iff]
  intro x hx
  rw [← (Nondeg.sup_inf_perp hW.disjoint hU)] at hx
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_sup.mp hx
  rw [splitAut_apply, map_add, splitMap_left hW _ _ hu, splitMap_right hW _ _ hv.2]
  exact add_mem (hU (W.smul_of_tower_mem _ hu)) (U.smul_of_tower_mem _ hv.1)

/-- The homomorphism `φ(y) = y^(m-a) | W ⊕ y^(-a) | Wᗮ` of Section 3.1. -/
noncomputable def torus : Eˣ →* (V ≃ₗ[D] V) where
  toFun y := splitAut hW (y ^ finrank D (F.perp W)) (y ^ finrank D W)⁻¹
  map_one' := by simp [splitAut_one]
  map_mul' y z := by rw [mul_pow, mul_pow, mul_inv, splitAut_mul]

theorem torus_mem_isom {y : Eˣ} (hy : algebraMap E D y * F.σ (algebraMap E D y) = 1) :
    torus hW y ∈ F.isom := by
  let N : Subgroup Eˣ :=
    { carrier := {z | algebraMap E D z * F.σ (algebraMap E D z) = 1}
      one_mem' := by simp
      mul_mem' := by
        intro z w hz hw
        simp only [Set.mem_ofPred_eq, Units.val_mul, map_mul, F.σ_mul] at *
        rw [mul_assoc, ← mul_assoc (algebraMap E D w), hw, one_mul, hz]
      inv_mem' := by
        intro z hz
        simp only [Set.mem_ofPred_eq, Units.val_inv_eq_inv_val, map_inv₀, F.σ_inv] at *
        rw [← mul_inv_rev, ← Algebra.commutes, hz, inv_one] }
  exact splitAut_mem_isom hW (N.pow_mem hy _) (N.inv_mem (N.pow_mem hy _))

theorem torus_commute (y : Eˣ) {g : V ≃ₗ[D] V} (hg : g ∈ F.isom) (hgW : act g W = W) :
    g * torus hW y = torus hW y * g := splitAut_commute hW _ _ hg hgW

theorem not_isOfFinOrder_torus [Module.Finite D V] (h0 : W ≠ ⊥) (h1 : W ≠ ⊤) {y : Eˣ}
    (hy : ¬ IsOfFinOrder y) : ¬ IsOfFinOrder (torus hW y) := by
  intro hfin
  obtain ⟨k, hk, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  rw [← map_pow] at hpow
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff W).mp h0
  have e : splitMap E hW (((y ^ k) ^ finrank D (F.perp W) : Eˣ) : E)
      ((((y ^ k) ^ finrank D W)⁻¹ : Eˣ) : E) x = x := congrArg (fun g : V ≃ₗ[D] V ↦ g x) hpow
  rw [splitMap_left hW _ _ hx, ← algebraMap_smul D] at e
  have e2 : algebraMap E D (((y ^ k) ^ finrank D (F.perp W) : Eˣ) : E) = 1 := by
    have : (algebraMap E D (((y ^ k) ^ finrank D (F.perp W) : Eˣ) : E) - 1) • x = 0 := by
      rw [sub_smul, e, one_smul, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hx0)
  have e3 : y ^ (k * finrank D (F.perp W)) = 1 := by
    rw [pow_mul]; exact Units.ext ((algebraMap E D).injective (e2.trans (map_one _).symm))
  have hp : F.perp W ≠ ⊥ := fun h ↦ h1 (by simpa [h] using hW.sup_eq_top)
  have hpos : 0 < finrank D (F.perp W) :=
    Nat.pos_of_ne_zero fun h ↦ hp (Submodule.finrank_eq_zero.mp h)
  exact hy (isOfFinOrder_iff_pow_eq_one.mpr ⟨_, Nat.mul_pos hk hpos, e3⟩)

/-- The determinant over `E` of `splitMap a b`. -/
theorem det_splitMap [Module.Finite E V] (a b : E) :
    LinearMap.det ((splitMap E hW a b).restrictScalars E) =
      a ^ finrank E W * b ^ finrank E (F.perp W) := by
  have : Module.Finite E W := Module.Finite.of_injective (W.subtype.restrictScalars E) W.injective_subtype
  have : Module.Finite E (F.perp W) :=
    Module.Finite.of_injective ((F.perp W).subtype.restrictScalars E) (F.perp W).injective_subtype
  let e : (W × F.perp W) ≃ₗ[E] V := (prodEquivOfIsCompl W (F.perp W) hW).restrictScalars E
  have : (splitMap E hW a b).restrictScalars E =
      (e : W × F.perp W →ₗ[E] V) ∘ₗ
        (LinearMap.prodMap (a • (LinearMap.id : W →ₗ[E] W))
          (b • (LinearMap.id : F.perp W →ₗ[E] F.perp W))) ∘ₗ (e.symm : V →ₗ[E] _) := by
    apply LinearMap.ext
    intro x
    obtain ⟨⟨u, v⟩, rfl⟩ := e.surjective x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      LinearMap.restrictScalars_apply, LinearMap.prodMap_apply, LinearMap.smul_apply,
      LinearMap.id_apply]
    change splitMap E hW a b ((u : V) + v) = a • (u : V) + b • (v : V)
    rw [map_add, splitMap_left hW _ _ u.2, splitMap_right hW _ _ v.2]
  rw [this, LinearMap.det_conj, LinearMap.det_prodMap]
  simp

/-- `φ(y)` has determinant one over the centre `E`, hence reduced norm one. -/
theorem det_torus [Module.Finite E V] [Module.Finite E D] (y : Eˣ) :
    LinearMap.det ((torus hW y : V →ₗ[D] V).restrictScalars E) = 1 := by
  change LinearMap.det ((splitMap E hW _ _).restrictScalars E) = 1
  rw [det_splitMap, ← Module.finrank_mul_finrank E D W,
    ← Module.finrank_mul_finrank E D (F.perp W)]
  rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
    ← pow_mul, inv_pow, ← pow_mul]
  rw [show finrank D (F.perp W) * (finrank E D * finrank D W) =
    finrank D W * (finrank E D * finrank D (F.perp W)) by ring, mul_inv_cancel, Units.val_one]

end Torus

/-! ### Unipotent isometries of anisotropic forms -/

/-- An anisotropic form has no nontrivial unipotent isometry (Lemma 4.1(1)). -/
theorem Aniso.eq_one_of_unipotent (hF : F.Aniso) {u : V ≃ₗ[D] V} (hu : u ∈ F.isom)
    (hnil : IsNilpotent ((u : V →ₗ[D] V) - 1)) : u = 1 := by
  classical
  set N : Module.End D V := (u : V →ₗ[D] V) - 1 with hN
  set M : Module.End D V := ((u⁻¹ : V ≃ₗ[D] V) : V →ₗ[D] V) - 1 with hM
  have hadj : ∀ x y, F.h (N x) y = F.h x (M y) := by
    intro x y
    simp only [hN, hM, LinearMap.sub_apply, one_apply_eq_self, LinearEquiv.coe_coe,
      F.sub_left, F.sub_right, LinearEquiv.coe_inv]
    rw [← hu x (u.symm y), LinearEquiv.apply_symm_apply]
  have hadjk : ∀ k x y, F.h ((N ^ k) x) y = F.h x ((M ^ k) y) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => intro x y; rw [pow_succ, pow_succ', mul_apply_eq_comp,
        mul_apply_eq_comp, ih, hadj]
  have hMN : M = -(((u⁻¹ : V ≃ₗ[D] V) : V →ₗ[D] V) * N) := by
    rw [hM, hN, mul_sub, mul_one, ← LinearEquiv.coe_toLinearMap_mul, inv_mul_cancel, LinearEquiv.coe_toLinearMap_one, ← Module.End.one_eq_id, neg_sub]
  have key : ∀ k, N ^ (k + 2) = 0 → N ^ (k + 1) = 0 := by
    intro k hk
    ext x
    apply hF
    rw [hadjk, ← mul_apply_eq_comp, pow_succ M, mul_assoc, hMN, neg_mul, mul_assoc,
      ← pow_succ', hk]
    simp
  have hall : ∀ k, N ^ (k + 1) = 0 → N = 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => exact fun h ↦ ih (key k h)
  obtain ⟨k, hk⟩ := hnil
  have : N = 0 := hall k (by rw [pow_succ, hk, zero_mul])
  exact LinearEquiv.toLinearMap_injective (sub_eq_zero.mp this)

end Form

end FormTheory
