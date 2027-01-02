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

public import SuperApproximation.Algebraic.Derived
public import SuperApproximation.Algebraic.Centroid
public import SuperApproximation.LieAlgebra.CasimirPositivity

/-!
# Whitehead's lemmas and Weyl's theorem

Every finite-dimensional representation of a semisimple Lie algebra `𝔤` splits as the sum of
its invariants and a part on which the Casimir operator is invertible. From this we get
Whitehead's two lemmas and complete reducibility.
-/

@[expose] public section

namespace Expansion.Alg

open Finset Matrix Module
open Shared (QMat QVec LieModel eb yb casB casB_inv lin_expand)
open ModelSetup (wsp envE algE ComplRed)

set_option linter.all false

noncomputable section

variable {𝔤 : LieModel}

/-- The bracket of `𝔤`. -/
abbrev bk (x y : QVec 𝔤.D) : QVec 𝔤.D := 𝔤.ad x *ᵥ y

theorem bk_skew (x y : QVec 𝔤.D) : bk x y = -bk y x := Calculus.Ad.ad_skew 𝔤 x y

theorem bk_jacobi (x y z : QVec 𝔤.D) : bk x (bk y z) = bk (bk x y) z + bk y (bk x z) := by
  simp only [bk, 𝔤.jacobi, sub_mulVec, ← mulVec_mulVec, sub_add_cancel]

theorem bk_add_l (x y z : QVec 𝔤.D) : bk (x + y) z = bk x z + bk y z := by simp [bk, add_mulVec]
theorem bk_smul_l (c : ℚ) (x z : QVec 𝔤.D) : bk (c • x) z = c • bk x z := by simp [bk, smul_mulVec]
theorem bk_neg_l (x z : QVec 𝔤.D) : bk (-x) z = -bk x z := by simp [bk, neg_mulVec]

/-- The adjoint representation. -/
def adE (𝔤 : LieModel) : QVec 𝔤.D →ₗ[ℚ] Module.End ℚ (QVec 𝔤.D) :=
  Matrix.toLinAlgEquiv'.toLinearMap ∘ₗ 𝔤.ad

@[simp] theorem adE_apply (x y : QVec 𝔤.D) : adE 𝔤 x y = bk x y := rfl

theorem isRep_adE : IsRep 𝔤 (adE 𝔤) := fun x y => LinearMap.ext fun z => by
  change bk (bk x y) z = bk x (bk y z) - bk y (bk x z)
  rw [bk_jacobi x, add_sub_cancel_right]

/-- `𝔤` is spanned by brackets. -/
theorem mem_of_bk {S : Submodule ℚ (QVec 𝔤.D)} (h : ∀ x y, bk x y ∈ S) (z : QVec 𝔤.D) : z ∈ S := by
  obtain ⟨R, J, a, b, hab⟩ := Calculus.Ad.exists_decomp 𝔤
  have : z = ∑ k, bk (a k) ((List.ofFn fun l => 𝔤.ad (b k l)).prod *ᵥ z) := by
    simp only [bk, mulVec_mulVec, ← sum_mulVec, hab, one_mulVec]
  rw [this]; exact S.sum_mem fun k _ => h _ _

theorem eq_zero_of_bk {M : Type} [AddCommGroup M] [Module ℚ M] {Δ : QVec 𝔤.D →ₗ[ℚ] M}
    (h : ∀ x y, Δ (bk x y) = 0) (z : QVec 𝔤.D) : Δ z = 0 :=
  mem_of_bk (S := LinearMap.ker Δ) h z

/-- Invariance of the Casimir tensor, in applied form. -/
theorem cas_inv {W : Type} [AddCommGroup W] [Module ℚ W] (B : QVec 𝔤.D → QVec 𝔤.D → W)
    (h1 : ∀ x x' y, B (x + x') y = B x y + B x' y) (h2 : ∀ (c : ℚ) x y, B (c • x) y = c • B x y)
    (h3 : ∀ x y y', B x (y + y') = B x y + B x y') (h4 : ∀ (c : ℚ) x y, B x (c • y) = c • B x y)
    (z : QVec 𝔤.D) : ∑ i, B (bk z (_root_.Shared.eb i)) (yb 𝔤 i) = -∑ i, B (_root_.Shared.eb i) (bk z (yb 𝔤 i)) :=
  eq_neg_of_add_eq_zero_left (casB_inv (LinearMap.mk₂ ℚ B h1 h2 h3 h4) z)

section Rep
variable {M : Type} [AddCommGroup M] [Module ℚ M] {f : QVec 𝔤.D →ₗ[ℚ] Module.End ℚ M}

theorem IsRep.app (hf : IsRep 𝔤 f) (x y : QVec 𝔤.D) (w : M) :
    f (bk x y) w = f x (f y w) - f y (f x w) := by rw [hf]; rfl

theorem casE_app (w : M) : casE f w = ∑ i, f (_root_.Shared.eb i) (f (yb 𝔤 i) w) := by
  simp [casE, LinearMap.sum_apply]

theorem casE_comm' (hf : IsRep 𝔤 f) (x : QVec 𝔤.D) (w : M) : f x (casE f w) = casE f (f x w) :=
  LinearMap.congr_fun (casE_comm hf x) w

/-- `W` is stable under `f`. -/
def Stab (f : QVec 𝔤.D →ₗ[ℚ] Module.End ℚ M) (W : Submodule ℚ M) : Prop :=
  ∀ x, ∀ w ∈ W, f x w ∈ W

theorem stab_top : Stab f ⊤ := fun _ _ _ => trivial

theorem Stab.cas {W : Submodule ℚ M} (hW : Stab f W) {w : M} (hw : w ∈ W) : casE f w ∈ W := by
  rw [casE_app]; exact W.sum_mem fun i _ => hW _ _ (hW _ _ hw)

theorem Stab.pow {W : Submodule ℚ M} (hW : Stab f W) (n : ℕ) {w : M} (hw : w ∈ W) :
    (casE f ^ n) w ∈ W := by
  induction n with
  | zero => exact hw
  | succ n ih => rw [pow_succ', mul_apply_eq_comp]; exact hW.cas ih

/-- The restriction of `f` to a stable subspace. -/
def resE (f : QVec 𝔤.D →ₗ[ℚ] Module.End ℚ M) (W : Submodule ℚ M) (hW : Stab f W) :
    QVec 𝔤.D →ₗ[ℚ] Module.End ℚ W where
  toFun x := (f x).restrict (hW x)
  map_add' x y := by ext; simp
  map_smul' c x := by ext; simp

@[simp] theorem resE_coe {W : Submodule ℚ M} (hW : Stab f W) (x : QVec 𝔤.D) (w : W) :
    (resE f W hW x w : M) = f x w := rfl

theorem IsRep.res (hf : IsRep 𝔤 f) {W : Submodule ℚ M} (hW : Stab f W) :
    IsRep 𝔤 (resE f W hW) := fun x y => LinearMap.ext fun w => Subtype.ext (hf.app x y w)

theorem casE_res {W : Submodule ℚ M} (hW : Stab f W) (w : W) :
    (casE (resE f W hW) w : M) = casE f w := by
  simp [casE_app]

theorem pow_comm (hf : IsRep 𝔤 f) (x : QVec 𝔤.D) (n : ℕ) (w : M) :
    f x ((casE f ^ n) w) = (casE f ^ n) (f x w) :=
  LinearMap.congr_fun ((Commute.pow_right (casE_comm hf x) n).eq) w

variable [FiniteDimensional ℚ M]

theorem zero_of_nilp (hf : IsRep 𝔤 f) {W : Submodule ℚ M} (hW : Stab f W) {n : ℕ}
    (h : ∀ w ∈ W, (casE f ^ n) w = 0) (x : QVec 𝔤.D) {w : M} (hw : w ∈ W) : f x w = 0 := by
  have hp : ∀ (k : ℕ) (v : W), ((casE (resE f W hW) ^ k) v : M) = (casE f ^ k) v := fun k v => by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, casE_res, ih]
  have hn : IsNilpotent (casE (resE f W hW)) := ⟨n, LinearMap.ext fun v => Subtype.ext (by
    rw [hp]; exact h v v.2)⟩
  have := (casE_pos (hf.res hW)).2
    (isNilpotent_iff_eq_zero.1 (LinearMap.isNilpotent_trace_of_isNilpotent hn)) x
  exact congrArg (fun a : Module.End ℚ W => (a ⟨w, hw⟩ : M)) this

/-- The Casimir operator is invertible on a stable subspace of `W` containing `f 𝔤 W`. -/
theorem exists_split (hf : IsRep 𝔤 f) {W : Submodule ℚ M} (hW : Stab f W) :
    ∃ R ≤ W, Stab f R ∧ (∀ x, ∀ w ∈ W, f x w ∈ R) ∧ (∀ r ∈ R, casE f r = 0 → r = 0) ∧
      ∀ r ∈ R, ∃ s ∈ R, casE f s = r := by
  obtain ⟨n, hn⟩ := ((casE f).eventually_isCompl_ker_pow_range_pow.and
    (Filter.eventually_ge_atTop 1)).exists
  obtain ⟨hc, hn1⟩ := hn
  set C := casE f
  let K : Submodule ℚ M := LinearMap.ker (C ^ n)
  have hK : Stab f K := fun x w hw => by
    rw [LinearMap.mem_ker] at *; rw [← pow_comm hf, hw, map_zero]
  have hK0 : ∀ x, ∀ w ∈ K, f x w = 0 := fun x w hw => zero_of_nilp hf hK (fun w hw => hw) x hw
  have hdec : ∀ w, ∃ k ∈ K, ∃ v, k + (C ^ n) v = w := fun w => by
    obtain ⟨k, hk, _, ⟨v, rfl⟩, rfl⟩ := Submodule.mem_sup.1
      (hc.sup_eq_top ▸ Submodule.mem_top : w ∈ K ⊔ LinearMap.range (C ^ n))
    exact ⟨k, hk, v, rfl⟩
  have hinj : ∀ v, C ((C ^ n) v) = 0 → (C ^ n) v = 0 := fun v h => by
    refine (Submodule.disjoint_def.1 hc.disjoint) _ ?_ ⟨v, rfl⟩
    rw [LinearMap.mem_ker]
    generalize (C ^ n) v = u at h ⊢
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [pow_succ, mul_apply_eq_comp, h, map_zero]
  let R := W ⊓ LinearMap.range (C ^ n)
  have hRi : ∀ r ∈ R, C r = 0 → r = 0 := by rintro _ ⟨-, v, rfl⟩; exact hinj v
  refine ⟨R, inf_le_left, ?_, fun x w hw => ⟨hW x w hw, ?_⟩, hRi, fun r hr => ?_⟩
  · rintro x _ ⟨hw, v, rfl⟩; exact ⟨hW x _ hw, f x v, (pow_comm hf x n v).symm⟩
  · obtain ⟨k, hk, v, rfl⟩ := hdec w
    exact ⟨f x v, by rw [map_add, hK0 x k hk, zero_add, pow_comm hf]⟩
  · let c : Module.End ℚ R := C.restrict fun r hr => ⟨hW.cas hr.1, by
      obtain ⟨v, rfl⟩ := hr.2
      exact ⟨C v, LinearMap.congr_fun ((Commute.self_pow C n).eq.symm) v⟩⟩
    have ci : Function.Injective c := (injective_iff_map_eq_zero c).2 fun r h =>
      Subtype.ext (hRi r r.2 (congrArg Subtype.val h))
    obtain ⟨s, hs⟩ := LinearMap.injective_iff_surjective.1 ci ⟨r, hr⟩
    exact ⟨s, s.2, congrArg Subtype.val hs⟩

/-- The Casimir operator is injective if there are no invariants. -/
theorem casE_inj (hf : IsRep 𝔤 f) (h0 : ∀ w, (∀ x, f x w = 0) → w = 0) :
    Function.Injective (casE f : Module.End ℚ M) :=
  (injective_iff_map_eq_zero _).2 fun w hw => h0 w fun x =>
    zero_of_nilp hf (W := LinearMap.ker (casE f)) (n := 1)
      (fun x w hw => by rw [LinearMap.mem_ker] at *; rw [← casE_comm' hf, hw, map_zero])
      (fun w hw => by rwa [pow_one]) x hw

/-! ### First Whitehead lemma -/

/-- `Δ` is a `1`-cocycle. -/
def Coc1 (f : QVec 𝔤.D →ₗ[ℚ] Module.End ℚ M) (Δ : QVec 𝔤.D →ₗ[ℚ] M) : Prop :=
  ∀ x y, Δ (bk x y) = f x (Δ y) - f y (Δ x)

theorem casE_coc1 (hf : IsRep 𝔤 f) {Δ : QVec 𝔤.D →ₗ[ℚ] M} (hΔ : Coc1 f Δ) (z : QVec 𝔤.D) :
    casE f (Δ z) = f z (∑ i, f (_root_.Shared.eb i) (Δ (yb 𝔤 i))) := by
  have h := cas_inv (fun x y => f x (Δ y)) (by simp) (by simp) (by simp) (by simp) z
  have h2 : ∀ i, f (_root_.Shared.eb i) (f (yb 𝔤 i) (Δ z)) - f z (f (_root_.Shared.eb i) (Δ (yb 𝔤 i))) =
      -(f (bk z (_root_.Shared.eb i)) (Δ (yb 𝔤 i)) + f (_root_.Shared.eb i) (Δ (bk z (yb 𝔤 i)))) := fun i => by
    rw [hf.app, hΔ]; simp only [map_sub]; abel
  rw [← sub_eq_zero, casE_app, map_sum, ← sum_sub_distrib]
  simp only [h2, sum_neg_distrib, sum_add_distrib, h, neg_add_cancel, neg_zero]

/-- Whitehead's first lemma, inside a stable subspace. -/
theorem whitehead1 (hf : IsRep 𝔤 f) {W : Submodule ℚ M} (hW : Stab f W)
    {Δ : QVec 𝔤.D →ₗ[ℚ] M} (hΔ : Coc1 f Δ) (hΔW : ∀ x, Δ x ∈ W) :
    ∃ w ∈ W, ∀ x, Δ x = f x w := by
  obtain ⟨R, hRW, hR, hfR, hi, hs⟩ := exists_split hf hW
  have hΔR : ∀ z, Δ z ∈ R := mem_of_bk (S := R.comap Δ) fun x y => by
    rw [Submodule.mem_comap, hΔ]; exact sub_mem (hfR _ _ (hΔW _)) (hfR _ _ (hΔW _))
  obtain ⟨w, hw, e⟩ := hs _ (R.sum_mem (t := univ) fun i _ => hfR (_root_.Shared.eb i) _ (hΔW (yb 𝔤 i)))
  refine ⟨w, hRW hw, fun x => sub_eq_zero.1 (hi _ (sub_mem (hΔR x) (hR x w hw)) ?_)⟩
  rw [map_sub, casE_coc1 hf hΔ, ← casE_comm' hf, e, sub_self]

/-! ### Weyl's theorem -/

/-- The representation on `Hom(N, M)`. -/
def homE {N : Type} [AddCommGroup N] [Module ℚ N] (g : QVec 𝔤.D →ₗ[ℚ] Module.End ℚ N)
    (f : QVec 𝔤.D →ₗ[ℚ] Module.End ℚ M) : QVec 𝔤.D →ₗ[ℚ] Module.End ℚ (N →ₗ[ℚ] M) where
  toFun x := LinearMap.llcomp ℚ N M M (f x) - (LinearMap.llcomp ℚ N N M).flip (g x)
  map_add' x y := by ext a v; simp; abel
  map_smul' c x := by ext a v; simp [smul_sub]

@[simp] theorem homE_app {N : Type} [AddCommGroup N] [Module ℚ N]
    (g : QVec 𝔤.D →ₗ[ℚ] Module.End ℚ N) (f : QVec 𝔤.D →ₗ[ℚ] Module.End ℚ M) (x : QVec 𝔤.D)
    (a : N →ₗ[ℚ] M) (v : N) : homE g f x a v = f x (a v) - a (g x v) := rfl

theorem IsRep.hom {N : Type} [AddCommGroup N] [Module ℚ N] {g : QVec 𝔤.D →ₗ[ℚ] Module.End ℚ N}
    (hg : IsRep 𝔤 g) (hf : IsRep 𝔤 f) : IsRep 𝔤 (homE g f) := fun x y => by
  ext a v
  change f (bk x y) (a v) - a (g (bk x y) v) =
    (f x (f y (a v) - a (g y v)) - (f y (a (g x v)) - a (g y (g x v)))) -
      (f y (f x (a v) - a (g x v)) - (f x (a (g y v)) - a (g x (g y v))))
  rw [hf.app, hg.app]; simp only [map_sub]; abel

/-- Weyl's theorem: an equivariant projection onto a stable subspace. -/
theorem exists_eproj (hf : IsRep 𝔤 f) {W : Submodule ℚ M} (hW : Stab f W) :
    ∃ P : Module.End ℚ M, (∀ v, P v ∈ W) ∧ (∀ w ∈ W, P w = w) ∧ ∀ x v, P (f x v) = f x (P v) := by
  obtain ⟨W', hc⟩ := W.exists_isCompl
  let P : Module.End ℚ M := W.projection W' hc
  have hP : ∀ v, P v ∈ W := W.projection_apply_mem hc
  have hP' : ∀ w ∈ W, P w = w := fun w hw => W.projection_apply_of_mem_left hc hw
  let N : Submodule ℚ (M →ₗ[ℚ] M) :=
    { carrier := {a | (∀ v, a v ∈ W) ∧ ∀ w ∈ W, a w = 0}
      add_mem' := fun ha hb => ⟨fun v => add_mem (ha.1 v) (hb.1 v), fun w hw => by
        simp [ha.2 w hw, hb.2 w hw]⟩
      zero_mem' := ⟨fun _ => zero_mem _, fun _ _ => rfl⟩
      smul_mem' := fun c a ha => ⟨fun v => W.smul_mem c (ha.1 v), fun w hw => by
        simp [ha.2 w hw]⟩ }
  have hN : Stab (homE f f) N := fun x a ha => ⟨fun v => sub_mem (hW x _ (ha.1 v)) (ha.1 _),
    fun w hw => by rw [homE_app, ha.2 w hw, ha.2 _ (hW x w hw), map_zero, sub_zero]⟩
  let Δ : QVec 𝔤.D →ₗ[ℚ] (M →ₗ[ℚ] M) := (homE f f).flip P
  obtain ⟨a, ha, e⟩ := whitehead1 (hf.hom hf) hN (Δ := Δ) (fun x y => by
    change homE f f (bk x y) P = homE f f x (homE f f y P) - homE f f y (homE f f x P)
    exact (hf.hom hf).app x y P) fun x => ⟨fun v => sub_mem (hW x _ (hP v)) (hP _),
      fun w hw => by
        change f x (P w) - P (f x w) = 0
        rw [hP' w hw, hP' _ (hW x w hw), sub_self]⟩
  refine ⟨P - a, fun v => sub_mem (hP v) (ha.1 v), fun w hw => ?_, fun x v => ?_⟩
  · rw [LinearMap.sub_apply, hP' w hw, ha.2 w hw, sub_zero]
  · have : f x (P v) - P (f x v) = f x (a v) - a (f x v) := LinearMap.congr_fun (e x) v
    rw [LinearMap.sub_apply, LinearMap.sub_apply, map_sub, ← sub_eq_zero]
    rw [← sub_eq_zero] at this
    rw [← neg_eq_zero, ← this]; abel

theorem complRed (hf : IsRep 𝔤 f) : ComplRed f := fun W hW => by
  obtain ⟨P, h1, h2, h3⟩ := exists_eproj hf hW
  refine ⟨LinearMap.ker P, ⟨Submodule.disjoint_def.2 fun w hw hk => ?_,
    codisjoint_iff.2 (eq_top_iff.2 fun v _ => ?_)⟩, fun x w hw => ?_⟩
  · rw [← h2 w hw]; exact hk
  · exact Submodule.mem_sup.2 ⟨P v, h1 v, v - P v, by
      rw [LinearMap.mem_ker, map_sub, h2 _ (h1 v), sub_self], add_sub_cancel _ _⟩
  · rw [LinearMap.mem_ker] at *; rw [h3, hw, map_zero]

/-! ### Second Whitehead lemma -/

/-- `ω` is a `2`-cocycle. -/
structure Coc2 (f : QVec 𝔤.D →ₗ[ℚ] Module.End ℚ M) (ω : QVec 𝔤.D →ₗ[ℚ] QVec 𝔤.D →ₗ[ℚ] M) :
    Prop where
  skew : ∀ x y, ω x y = -ω y x
  coc : ∀ x y z, f x (ω y z) + f y (ω z x) + f z (ω x y) =
    ω (bk x y) z + ω (bk y z) x + ω (bk z x) y

/-- The coboundary of a `1`-cochain. -/
def cob (f : QVec 𝔤.D →ₗ[ℚ] Module.End ℚ M) (ψ : QVec 𝔤.D →ₗ[ℚ] M) :
    QVec 𝔤.D →ₗ[ℚ] QVec 𝔤.D →ₗ[ℚ] M :=
  LinearMap.mk₂ ℚ (fun x y => f x (ψ y) - f y (ψ x) - ψ (bk x y))
    (fun _ _ _ => by simp only [bk_add_l, map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ => by simp only [bk_smul_l, map_smul, LinearMap.smul_apply, smul_sub])
    (fun _ _ _ => by simp only [bk, mulVec_add, map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ => by simp only [bk, mulVec_smul, map_smul, LinearMap.smul_apply, smul_sub])

@[simp] theorem cob_app (ψ : QVec 𝔤.D →ₗ[ℚ] M) (x y : QVec 𝔤.D) :
    cob f ψ x y = f x (ψ y) - f y (ψ x) - ψ (bk x y) := rfl

theorem Coc2.sub_cob (hf : IsRep 𝔤 f) {ω : QVec 𝔤.D →ₗ[ℚ] QVec 𝔤.D →ₗ[ℚ] M} (h : Coc2 f ω)
    (ψ : QVec 𝔤.D →ₗ[ℚ] M) : Coc2 f (ω - cob f ψ) where
  skew x y := by
    simp only [LinearMap.sub_apply, cob_app]
    rw [h.skew, bk_skew x y, map_neg]; abel
  coc x y z := by
    simp only [LinearMap.sub_apply, cob_app, map_sub, hf.app]
    have hj : ψ (bk (bk x y) z) + ψ (bk (bk y z) x) + ψ (bk (bk z x) y) = 0 := by
      rw [← map_add, ← map_add, bk_skew (bk y z) x, bk_jacobi x y z, bk_skew z x, bk_neg_l,
        bk_skew (bk x z) y]
      simp
    have hc := h.coc x y z
    rw [← sub_eq_zero] at hc ⊢
    rw [← hc, ← sub_zero (f x (ω y z) + f y (ω z x) + f z (ω x y) -
      (ω (bk x y) z + ω (bk y z) x + ω (bk z x) y)), ← hj]
    abel

/-- Contraction of a `2`-cochain with the Casimir tensor. -/
def ctr (f : QVec 𝔤.D →ₗ[ℚ] Module.End ℚ M) (ω : QVec 𝔤.D →ₗ[ℚ] QVec 𝔤.D →ₗ[ℚ] M) :
    QVec 𝔤.D →ₗ[ℚ] M := ∑ i, f (_root_.Shared.eb i) ∘ₗ ω (yb 𝔤 i)

theorem ctr_app (ω : QVec 𝔤.D →ₗ[ℚ] QVec 𝔤.D →ₗ[ℚ] M) (x : QVec 𝔤.D) :
    ctr f ω x = ∑ i, f (_root_.Shared.eb i) (ω (yb 𝔤 i) x) := by simp [ctr, LinearMap.sum_apply]

theorem casE_coc2 (hf : IsRep 𝔤 f) {ω : QVec 𝔤.D →ₗ[ℚ] QVec 𝔤.D →ₗ[ℚ] M} (h : Coc2 f ω)
    (x z : QVec 𝔤.D) : cob f (ctr f ω) x z = casE f (ω x z) := by
  have h1 := cas_inv (fun a b => f a (ω b z)) (by simp) (by simp) (by simp) (by simp) x
  have h2 := cas_inv (fun a b => f a (ω b x)) (by simp) (by simp) (by simp) (by simp) z
  have key : ∀ y, ω y (bk x z) = -(f y (ω x z)) + f x (ω y z) - f z (ω y x) -
      ω (bk x y) z + ω (bk z y) x := fun y => by
    have := h.coc y x z
    rw [h.skew z y, h.skew (bk x z) y, bk_skew y x, map_neg, map_neg,
      LinearMap.neg_apply] at this
    rw [← sub_eq_zero] at this ⊢
    rw [← this]; abel
  have h3 : ∀ i, f x (f (_root_.Shared.eb i) (ω (yb 𝔤 i) z)) - f z (f (_root_.Shared.eb i) (ω (yb 𝔤 i) x)) -
      f (_root_.Shared.eb i) (ω (yb 𝔤 i) (bk x z)) - f (_root_.Shared.eb i) (f (yb 𝔤 i) (ω x z)) =
      (f (bk x (_root_.Shared.eb i)) (ω (yb 𝔤 i) z) + f (_root_.Shared.eb i) (ω (bk x (yb 𝔤 i)) z)) -
        (f (bk z (_root_.Shared.eb i)) (ω (yb 𝔤 i) x) + f (_root_.Shared.eb i) (ω (bk z (yb 𝔤 i)) x)) := fun i => by
    rw [key, hf.app, hf.app]; simp only [map_sub, map_add, map_neg]; abel
  rw [← sub_eq_zero, cob_app, ctr_app, ctr_app, ctr_app, casE_app, map_sum, map_sum,
    ← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
  simp only [h3, sum_sub_distrib, sum_add_distrib, h1, h2]; abel

theorem whitehead2_zero {ω : QVec 𝔤.D →ₗ[ℚ] QVec 𝔤.D →ₗ[ℚ] M} (h : Coc2 f ω)
    (h0 : ∀ x y z, f x (ω y z) = 0) : ∃ ψ : QVec 𝔤.D →ₗ[ℚ] M, ∀ x y, ω x y = -ψ (bk x y) := by
  have hr : IsRep 𝔤 (0 : QVec 𝔤.D →ₗ[ℚ] Module.End ℚ M) := fun x y => by simp
  obtain ⟨ψ, -, e⟩ := whitehead1 (isRep_adE.hom hr) stab_top (Δ := ω) (fun x z => by
    refine LinearMap.ext fun y => ?_
    change ω (bk x z) y = (0 - ω z (bk x y)) - (0 - ω x (bk z y))
    have := h.coc x z y
    rw [h0, h0, h0, h.skew (bk z y) x, bk_skew y x, map_neg,
      LinearMap.neg_apply, h.skew (bk x y) z] at this
    rw [← sub_eq_zero] at this ⊢
    rw [← neg_eq_zero, ← this]; abel) fun _ => trivial
  exact ⟨ψ, fun x y => by rw [e x, homE_app]; simp⟩

/-- Whitehead's second lemma. -/
theorem whitehead2 (hf : IsRep 𝔤 f) {ω : QVec 𝔤.D →ₗ[ℚ] QVec 𝔤.D →ₗ[ℚ] M} (h : Coc2 f ω) :
    ∃ ψ : QVec 𝔤.D →ₗ[ℚ] M, ∀ x y, ω x y = f x (ψ y) - f y (ψ x) - ψ (bk x y) := by
  obtain ⟨R, -, hR, hfR, hi, hs⟩ := exists_split hf stab_top
  have hmem : ∀ x, ctr f ω x ∈ R := fun x => by
    rw [ctr_app]; exact R.sum_mem fun i _ => hfR _ _ trivial
  let c : Module.End ℚ R := (casE f).restrict fun r hr => hR.cas hr
  let e : R ≃ₗ[ℚ] R := LinearEquiv.ofBijective c ⟨(injective_iff_map_eq_zero c).2 fun r h =>
    Subtype.ext (hi r r.2 (congrArg Subtype.val h)), fun r => by
      obtain ⟨s, hs', e⟩ := hs r r.2; exact ⟨⟨s, hs'⟩, Subtype.ext e⟩⟩
  let ψ : QVec 𝔤.D →ₗ[ℚ] M := R.subtype ∘ₗ e.symm.toLinearMap ∘ₗ (ctr f ω).codRestrict R hmem
  have hψ : ∀ x, casE f (ψ x) = ctr f ω x := fun x =>
    congrArg Subtype.val (e.apply_symm_apply ⟨_, hmem x⟩)
  have hγ := h.sub_cob hf ψ
  obtain ⟨φ, hφ⟩ := whitehead2_zero hγ fun z x y => by
    refine zero_of_nilp hf (W := LinearMap.ker (casE f)) (n := 1)
      (fun x w hw => by rw [LinearMap.mem_ker] at *; rw [← casE_comm' hf, hw, map_zero])
      (fun w hw => by rwa [pow_one]) z ?_
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.sub_apply, map_sub, ← casE_coc2 hf h]
    simp only [cob_app, map_sub, ← casE_comm' hf, hψ, sub_self]
  -- `φ` may be projected to the invariants
  obtain ⟨P, hP, hP', hPe⟩ := exists_eproj hf hR
  have hR0 : ∀ x v, f x (v - P v) = 0 := fun x v => by
    have := hP' _ (hfR x v trivial)
    rw [hPe] at this
    rw [map_sub, this, sub_self]
  refine ⟨ψ + (LinearMap.id - P) ∘ₗ φ, fun x y => ?_⟩
  have := hφ x y
  simp only [LinearMap.sub_apply, cob_app] at this
  have hfix : ∀ v, casE f v = 0 → P v = 0 := fun v hv =>
    hi _ (hP v) (by
      rw [casE_app] at hv ⊢
      simp only [← hPe, ← map_sum, hv, map_zero])
  have hc : casE f (φ (bk x y)) = 0 := by
    rw [← neg_eq_zero, ← map_neg, ← this, map_sub, ← casE_coc2 hf h]
    simp only [cob_app, map_sub, ← casE_comm' hf, hψ, sub_self]
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
    map_add, hR0, add_zero, hfix _ hc, sub_zero]
  rw [← sub_eq_zero] at this ⊢
  rw [← this]; abel

end Rep

/-! ### The enveloping algebra -/

section Env
variable {M : Type} [AddCommGroup M] [Module ℚ M] [FiniteDimensional ℚ M]
  {f : QVec 𝔤.D →ₗ[ℚ] Module.End ℚ M}

theorem mem_wsp_two (hf : IsRep 𝔤 f) (z : QVec 𝔤.D) : f z ∈ wsp f 2 :=
  mem_of_bk (S := (wsp f 2).comap f) (fun x y => by
    rw [Submodule.mem_comap, hf]
    exact sub_mem (ModelSetup.mul_mem_wsp_succ x (ModelSetup.mem_wsp_one y))
      (ModelSetup.mul_mem_wsp_succ y (ModelSetup.mem_wsp_one x))) z

/-- The trace form is nondegenerate on the algebra generated by `f`. -/
theorem trace_nondeg (hf : IsRep 𝔤 f) {y : Module.End ℚ M} (hy : y ∈ algE f)
    (h : ∀ z ∈ algE f, LinearMap.trace ℚ M (y * z) = 0) : y = 0 := by
  have := ModelSetup.isSemisimpleRing_algE (complRed hf)
  let a : algE f := ⟨y, hy⟩
  obtain ⟨e, he, hI⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (Ideal.span {a})
  have he' : e ∈ Ideal.span {a} := hI ▸ Ideal.mem_span_singleton_self e
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 he'
  have hid : IsIdempotentElem (e : Module.End ℚ M) := congrArg Subtype.val he
  have h0 : (e : Module.End ℚ M) = 0 := (LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero hid) (by
    rw [← hb]; change LinearMap.trace ℚ M (b * y) = 0
    rw [LinearMap.trace_mul_comm]; exact h b b.2)
  have ha : a ∈ Ideal.span {e} := hI ▸ Ideal.mem_span_singleton_self a
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 ha
  change (a : Module.End ℚ M) = 0
  rw [← hc]; change (c : Module.End ℚ M) * e = 0
  rw [h0, mul_zero]

end Env

end

end Expansion.Alg
