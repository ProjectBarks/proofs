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

public import TernaryKernel.Bridge.Adel
public import TernaryKernel.Bridge.Arith

/-!
# `G(A_S)` as a realization of the adelic system
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace LayerLib.Br

open TernaryKernel NumberField Filter Topology
open CoreLib (QA cjQ mapQ gram SUq Setup OrderApi map_gram mapSU)
open scoped Matrix

noncomputable section

variable {K : Type} [Field K] [NumberField K] {σ : K ≃ₐ[ℚ] K} {J : Mat K} {p : Place}
  {S : Finset Place}

/-! ## Components of adelic matrices -/

/-- The component at `v` of an adelic matrix. -/
abbrev at' {δ : ℕ} (v : Out S) (A : Mat (QA (Adeles S) δ)) : Mat (QA (Kv v.1) δ) :=
  A.map (mapQ (ev v))

theorem qa_ext {δ : ℕ} {x y : QA (Adeles S) δ} (h : ∀ v, mapQ (ev v) x = mapQ (ev v) y) :
    x = y :=
  QuadraticAlgebra.ext (ev_ext fun v => congrArg QuadraticAlgebra.re (h v))
    (ev_ext fun v => congrArg QuadraticAlgebra.im (h v))

theorem at_ext {δ : ℕ} {A B : Mat (QA (Adeles S) δ)} (h : ∀ v, at' v A = at' v B) : A = B :=
  Matrix.ext fun i j => qa_ext fun v => congrFun (congrFun (h v) i) j

theorem at_one {δ : ℕ} (v : Out S) : at' v (1 : Mat (QA (Adeles S) δ)) = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

theorem at_sub {δ : ℕ} (v : Out S) (A B : Mat (QA (Adeles S) δ)) :
    at' v (A - B) = at' v A - at' v B :=
  Matrix.map_sub _ (map_sub _) _ _

theorem at_up {Z : Setup} (v : Out S) (A : Mat Z.K) : at' v (A.map (upQ S Z.δ)) = A.map (Z.loc v.1) :=
  rfl

theorem deep_iff_at {Z : Setup} {n : ℕ} (hn : n ≠ 0) (A : Mat (QA (Adeles S) Z.δ)) :
    Deep n A ↔ ∀ v : Out S, MQDp (n.factorization v.1.prime) (at' v A) := by
  simp only [deep_iff, mem_nZhat_iff hn]
  exact ⟨fun h v i j => ⟨(h i j).1 v, (h i j).2 v⟩,
    fun h i j => ⟨fun v => (h v i j).1, fun v => (h v i j).2⟩⟩

theorem finite_not_mqdp {Z : Setup} (A : Mat (QA (Adeles S) Z.δ)) :
    {v : Out S | ¬ MQDp 0 (at' v A)}.Finite := by
  have : ∀ᶠ v : Out S in cofinite, ∀ i, ev v (encA A i) ∈ Ov v.1 :=
    eventually_all.2 fun i => eventually_ev_mem _
  exact Set.Finite.subset this fun v hv h =>
    hv fun i j => ⟨Dp.zero_iff.2 (h (i, j, false)), Dp.zero_iff.2 (h (i, j, true))⟩

/-- Assemble an adelic matrix from its components. -/
def glue {Z : Setup} (f : ∀ v : Out S, Mat (Z.Kloc v.1))
    (hf : ∀ᶠ v in cofinite, MQDp 0 (f v)) : Mat (QA (Adeles S) Z.δ) :=
  Matrix.of fun i j =>
    ⟨mkAd (fun v => (f v i j).re) (hf.mono fun _ h => Dp.zero_iff.1 (h i j).1),
      mkAd (fun v => (f v i j).im) (hf.mono fun _ h => Dp.zero_iff.1 (h i j).2)⟩

theorem at_glue {Z : Setup} (f : ∀ v : Out S, Mat (Z.Kloc v.1))
    (hf : ∀ᶠ v in cofinite, MQDp 0 (f v)) (v : Out S) : at' v (glue f hf) = f v := rfl

theorem at_form {δ b₁ b₂ : ℕ} (v : Out S) (A : Mat (QA (Adeles S) δ)) :
    at' v (Aᵀ * gram b₁ b₂ * A.map cjQ) = (at' v A)ᵀ * gram b₁ b₂ * (at' v A).map cjQ := by
  have e : at' v (A.map cjQ) = (at' v A).map cjQ := Matrix.ext fun _ _ => mq_cj _ _
  rw [at', Matrix.map_mul, Matrix.map_mul, map_gram, ← e]; rfl

/-- Assemble an adelic group element from its components. -/
def glueSU {Z : Setup} (f : ∀ v : Out S, Z.Gloc v.1)
    (hf : ∀ᶠ v in cofinite, MQDp 0 (mm (f v))) : SUq (Adeles S) Z.δ Z.b₁ Z.b₂ :=
  ⟨⟨glue (fun v => mm (f v)) hf, qa_ext fun v => by
      rw [RingHom.map_det, map_one]
      exact det_mm (f v)⟩,
    at_ext fun v => by
      rw [at_form, at_glue]
      exact (f v).2.trans (map_gram _ _ _).symm⟩

/-! ## Components of `G(A_S)` -/

theorem ne_p {Z : Setup} (hp : Z.p ∈ S) (v : Out S) : v.1 ≠ Z.p := fun e => v.2 (e ▸ hp)

variable (S) in
/-- The component at `v` of an element of `G(A_S)`. -/
def cmpv (M : Model σ J p) (hp : M.Z.p ∈ S) (v : Out S) : GA σ J S →* M.Z.Gv v.1 :=
  (MulEquiv.subgroupCongr (M.Z.GvS_eq (ne_p hp v)).symm).toMonoidHom.comp
    ((mapSU (ev v)).comp (chgA S M).e.toMonoidHom)

theorem lval_cmpv (M : Model σ J p) (hp : M.Z.p ∈ S) (v : Out S) (a : GA σ J S) :
    M.Z.lval (cmpv S M hp v a) = at' v (am M a) := rfl

open Classical in
variable (S) in
/-- The component at any place; trivial inside `S`. -/
def cmpA (M : Model σ J p) (hp : M.Z.p ∈ S) (v : Place) : GA σ J S →* M.Z.Gv v :=
  if h : v ∈ S then 1 else cmpv S M hp ⟨v, h⟩

theorem cmpA_in (M : Model σ J p) (hp : M.Z.p ∈ S) {v : Place} (h : v ∈ S) (a : GA σ J S) :
    cmpA S M hp v a = 1 := by
  rw [cmpA, dite_eq_left h]; rfl

theorem cmpA_out (M : Model σ J p) (hp : M.Z.p ∈ S) (v : Out S) (a : GA σ J S) :
    cmpA S M hp v.1 a = cmpv S M hp v a := by
  rw [cmpA, dite_eq_right v.2]

theorem inKn_cmpv (M : Model σ J p) (hp : M.Z.p ∈ S) {n : ℕ} (hn : n ≠ 0) (a : GA σ J S) :
    Deep n (am M a - 1) ↔ ∀ v : Out S, M.Z.InKn v.1 n (cmpv S M hp v a) := by
  rw [deep_iff_at hn]
  refine forall_congr' fun v => ?_
  rw [Setup.InKn, inK_iff, lval_cmpv, at_sub, at_one]

variable {L : Submodule (𝓞 K) (Fin 3 → K)} {M : Model σ J p}

theorem mem_box_cmpA (hp : M.Z.p ∈ S) (hO : OrderApi M.Z) (n : Lev) (a : GA σ J S) :
    a ∈ (sys M.Z hO).box (cmpA S M hp) n ↔ Deep n.1 (am M a - 1) := by
  rw [mem_box_iff, inKn_cmpv M hp n.2]
  refine ⟨fun h v => cmpA_out M hp v a ▸ h v.1, fun h v => ?_⟩
  by_cases hv : v ∈ S
  · rw [cmpA_in M hp hv]; exact mem_sysK.1 (one_mem ((sys M.Z hO).K v n))
  · exact (cmpA_out M hp ⟨v, hv⟩ a).symm ▸ h ⟨v, hv⟩

theorem exists_glue (hp : M.Z.p ∈ S) (hO : OrderApi M.Z) (x : (sys M.Z hO).GA) :
    ∃ a : GA σ J S, ∀ v, v ∉ (S : Set Place) → cmpA S M hp v a = (sys M.Z hO).comp v x := by
  let f : ∀ v : Out S, M.Z.Gloc v.1 := fun v =>
    MulEquiv.subgroupCongr (M.Z.GvS_eq (ne_p hp v)) ((sys M.Z hO).comp v.1 x)
  have hf : ∀ᶠ v in cofinite, MQDp 0 (mm (f v)) :=
    ((Abs.Sys.finite_bad x).preimage Subtype.val_injective.injOn).subset fun v hv =>
      fun h => hv (mqdp_of_inK (mem_sysK1.1 h))
  refine ⟨(chgA S M).e.symm (glueSU f hf), fun v hv => ?_⟩
  have hv' : v ∉ S := hv
  rw [cmpA_out M hp ⟨v, hv'⟩]
  refine Gv_ext ?_
  rw [lval_cmpv, am, MulEquiv.apply_symm_apply]
  rfl

/-- `G(A_S)` realizes the adelic system outside `S`. -/
def Den.real (D : Den M L) (hO : OrderApi M.Z) (hp : M.Z.p ∈ S) :
    Real (D.cmp hO hp) (toGA σ J S) where
  c := cmpA S M hp
  c_in _ hv := cmpA_in M hp hv
  c_f v hv g := by
    have hv' : v ∉ S := hv
    rw [cmpA_out M hp ⟨v, hv'⟩]
    refine Gv_ext ?_
    change at' ⟨v, hv'⟩ (am M (toGA σ J S g)) = M.Z.lval (M.Z.toLoc v (M.c.e g))
    rw [am_toGA, lval_toLoc (ne_p hp ⟨v, hv'⟩)]; rfl
  ext a b h := (chgA S M).e.injective (mm_ext (at_ext fun v => by
    have := congrArg M.Z.lval (h v.1)
    rwa [cmpA_out, cmpA_out] at this))
  fin a := by
    refine ((finite_not_mqdp (am M a)).image Subtype.val).subset fun v hv => ?_
    by_cases hS : v ∈ S
    · exact absurd (by rw [cmpA_in M hp hS]; exact one_mem _) hv
    · refine ⟨⟨v, hS⟩, fun h => hv (mem_sysK1.2 (inK_of_mqdp ?_)), rfl⟩
      rw [cmpA_out M hp ⟨v, hS⟩]; exact h
  surj := exists_glue hp hO
  nhds n := mem_of_superset (deep_mem_nhds M n.2) fun a => (mem_box_cmpA hp hO n a).2
  basis U hU :=
    let ⟨n, hn, h⟩ := exists_deep M hU
    ⟨⟨n, hn⟩, fun a ha => h ((mem_box_cmpA hp hO ⟨n, hn⟩ a).1 ha)⟩

end

end LayerLib.Br
