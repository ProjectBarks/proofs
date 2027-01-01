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

public import FunctionFieldKernel.Approx.Filt
public import FunctionFieldKernel.Algebra.Api

/-!
# Link between the standard order and a setup

Denominators and scaling factors are nonzero integral elements of `k`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace KernelCore.Approx

open IsDedekindDomain
open KernelCore.Algebra (Q emb pi Bd bd_iff Splits norm_pi_pos coord ofCoord coord_sub coord_ofCoord bas)

/-! ### Rescaling the structure constants -/

section Scale

variable {F : Type} [CommRing F] {a b a' b' c : F}

/-- The map `(c² a, c² b) → (a, b)`. -/
def resc (c : F) (ha : a' = c ^ 2 * a) (hb : b' = c ^ 2 * b) : Q F a' b' →+* Q F a b where
  toFun x := ⟨x.re, c * x.imI, c * x.imJ, c ^ 2 * x.imK⟩
  map_one' := by ext <;> simp
  map_mul' x y := by subst ha hb; ext <;> simp <;> ring
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp <;> ring

theorem nrd_resc (ha : a' = c ^ 2 * a) (hb : b' = c ^ 2 * b) (x : Q F a' b') :
    nrd (resc c ha hb x) = nrd x := by subst ha hb; simp [resc, nrd]; ring

/-- The induced map on norm-one groups. -/
def rescG (c : F) (ha : a' = c ^ 2 * a) (hb : b' = c ^ 2 * b) : SL1 a' b' →* SL1 a b where
  toFun g := ⟨resc c ha hb g.val, (nrd_resc ha hb _).trans g.norm_eq⟩
  map_one' := SL1.ext (map_one _)
  map_mul' x y := SL1.ext (map_mul (resc c ha hb) x.val y.val)

end Scale

section ScaleF

variable {F : Type} [Field F] {a b a' b' c : F}

theorem inv_scale (hc : c ≠ 0) (ha : a' = c ^ 2 * a) : a = c⁻¹ ^ 2 * a' := by
  subst ha; field_simp

theorem resc_resc (hc : c ≠ 0) (ha : a' = c ^ 2 * a) (hb : b' = c ^ 2 * b) (x : Q F a b) :
    resc c ha hb (resc c⁻¹ (inv_scale hc ha) (inv_scale hc hb) x) = x := by
  ext <;> simp [resc] <;> field_simp

theorem resc_ne_zero (hc : c ≠ 0) (ha : a' = c ^ 2 * a) (hb : b' = c ^ 2 * b) {x : Q F a' b'}
    (hx : x ≠ 0) : resc c ha hb x ≠ 0 := fun h => hx (by
  have e : resc c⁻¹ (inv_scale hc ha) (inv_scale hc hb) (resc c ha hb x) = x := by
    ext <;> simp [resc] <;> field_simp
  rw [← e, h, map_zero])

theorem splits_of_aniso [NeZero (2 : F)] (ha : a ≠ 0) (hb : b ≠ 0) (h : ¬ Aniso a b) : Splits a b := by
  rw [KernelCore.Algebra.splits_iff_isotropic ha hb]
  simpa [Aniso, and_comm] using h

theorem splits_scale (ha : a' = c ^ 2 * a) (hb : b' = c ^ 2 * b) (h : Splits a b) :
    Splits a' b' := by
  obtain ⟨x, y, h⟩ := h
  exact ⟨c * x, y, by subst ha hb; rw [← h]; ring⟩

end ScaleF

theorem bd_resc {F : Type} [NormedField F] [IsUltrametricDist F] {a b a' b' c : F}
    (hc : ‖c‖ ≤ 1) (ha : a' = c ^ 2 * a) (hb : b' = c ^ 2 * b) {t : ℝ} {x : Q F a' b'}
    (hx : Bd t x) : Bd t (resc c ha hb x) := by
  obtain ⟨h0, h1, h2, h3⟩ := bd_iff.1 hx
  have m : ∀ {u w : F}, ‖u‖ ≤ 1 → ‖w‖ ≤ t → ‖u * w‖ ≤ t := fun hu hw => by
    simpa using KernelCore.Algebra.nmul_le hu hw
  exact bd_iff.2 ⟨h0, m hc h1, m hc h2,
    m (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hc) h3⟩

/-! ### The adapter -/

variable {k : Type} [Field k] [FFld k]

theorem map_scale {F : Type} [CommRing F] (f : k →+* F) {a a' n : k}
    (h : a' = n ^ 2 * a) : f a' = f n ^ 2 * f a := by rw [h]; simp

/-- A rescaling with integral structure constants. -/
theorem exists_ctx (A : Alg) : ∃ (n : A.k) (X : Ctx A.k), (n ≠ 0 ∧ Itg n) ∧
    X.a = n ^ 2 * A.a ∧ X.b = n ^ 2 * A.b := by
  obtain ⟨n, hn, hin, ha⟩ := exists_den A.a
  obtain ⟨m, hm, him, hb⟩ := exists_den A.b
  have hc : n * m ≠ 0 := mul_ne_zero hn hm
  have hi : Itg (n * m) := hin.mul him
  refine ⟨n * m, ⟨(n * m) ^ 2 * A.a, (n * m) ^ 2 * A.b, ?_, ?_,
    fun x hx => ?_⟩, ⟨hc, hi⟩, rfl, rfl⟩
  · convert (hi.mul him).mul ha using 1; ring
  · convert (hi.mul hin).mul hb using 1; ring
  · rw [← nrd_resc rfl rfl]; exact fun h => resc_ne_zero hc rfl rfl hx (A.aniso _ h)

theorem inK_iff_deep (Z : Setup) {v : Place Z.k} {n : ℕ} {g : Z.Gv v} :
    Z.InK v n g ↔ g.val - 1 ∈ KernelCore.Algebra.deep n (Z.Ocomp v) := by
  rw [Setup.InK, KernelCore.Algebra.maxIdeal_pow_smul]

theorem exists_inK (Z : Setup) {n : Z.k} {X : Ctx Z.k} (hn : Itg n) (ha : X.a = (n : Z.k) ^ 2 * Z.a)
    (hb : X.b = (n : Z.k) ^ 2 * Z.b) (v : Place Z.k) (d : ℕ) :
    ∃ d', ∀ g ∈ X.K v d', Z.InK v d (rescG _ (map_scale _ ha) (map_scale _ hb) g) := by
  obtain ⟨C, hC, h⟩ := ((KernelCore.Algebra.isOrder_iff.1 Z.isOrder).toIsLat.isLat_comp v).nbhd
  have hp : 0 < ‖pi v ^ d‖ := by rw [norm_pow]; exact pow_pos (norm_pi_pos v) d
  obtain ⟨d', hd'⟩ := exists_pow_pi_le v (mul_pos hp hC)
  refine ⟨d', fun g hg => (inK_iff_deep Z).2 ?_⟩
  rw [KernelCore.Algebra.mem_scale_iff (KernelCore.Algebra.pi_pow_ne v d)]
  refine h _ ?_
  change Bd C ((pi v ^ d)⁻¹ • (resc _ (map_scale _ ha) (map_scale _ hb) g.val - 1))
  rw [← map_one (resc _ (map_scale _ ha) (map_scale _ hb)), ← map_sub]
  refine ((bd_resc (hn v) _ _ (hg.2.mono hd')).smul _).mono (le_of_eq ?_)
  rw [norm_inv, inv_mul_cancel_left₀ hp.ne']

/-- The places of `T` outside `S`. -/
def outOf (S T : Finset (Place k)) : Finset {v // v ∉ S} :=
  open Classical in T.subtype (· ∉ S)

theorem mem_outOf {S T : Finset (Place k)} {v : {v // v ∉ S}} : v ∈ outOf S T ↔ v.1 ∈ T := by
  classical
  exact Finset.mem_subtype

/-- Strong approximation passes from the standard order to `Z`. -/
theorem approx_of_strong (Z : Setup) {n : Z.k} {X : Ctx Z.k} (hn : n ≠ 0) (hi : Itg n)
    (ha : X.a = n ^ 2 * Z.a) (hb : X.b = n ^ 2 * Z.b) (hs : (X.sys Z.S).Strong) :
    StrongApprox Z := by
  classical
  intro T g l
  have hc : ∀ v : Place Z.k, emb v n ≠ 0 := fun v => (map_ne_zero _).2 hn
  let φ : ∀ v : Z.Out, X.Gv v.1 →* Z.Gv v.1 := fun v =>
    rescG _ (map_scale _ ha) (map_scale _ hb)
  let ψ : ∀ v : Z.Out, Z.Gv v.1 →* X.Gv v.1 := fun v =>
    rescG _ (inv_scale (hc v) (map_scale _ ha)) (inv_scale (hc v) (map_scale _ hb))
  have hφ : ∀ v (x : X.G), φ v (X.toLoc v.1 x) = Z.toLoc v.1 (rescG _ ha hb x) := fun v x =>
    SL1.ext (by
      change (⟨_, emb v.1 n * emb v.1 _, emb v.1 n * emb v.1 _,
        emb v.1 n ^ 2 * emb v.1 _⟩ : Z.Dv v.1) = ⟨_, emb v.1 ((n : Z.k) * _),
        emb v.1 ((n : Z.k) * _), emb v.1 ((n : Z.k) ^ 2 * _)⟩
      simp only [map_mul, map_pow]; rfl)
  let d := T.sup fun v => expo v.1 l.1
  have hL := (KernelCore.Algebra.isOrder_iff.1 Z.isOrder).toIsLat
  obtain ⟨x, hx, hx'⟩ := hs.transfer
    (fun v m g => Z.InK v.1 (if m = 0 then 0 else d) (φ v g))
    (fun v m => exists_inK Z hi ha hb v.1 _) (outOf Z.S hL.finite_comp_ne.toFinset)
    (fun v hv g hg => by
      have he : Z.Ocomp v.1 = KernelCore.Algebra.std (Ov v.1) _ _ :=
        not_not.1 fun h => hv (mem_outOf.2 ((Set.Finite.mem_toFinset _).2 h))
      rw [ite_eq_left rfl, inK_iff_deep, KernelCore.Algebra.deep_zero, he, KernelCore.Algebra.mem_std_ov]
      have := hg.2
      rw [pow_zero] at this
      change Bd 1 (resc _ (map_scale _ ha) (map_scale _ hb) g.val - 1)
      rw [← map_one (resc _ (map_scale _ ha) (map_scale _ hb)), ← map_sub]
      exact bd_resc (hi v.1) _ _ this)
    T (fun v => ψ v (g v)) 1
  refine ⟨rescG _ ha hb x, fun v hv => ?_, fun v hv => ?_⟩
  · have := hx v hv
    have e : φ v (ψ v (g v)) = g v := SL1.ext (resc_resc (hc v) _ _ _)
    simp only [one_ne_zero, ite_false, map_mul, map_inv, e] at this
    change Z.InK v.1 d ((g v)⁻¹ * φ v (X.toLoc v.1 x)) at this
    rw [hφ, inK_iff_deep] at this
    exact (inK_iff_deep Z).2 (KernelCore.Algebra.deep_anti (Finset.le_sup (f := fun v : Z.Out =>
      expo v.1 l.1) hv) this)
  · have := hx' v hv
    change Z.InK v.1 0 (φ v (X.toLoc v.1 x)) at this
    rwa [hφ] at this

/-- A place outside `S`. -/
theorem exists_place_out (S : Finset (Place k)) : ∃ w : Place k, w ∉ S :=
  let ⟨w, hw, _⟩ := KernelCore.Algebra.exists_odd_notMem S; ⟨w, hw⟩

namespace Ctx

variable (X : Ctx k)

/-- The standard basis. -/
def gen (i : Fin 4) : X.D := bas i

variable {X}

theorem inO_iff {x : X.D} : InO x ↔ ∀ i, Itg (coord x i) :=
  ⟨fun h i v => at_iff.1 (h v) i, fun h v => at_iff.2 fun i => h i v⟩

theorem inO_gen (p : Fin 4) : InO (X.gen p) := inO_iff.2 fun i v => by
  rw [gen]; unfold bas; rw [coord_ofCoord]
  by_cases h : i = p
  · subst h; simp
  · simp [h]

theorem mem_span_gen {x : X.D} (hx : InO x) : x ∈ Submodule.span (OInt k) (Set.range X.gen) := by
  rw [← KernelCore.Algebra.sum_bas x]
  refine sum_mem fun i _ => ?_
  obtain ⟨y, hy⟩ := (inO_iff.1 hx i).exists
  rw [← hy, algebraMap_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Approximate a quaternion integral on `V` by an element of the standard order. -/
theorem exists_inO_near (V : Finset (Place k)) {x : X.D} (hx : ∀ v ∈ V, At v 1 x) {ε : ℝ}
    (hε : 0 < ε) : ∃ y : X.D, InO y ∧ ∀ v ∈ V, At v ε (x - y) := by
  choose y hy using fun i : Fin 4 => crt V (fun v => emb v (coord x i))
    (fun v hv => at_iff.1 (hx v hv) i) hε
  refine ⟨ofCoord fun i => (y i : k), inO_iff.2 fun i => by simpa using itg_coe (y i),
    fun v hv => at_iff.2 fun i => ?_⟩
  rw [coord_sub, coord_ofCoord]
  simpa [nv, norm_sub_rev] using hy i v hv

end Ctx

end KernelCore.Approx

end
