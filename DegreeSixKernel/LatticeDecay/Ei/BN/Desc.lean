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
public import DegreeSixKernel.LatticeDecay.Ei.BN.Side
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Descent of the binorm principle to the base field -/

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero Polynomial
open scoped Pointwise AdicCompletionExtension

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace LatticeDecay.Ei.BN

noncomputable section
/-- Coefficients of the cubic `X³ - a X² + b X - c`. -/
structure C3 (B : Type) where
  a : B
  b : B
  c : B

namespace C3

variable {B : Type} [Field B] (p : C3 B)

/-- The polynomial. -/
def poly : B[X] := cpoly p.a p.b p.c

/-- The value at `x` along `ι`. -/
def ev {A : Type} [CommRing A] (ι : B →+* A) (x : A) : A := cval (ι p.a) (ι p.b) (ι p.c) x

/-- `p` has a root along `ι`. -/
def HasRoot {A : Type} [CommRing A] (ι : B →+* A) : Prop := ∃ x : A, p.ev ι x = 0

/-- `p` has a root at `v`. -/
def RootAt [NumberField B] (v : Pl B) : Prop := p.HasRoot (algebraMap B (v.adicCompletion B))

variable {p}

theorem ev_eq {A : Type} [CommRing A] (ι : B →+* A) (x : A) : p.poly.eval₂ ι x = p.ev ι x := by
  simp [poly, cpoly, ev, cval]

theorem aeval_poly {A : Type} [CommRing A] [Algebra B A] (x : A) :
    aeval x p.poly = p.ev (algebraMap B A) x := ev_eq _ x

theorem ev_comp {A A' : Type} [CommRing A] [CommRing A'] (ι : B →+* A) (j : A →+* A') (x : A) :
    p.ev (j.comp ι) (j x) = j (p.ev ι x) := by simp [ev, cval]

theorem irr3 (h : ∀ x : B, cval p.a p.b p.c x ≠ 0) : Irr3 p.poly := by
  have hd : p.poly.natDegree = 3 := cpoly_natDegree ..
  refine ⟨cpoly_monic .., irreducible_of_degree_le_three_of_not_isRoot (by rw [hd]; decide)
    fun x hx ↦ h x ?_, hd⟩
  have := ev_eq (p := p) (RingHom.id B) x
  rw [eval₂_id] at this
  exact this.symm.trans hx

end C3

/-! ### The discriminant of an integral model -/

section Disc

variable {B : Type} [Field B] [NumberField B]

theorem isIntegral_of_cval {A : Type} [CommRing A] {a b c x : A} (ha : IsIntegral ℤ a)
    (hb : IsIntegral ℤ b) (hc : IsIntegral ℤ c) (hx : cval a b c x = 0) : IsIntegral ℤ x := by
  let a' : integralClosure ℤ A := ⟨a, ha⟩
  let b' : integralClosure ℤ A := ⟨b, hb⟩
  let c' : integralClosure ℤ A := ⟨c, hc⟩
  have : IsIntegral (integralClosure ℤ A) x := ⟨cpoly a' b' c', cpoly_monic .., by
    change aeval x (cpoly a' b' c') = 0
    rw [aeval_cpoly]; exact hx⟩
  exact isIntegral_trans x this

theorem exists_scale (p : C3 B) : ∃ n : ℤ, n ≠ 0 ∧ IsIntegral ℤ (n * p.a) ∧
    IsIntegral ℤ (n * p.b) ∧ IsIntegral ℤ (n * p.c) := by
  classical
  have : Algebra.IsAlgebraic ℤ B :=
    (IsFractionRing.comap_isAlgebraic_iff (A := ℤ) (K := ℚ)).2 inferInstance
  obtain ⟨n, hn, h⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ
    ({p.a, p.b, p.c} : Finset B)
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
    zsmul_eq_mul] at h
  exact ⟨n, hn, h⟩

theorem cval_scale {A : Type} [CommRing A] {a b c x : A} (n : A) (hx : cval a b c x = 0) :
    cval (n * a) (n ^ 2 * b) (n ^ 3 * c) (n * x) = 0 := by
  unfold cval at *; linear_combination n ^ 3 * hx

variable {p : C3 B} {n : ℤ}

theorem scale_int (ha : IsIntegral ℤ (n * p.a)) (hb : IsIntegral ℤ (n * p.b))
    (hc : IsIntegral ℤ (n * p.c)) {A : Type} [Field A] [Algebra B A] {x : A}
    (hx : aeval x p.poly = 0) : IsIntegral ℤ (n * x) := by
  rw [C3.aeval_poly] at hx
  have h := cval_scale (n : A) hx
  have ha' := ha.algebraMap (B := A)
  have hb' := (hb.algebraMap (B := A)).mul (isIntegral_algebraMap (R := ℤ) (A := A) (x := n))
  have hc' := (hc.algebraMap (B := A)).mul
    ((isIntegral_algebraMap (R := ℤ) (A := A) (x := n)).pow 2)
  simp only [map_mul, map_intCast, eq_intCast] at ha' hb' hc'
  refine isIntegral_of_cval ha' hb' hc' ?_
  rw [← h]; unfold cval; ring

theorem disc_eq {A : Type} [Field A] [Algebra B A] {x y z : A} (hx : aeval x p.poly = 0)
    (hy : aeval y p.poly = 0) (hz : aeval z p.poly = 0) (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) (n : ℤ) :
    algebraMap B A (cdisc (n * p.a) (n ^ 2 * p.b) (n ^ 3 * p.c)) =
      ((n * x - n * y) * (n * x - n * z) * (n * y - n * z)) ^ 2 := by
  rw [C3.aeval_poly] at hx hy hz
  obtain ⟨h1, h2, h3⟩ := vieta hx hy hz hxy hxz hyz
  rw [← cdisc_eq]; simp only [cdisc, map_add, map_sub, map_mul, map_pow, map_intCast,
    map_ofNat, h1, h2, h3]; ring

end Disc

/-! ### Discriminant data -/

/-- An integral model of `p` and its discriminant. -/
structure Disc {B : Type} [Field B] (p : C3 B) where
  n : ℤ
  ne : n ≠ 0
  ha : IsIntegral ℤ (n * p.a)
  hb : IsIntegral ℤ (n * p.b)
  hc : IsIntegral ℤ (n * p.c)

/-- The discriminant of the integral model. -/
def Disc.Δ {B : Type} [Field B] {p : C3 B} (d : Disc p) : B :=
  cdisc (d.n * p.a) (d.n ^ 2 * p.b) (d.n ^ 3 * p.c)

section Disc2

variable {B : Type} [Field B] [NumberField B] {p : C3 B}

theorem Disc.int (d : Disc p) {A : Type} [Field A] [Algebra B A] {x : A}
    (hx : aeval x p.poly = 0) : IsIntegral ℤ (d.n * x) := scale_int d.ha d.hb d.hc hx

theorem Disc.scale_ne (d : Disc p) {A : Type} [Field A] [CharZero A] {x y : A} (h : x ≠ y) :
    (d.n : A) * x ≠ d.n * y := fun e ↦ h (mul_left_cancel₀ (Int.cast_ne_zero.2 d.ne) e)

theorem Tri.ne {f : B[X]} {E : Type} [Field E] [Algebra B E] (t : Tri f E) {i j : Fin 3}
    (h : i ≠ j) : t.r i ≠ t.r j := fun e ↦ h (t.inj e)

theorem Tri.third {f : B[X]} {E : Type} [Field E] [NumberField E] [Algebra B E] (t : Tri f E) {x y : E}
    (hx : aeval x f = 0) (hy : aeval y f = 0) (hxy : x ≠ y) :
    ∃ z, aeval z f = 0 ∧ x ≠ z ∧ y ≠ z := by
  obtain ⟨i, rfl⟩ := (t.root _).1 hx
  obtain ⟨j, rfl⟩ := (t.root _).1 hy
  obtain ⟨l, hl, hl'⟩ : ∃ l : Fin 3, i ≠ l ∧ j ≠ l := by
    clear * - ; revert i j; decide
  exact ⟨t.r l, t.aeval_r l, t.ne hl, t.ne hl'⟩

theorem Disc.div (d : Disc p) {E : Type} [Field E] [NumberField E] [Algebra B E] (t : Tri p.poly E) {x y : E}
    (hx : aeval x p.poly = 0) (hy : aeval y p.poly = 0) (hxy : x ≠ y) :
    ∃ z : E, IsIntegral ℤ z ∧ algebraMap B E d.Δ = (d.n * y - d.n * x) * z := by
  obtain ⟨z, hz, hxz, hyz⟩ := t.third hx hy hxy
  have ix := d.int hx
  have iy := d.int hy
  have iz := d.int hz
  refine ⟨(d.n * y - d.n * x) * ((d.n * x - d.n * z) * (d.n * y - d.n * z)) ^ 2,
    (iy.sub ix).mul (((ix.sub iz).mul (iy.sub iz)).pow 2), ?_⟩
  rw [Disc.Δ, disc_eq hx hy hz hxy hxz hyz]; ring

theorem Disc.Δ_ne (d : Disc p) (hf : Irr3 p.poly) : d.Δ ≠ 0 := by
  obtain ⟨t⟩ := nonempty_tri (E := p.poly.SplittingField) hf (SplittingField.splits _)
  intro h
  have := disc_eq (t.aeval_r 0) (t.aeval_r 1) (t.aeval_r 2) (t.ne (by decide))
    (t.ne (by decide)) (t.ne (by decide)) d.n
  rw [← Disc.Δ, h, map_zero, eq_comm] at this
  simp only [pow_eq_zero_iff two_ne_zero, mul_eq_zero, sub_eq_zero] at this
  rcases this with (h | h) | h <;> exact d.scale_ne (t.ne (by decide)) h

end Disc2

/-! ### Descent along one side -/

section Down

variable {B F K : Type} [Field B] [NumberField B] [Field F] [NumberField F] [Field K]
  [NumberField K] [Algebra B F] [Algebra F K] [Algebra B K]
  [IsScalarTower B F K]

/-- The output of the binorm principle for one cubic. -/
def Out (p : C3 B) (m k : ℕ) (q : B[X]) (N : B) : Prop :=
  ∀ (L : Type) [Field L] [Algebra B L] (x : L), Module.finrank B L = 3 →
    p.ev (algebraMap B L) x = 0 →
    Algebra.norm B (aeval x q) = N ∧ Sm m 0 (Algebra.norm B ((aeval x q - 1) / (m : L) ^ k)) ∧
      ∀ [NumberField L], Nr m k (aeval x q)

theorem nr_equiv {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    (e : K ≃+* L) {m k : ℕ} {x : K} (h : Nr m k x) : Nr m k (e x) := by
  let _ : Algebra K L := e.toRingHom.toAlgebra
  exact (nr_algebraMap_iff (K := K) (L := L)).2 h

theorem out_of_nr (E : Type) [Field E] [NumberField E] [Algebra B E] [IsGalois B E]
    {p : C3 B} (hf : Irr3 p.poly) [Fact (Irreducible p.poly)]
    [NumberField (AdjoinRoot p.poly)] [Algebra (AdjoinRoot p.poly) E]
    [IsScalarTower B (AdjoinRoot p.poly) E] {m k : ℕ} (hm : m ≠ 0) {q : B[X]}
    (hq : Nr m k (AdjoinRoot.mk p.poly q)) :
    Out p m k q (Algebra.norm B (AdjoinRoot.mk p.poly q)) := by
  intro L _ _ x hL hx
  rw [← C3.aeval_poly] at hx
  rw [← equivR_mk hf hL x hx, Algebra.norm_eq_of_algEquiv]
  refine ⟨rfl, ?_, ?_⟩
  · have := Sm.norm (L := B) E ((sm_iff_div hm).1 hq)
    rw [← Algebra.norm_eq_of_algEquiv (equivR hf hL x hx)] at this
    simpa using this
  · intro _
    exact nr_equiv (equivR hf hL x hx).toRingEquiv hq

theorem descend (E : Type) [Field E] [NumberField E] [Algebra K E] [Algebra B E]
    [IsScalarTower B K E] [IsGalois B E] {p : C3 B} (hf : Irr3 p.poly) {θ : K}
    (hθ : aeval θ p.poly = 0) {m k : ℕ} (hm : m ≠ 0) {α : K} (hα : Nr m k α)
    (e : ℕ) {s : B} (hs : Nr m k s) :
    ∃ q : B[X], Out p m k q (Algebra.norm B (Algebra.norm F α) ^ e * s ^ 3) := by
  have : Fact (Irreducible p.poly) := ⟨hf.irr⟩
  have : Module.Finite B (AdjoinRoot p.poly) := (AdjoinRoot.powerBasis hf.monic.ne_zero).finite
  have : NumberField (AdjoinRoot p.poly) := .of_module_finite B _
  let φ := liftR θ hθ
  let _ : Algebra (AdjoinRoot p.poly) K := φ.toRingHom.toAlgebra
  have : IsScalarTower B (AdjoinRoot p.poly) K := .of_algebraMap_eq' φ.comp_algebraMap.symm
  let _ : Algebra (AdjoinRoot p.poly) E := ((algebraMap K E).comp φ.toRingHom).toAlgebra
  have : IsScalarTower (AdjoinRoot p.poly) K E := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower B (AdjoinRoot p.poly) E := .of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply B K E, IsScalarTower.algebraMap_apply B (AdjoinRoot p.poly) K,
      IsScalarTower.algebraMap_apply (AdjoinRoot p.poly) K E]
  have : IsGalois (AdjoinRoot p.poly) E := .tower_top_of_isGalois B _ E
  set y := Algebra.norm (AdjoinRoot p.poly) α ^ e * algebraMap B (AdjoinRoot p.poly) s with hy
  have hy1 : Nr m k y := ((Nr.norm E hα).pow e).mul (nr_algebraMap_iff.2 hs)
  have hy2 : Algebra.norm B y = Algebra.norm B (Algebra.norm F α) ^ e * s ^ 3 := by
    rw [hy, map_mul, map_pow, Algebra.norm_norm, Algebra.norm_norm, Algebra.norm_algebraMap,
      finrank_adjoinRoot hf]
  obtain ⟨q, hq⟩ := AdjoinRoot.mk_surjective y
  refine ⟨q, ?_⟩
  rw [← hy2, ← hq]
  exact out_of_nr E hf hm (hq ▸ hy1)

end Down

/-! ### One side -/

section OneSide

variable {B F K E : Type} [Field B] [NumberField B] [Field F] [NumberField F] [Field K]
  [NumberField K] [Field E] [NumberField E] [Algebra B F] [Algebra F K] [Algebra B K]
  [IsScalarTower B F K] [Algebra K E] [Algebra B E] [IsScalarTower B K E]

theorem aeval_map_iff {A : Type} [Field A] [Algebra F A] (f : B[X]) (x : A) :
    aeval x (f.map (algebraMap B F)) = f.eval₂ ((algebraMap F A).comp (algebraMap B F)) x := by
  rw [aeval_def, eval₂_map]

theorem aeval_map_K (f : B[X]) (x : K) :
    aeval x (f.map (algebraMap B F)) = aeval x f := by
  rw [aeval_map_iff, ← IsScalarTower.algebraMap_eq, aeval_def]

theorem comp_eq (u : Pl F) :
    (algebraMap F (u.adicCompletion F)).comp (algebraMap B F) =
      (algebraMap ((u.under (𝓞 B)).adicCompletion B) (u.adicCompletion F)).comp
        (algebraMap B ((u.under (𝓞 B)).adicCompletion B)) := by
  rw [← IsScalarTower.algebraMap_eq, ← IsScalarTower.algebraMap_eq]

variable {p : C3 B} {θ : K}

theorem spl_iff (hf : Irr3 p.poly) (hd : Module.finrank B F ∣ 4)
    (hK : Module.finrank F K = 3) (hθ : aeval θ p.poly = 0) (u : Pl F) :
    Spl F K u ↔ p.HasRoot ((algebraMap ((u.under (𝓞 B)).adicCompletion B)
      (u.adicCompletion F)).comp (algebraMap B ((u.under (𝓞 B)).adicCompletion B))) := by
  have hθ' : aeval θ (p.poly.map (algebraMap B F)) = 0 := by rwa [aeval_map_K]
  rw [← comp_eq]
  constructor
  · intro h
    obtain ⟨r, hr⟩ := exists_root_of_spl hθ' h
    exact ⟨r, by rwa [aeval_map_iff, C3.ev_eq] at hr⟩
  · rintro ⟨r, hr⟩
    exact spl_of_root (hf.map hd) hK hθ' (r := r) (by rwa [aeval_map_iff, C3.ev_eq])

theorem spl_of_rootAt (hf : Irr3 p.poly) (hd : Module.finrank B F ∣ 4)
    (hK : Module.finrank F K = 3) (hθ : aeval θ p.poly = 0) {u : Pl F}
    (h : p.RootAt (u.under (𝓞 B))) : Spl F K u := by
  obtain ⟨r, hr⟩ := h
  exact (spl_iff hf hd hK hθ u).2 ⟨_, by rw [C3.ev_comp, hr, map_zero]⟩

theorem not_spl_of (hf : Irr3 p.poly) (hd : Module.finrank B F ∣ 4)
    (hK : Module.finrank F K = 3) (hθ : aeval θ p.poly = 0) {u : Pl F}
    (hloc : Module.finrank ((u.under (𝓞 B)).adicCompletion B) (u.adicCompletion F) ∣ 4)
    (h : ¬ p.RootAt (u.under (𝓞 B))) : ¬ Spl F K u := fun hs ↦ by
  obtain ⟨r, hr⟩ := (spl_iff hf hd hK hθ u).1 hs
  exact no_root_of_dvd _ hf (fun r hr ↦ h ⟨r, by rwa [C3.ev_eq] at hr⟩) hloc r
    (by rwa [C3.ev_eq])

theorem vl_alg_eq_one {u : Pl F} {x : B} (h : vl (u.under (𝓞 B)) x = 1) :
    vl u (algebraMap B F x) = 1 := by rw [vl_algebraMap (u.under (𝓞 B)) u, h, one_pow]

theorem unr_of_disc (d : Disc p) (t : Tri p.poly E) {σ : K ≃ₐ[F] K} (h : Cyc3 σ)
    (hf : Irr3 p.poly) (hd : Module.finrank B F ∣ 4) (hθ : aeval θ p.poly = 0) {u : Pl F}
    (hu : vl (u.under (𝓞 B)) d.Δ = 1) : Unr F K u := by
  have hn : (d.n : K) ≠ 0 := Int.cast_ne_zero.2 d.ne
  have hE : ∀ x : K, aeval x p.poly = 0 → aeval (algebraMap K E x) p.poly = 0 := fun x hx ↦ by
    rw [aeval_algebraMap_apply, hx, map_zero]
  refine h.unr (E := E) (d.int hθ) (fun e ↦ ?_) (vl_alg_eq_one hu) fun τ hτ ↦ ?_
  · rw [map_mul, map_intCast] at e
    obtain ⟨y, hy⟩ := h.fixed (mul_left_cancel₀ hn e)
    have hθ' : aeval θ (p.poly.map (algebraMap B F)) = 0 := by rwa [aeval_map_K]
    rw [← hy, aeval_algebraMap_apply, map_eq_zero_iff _ (algebraMap F K).injective] at hθ'
    have h3 := (hf.map hd).deg
    have := minpoly.eq_of_irreducible_of_monic (hf.map hd).irr hθ' (hf.map hd).monic
    have h4 : minpoly F y = X - C y := minpoly.eq_X_sub_C F y; rw [h4] at this
    rw [this, natDegree_X_sub_C] at h3
    omega
  · have hne : θ ≠ τ θ := fun e ↦ hτ (by rw [map_mul, map_intCast, ← e])
    have hτθ : aeval (τ θ) p.poly = 0 := by
      rw [← aeval_map_K (F := F), aeval_algHom_apply, aeval_map_K, hθ, map_zero]
    obtain ⟨z, hz, hz'⟩ := d.div t (hE _ hθ) (hE _ hτθ)
      fun e ↦ hne ((algebraMap K E).injective e)
    refine ⟨z, hz, ?_⟩
    rw [← IsScalarTower.algebraMap_apply B F K, ← IsScalarTower.algebraMap_apply B K E, hz']
    simp

end OneSide

/-! ### Both sides -/

theorem exists_corr_exp {d : ℕ} (hd : d ∣ 4) : ∃ s : ℕ, d * d = 1 + 3 * s := by
  have : d ≤ 4 := Nat.le_of_dvd (by norm_num) hd
  interval_cases d
  · exact absurd hd (by decide)
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact absurd hd (by decide)
  · exact ⟨5, rfl⟩

section Both

variable {B F K M E : Type} [Field B] [NumberField B] [Field F] [NumberField F] [Field K]
  [NumberField K] [Field M] [NumberField M] [Field E] [NumberField E] [Algebra B F]
  [Algebra F K] [Algebra B K] [IsScalarTower B F K] [Algebra F M] [Algebra B M]
  [IsScalarTower B F M] [Algebra K E] [Algebra M E] [Algebra F E] [Algebra B E]
  [IsScalarTower B K E] [IsScalarTower B M E] [IsScalarTower F K E] [IsScalarTower F M E]
  [IsGalois B E] [IsAbelianGalois F E]

theorem binorm_desc {m k b : ℕ} (hm : m ≠ 0) (hb : Sm m 0 ((m : B) ^ b * (1 / 27)))
    {p₁ p₂ : C3 B} (h₁ : Irr3 p₁.poly) (h₂ : Irr3 p₂.poly) (d : Disc p₁) (t : Tri p₁.poly E)
    {θ₁ : K} {θ₂ : M} (hθ₁ : aeval θ₁ p₁.poly = 0) (hθ₂ : aeval θ₂ p₂.poly = 0)
    (hd : Module.finrank B F ∣ 4) (hK : Module.finrank F K = 3)
    (hM : Module.finrank F M = 3) (hE : Module.finrank F E = 3 ∨ Module.finrank F E = 9)
    (hloc : ∀ u : Pl F,
      Module.finrank ((u.under (𝓞 B)).adicCompletion B) (u.adicCompletion F) ∣ 4)
    (hno : ∀ v : Pl B, Abv m v → ¬ p₁.RootAt v)
    {c : B} (hc0 : c ≠ 0) (hc : Nr m (b + (k + 1) + 1 + 3) c)
    (hT : ∀ v : Pl B, ¬ Abv m v → ¬ (vl v d.Δ = 1 ∧ vl v c = 1) → p₂.RootAt v) :
    ∃ (q₁ q₂ : B[X]) (N₁ N₂ : B), N₁ * N₂ = c ∧ Out p₁ m k q₁ N₁ ∧ Out p₂ m k q₂ N₂ := by
  have : IsAbelianGalois F K := .tower_bot F K E
  have : IsAbelianGalois F M := .tower_bot F M E
  obtain ⟨σ, hσ⟩ := exists_cyc3 (F := F) hK
  have hns : ∀ u : Pl F, Abv m u → ¬ Spl F K u := fun u hu ↦
    not_spl_of h₁ hd hK hθ₁ (hloc u) (hno _ ((abv_under u).2 hu))
  let c' : Fˣ := Units.map (algebraMap B F).toMonoidHom (Units.mk0 c hc0)
  have hc' : Nr m (b + (k + 1) + 1 + 3) (c' : F) := nr_algebraMap_iff.2 hc
  have hg : Good K M m c' := fun u hu ↦ by
    by_cases h : vl (u.under (𝓞 B)) d.Δ = 1 ∧ vl (u.under (𝓞 B)) c = 1
    · exact .inr ⟨unr_of_disc d t hσ h₁ hd hθ₁ h.1, vl_alg_eq_one h.2⟩
    · exact .inl (spl_of_rootAt h₂ hd hM hθ₂ (hT _ (fun h' ↦ hu ((abv_under u).1 h')) h))
  obtain ⟨α, β, hαβ, hβ⟩ : ∃ (α : Kˣ) (β : Mˣ),
      TauCeti.Algebra.normUnits F α * TauCeti.Algebra.normUnits F β = c' ∧ Nr m (b + (k + 1) + 1) (β : M) := by
    rcases hE with hE | hE
    · have hbij : Function.Bijective (IsScalarTower.toAlgHom F M E) := by
        have hi : Function.Injective (IsScalarTower.toAlgHom F M E).toLinearMap :=
          (algebraMap M E).injective
        exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (by rw [hM, hE])).1 hi⟩
      exact binorm_same hK ((AlgEquiv.ofBijective _ hbij).symm.toAlgHom.comp
        (IsScalarTower.toAlgHom F K E)) (hc'.mono (by omega)) hg
    · exact binorm (E := E) hm hK hM hE (hc'.mono (by omega)) hg
  have hαβ' : Algebra.norm F (α : K) * Algebra.norm F (β : M) = algebraMap B F c :=
    congrArg Units.val hαβ
  have hβn : Nr m (b + (k + 1) + 1) (Algebra.norm F (β : M)) := Nr.norm E hβ
  have hαn : Nr m (b + (k + 1) + 1) (Algebra.norm F (α : K)) := by
    rw [eq_div_of_mul_eq (Algebra.norm_ne_zero_iff.2 β.ne_zero) hαβ']
    exact (hc'.mono (by omega)).div hβn (by omega)
  have hb' : Sm m 0 ((m : F) ^ b * (1 / 27)) := by
    have := (sm_algebraMap_iff (L := F)).2 hb
    simpa [map_ofNat] using this
  obtain ⟨α', hα', hαn'⟩ := adjust hm hσ (hσ.inv hns) (hσ.uniq hns) hb' k _ _ rfl hαn
  obtain ⟨s, hs⟩ := exists_corr_exp hd
  have hck : Nr m k c⁻¹ := (hc.inv (by omega)).mono (by omega)
  obtain ⟨q₁, hq₁⟩ := descend (F := F) E h₁ hθ₁ hm hαn' (Module.finrank B F) (hck.pow s)
  obtain ⟨q₂, hq₂⟩ := descend (F := F) E h₂ hθ₂ (k := k) hm (hβ.mono (by omega)) (Module.finrank B F)
    (s := 1) nr_one
  refine ⟨q₁, q₂, _, _, ?_, hq₁, hq₂⟩
  have : Algebra.norm B (Algebra.norm F α') * Algebra.norm B (Algebra.norm F (β : M)) =
      c ^ Module.finrank B F := by
    rw [← map_mul, hα', hαβ', Algebra.norm_algebraMap]
  rw [one_pow, mul_one, mul_right_comm, ← mul_pow, this, ← pow_mul, hs, pow_add, pow_one,
    pow_mul', inv_pow, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (pow_ne_zero _ hc0)), mul_one]

end Both

end

end LatticeDecay.Ei.BN
end
