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
public import DegreeSixKernel.KernelCore.Ob.Fam
public import DegreeSixKernel.KernelCore.Ob.Fix
public import DegreeSixKernel.LayerExclusion.Ar.Root
public import DegreeSixKernel.KernelCore.MN.Adjust
public import DegreeSixKernel.LatticeDecay.Ei.Deep
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! Moving a root of a nearby cubic close to a reference root inside the centralizer. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false

namespace KernelCore.Ob

open NumberField DegreeSixKernel KernelCore KernelCore.Ord KernelCore.Ap KernelCore.MN KernelCore.AM KernelCore.DT

noncomputable section
/-! ## Choosing a combination -/

/-- The combination `∑ c^(s i) x_i`. -/
def cmb {M : Type} [AddCommMonoid M] (c s : ℕ) (x : Fin 9 → M) : M :=
  ∑ i : Fin 9, c ^ (s * (i : ℕ)) • x i

theorem map_cmb {M N G : Type} [AddCommMonoid M] [AddCommMonoid N] [FunLike G M N]
    [AddMonoidHomClass G M N] (φ : G) (c s : ℕ) (x : Fin 9 → M) :
    φ (cmb c s x) = cmb c s fun i ↦ φ (x i) := by
  simp [cmb]

theorem tw_cmb {D : Type} [Ring D] (g : Cub) (y z : D) (c s : ℕ) (x : Fin 9 → D) :
    tw g y z (cmb c s x) = cmb c s fun i ↦ tw g y z (x i) := by
  simp only [cmb, tw_sum, tw_nsmul]

section Pick
variable {L : Type} [Field L] [NumberField L]

theorem exists_pick (S : Md) {s₀ : L} (hs : s₀ ≠ 0) :
    ∃ l : ℕ, ∀ b : Fin 9 → Fin 9 → L, Nr S.m 1 (s₀⁻¹ * ∑ i, b i i) →
      ∃ c : ℕ, cmb c 9 (fun i ↦ cmb c 1 (b i)) ≠ 0 ∧
        Sm S.m 0 ((S.m : L) ^ l * (cmb c 9 fun i ↦ cmb c 1 (b i))⁻¹) := by
  obtain ⟨l, hl⟩ := exists_lower S.hm hs
  obtain ⟨l', hl'⟩ := exists_comb (K := L) S.hm (9 * 9) l
  refine ⟨l', fun b hb ↦ ?_⟩
  obtain ⟨c, hc⟩ := hl' (fun q ↦ b (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2)
    fun w hw ↦ by
      have h1 := hb.unit one_ne_zero hw
      rw [map_mul, map_inv₀, inv_mul_eq_one₀ (vl_ne_zero w hs)] at h1
      obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i ↦ vl w (b i i))
        Finset.univ_nonempty
      refine ⟨finProdFinEquiv (i, i), ?_⟩
      rw [Equiv.symm_apply_apply]
      exact ((hl w hw).trans h1.le).trans (Valuation.map_sum_le _ hi)
  have e : (∑ q : Fin (9 * 9), (c : L) ^ (q : ℕ) *
      b (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2) =
      cmb c 9 fun i ↦ cmb c 1 (b i) := by
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp only [cmb, Equiv.symm_apply_apply, Finset.smul_sum, nsmul_eq_mul,
      finProdFinEquiv_apply_val, one_mul]
    push_cast
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [e] at hc
  have h0 : (cmb c 9 fun i ↦ cmb c 1 (b i)) ≠ 0 := fun h ↦ by
    obtain ⟨w, hw⟩ := S.ex (K := L)
    have := hc w hw
    rw [h, map_zero, le_zero_iff] at this
    exact pow_vl_ne_zero S.hm w l' this
  refine ⟨c, h0, fun w hw ↦ ?_⟩
  rw [map_mul, map_pow, map_inv₀, pow_zero, ← div_eq_mul_inv,
    div_le_one₀ (zero_lt_iff.2 (vl_ne_zero w h0))]
  exact hc w hw

end Pick

/-! ## The core -/

section Gen
variable {D Ω : Type} [DivisionRing D] {Φ : Flt D} {n : Ω → ℕ} {g : Ω → Cub} {f₀ : Cub}

/-- The coefficients of the family `g` are uniformly close to those of `f₀`. -/
structure Ucc (Φ : Flt D) (n : Ω → ℕ) (g : Ω → Cub) (f₀ : Cub) : Prop where
  a : Us Φ n fun ω ↦ ((g ω).a - f₀.a) • (1 : D)
  b : Us Φ n fun ω ↦ ((g ω).b - f₀.b) • (1 : D)
  c : Us Φ n fun ω ↦ ((g ω).c - f₀.c) • (1 : D)

theorem Ucc.evs' (h : Ucc Φ n g f₀) {u : D} (hu : ev f₀ u = 0) :
    Us Φ n fun ω ↦ ev (g ω) u :=
  (((h.a.mulR (ub_const (u * u))).neg.add (h.b.mulR (ub_const u))).sub h.c).congr fun ω ↦ by
    rw [← sub_zero (Ob.ev (g ω) u), ← hu, ← evs_eq, ← evs_eq]
    simp only [evs, smul_mul_assoc, one_mul]; module

theorem Ucc.tw (h : Ucc Φ n g f₀) {x y z z' : Ω → D} (c : D) (hx : Uc Φ n x y)
    (hz : Uc Φ n z z') :
    Uc Φ n (fun ω ↦ tw (g ω) (x ω) (z ω) c) fun ω ↦ tw f₀ (y ω) (z' ω) c :=
  Uc.tw c h.a h.b hx hz

theorem us_zs {m : ℕ} (hπ : Φ.π = m) {a : Ω → ℤ}
    (h : ∀ ω, ((m ^ n ω : ℕ) : ℤ) ∣ a ω) : Us Φ n fun ω ↦ a ω • (1 : D) :=
  ⟨0, fun ω k hk ↦ by
    obtain ⟨t, ht⟩ := h ω
    have := sm_zs (Φ.mono (by omega : k ≤ n ω) (Φ.π_pow (n ω))) t
    have e : a ω • (1 : D) = t • Φ.π ^ n ω := by
      rw [ht, hπ, mul_comm, mul_smul]; simp [nsmul_eq_mul]
    change Φ.sm k (a ω • 1)
    rwa [e]⟩

theorem ucc_of {m : ℕ} (hπ : Φ.π = m) (h : ∀ ω, (g ω).Cong (m ^ n ω) f₀) : Ucc Φ n g f₀ :=
  ⟨us_zs hπ fun ω ↦ (h ω).1, us_zs hπ fun ω ↦ (h ω).2.1, us_zs hπ fun ω ↦ (h ω).2.2⟩

end Gen

section Core
open LatticeDecay.Ei
variable {F A L Ω : Type} [Field F] [CharZero F] [DivisionRing A] [Algebra F A] [IsCub F A]
  [Field L] [NumberField L] [Algebra F L] {Φ : Flt A} {n : Ω → ℕ} {g : Ω → Cub} {f₀ : Cub}
  {θ : Ω → A}

theorem cert_sub (f : L →ₐ[F] A) (g f₀ : Cub) (u : L) :
    f (cert g u) - f (tw f₀ u u 1 ^ 2) =
      tw g (f u) (f u) 1 * tw g (f u) (f u) 1 - tw f₀ (f u) (f u) 1 * tw f₀ (f u) (f u) 1 -
        ((6 : ℤ) • f u - (2 * g.a) • (1 : A)) * ev g (f u) := by
  rw [← map_one f, ← map_tw, ← map_tw, ← LayerExclusion.Ar.map_ev, cert_eq]
  simp only [← map_mul, ← map_sub, ← map_zsmul]
  congr 1
  simp only [zsmul_eq_mul]; push_cast; ring

/-- The abstract core: a uniformly bounded family of roots is moved close to `f u`. -/
theorem core (S : Md) (f : L →ₐ[F] A) (hL : Module.finrank F L = 3) {u : L}
    (hn : NonC F (f u)) (hu : ev f₀ u = 0) (hπ : Φ.π = S.m)
    (hout : ∀ k y, Φ.sm k (f y) → Sm S.m k y)
    (hin : ∃ b, ∀ y, Sm S.m 0 y → Φ.sm 0 (Φ.π ^ b * f y))
    (hg : Ucc Φ n g f₀) (hθ : Ub Φ n θ) (hθn : ∀ ω, NonC F (θ ω))
    (hθe : ∀ ω, ev (g ω) (θ ω) = 0) :
    ∃ X : Ω → A, (∃ e, ∀ ω, e ≤ n ω → X ω ≠ 0) ∧
      Us Φ n fun ω ↦ (X ω)⁻¹ * θ ω * X ω - f u := by
  classical
  obtain ⟨r, hr, hr'⟩ := exists_proj f hL hn hu
  have hd := tw_one_ne f (g := f₀) hn
  set d := tw f₀ u u 1 with hdd
  set U := f u with hU
  have hU0 : ev f₀ U = 0 := by rw [hU, ← LayerExclusion.Ar.map_ev, hu, map_zero]
  have hev := hg.evs' hU0
  -- the certificate
  obtain ⟨l, hl⟩ := exists_pick S (pow_ne_zero 2 hd)
  have hT := hg.tw 1 (uc_const U) (uc_const U)
  have hcert : Us Φ n fun ω ↦ f ((d ^ 2)⁻¹ * cert (g ω) u) - 1 := by
    have h1 := ((hT.mul hT).1.sub (hev.mulL (((ub_const U).zs fun _ ↦ 6).sub
      ((ub_const 1).zs fun ω ↦ 2 * (g ω).a)))).mulL (ub_const (f (d ^ 2)⁻¹))
    refine h1.congr fun ω ↦ ?_
    rw [← cert_sub, mul_sub, ← map_mul, ← map_mul, inv_mul_cancel₀ (pow_ne_zero 2 hd), map_one]
  obtain ⟨e₀, he₀⟩ := hcert.ev1
  let b : Ω → Fin 9 → Fin 9 → L := fun ω i j ↦ r (tw (g ω) U (θ ω) (dl F A i) *
    tw (g ω) (θ ω) U (ob F A j))
  have hpick : ∀ ω, ∃ c : ℕ, e₀ ≤ n ω → cmb c 9 (fun i ↦ cmb c 1 (b ω i)) ≠ 0 ∧
      Sm S.m 0 ((S.m : L) ^ l * (cmb c 9 fun i ↦ cmb c 1 (b ω i))⁻¹) := fun ω ↦ by
    by_cases hω : e₀ ≤ n ω
    · have h1 : ∑ i, b ω i i = cert (g ω) u := by
        simp only [b]; rw [← map_sum, sum_tw f (hθn ω) (hθe ω), hr]
      have h2 := he₀ ω hω
      rw [← map_one f, ← map_sub] at h2
      obtain ⟨c, hc⟩ := hl (b ω) (by rw [h1]; exact hout 1 _ h2)
      exact ⟨c, fun _ ↦ hc⟩
    · exact ⟨0, fun h ↦ absurd h hω⟩
  choose c hc using hpick
  let p : Ω → A := fun ω ↦ cmb (c ω) 9 (dl F A)
  let q : Ω → A := fun ω ↦ cmb (c ω) 1 (ob F A)
  let Y : Ω → A := fun ω ↦ tw (g ω) U (θ ω) (p ω)
  let X : Ω → A := fun ω ↦ tw (g ω) (θ ω) U (q ω)
  let s : Ω → L := fun ω ↦ cmb (c ω) 9 fun i ↦ cmb (c ω) 1 (b ω i)
  have hs : ∀ ω, r (Y ω * X ω) = s ω := fun ω ↦ by
    simp only [Y, X, p, q, s, tw_cmb]
    simp only [cmb, Finset.sum_mul, smul_mul_assoc, map_sum, map_nsmul]
    simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_nsmul, b]
  have hp : Ub Φ n p := Ub.sum _ fun i ↦ (ub_const _).ns _
  have hq : Ub Φ n q := Ub.sum _ fun i ↦ (ub_const _).ns _
  have hY : Ub Φ n Y := Ub.tw g (ub_const U) hθ hp
  have hX : Ub Φ n X := Ub.tw g hθ (ub_const U) hq
  have iY : ∀ ω, U * Y ω - Y ω * θ ω = ev (g ω) U * p ω := fun ω ↦ by
    simp only [Y]; rw [tw_id, hθe, mul_zero, sub_zero]
  have iX : ∀ ω, θ ω * X ω - X ω * U = -(q ω * ev (g ω) U) := fun ω ↦ by
    simp only [X]; rw [tw_id, hθe, zero_mul, zero_sub]
  have sX : Us Φ n fun ω ↦ θ ω * X ω - X ω * U :=
    (hev.mulL hq).neg.congr fun ω ↦ (iX ω).symm
  have sW : Us Φ n fun ω ↦ Y ω * X ω * U - U * (Y ω * X ω) := by
    refine ((hev.mulR hp).mulR hX |>.add (sX.mulL hY)).neg.congr fun ω ↦ ?_
    rw [← iY]; noncomm_ring
  have sP : Us Φ n fun ω ↦ Y ω * X ω - f (s ω) := by
    refine (((sW.mulR (ub_const (U + U - f₀.a • (1 : A)))).add (sW.mulL (ub_const U))).mulR
      (ub_const (f d⁻¹))).congr fun ω ↦ ?_
    rw [← hs, hr', ← tw_comm_sub, sub_mul, mul_assoc, hU, ← map_one f, ← map_tw, ← map_mul,
      mul_inv_cancel₀ hd, map_one, mul_one]
  obtain ⟨b₁, hb₁⟩ := hin
  have sI : Ub Φ n fun ω ↦ (f (s ω))⁻¹ := ⟨e₀ + (b₁ + l), fun ω hω ↦ by
    have := hb₁ _ (hc ω (by omega)).2
    rw [map_mul, map_pow, map_natCast, map_inv₀, ← hπ, ← mul_assoc, ← pow_add] at this
    exact Φ.bd_mono this (Nat.le_add_left _ _)⟩
  obtain ⟨⟨e₁, he₁⟩, hI⟩ := sP.inv sI ⟨e₀, fun ω hω ↦ (map_ne_zero f).2 (hc ω hω).1⟩
  refine ⟨X, ⟨e₁, fun ω hω ↦ right_ne_zero_of_mul (he₁ ω hω)⟩, ?_⟩
  obtain ⟨e₂, he₂⟩ := sX.mulL (hI.mul hY)
  refine ⟨e₁ + e₂, fun ω k hω ↦ ?_⟩
  have h0 := he₁ ω (by omega)
  have := he₂ ω k (by omega)
  have e : (Y ω * X ω)⁻¹ * Y ω * (θ ω * X ω - X ω * U) = (X ω)⁻¹ * θ ω * X ω - U := by
    rw [mul_inv_rev, inv_mul_cancel_right₀ (left_ne_zero_of_mul h0), mul_sub,
      inv_mul_cancel_left₀ (right_ne_zero_of_mul h0), mul_assoc]
  exact (congrArg (Φ.sm k) e).mp this

/-- Conjugating a root. -/
theorem ev_conj {D : Type} [DivisionRing D] {g : Cub} {x y : D} (hx : x ≠ 0)
    (h : ev g y = 0) : ev g (x⁻¹ * y * x) = 0 := by
  have e2 : x⁻¹ * y * x * (x⁻¹ * y * x) = x⁻¹ * (y * y) * x := by
    simp only [mul_assoc, mul_inv_cancel_left₀ hx]
  have e3 : x⁻¹ * y * x * (x⁻¹ * (y * y) * x) = x⁻¹ * (y * (y * y)) * x := by
    simp only [mul_assoc, mul_inv_cancel_left₀ hx]
  have e1 : x⁻¹ * (1 : D) * x = 1 := by rw [mul_one, inv_mul_cancel₀ hx]
  rw [← evs_eq] at h ⊢
  have := congrArg (fun z ↦ x⁻¹ * z * x) h
  simp only [evs, mul_sub, sub_mul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, e1,
    mul_zero, zero_mul] at this
  rwa [evs, e2, e3]

theorem comm_tw_self {D : Type} [Ring D] {g : Cub} {y : D} (c : D) (h : ev g y = 0) :
    Commute (tw g y y c) y := by
  have := tw_id g y y c
  rw [h, zero_mul, mul_zero, sub_zero, sub_eq_zero] at this
  exact this.symm

theorem ev_of_map {D D' G : Type} [Ring D] [Ring D'] [FunLike G D D'] [RingHomClass G D D']
    (φ : G) (hφ : Function.Injective φ) {g : Cub} {x : D} (h : ev g (φ x) = 0) : ev g x = 0 :=
  hφ (by rw [LayerExclusion.Ar.map_ev, h, map_zero])

theorem tw_scaled {D : Type} [DivisionRing D] (g : Cub) {u j : D} (hd : tw g u u 1 ≠ 0)
    (hj : Commute j u) (ht : Commute (tw g u u 1)⁻¹ u) :
    tw g u u (j * (tw g u u 1)⁻¹) = j := by
  rw [tw_self g (hj.mul_left ht), inv_mul_cancel_right₀ hd]

end Core

/-! ## Assembly -/

section Asm
open LatticeDecay.Ei (Cen NonC)
variable {Z : Setup} {I : Invol Z}

/-- The filtration of the centralizer. -/
def fltA (E : Cen I) (S : Md) : Flt E.A where
  sm k x := (S.F Z).sm k (E.ι x)
  mono h hx := (S.F Z).mono h hx
  zero k := by rw [map_zero]; exact (S.F Z).zero k
  one := by rw [map_one]; exact (S.F Z).one
  add hx hy := by rw [map_add]; exact (S.F Z).add hx hy
  neg hx := by rw [map_neg]; exact (S.F Z).neg hx
  mul hx hy := by rw [map_mul]; exact (S.F Z).mul hx hy
  inv {x} hx := by
    rw [map_sub, map_one] at hx
    rw [map_inv₀]
    exact ⟨fun h ↦ ((S.F Z).inv hx).1 (by rw [h, map_zero]), ((S.F Z).inv hx).2⟩
  π := S.m
  π_ne h := (S.F Z).π_ne (by change (S.m : Z.D) = 0; rw [← map_natCast E.ι, h, map_zero])
  π_comm x := Nat.cast_commute _ _
  π_sm := by rw [map_natCast]; exact (S.F Z).π_sm
  π_sat h := (S.F Z).π_sat (by rw [map_mul, map_natCast] at h; exact h)
  bd x := ((S.F Z).bd (E.ι x)).imp fun b h ↦ by rw [map_mul, map_pow, map_natCast]; exact h

theorem nonC_of_ev (E : Cen I) (S : Md) {g : Cub} (hg : Inert S.m g) {x : E.A}
    (h : ev g x = 0) : NonC E.F x := by
  rintro ⟨c, rfl⟩
  have hc := ev_of_map _ (algebraMap E.F E.A).injective h
  have := minpoly.natDegree_le (A := ℚ) c
  rw [CubicSupply.Ar.minpoly_eq (LayerExclusion.Ar.noRoot_of S hg) ((LayerExclusion.Ar.ev_eqA g c).symm.trans hc),
    CubicSupply.Ar.pol_natDegree, E.rank] at this
  omega

theorem isIntegral_ev {g : Cub} {x : Z.D} (h : ev g x = 0) : IsIntegral ℤ x :=
  ⟨LatticeDecay.Ei.cubic g.a g.b g.c, LatticeDecay.Ei.cubic_monic _ _ _, by
    rw [← Polynomial.aeval_def, LatticeDecay.Ei.aeval_cubic, ← h, ← evs_eq, evs,
      Algebra.algebraMap_eq_smul_one, pow_succ', pow_two]⟩

theorem exists_conjA (E : Cen I) (S : Md) : ∃ e : ℕ, ∀ (g : Cub) (x : E.A), ev g x = 0 →
    ∃ G : E.A, G ≠ 0 ∧ (fltA E S).sm 0 ((fltA E S).π ^ e * (G⁻¹ * x * G)) := by
  obtain ⟨M, hM, h⟩ := E.exists_conj_bd
  obtain ⟨e, he⟩ := E.exists_absorb hM S
  refine ⟨e, fun g x hx ↦ ?_⟩
  obtain ⟨G, hG, hb⟩ := h x (isIntegral_ev (g := g) (by rw [← LayerExclusion.Ar.map_ev, hx, map_zero]))
  refine ⟨G, hG, ?_⟩
  have := he 0 _ fun v _ ↦ at_of_mem (v := v) (by rwa [E.ι_nat_smul])
  change Dm S.V 0 (E.ι ((S.m : E.A) ^ e * _))
  rw [zero_add, Algebra.smul_def, map_pow, map_natCast] at this
  exact this

theorem anti_tw (g : Cub) {y c : Z.D} (hy : Commute y I.s) (hc : AntiS I c) :
    AntiS I (tw g y y c) := by
  have hs := LatticeDecay.Ei.s_ne I
  have hc' : c * I.s = -(I.s * c) := hc
  have h1 : CubicSupply.Ob.cjD hs y = y := by
    rw [CubicSupply.Ob.cjD_apply, ← hy.eq, mul_inv_cancel_right₀ hs]
  have h2 : CubicSupply.Ob.cjD hs c = -c := by
    rw [CubicSupply.Ob.cjD_apply, mul_inv_eq_iff_eq_mul₀ hs, neg_mul, hc', neg_neg]
  refine CubicSupply.Ob.anti_of_conj ?_
  rw [← CubicSupply.Ob.cjD_apply hs, map_tw, h1, h2, tw_neg]

/-- An instance of the problem. -/
structure Inst (E : Cen I) (S : Md) (f₀ : Cub) (e : ℕ) where
  n : ℕ
  g : Cub
  θ : E.A
  cong : g.Cong (S.m ^ n) f₀
  nc : NonC E.F θ
  root : ev g θ = 0
  bd : (fltA E S).sm 0 ((fltA E S).π ^ e * θ)

/-- **Moving a nearby root close to the reference root.** -/
theorem nearC : NearC := by
  intro _ Z _ I S f₀ θ₀ J₀ hf hc₀ hθ₀ _ hj₀ hcj₀ _
  obtain ⟨E⟩ := LatticeDecay.Ei.nonempty_cen I
  obtain ⟨x₀, rfl⟩ := E.surj θ₀ hc₀
  have hx₀ := ev_of_map E.ι E.inj hθ₀
  have hn₀ := nonC_of_ev E S hf hx₀
  refine E.with_sub x₀ fun L _ _ _ f u hL hfu ↦ ?_
  subst hfu
  have hu := ev_of_map f f.toRingHom.injective hx₀
  obtain ⟨e, he⟩ := exists_conjA E S
  have hg : Ucc (fltA E S) (Inst.n (E := E) (S := S) (f₀ := f₀) (e := e)) Inst.g f₀ :=
    ucc_of rfl Inst.cong
  obtain ⟨b, hb⟩ := exists_dm_of_sm (E.emb f) S
  obtain ⟨X, ⟨e₁, h₁⟩, e₂, h₂⟩ := core (Φ := fltA E S) S f hL hn₀ hu rfl
    (fun k y h ↦ sm_of_dm (E.emb f) h)
    ⟨b, fun y hy ↦ by
      have := hb 0 _ (by rw [zero_add]; exact (sm_pow_self S.m b).mul_right hy)
      rw [map_mul, map_pow, map_natCast] at this
      change Dm S.V 0 (E.ι ((S.m : E.A) ^ b * f y))
      rw [map_mul, map_pow, map_natCast]
      exact this⟩
    hg ⟨e, fun ω _ ↦ ω.bd⟩ Inst.nc Inst.root
  -- the anticommuting element
  have hT : tw f₀ (E.ι (f u)) (E.ι (f u)) 1 = E.ι (f (tw f₀ u u 1)) := by
    rw [map_tw, map_tw, map_one, map_one]
  have hTs : Commute (tw f₀ (E.ι (f u)) (E.ι (f u)) 1)⁻¹ I.s := by
    rw [hT]; exact (E.comm _).inv_left₀
  have hC := tw_scaled f₀ (by rw [hT]; exact E.ι_ne ((map_ne_zero f).2 (tw_one_ne f hn₀)))
    hcj₀ (by rw [hT]; exact (((Commute.all _ u).map f).map E.ι).inv_left₀)
  have hCa : AntiS I (J₀ * (tw f₀ (E.ι (f u)) (E.ι (f u)) 1)⁻¹) := by
    have : J₀ * I.s = -(I.s * J₀) := hj₀
    rw [AntiS, mul_assoc, hTs.eq, ← mul_assoc, this, neg_mul, mul_assoc]
  have hU : Uc (S.F Z) Inst.n (fun ω ↦ E.ι ((X ω)⁻¹ * ω.θ * X ω)) fun _ ↦ E.ι (f u) :=
    ⟨⟨e₂, fun ω k h ↦ by
      have := h₂ ω k h
      change Dm S.V k (E.ι (_ - _)) at this
      rwa [map_sub] at this⟩, ub_const _⟩
  obtain ⟨e₃, h₃⟩ := ((ucc_of (Φ := S.F Z) rfl Inst.cong).tw
    (J₀ * (tw f₀ (E.ι (f u)) (E.ι (f u)) 1)⁻¹) hU hU).1
  refine ⟨e₁ + e₂ + e₃, fun k g θ hgc hc hθ ↦ ?_⟩
  obtain ⟨x, rfl⟩ := E.surj θ hc
  have hx := ev_of_map E.ι E.inj hθ
  obtain ⟨G, hG, hbG⟩ := he g x hx
  have hy := ev_conj hG hx
  let ω : Inst E S f₀ e := ⟨k + (e₁ + e₂ + e₃) + 1, g, G⁻¹ * x * G, hgc,
    nonC_of_ev E S (inert_congr hf (cong_le (dvd_pow_self _ (Nat.succ_ne_zero _)) hgc)) hy,
    hy, hbG⟩
  have hω : ω.n = k + (e₁ + e₂ + e₃) + 1 := rfl
  have eX : (E.ι (G * X ω))⁻¹ * E.ι x * E.ι (G * X ω) = E.ι ((X ω)⁻¹ * ω.θ * X ω) := by
    simp only [ω, ← map_inv₀, ← map_mul, mul_inv_rev, mul_assoc]
  have h3 := h₃ ω k (by omega)
  rw [hC] at h3
  have hX := h₁ ω (by omega)
  have h4 : Dm S.V k (E.ι ((X ω)⁻¹ * ω.θ * X ω - f u)) := h₂ ω k (by omega)
  rw [map_sub] at h4
  refine ⟨E.ι (G * X ω), tw g (E.ι ((X ω)⁻¹ * ω.θ * X ω)) (E.ι ((X ω)⁻¹ * ω.θ * X ω))
    (J₀ * (tw f₀ (E.ι (f u)) (E.ι (f u)) 1)⁻¹), E.unC (mul_ne_zero hG hX), ?_⟩
  rw [eX]
  exact ⟨h4, anti_tw g (E.comm _) hCa,
    comm_tw_self _ (by rw [← LayerExclusion.Ar.map_ev, ev_conj hX hy, map_zero]), h3⟩

end Asm

end

end KernelCore.Ob
end
