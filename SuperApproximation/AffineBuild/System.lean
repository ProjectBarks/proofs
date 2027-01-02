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

public import SuperApproximation.AffineBuild.Kernels

/-!
# The rational data of an affine model and its adjoint model
-/

@[expose] public section

set_option linter.all false

open MvPolynomial Module SuperApproximation Shared Finset Matrix
open Calculus (Dp)
open Calculus.Ad (tp vp PVec Ds mat_ind vec_ind)
open ModelSetup.PO
open ModelSetup.AdSys (Dense)
open SumProduct.AA (VecOut' sand sand_mulVec)

namespace ModelSetup.AB

noncomputable section

variable {d e n q₀ : ℕ} {Γ Δ : Subgroup (GL (Fin d) ℚ)}

/-! ### Density on subgroups -/

theorem PHom.span_sub {𝔤 : LieModel} (P : PHom Γ 𝔤.D) (h : Dense Γ Δ)
    {π : QMat d →ₗ[ℚ] QVec 𝔤.D} (hs : ∀ y, ∃ x ∈ lieQ Γ, π x = y)
    (hD : ∀ x ∈ lieQ Γ, P.D x = 𝔤.ad (π x)) {y : QMat 𝔤.D} (hy : y ∈ 𝔤.E) :
    y ∈ subSpan (mrep (P.res h.le (dense_conn P.conn h)).ρ) :=
  mem_subSpan_of_E (fun z => by
    obtain ⟨x, hx, rfl⟩ := hs z
    rw [← hD x hx]
    exact (P.res h.le (dense_conn P.conn h)).D_mem_of
      (fun g => mem_subSpan (τ := mrep (P.res h.le (dense_conn P.conn h)).ρ) g)
      ((dense_lie h).symm ▸ hx)) hy

/-- The pair of blocks. -/
def pairL (n : ℕ) : QMat (n + 1) →ₗ[ℚ] QMat n × QVec n := (blkM n).prod (blkV n)

/-- The matrix of a pair of blocks. -/
def unpairL (n : ℕ) : QMat n × QVec n →ₗ[ℚ] QMat (n + 1) := (inM n).coprod (inV n)

theorem unpairL_apply (y : QMat n) (w : QVec n) : unpairL n (y, w) = afb 0 y w := by
  change afb 0 y 0 + afb 0 0 w = _
  rw [afb_add, add_zero, add_zero, zero_add]

theorem aff_sub_one (s : QMat n) (v : QVec n) : affMat s v - 1 = afb 0 (s - 1) v := by
  change afb 1 s v - 1 = _
  rw [← afb_one, afb_sub, sub_self, sub_zero]

theorem PHom.dense_res (P : PHom Γ (n + 1)) (h : Dense Γ Δ) (σ : Γ →* GL (Fin n) ℚ)
    (v : Γ → QVec n) (e : ∀ g, P.M g = affMat (mrep σ g) (v g)) {y : QMat n} {w : QVec n}
    (hy : (y, w) ∈ Submodule.span ℚ (Set.range fun g : Γ => (mrep σ g - 1, v g))) :
    (y, w) ∈ Submodule.span ℚ (Set.range fun g : Δ =>
      (mrep σ (Subgroup.inclusion h.le g) - 1, v (Subgroup.inclusion h.le g))) := by
  have h1 : subSpan (mrep P.ρ) ≤ subSpan (mrep (P.res h.le (dense_conn P.conn h)).ρ) :=
    Submodule.span_le.2 (by
      rintro _ ⟨g, rfl⟩; exact P.mem_subSpan_res h.le (dense_conn P.conn h) (dense_lie h) g)
  have h2 : unpairL n (y, w) ∈ subSpan (mrep P.ρ) :=
    (Submodule.span_le (p := (subSpan (mrep P.ρ)).comap (unpairL n))).2 (by
      rintro _ ⟨g, rfl⟩
      change unpairL n _ ∈ subSpan _
      rw [unpairL_apply, ← aff_sub_one, ← e]
      exact mem_subSpan (τ := mrep P.ρ) g) hy
  have h3 : subSpan (mrep (P.res h.le (dense_conn P.conn h)).ρ) ≤ (Submodule.span ℚ
      (Set.range fun g : Δ =>
        (mrep σ (Subgroup.inclusion h.le g) - 1, v (Subgroup.inclusion h.le g)))).comap
      (pairL n) := Submodule.span_le.2 (by
    rintro _ ⟨g, rfl⟩
    change pairL n (P.M (Subgroup.inclusion h.le g) - 1) ∈ Submodule.span ℚ _
    rw [e, aff_sub_one]
    exact Submodule.subset_span ⟨g, rfl⟩)
  rw [unpairL_apply] at h2
  exact h3 (h1 h2)

theorem PHom.mem_envF (P : PHom Γ n) {D : ℕ} {f : QVec D →ₗ[ℚ] QMat n}
    (h1 : (1 : QMat n) ∈ envF f) (hD : ∀ x ∈ lieQ Γ, P.D x ∈ envF f) (g : Γ) :
    P.M g ∈ envF f := by
  have := sub_one_mem P.conn_range (W := envF f) (fun _ hx _ hy => mul_mem_envF hx hy)
    (by rw [P.lieQ_range]; rintro _ ⟨x, hx, rfl⟩; exact hD x hx) ⟨g, rfl⟩
  simpa using add_mem this h1

/-! ### The data -/

/-- The adjoint representation through the quotient. -/
abbrev Quo.ρ (Q : Quo Γ) (S : AdSys Q.P.ρ.range) : Γ →* GL (Fin S.𝔤.D) ℚ :=
  (S.rep le_rfl).comp Q.P.ρ.rangeRestrict

/-- The rational data of an affine model of `Γ`. -/
structure Sys (Γ : Subgroup (GL (Fin d) ℚ)) where
  Q : Quo Γ
  S : AdSys Q.P.ρ.range
  H : VecIn Γ S.𝔤 (Q.π S) Q.C.φ (Q.f S)
  V : VecOut' Γ S.𝔤 (Q.π S) Q.C.φ (Q.f S)
  τ : Tau Γ V.σ V.v (Q.f S ∘ₗ Q.π S) V.φ'
  R : PHom Γ S.𝔤.D
  R_eq : R.ρ = Q.ρ S
  R_D : ∀ x ∈ lieQ Γ, R.D x = S.𝔤.ad (Q.π S x)
  σ : PHom Γ Q.C.n
  σ_eq : σ.ρ = V.σ
  σ_D : ∀ x ∈ lieQ Γ, σ.D x = Q.f S (Q.π S x)

theorem exists_sigHom {𝔤 : LieModel} {π : QMat d →ₗ[ℚ] QVec 𝔤.D} {φ : QMat d →ₗ[ℚ] QVec n}
    {f : QVec 𝔤.D →ₗ[ℚ] QMat n} (hc : ConnPerfect Γ) (V : VecOut' Γ 𝔤 π φ f) :
    ∃ P : PHom Γ n, P.ρ = V.σ ∧ ∀ x ∈ lieQ Γ, P.D x = f (π x) :=
  ⟨PHom.ofA hc V.A V.σ V.lin, rfl, fun x hx => (PHom.D_ofA hc V.A V.σ V.lin x).trans (V.diff x hx)⟩

theorem exists_adHom (Q : Quo Γ) (S : AdSys Q.P.ρ.range) :
    ∃ R : PHom Γ S.𝔤.D, R.ρ = Q.ρ S ∧ ∀ x ∈ lieQ Γ, R.D x = S.𝔤.ad (Q.π S x) := by
  let L := Q.radSys S
  refine ⟨PHom.ofK Q.P.conn (sand L.σ (Q.π S)) (Q.ρ S) fun g => mat_ext' fun y => ?_, rfl,
    fun x hx => (PHom.D_ofK _ _ _ _ x).trans (mat_ext' fun y => ?_)⟩
  · rw [sand_mulVec]
    change Q.π S (AdQ g (L.σ y)) = S.op (Q.P.ρ g) *ᵥ y
    rw [Q.π_AdQ S g (L.σ_mem y), L.π_σ]
  · rw [sand_mulVec]
    change Q.π S (bq x (L.σ y)) = _
    rw [L.lie x hx _ (L.σ_mem y), L.π_σ]

theorem nonempty_sys (hc : ConnPerfect Γ) (Z : Semi (lieQ Γ)) (hZ : Z.R ≠ ⊥) :
    Nonempty (Sys Γ) := by
  obtain ⟨Q, rfl⟩ := nonempty_quo hc Z
  obtain ⟨S⟩ := nonempty_adSys Q.P.conn_range Q.trivRad
    (Q.range_ne_bot fun h => hZ (le_bot_iff.1 (h ▸ inf_le_left)))
  obtain ⟨V⟩ := SumProduct.AA.vec' _ _ _ _ _ _ _ (Q.vecIn S hZ)
  obtain ⟨τ⟩ := nonempty_tau (Q.vecIn S hZ) V
  obtain ⟨R, h1, h2⟩ := exists_adHom Q S
  obtain ⟨σ, h3, h4⟩ := exists_sigHom hc V
  exact ⟨⟨Q, S, Q.vecIn S hZ, V, τ, R, h1, h2, σ, h3, h4⟩⟩

namespace Sys
variable (Y : Sys Γ)

theorem R_M (g : Γ) : Y.R.M g = Y.S.op (Y.Q.P.ρ g) := by
  rw [PHom.M, Y.R_eq]; rfl

theorem bl2_M (g : Γ) : bl2 (Y.Q.P.M g) = mrep Y.V.σ g := by
  rw [Y.Q.M_eq, bl2_dg2]
  refine mat_ext' fun w => ?_
  rw [Y.Q.C.op_mulVec]
  conv_rhs => rw [← Y.Q.C.φ_ι w]
  exact Y.V.ad g _ ((Y.Q.rad_eq Y.S).ge (Y.Q.C.ι_mem w))

theorem bl1_M (g : Γ) : bl1 (Y.Q.P.M g) = Y.Q.Z.δ ((g : GL (Fin d) ℚ) : QMat d) := by
  rw [Y.Q.M_eq, bl1_dg2]

theorem σ_M (g : Γ) : Y.σ.M g = mrep Y.V.σ g := by rw [PHom.M, Y.σ_eq]; rfl

theorem σ_mem (g : Γ) : Y.σ.M g ∈ envF (Y.Q.f Y.S) := by
  obtain ⟨_, -, h1, -⟩ := Y.V.gen_f
  exact Y.σ.mem_envF h1 (fun x hx => by rw [Y.σ_D x hx]; exact mem_envF _) g

theorem σ_f (g : Γ) (y : QVec Y.S.𝔤.D) :
    mrep Y.V.σ g * Y.Q.f Y.S y = Y.Q.f Y.S (Y.R.M g *ᵥ y) * mrep Y.V.σ g := by
  obtain ⟨x, hx, rfl⟩ := Y.H.sys.surj y
  rw [Y.R_M, ← Y.Q.π_AdQ Y.S g hx]; exact Y.V.σ_f g x hx

theorem π_AdQ (g : Γ) {x : QMat d} (hx : x ∈ lieQ Γ) :
    Y.Q.π Y.S (AdQ g x) = Y.R.M g *ᵥ Y.Q.π Y.S x := by
  rw [Y.R_M, Y.Q.π_AdQ Y.S g hx]

/-! ### On a dense subgroup -/

/-- A dense subgroup on which the representations are integral. -/
structure Int (q₀ : ℕ) (Δ : Subgroup (GL (Fin d) ℚ)) : Prop where
  dense : Dense Γ Δ
  o : ∀ g : Δ, InGL q₀ (Δ.subtype g)
  q : ∀ g : Δ, InGL q₀ (Y.Q.P.ρ (Subgroup.inclusion dense.le g))
  t : ∀ g : Δ, InGL q₀ (Y.τ.P.ρ (Subgroup.inclusion dense.le g))

theorem exists_int {Ω : Finset (GL (Fin d) ℚ)} (hT : TransferDownC) (hV : Valid q₀ Ω)
    (h : Dense Γ (gen Ω)) : ∃ Ω' : Finset (GL (Fin d) ℚ), Valid q₀ Ω' ∧ Y.Int q₀ (gen Ω') := by
  have hc := dense_conn Y.Q.P.conn h
  have ho : ∀ g : gen Ω, InGL q₀ ((gen Ω).subtype g) := fun g => Expansion.gen_le hV.2.1 g.2
  obtain ⟨K, hK, k⟩ := (Y.Q.P.res h.le hc).exists_int hV.1 ho
  obtain ⟨K', hK', k'⟩ := (Y.τ.P.res h.le hc).exists_int hV.1 ho
  obtain ⟨Ω', hV', h', hle, e⟩ := dense_sub hT Y.Q.P.conn hV h (K ⊓ K') inferInstance
  exact ⟨Ω', hV', h', fun g => Expansion.gen_le hV'.2.1 g.2, fun g => k _ (e.le ⟨g, rfl⟩).1,
    fun g => k' _ (e.le ⟨g, rfl⟩).2⟩

variable {Y}

/-- The restriction of a polynomial homomorphism. -/
abbrev Int.res (I : Y.Int q₀ Δ) (P : PHom Γ e) : PHom Δ e :=
  P.res I.dense.le (dense_conn P.conn I.dense)

theorem Int.r (I : Y.Int q₀ Δ) (hq : 1 ≤ q₀) (g : Δ) : InGL q₀ ((I.res Y.R).ρ g) := by
  change InGL q₀ (Y.R.ρ _)
  rw [Y.R_eq]
  exact fun i j => ⟨Y.S.sint q₀ hq _ ⟨_, rfl⟩ (I.q g) i j, by
    rw [← map_inv]; exact Y.S.sint q₀ hq _ ⟨_, rfl⟩ (I.q g⁻¹) i j⟩

/-- The comparison. -/
def Int.cmp (I : Y.Int q₀ Δ) (hq : 1 ≤ q₀) : Cmp Y.S q₀ Δ :=
  ⟨(I.res Y.Q.P).ρ, (I.res Y.R).ρ, fun _ => ⟨_, rfl⟩, fun _ => Y.R_M _, I.q, I.r hq⟩

theorem Int.aut (I : Y.Int q₀ Δ) (g : Δ) : Y.S.𝔤.IsAut (glMat ((I.res Y.R).ρ g)) := by
  change Y.S.𝔤.IsAut (Y.R.M _)
  rw [Y.R_M]; exact Y.S.aut _ ⟨_, rfl⟩

theorem Int.sub (I : Y.Int q₀ Δ) : ∀ y ∈ Y.S.𝔤.E, y ∈ subSpan (mrep (I.res Y.R).ρ) :=
  fun _ => Y.R.span_sub I.dense Y.H.sys.surj Y.R_D

/-- The reductions modulo large primes lie in `G⁺(F_p)`. -/
def Int.Inner (I : Y.Int q₀ Δ) : Prop := ∃ p₀ : ℕ, ∀ p : ℕ, p.Prime → ¬ p ∣ q₀ → p₀ < p →
  ∀ g, red p ((I.res Y.R).ρ g) ∈ Y.S.𝔤.plusMod p

theorem Int.mono {Δ' : Subgroup (GL (Fin d) ℚ)} (I : Y.Int q₀ Δ) (h : Dense Γ Δ')
    (hle : Δ' ≤ Δ) : Y.Int q₀ Δ' :=
  ⟨h, fun g => I.o (Subgroup.inclusion hle g), fun g => I.q (Subgroup.inclusion hle g),
    fun g => I.t (Subgroup.inclusion hle g)⟩

theorem Int.exists_inner {Ω : Finset (GL (Fin d) ℚ)} (hT : TransferDownC) (hI : InnerC)
    (hV : Valid q₀ Ω) (I : Y.Int q₀ (gen Ω)) : ∃ Ω' : Finset (GL (Fin d) ℚ), Valid q₀ Ω' ∧
      ∃ I' : Y.Int q₀ (gen Ω'), I'.Inner := by
  obtain ⟨K, hK, p₀, hp⟩ := hI q₀ d Ω Y.S.𝔤 (I.res Y.R).ρ hV (I.r hV.1) I.aut
    (I.res Y.R).conn_range I.sub
  obtain ⟨Ω', hV', h', hle, e⟩ := dense_sub hT Y.Q.P.conn hV I.dense K hK
  exact ⟨Ω', hV', I.mono h' hle, p₀, fun p h1 h2 h3 g =>
    hp p h1 h2 h3 (Subgroup.inclusion hle g) (e.le ⟨g, rfl⟩)⟩

/-- The adjoint model. -/
def Int.model {Ω : Finset (GL (Fin d) ℚ)} (I : Y.Int q₀ (gen Ω)) (hV : Valid q₀ Ω)
    (hin : I.Inner) (K : ℕ → Subgroup (gen Ω))
    (hK : ∀ q ∈ moduli q₀, ∀ g, g ∈ K q ↔ red q ((I.res Y.R).ρ g) = 1) : Model q₀ d Ω where
  𝔤 := Y.S.𝔤
  valid := hV
  ρ := (I.res Y.R).ρ
  int := I.r hV.1
  aut := I.aut
  conn := (I.res Y.R).conn_range
  span y hy := mem_span_of_subSpan (τ := mrep (I.res Y.R).ρ) (I.sub y hy)
  span_sub := I.sub
  inner := hin
  log_mem _ _ hq g := (I.cmp hV.1).log_mem hq g
  ker := K
  mem_ker := hK

end Sys

end

end ModelSetup.AB
