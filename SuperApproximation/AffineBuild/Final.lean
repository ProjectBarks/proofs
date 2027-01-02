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

public import SuperApproximation.AffineBuild.Build

/-!
# The affine model of a given group
-/

@[expose] public section

set_option linter.all false

open MvPolynomial Module SuperApproximation Shared Finset Matrix
open Calculus (Dp)
open Calculus.Ad (tp vp PVec Ds mat_ind vec_ind)
open ModelSetup.PO
open ModelSetup.AdSys (Dense)
open SumProduct.AA (VecOut')

namespace ModelSetup.AB

noncomputable section

variable {d e n a q₀ : ℕ} {Γ Δ : Subgroup (GL (Fin d) ℚ)}

theorem rad_dense {𝔤 : LieModel} (h : Dense Γ Δ) (π : QMat d →ₗ[ℚ] QVec 𝔤.D) : rad Δ π = rad Γ π := by
  rw [rad, rad, dense_lie h]

theorem vecIn_res {𝔤 : LieModel} {π : QMat d →ₗ[ℚ] QVec 𝔤.D} {φ : QMat d →ₗ[ℚ] QVec n}
    {f : QVec 𝔤.D →ₗ[ℚ] QMat n} (H : VecIn Γ 𝔤 π φ f) (h : Dense Γ Δ) : VecIn Δ 𝔤 π φ f where
  sys :=
    { conn := dense_conn H.sys.conn h
      surj := by rw [dense_lie h]; exact H.sys.surj
      lie := by rw [dense_lie h]; exact H.sys.lie
      ad g hg := by rw [dense_lie h]; exact H.sys.ad g (h.le hg)
      nil := by rw [dense_lie h]; exact H.sys.nil }
  pos := H.pos
  surj := by rw [rad_dense h]; exact H.surj
  ker := by rw [rad_dense h]; exact H.ker
  lie := by rw [rad_dense h, dense_lie h]; exact H.lie

theorem PHom.M_congr {P : PHom Γ e} {ρ : Γ →* GL (Fin e) ℚ} (h : P.ρ = ρ) (g : Γ) :
    P.M g = mrep ρ g := by rw [PHom.M, h]; rfl

/-- The restriction of the data to a dense subgroup. -/
def datOf {Ω : Finset (GL (Fin d) ℚ)} (M : Model q₀ d Ω) {π : QMat d →ₗ[ℚ] QVec M.𝔤.D}
    {φ : QMat d →ₗ[ℚ] QVec n} {f : QVec M.𝔤.D →ₗ[ℚ] QMat n} (h : Dense Γ (gen Ω))
    (H : VecIn Γ M.𝔤 π φ f) (V : VecOut' Γ M.𝔤 π φ f) (τ : Tau Γ V.σ V.v (f ∘ₗ π) V.φ')
    (hf : ∀ x, IntV x → IntM (f x)) (R : PHom Γ M.𝔤.D)
    (hR : (R.res h.le (dense_conn R.conn h)).ρ = M.ρ)
    (hRD : ∀ x ∈ lieQ Γ, R.D x = M.𝔤.ad (π x))
    (had : ∀ (g : Γ), ∀ x ∈ lieQ Γ, π (AdQ g x) = R.M g *ᵥ π x)
    (σ : PHom Γ n) (hσ : σ.ρ = V.σ) (hσD : ∀ x ∈ lieQ Γ, σ.D x = f (π x))
    (ht : ∀ g : gen Ω, InGL q₀ ((τ.P.res h.le (dense_conn τ.P.conn h)).ρ g)) :
    Dat M n π φ f :=
  let ι := Subgroup.inclusion h.le
  have hl : ∀ {x}, x ∈ lieQ (gen Ω) → x ∈ lieQ Γ := fun hx => (dense_lie h).le hx
  have hr : ∀ {x}, x ∈ rad (gen Ω) π → x ∈ rad Γ π := fun hx => (rad_dense h π).le hx
  have eσ : ∀ g, σ.M (ι g) = mrep V.σ (ι g) := fun g => PHom.M_congr hσ _
  have hτ : ∀ g : gen Ω, mrep (τ.P.res h.le (dense_conn τ.P.conn h)).ρ g =
      affMat (mrep (σ.res h.le (dense_conn σ.conn h)).ρ g) (V.v (ι g)) :=
    fun g => (τ.M_eq (ι g)).trans (congrArg (affMat · (V.v (ι g))) (eσ g).symm)
  { R := R.res h.le (dense_conn R.conn h)
    R_eq := hR
    R_D := fun x hx => hRD x (hl hx)
    ad := fun g x hx => had (ι g) x (hl hx)
    H := vecIn_res H h
    f_lie := V.f_lie
    f_int := hf
    cas := V.cas
    gen_f := V.gen_f
    trace := V.trace
    φ' := V.φ'
    φ'_eq := fun x hx => V.φ'_eq x (hr hx)
    σ := σ.res h.le (dense_conn σ.conn h)
    σ_D := fun x hx => hσD x (hl hx)
    v := fun g => V.v (ι g)
    v_mul := fun g k => (V.v_mul (ι g) (ι k)).trans
      (congrArg (fun s => V.v (ι g) + s *ᵥ V.v (ι k)) (eσ g).symm)
    σ_ad := fun g y hy => (V.ad (ι g) y (hr hy)).trans
      (congrArg (· *ᵥ φ y) (eσ g).symm)
    σ_f := fun g x => by
      obtain ⟨x, hx, rfl⟩ := H.sys.surj x
      change σ.M (ι g) * _ = f (R.M (ι g) *ᵥ _) * σ.M (ι g)
      rw [eσ, ← had (ι g) x hx]; exact V.σ_f (ι g) x hx
    τ := ⟨τ.P.res h.le (dense_conn τ.P.conn h), hτ, fun x hx => τ.D_M x (hl hx),
      fun x hx => τ.D_V x (hl hx)⟩
    τ_int := ht
    σ_int := (int_of_aff ht hτ).1
    dense := fun y hy w => by
      have := τ.P.dense_res h V.σ V.v τ.M_eq (V.dense y hy w)
      have e : (fun g => ((σ.res h.le (dense_conn σ.conn h)).M g - 1, V.v (ι g))) =
          fun g => (mrep V.σ (ι g) - 1, V.v (ι g)) := funext fun g => by rw [← eσ]; rfl
      rwa [e] }

/-- The conclusion of the assembly. -/
theorem Dat.exists_link {Ω : Finset (GL (Fin d) ℚ)} {M : Model q₀ d Ω}
    {π : QMat d →ₗ[ℚ] QVec M.𝔤.D} {φ : QMat d →ₗ[ℚ] QVec n} {f : QVec M.𝔤.D →ₗ[ℚ] QMat n}
    (W : Dat M n π φ f) {Γ' : Subgroup (GL (Fin e) ℚ)} {S : AdSys Γ'} {G : Type} [Group G]
    {T : Cmp S q₀ G} {B p₀ l c : ℕ} {H : Subgroup G} (X : T.Choice B p₀ l c H)
    (ι : gen Ω →* G) (hι : ι.range = H) (hK : ∀ q, M.ker q = (T.kA q).comap ι)
    (hle : ∀ q ∈ moduli q₀, (T.kO q).comap ι ≤ kfam W.σ.ρ W.σ_int q)
    (hd : ∀ g, g ∈ kO M (Cmp.badC q₀ p₀ 16))
    (hu : ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ¬ p ∣ q₀ → ∀ g, ι g ∈ T.kO p →
      g ^ p ∈ kO M p) : ∃ M : AffModel q₀ d Ω, Nonempty (AffLink M) :=
  ⟨_, ⟨W.link X ι hι hK hle hd hu⟩⟩

theorem mem_kfam_congr {G G' : Type} [Group G] [Group G'] {ρ : G →* GL (Fin e) ℚ}
    {ρ' : G' →* GL (Fin e) ℚ} (h : ∀ g, InGL q₀ (ρ g)) (h' : ∀ g, InGL q₀ (ρ' g)) {q : ℕ}
    (hq : q ∈ moduli q₀) {g : G} {g' : G'} (e : ρ g = ρ' g') (hg : g ∈ kfam ρ h q) :
    g' ∈ kfam ρ' h' q := by
  rw [mem_kfam _ _ hq] at hg ⊢; rwa [← e]

theorem kfam_comap_le {G G' : Type} [Group G] [Group G'] {a : ℕ}
    (ρ : G →* GL (Fin (a + n)) ℚ) (hρ : ∀ g, InGL q₀ (ρ g)) (ι : G' →* G)
    (σ : G' →* GL (Fin n) ℚ) (hσ : ∀ g, InGL q₀ (σ g)) (e : ∀ g, bl2 (mrep ρ (ι g)) = mrep σ g)
    {q : ℕ} (hq : q ∈ moduli q₀) : (kfam ρ hρ q).comap ι ≤ kfam σ hσ q := fun g hg =>
  kfam_le_bl2 (ρ.comp ι) (fun g => hρ (ι g)) σ hσ e hq
    (mem_kfam_congr hρ (ρ' := ρ.comp ι) (fun g => hρ (ι g)) hq (g' := g) rfl hg)

/-- The assembly for a chosen subgroup, over abstract data. -/
theorem exists_link_of {Ω Ω' : Finset (GL (Fin d) ℚ)} {Γ' : Subgroup (GL (Fin (a + n)) ℚ)}
    {S : AdSys Γ'} {T : Cmp S q₀ (gen Ω)} {B p₀ l c : ℕ} {H : Subgroup (gen Ω)}
    (X : T.Choice B p₀ l c H) (hle : gen Ω' ≤ gen Ω)
    (hf : (Subgroup.inclusion hle).range = H) (M : Model q₀ d Ω')
    (hK : ∀ q, M.ker q = (T.kA q).comap (Subgroup.inclusion hle))
    {π : QMat d →ₗ[ℚ] QVec M.𝔤.D} {φ : QMat d →ₗ[ℚ] QVec n} {f : QVec M.𝔤.D →ₗ[ℚ] QMat n}
    (W : Dat M n π φ f) (hbl : ∀ g, bl2 (mrep T.σ (Subgroup.inclusion hle g)) = mrep W.σ.ρ g)
    (ho : ∀ g : gen Ω, InGL q₀ ((gen Ω).subtype g))
    (hHK : H ≤ kfam (gen Ω).subtype ho (Cmp.badC q₀ p₀ 16))
    (hu : ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ¬ p ∣ q₀ → ∀ g ∈ T.kO p,
      g ^ p ∈ kfam (gen Ω).subtype ho p) : ∃ M : AffModel q₀ d Ω', Nonempty (AffLink M) :=
  W.exists_link X (Subgroup.inclusion hle) hf hK
    (fun q hq => kfam_comap_le T.σ T.σ_int _ W.σ.ρ W.σ_int hbl hq)
    (fun g => mem_kfam_congr ho (oInt M) (Cmp.badC_mem q₀ p₀ 16)
      (g := Subgroup.inclusion hle g) (g' := g) rfl (hHK (hf.le ⟨g, rfl⟩)))
    fun p hp hlt hq g hg => mem_kfam_congr ho (oInt M) (Expansion.prime_mem_moduli hp.out hq)
      (g := Subgroup.inclusion hle g ^ p) (g' := g ^ p) rfl (hu p hlt hq _ hg)

/-- The conclusion of the assembly. -/
def LinkAt (q₀ : ℕ) (Ω : Finset (GL (Fin d) ℚ)) : Prop :=
  ∃ M : AffModel q₀ d Ω, Nonempty (AffLink M)

/-- A way to produce an adjoint model with given kernels. -/
def MkModel (q₀ : ℕ) (Ω : Finset (GL (Fin d) ℚ)) (ρ : gen Ω →* GL (Fin e) ℚ) : Prop :=
  ∀ K : ℕ → Subgroup (gen Ω), (∀ q ∈ moduli q₀, ∀ g, g ∈ K q ↔ red q (ρ g) = 1) →
    ∃ M : Model q₀ d Ω, M.ker = K

/-- A way to produce the data on a subgroup with given kernels. -/
def MkDat (q₀ n : ℕ) (Ω' : Finset (GL (Fin d) ℚ)) (ρ : gen Ω' → GL (Fin e) ℚ)
    (σ : gen Ω' → QMat n) : Prop :=
  ∀ K : ℕ → Subgroup (gen Ω'), (∀ q ∈ moduli q₀, ∀ g, g ∈ K q ↔ red q (ρ g) = 1) →
    ∃ (M : Model q₀ d Ω') (π : QMat d →ₗ[ℚ] QVec M.𝔤.D) (φ : QMat d →ₗ[ℚ] QVec n)
      (f : QVec M.𝔤.D →ₗ[ℚ] QMat n) (W : Dat M n π φ f), M.ker = K ∧ ∀ g, mrep W.σ.ρ g = σ g

/-- The choice of the subgroup and the assembly, over abstract data. -/
theorem exists_link_abs {Ω : Finset (GL (Fin d) ℚ)} {Γ' : Subgroup (GL (Fin (a + n)) ℚ)}
    {S : AdSys Γ'} (hT : TransferDownC) (hc : ConnPerfect Γ) (hV : Valid q₀ Ω)
    (h : Dense Γ (gen Ω)) (T : Cmp S q₀ (gen Ω)) (p₁ : ℕ)
    (ho : ∀ g : gen Ω, InGL q₀ ((gen Ω).subtype g)) (hM : MkModel q₀ Ω T.ρ)
    (σ : gen Ω → QMat n) (hbl : ∀ g, bl2 (mrep T.σ g) = σ g)
    (hW : ∀ (Ω' : Finset (GL (Fin d) ℚ)), Valid q₀ Ω' → Dense Γ (gen Ω') →
      ∀ hle : gen Ω' ≤ gen Ω, MkDat q₀ n Ω' (fun g => T.ρ (Subgroup.inclusion hle g))
        fun g => σ (Subgroup.inclusion hle g))
    (hu : ∀ (p : ℕ) [Fact p.Prime], p₁ < p → ¬ p ∣ q₀ → ∀ g ∈ T.kO p,
      g ^ p ∈ kfam (gen Ω).subtype ho p) :
    ∃ Ω' : Finset (GL (Fin d) ℚ), Valid q₀ Ω' ∧ Dense Γ (gen Ω') ∧ LinkAt q₀ Ω' := by
  obtain ⟨M, hK⟩ := hM T.kA fun q hq => mem_kfam _ _ hq
  obtain ⟨B, p₀, l, c, H, X, hp₁, hH, hHK⟩ := exists_choice₂ (T := T) M hK p₁
    (fam_kfam (gen Ω).subtype ho)
  obtain ⟨Ω', hV', h', hle, hf⟩ := dense_sub hT hc hV h H hH
  obtain ⟨M', π, φ, f, W, hK', hσ⟩ := hW Ω' hV' h' hle
    (fun q => (T.kA q).comap (Subgroup.inclusion hle))
    fun q hq g => mem_kfam T.ρ T.ρ_int hq (Subgroup.inclusion hle g)
  exact ⟨Ω', hV', h', exists_link_of X hle hf M' (fun q => congrFun hK' q) W
    (fun g => (hbl _).trans (hσ g).symm) ho hHK
    fun p _ hlt hq => hu p (hp₁.trans_lt hlt) hq⟩

namespace Sys

/-- The data on a dense subgroup. -/
def Int.dat {Y : Sys Γ} {Ω : Finset (GL (Fin d) ℚ)} (I : Y.Int q₀ (gen Ω)) (hV : Valid q₀ Ω)
    (hin : I.Inner) (K : ℕ → Subgroup (gen Ω))
    (hK : ∀ q ∈ moduli q₀, ∀ g, g ∈ K q ↔ red q ((I.res Y.R).ρ g) = 1) :
    Dat (I.model hV hin K hK) Y.Q.C.n (Y.Q.π Y.S) Y.Q.C.φ (Y.Q.f Y.S) :=
  datOf (I.model hV hin K hK) I.dense Y.H Y.V Y.τ (fun _ => Y.Q.f_int Y.S) Y.R rfl Y.R_D
    (fun g _ => Y.π_AdQ g) Y.σ Y.σ_eq Y.σ_D I.t

theorem bl2_σ (Y : Sys Γ) (g : Γ) : bl2 (Y.Q.P.M g) = Y.σ.M g := (Y.bl2_M g).trans (Y.σ_M g).symm

theorem Int.mkDat {Y : Sys Γ} {Ω : Finset (GL (Fin d) ℚ)} (I : Y.Int q₀ (gen Ω))
    (hV : Valid q₀ Ω) (hin : I.Inner) :
    MkDat q₀ Y.Q.C.n Ω (fun g => (I.res Y.R).ρ g) fun g => (I.res Y.σ).M g :=
  fun K hK => ⟨I.model hV hin K hK, _, _, _, I.dat hV hin K hK, rfl, fun _ => rfl⟩

theorem Int.mkModel {Y : Sys Γ} {Ω : Finset (GL (Fin d) ℚ)} (I : Y.Int q₀ (gen Ω))
    (hV : Valid q₀ Ω) (hin : I.Inner) : MkModel q₀ Ω (I.res Y.R).ρ :=
  fun K hK => ⟨I.model hV hin K hK, rfl⟩

theorem Int.inner_mono {Y : Sys Γ} {Δ' : Subgroup (GL (Fin d) ℚ)} {I : Y.Int q₀ Δ}
    (hin : I.Inner) (h : Dense Γ Δ') (hle : Δ' ≤ Δ) : (I.mono h hle).Inner :=
  let ⟨p₀, hp⟩ := hin
  ⟨p₀, fun p h1 h2 h3 g => hp p h1 h2 h3 (Subgroup.inclusion hle g)⟩

theorem Int.exists_aff {Y : Sys Γ} {Ω : Finset (GL (Fin d) ℚ)} (hT : TransferDownC)
    (hV : Valid q₀ Ω) (I : Y.Int q₀ (gen Ω)) (hin : I.Inner)
    (hΓ : ∀ g : Γ, InGL q₀ (Γ.subtype g)) :
    ∃ Ω' : Finset (GL (Fin d) ℚ), Valid q₀ Ω' ∧ Dense Γ (gen Ω') ∧ LinkAt q₀ Ω' := by
  obtain ⟨p₁, hu⟩ := Y.Q.Z.large_uni Y.Q.P.conn
  exact exists_link_abs (a := d) (n := Y.Q.C.n) hT Y.Q.P.conn hV I.dense (I.cmp hV.1) p₁ I.o
    (I.mkModel hV hin) (fun g => (I.res Y.σ).M g)
    (fun g => Y.bl2_σ (Subgroup.inclusion I.dense.le g))
    (fun Ω' hV' h' hle => (I.mono h' hle).mkDat hV' (Int.inner_mono hin h' hle))
    fun p _ hlt hq g hg => I.uni hV.1 hu hΓ hlt hq hg

theorem exists_aff (Y : Sys Γ) (hT : TransferDownC) (hI : InnerC) {Ω : Finset (GL (Fin d) ℚ)}
    (hV : Valid q₀ Ω) (h : Dense Γ (gen Ω)) (hΓ : ∀ g : Γ, InGL q₀ (Γ.subtype g)) :
    ∃ Ω' : Finset (GL (Fin d) ℚ), Valid q₀ Ω' ∧ Dense Γ (gen Ω') ∧ LinkAt q₀ Ω' := by
  obtain ⟨Ω₁, hV₁, I₁⟩ := exists_int (Y := Y) hT hV h
  obtain ⟨Ω₂, hV₂, I₂, hin⟩ := I₁.exists_inner hT hI hV₁
  exact I₂.exists_aff hT hV₂ hin hΓ

end Sys

end

end ModelSetup.AB
