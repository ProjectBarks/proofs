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

public import SuperApproximation.Shared.AffineLink
public import SuperApproximation.Local.Central
public import SuperApproximation.AffineBuild.System

/-!
# Building an affine model
-/

@[expose] public section

set_option linter.all false

open MvPolynomial Module SuperApproximation Shared Finset Matrix
open Calculus (Dp)
open Calculus.Ad (tp vp PVec Ds mat_ind vec_ind)
open ModelSetup.PO
open ModelSetup.AdSys (Dense)
open scoped commutatorElement

namespace ModelSetup.AB

noncomputable section

variable {d e n q₀ : ℕ} {Γ Δ : Subgroup (GL (Fin d) ℚ)}

/-! ### Generic steps -/

theorem log_pair {D : ℕ} (P : PHom Γ e) (P' : PHom Γ n) (hΓ : ∀ g : Γ, InGL q₀ (Γ.subtype g))
    (F : QVec D →ₗ[ℚ] QMat e) (F' : QVec D →ₗ[ℚ] QMat n) (π : QMat d →ₗ[ℚ] QVec D)
    (hD : ∀ x ∈ lieQ Γ, P.D x = F (π x)) (hD' : ∀ x ∈ lieQ Γ, P'.D x = F' (π x))
    {p : ℕ} [Fact p.Prime] (hq : ¬ p ∣ q₀) {g : Γ} (h : Dp 2 (pRep P.ρ p g - 1))
    (h' : Dp 2 (pRep P'.ρ p g - 1)) :
    ∃ x, plog (pRep P.ρ p g) = vmQ F x ∧ plog (pRep P'.ρ p g) = vmQ F' x := by
  obtain ⟨m, hm, hU⟩ := exists_pow_dp Γ.subtype hΓ hq 2 g
  exact exists_pair _ _ _ _ hm h h' (P.log_eq F π hD hU (dp_pow_rep _ h m))
    (P'.log_eq F' π hD' hU (dp_pow_rep _ h' m))

theorem dp_bl1 {a b p : ℕ} [Fact p.Prime] {i : ℤ} {X : QMat (a + b)}
    (h : Dp i (tp p X - 1)) : Dp i (tp p (bl1 X) - 1) := by
  have e1 : bl1 (1 : QMat (a + b)) = 1 := by rw [← dg2_one, bl1_dg2]
  rw [← map_one (tp p (D := a)), ← e1]
  rw [← map_one (tp p (D := a + b))] at h
  exact fun i j => h _ _

theorem orig_of {Ω : Finset (GL (Fin d) ℚ)} (h : ∀ g : gen Ω, InGL q₀ ((gen Ω).subtype g))
    {q : ℕ} (hq : q ∈ moduli q₀) {g : gen Ω} (hg : g ∈ kfam (gen Ω).subtype h q) : Orig q g :=
  (mem_kfam _ h hq g).1 hg

section Ch0
variable {S : AdSys Γ}

/-- `exists_choice'` with the subgroup deep at small primes in a further family. -/
theorem exists_choice₂ {d' : ℕ} {Ω : Finset (GL (Fin d') ℚ)} {T : Cmp S q₀ (gen Ω)} (M : Model q₀ d' Ω)
    (hK : M.ker = T.kA) (p₁ : ℕ) {N : ℕ} {K : ℕ → Subgroup (gen Ω)}
    (hF : KFam (moduli q₀) K N) :
    ∃ B p₀ l e H, T.Choice B p₀ l e H ∧ p₁ ≤ p₀ ∧ H.FiniteIndex ∧ H ≤ K (Cmp.badC q₀ p₀ 16) := by
  obtain ⟨B, a, ha⟩ := T.exists_big
  obtain ⟨b, hb⟩ := StrongApprox.large_red M
  obtain ⟨l, hl⟩ := T.bnd_good.unif
  obtain ⟨p₀, hp₀⟩ : ∃ p₀, p₀ = a + b + B + p₁ + 1 := ⟨_, rfl⟩
  have hB : T.Big B p₀ := ha.mono T (by omega)
  have hD := Cmp.badC_mem q₀ p₀ (l + 1 + 16)
  have : (T.deepK p₀ (l + 1)).Normal := by
    have := T.famA.normal _ hD; have := T.famO.normal _ hD
    unfold Cmp.deepK; infer_instance
  have : (T.deepK p₀ (l + 1)).FiniteIndex := by
    have := T.famA.fin _ hD; have := T.famO.fin _ hD
    unfold Cmp.deepK; infer_instance
  have := hF.normal _ (Cmp.badC_mem q₀ p₀ 16)
  have := hF.fin _ (Cmp.badC_mem q₀ p₀ 16)
  obtain ⟨H, hle, hfin, hH⟩ := exists_perfect_sub (Shared.gens Ω) Expansion.closure_gens
    (T.deepK p₀ (l + 1) ⊓ K (Cmp.badC q₀ p₀ 16)) T.kA (fun p => T.kA p ⊓ T.kO p) (fun p => p.Prime ∧ ¬ p ∣ q₀ ∧ p₀ < p) B
    fun p ⟨hp, hq, hlt⟩ => by
      have := Fact.mk hp
      have hm := Expansion.prime_mem_moduli hp hq
      have := T.famA.normal _ hm; have := T.famO.normal _ hm
      have := T.famA.fin _ hm; have := T.famO.fin _ hm
      refine ⟨inferInstance, inferInstance, inferInstance, inf_le_left, ?_, fun g hg g' => ?_, ?_⟩
      · rw [Subgroup.inf_relIndex_left]; exact hB.bound p hlt hq
      · have := hB.comm_mem hlt hq (n := 1) (g := g) (by rwa [pow_one]) g'
        rwa [pow_one] at this
      · have := le_comm_sup_ker (hb p hp (by omega) hq) (T.deepK p₀ (l + 1) ⊓ K (Cmp.badC q₀ p₀ 16))
        rwa [hK] at this
  exact ⟨B, p₀, l, l + 1, H, ⟨hB, by omega, hl l le_rfl, l.le_succ, l.succ_ne_zero, hle.trans inf_le_left,
    fun p hp hq hlt => hH p ⟨hp, hq, hlt⟩⟩, by omega, hfin, hle.trans inf_le_right⟩

end Ch0

section Ch
variable {S : AdSys Γ} {G G' : Type} [Group G] [Group G'] {T : Cmp S q₀ G} {B p₀ l c : ℕ}
  {H : Subgroup G} (X : T.Choice B p₀ l c H) (f : G' →* G) (ρ : G' →* GL (Fin e) ℚ)
  (h : ∀ g, InGL q₀ (ρ g)) (hK : ∀ g, g ∈ kfam ρ h (Cmp.badC q₀ p₀ 16))
  (hu : ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ¬ p ∣ q₀ → ∀ g, f g ∈ T.kO p →
    g ^ p ∈ kfam ρ h p)

include hK in
theorem deep_orig {p : ℕ} (hp : p.Prime) (hc : p ∣ Cmp.badC q₀ p₀ c) (g : G') :
    g ∈ kfam ρ h (p ^ 16) :=
  (fam_kfam _ h).anti _ (Cmp.badC_mem q₀ p₀ 16) _
    (Cmp.dvd_badC (Cmp.mem_of_dvd_badC hp hc)) (hK g)

include X hu hK in
theorem orig_pow {p : ℕ} (hp : p.Prime) (hq : ¬ p ∣ q₀) {g : G'}
    (hg : f g ∈ T.kA p) : g ^ (B.factorial * p ^ 17) ∈ kfam ρ h (p ^ 16) := by
  have := Fact.mk hp
  by_cases hc : p ∣ Cmp.badC q₀ p₀ c
  · exact deep_orig ρ h hK hp hc _
  · have h1 := hu p (X.big' hp hq hc) hq (g ^ B.factorial)
      (by rw [map_pow]; exact pow_fact X hq (X.big' hp hq hc) hg)
    rw [pow_mul, show p ^ 17 = p * p ^ 16 from pow_succ' p 16, pow_mul _ p]
    exact pow_mem_kfam _ h hp hq h1 16

end Ch

/-! ### The affine model -/

namespace Sys.Int
variable {Y : Sys Γ}

theorem σ_M' (I : Y.Int q₀ Δ) (g : Δ) :
    (I.res Y.σ).M g = mrep Y.V.σ (Subgroup.inclusion I.dense.le g) := Y.σ_M _

theorem τ_M (I : Y.Int q₀ Δ) (g : Δ) : mrep (I.res Y.τ.P).ρ g =
    affMat (mrep (I.res Y.σ).ρ g) (Y.V.v (Subgroup.inclusion I.dense.le g)) := by
  change Y.τ.P.M _ = affMat (Y.σ.M _) _
  rw [Y.σ_M]; exact Y.τ.M_eq _

theorem s (I : Y.Int q₀ Δ) (g : Δ) : InGL q₀ ((I.res Y.σ).ρ g) := (int_of_aff I.t I.τ_M).1 g

theorem lie_mem (I : Y.Int q₀ Δ) {x : QMat d} (hx : x ∈ lieQ Δ) : x ∈ lieQ Γ :=
  (dense_lie I.dense).le hx

theorem rad_eq (I : Y.Int q₀ Δ) : rad Δ (Y.Q.π Y.S) = rad Γ (Y.Q.π Y.S) := by
  rw [rad, rad, dense_lie I.dense]

theorem uni (I : Y.Int q₀ Δ) (hq₀ : 1 ≤ q₀) {p₁ : ℕ}
    (hu : ∀ (q₀ p : ℕ) (hΓ : ∀ g : Γ, InGL q₀ (Γ.subtype g)) [Fact p.Prime], p₁ < p →
      ¬ p ∣ q₀ → ∀ g : Γ, Dp 1 (tp p (Y.Q.Z.δ ((g : GL (Fin d) ℚ) : QMat d)) - 1) →
        g ^ p ∈ kfam Γ.subtype hΓ p) (hΓ : ∀ g : Γ, InGL q₀ (Γ.subtype g))
    {p : ℕ} [hp : Fact p.Prime] (hlt : p₁ < p) (hq : ¬ p ∣ q₀) {g : Δ}
    (hg : g ∈ (I.cmp hq₀).kO p) : g ^ p ∈ kfam Δ.subtype I.o p := by
  have hm := Expansion.prime_mem_moduli hp.out hq
  rw [← pow_one p] at hg
  have h1 : Dp 1 (tp p (Y.Q.P.M (Subgroup.inclusion I.dense.le g)) - 1) :=
    ((I.cmp hq₀).mem_kO hq 1 g).1 hg
  have h2 := dp_bl1 h1
  rw [Y.bl1_M] at h2
  rw [mem_kfam _ _ hm]
  exact (mem_kfam _ hΓ hm _).1 (hu q₀ p hΓ hlt hq _ h2)

end Sys.Int

/-! ### Assembly over abstract data -/

section Asm
variable {Ω : Finset (GL (Fin d) ℚ)}

theorem quotLink (M : Model q₀ d Ω) (P : PHom (gen Ω) M.𝔤.D) (hP : P.ρ = M.ρ)
    (π : QMat d →ₗ[ℚ] QVec M.𝔤.D) (L : RadSys (gen Ω) M.𝔤 π)
    (had : ∀ (g : gen Ω), ∀ x ∈ lieQ (gen Ω), π (AdQ g x) = P.M g *ᵥ π x)
    (hD : ∀ x ∈ lieQ (gen Ω), P.D x = M.𝔤.ad (π x)) : QuotLink M π where
  conn := L.conn
  surj := L.surj
  lie := L.lie
  ad g x hx := by rw [had g x hx, PHom.M, hP]
  nil := L.nil
  log p _ _ g h1 h2 := by
    rw [← hP] at h2 ⊢
    exact P.log_eq M.𝔤.ad π hD (dp_of_deep h1) (dp_of_deep h2)

/-- The data of an affine model on `⟨Ω⟩`. -/
structure Dat (M : Model q₀ d Ω) (n : ℕ) (π : QMat d →ₗ[ℚ] QVec M.𝔤.D)
    (φ : QMat d →ₗ[ℚ] QVec n) (f : QVec M.𝔤.D →ₗ[ℚ] QMat n) where
  R : PHom (gen Ω) M.𝔤.D
  R_eq : R.ρ = M.ρ
  R_D : ∀ x ∈ lieQ (gen Ω), R.D x = M.𝔤.ad (π x)
  ad : ∀ (g : gen Ω), ∀ x ∈ lieQ (gen Ω), π (AdQ g x) = R.M g *ᵥ π x
  H : VecIn (gen Ω) M.𝔤 π φ f
  f_lie : ∀ x y, f (M.𝔤.ad x *ᵥ y) = f x * f y - f y * f x
  f_int : ∀ x, IntV x → IntM (f x)
  cas : (casimir M.𝔤 f).det ≠ 0
  gen_f : ∃ R : ℕ, 1 ≤ R ∧ (1 : QMat n) ∈ envF f ∧ envF f ≤ Submodule.span ℚ (fWords f R)
  trace : ∀ y ∈ envF f, (∀ z ∈ envF f, (y * z).trace = 0) → y = 0
  φ' : QMat d →ₗ[ℚ] QVec n
  φ'_eq : ∀ x ∈ rad (gen Ω) π, φ' x = φ x
  σ : PHom (gen Ω) n
  σ_D : ∀ x ∈ lieQ (gen Ω), σ.D x = f (π x)
  v : gen Ω → QVec n
  v_mul : ∀ g h, v (g * h) = v g + σ.M g *ᵥ v h
  σ_ad : ∀ (g : gen Ω), ∀ y ∈ rad (gen Ω) π, φ (AdQ g y) = σ.M g *ᵥ φ y
  σ_f : ∀ (g : gen Ω) x, σ.M g * f x = f (R.M g *ᵥ x) * σ.M g
  τ : Tau (gen Ω) σ.ρ v (f ∘ₗ π) φ'
  τ_int : ∀ g, InGL q₀ (τ.P.ρ g)
  σ_int : ∀ g, InGL q₀ (σ.ρ g)
  dense : ∀ y ∈ envF f, ∀ w : QVec n,
    (y, w) ∈ Submodule.span ℚ (Set.range fun g => (σ.M g - 1, v g))

variable {M : Model q₀ d Ω} {π : QMat d →ₗ[ℚ] QVec M.𝔤.D} {φ : QMat d →ₗ[ℚ] QVec n}
  {f : QVec M.𝔤.D →ₗ[ℚ] QMat n} (W : Dat M n π φ f)
  {Γ' : Subgroup (GL (Fin e) ℚ)} {S : AdSys Γ'} {G : Type} [Group G] {T : Cmp S q₀ G}
  {B p₀ l c : ℕ} {H : Subgroup G} (X : T.Choice B p₀ l c H) (ι : gen Ω →* G)
  (hι : ι.range = H) (hK : ∀ q, M.ker q = (T.kA q).comap ι)
  (hle : ∀ q ∈ moduli q₀, (T.kO q).comap ι ≤ kfam W.σ.ρ W.σ_int q)

namespace Dat

theorem log_f (p : ℕ) [Fact p.Prime] (hq : ¬ p ∣ q₀) (g : gen Ω)
    (h1 : Deep 16 (toP p (glMat (M.ρ g)) - 1)) (h2 : Deep 16 (toP p (glMat (W.σ.ρ g)) - 1)) :
    ∃ x : Fin M.𝔤.D → ℚ_[p], plog (toP p (glMat (M.ρ g))) = extP p M.𝔤.ad x ∧
      plog (toP p (glMat (W.σ.ρ g))) = extP p f x := by
  rw [← W.R_eq] at h1 ⊢
  exact log_pair W.R W.σ (oInt M) M.𝔤.ad f π W.R_D W.σ_D hq (dp_of_deep h1) (dp_of_deep h2)

theorem σ_mem (g : gen Ω) : W.σ.M g ∈ envF f := by
  obtain ⟨_, -, h1, -⟩ := W.gen_f
  exact W.σ.mem_envF h1 (fun x hx => by rw [W.σ_D x hx]; exact mem_envF _) g

theorem σ_f' (g : gen Ω) (x : QVec M.𝔤.D) : W.σ.M g * f x = f (glMat (M.ρ g) *ᵥ x) * W.σ.M g := by
  rw [← W.R_eq]; exact W.σ_f g x

/-- The affine model. -/
def model : AffModel q₀ d Ω where
  toModel := M
  n := n
  n_pos := W.H.pos
  f := f
  f_lie := W.f_lie
  f_int := W.f_int
  cas := W.cas
  gen_f := W.gen_f
  trace := W.trace
  σ := W.σ.ρ
  v := W.v
  v_mul := W.v_mul
  σ_int := W.σ_int
  v_int := (int_of_aff W.τ_int W.τ.M_eq).2
  σ_mem := W.σ_mem
  σ_f := W.σ_f'
  τ := W.τ.P.ρ
  τ_eq := W.τ.M_eq
  τ_conn := W.τ.P.conn_range
  dense := W.dense
  log_f := W.log_f
  kH q := (T.kA q).comap ι ⊓ kfam W.σ.ρ W.σ_int q
  mem_kH q hq g := and_congr (by rw [hK]; rfl) (mem_kfam _ _ hq g)
  kA q := ((T.kA q).comap ι ⊓ kfam W.σ.ρ W.σ_int q) ⊓ kfam W.τ.P.ρ W.τ_int q
  mem_kA q hq g := and_congr_right fun h =>
    (mem_kfam_aff _ _ _ W.σ_int _ W.τ.M_eq hq g).trans (and_iff_right h.2)
  c := Cmp.badC q₀ p₀ c
  c_mem := Cmp.badC_mem q₀ p₀ c
  small p hp hc := by
    simp only [hK]; exact above_small X ι _ W.σ_int hle hι hp hc
  B := B
  bound p j hp hq hc := by
    simp only [hK]; exact above_bound X ι _ W.σ_int hle hp hq hc j
  central p j hp hq hc g hg h := by
    rw [hK] at hg; exact above_central X ι _ W.σ_int hle hp hq hc hg h
  perfect p j hp hq hc := by
    simp only [hK]; exact above_perfect X ι _ W.σ_int hle hι hp hq hc j
  agree p j hp hq hc hj := by
    simp only [hK]; exact above_agree X ι _ W.σ_int hle hp hq hc hj

theorem φ'_surj (w : QVec n) : ∃ x ∈ rad (gen Ω) π, W.φ' x = w :=
  let ⟨x, hx, e⟩ := W.H.surj w; ⟨x, hx, (W.φ'_eq x hx).trans e⟩

theorem φ'_ad (g : gen Ω) {y : QMat d} (hy : y ∈ rad (gen Ω) π) :
    W.φ' (AdQ g y) = W.σ.M g *ᵥ W.φ' y := by
  have : AdQ g y ∈ rad (gen Ω) π := ⟨AdQ_mem g.2 hy.1, by
    change π _ = 0
    rw [W.ad g y hy.1, (RadSys.mem_rad.1 hy).2, mulVec_zero]⟩
  rw [W.φ'_eq _ this, W.φ'_eq _ hy, W.σ_ad g y hy]

theorem φ'_lie {x y : QMat d} (hx : x ∈ lieQ (gen Ω)) (hy : y ∈ rad (gen Ω) π) :
    W.φ' (bq x y) = f (π x) *ᵥ W.φ' y := by
  rw [W.φ'_eq _ (W.H.sys.bq_mem_rad hx hy), W.φ'_eq _ hy, W.H.lie x hx y hy]

theorem φ'_ker {x : QMat d} (hx : x ∈ rad (gen Ω) π) :
    W.φ' x = 0 ↔ x ∈ brSpan (rad (gen Ω) π) := by
  rw [W.φ'_eq x hx]; exact W.H.ker x hx

include X hι hK in
theorem levi_at {p : ℕ} (hp : p.Prime) (hq : ¬ p ∣ q₀) (hc : ¬ p ∣ Cmp.badC q₀ p₀ c)
    (hu : ∀ g, ι g ∈ T.kO p → g ^ p ∈ kO M p) :
    LeviAt M B p ((T.kA p ⊓ T.kO p).comap ι) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := joint_at X ι hι hp hq hc
  refine ⟨h1, h2, ?_⟩
  rw [hK]
  exact ⟨Subgroup.comap_mono inf_le_left, h3, h4, h5, fun g hg => ⟨1, orig_of (oInt M)
    (Expansion.prime_mem_moduli hp hq) (by rw [pow_one]; exact hu g hg.2)⟩⟩

theorem deep' (hd : ∀ g, g ∈ kO M (Cmp.badC q₀ p₀ 16)) {p : ℕ} (hp : p.Prime)
    (hc : p ∣ Cmp.badC q₀ p₀ c) (g : gen Ω) : Orig (p ^ 16) g :=
  orig_of (oInt M) (pow_mem_moduli hp (Calculus.Ad.smallP_spec p (Cmp.mem_of_dvd_badC hp hc)).2 16)
    (deep_orig (c := c) _ (oInt M) hd hp hc g)

include X in
theorem pow' (hd : ∀ g, g ∈ kO M (Cmp.badC q₀ p₀ 16))
    (hu : ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ¬ p ∣ q₀ → ∀ g, ι g ∈ T.kO p →
      g ^ p ∈ kO M p) {p : ℕ} (hp : p.Prime) (hq : ¬ p ∣ q₀) {g : gen Ω}
    (hg : ι g ∈ T.kA p) : Orig (p ^ 16) (g ^ (B.factorial * p ^ 17)) :=
  orig_of (oInt M) (pow_mem_moduli hp hq 16) (orig_pow X ι _ (oInt M) hd hu hp hq hg)

/-- The link. -/
def link (hd : ∀ g, g ∈ kO M (Cmp.badC q₀ p₀ 16))
    (hu : ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ¬ p ∣ q₀ → ∀ g, ι g ∈ T.kO p →
      g ^ p ∈ kO M p) : AffLink (W.model X ι hι hK hle) where
  π := π
  quot := quotLink M W.R W.R_eq π W.H.sys W.ad W.R_D
  φ := W.φ'
  surj := W.φ'_surj
  ker _ hx := W.φ'_ker hx
  lie _ hx _ hy := W.φ'_lie hx hy
  ad g _ hy := W.φ'_ad g hy
  log p _ _ g h1 h2 i := W.τ.P.log_vec (blkV n) i i.succ 0 (fun _ => rfl) W.φ' W.τ.D_V
    (dp_of_deep h1) (dp_of_deep h2)
  deep _ hp hc g := deep' hd hp hc g
  pow := ⟨B.factorial, 17, B.factorial_pos, fun _ hp hq _ hg => pow' X ι hd hu hp hq hg.1⟩
  levi := ⟨B, fun p hp hq hc => have := Fact.mk hp
    ⟨_, levi_at X ι hι hK hp hq hc (hu p (X.big' hp hq hc) hq)⟩⟩

end Dat
end Asm

end

end ModelSetup.AB
