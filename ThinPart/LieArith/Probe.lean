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

public import ThinPart.LieArith.Curve
public import ThinPart.LieArith.Aniso

@[expose] public section

set_option linter.all false

set_option autoImplicit false
set_option linter.all false

namespace LieArith

open Module Finset Matrix ThinPart

noncomputable section

/-! # A short element with anisotropic centralizer -/

open Shared GapTheory Filter Topology
open OrbitGeom (Pl plSet mem_plSet)

attribute [local instance] Classical.propDecidable

variable {A : Amb} {P : Arith A}

theorem isIntegral_rat (r : Rat P) (γ : P.Γ) : IsIntegral ℤ (r.σ γ) :=
  isIntegral_trans _ (isIntegral_of_preserves r.isLattice.1 r.isLattice.2 (r.stable γ))

/-- At compact places, torus points have modulus one. -/
theorem norm_eq_one_of_notMem {r : Rat P} {γ : P.Γ} (G : TorOf r γ) {τ : SF (r.σ γ) →+* ℂ}
    (hτ : τ.comp (algebraMap P.k _) ∉ plSet P.pr) {w : Fin G.S.r → (SF (r.σ γ))ˣ}
    (hw : G.Rat' w) (i : Fin G.S.m) : ‖τ ((mono w (G.S.A i) : _ˣ) : SF (r.σ γ))‖ = 1 := by
  obtain ⟨Q⟩ := OrbitGeom.nonempty_compl P.simple P.proj
  have h0 := not_not.1 (mt mem_plSet.2 hτ)
  have h1 := Q.one (τ.comp (algebraMap P.k _))
  obtain ⟨b, hb⟩ := OrbitGeom.exists_unitary_of_compact Q.pr Q.cpt Q.free'
    ⟨τ.comp (algebraMap P.k _), by
      change OrbitGeom.mult (OrbitGeom.realC Q.pr) (OrbitGeom.idx0 P.pr) _ ≠ 0
      change OrbitGeom.mult (OrbitGeom.realC P.pr) (OrbitGeom.idx0 P.pr) _ = 0 at h0
      omega⟩
  exact G.norm_eq_one_of_unitary hb hw i

variable (P) in
/-- The power sums of the tensor power of the adjoint representation over `ℚ`. -/
def pseq (g : A.G) (j : ℕ) : ℂ := ∏ σ : Pl P.pr, ((lrep σ g) ^ j).trace ^ (2 * P.D)

variable (P) in
/-- The regularity test on `G`. -/
def rtest (g : A.G) : ℂ := regTest (P.ck.map (pl0 P : P.k →+* ℂ)) (nrP P) (lrep (pl0 P) g)

variable (P) in
/-- The combined test. -/
def atest (h : ℕ) (g : A.G) : ℂ := rtest P g * hank h (dseq (pseq P g))

/-- A bound for the number of nodes. -/
def nmax (D s : ℕ) : ℕ := D ^ (s * (2 * D))

/-- The degree of the combined test. -/
def adeg (D s h : ℕ) : ℕ := regDeg D + h * (s * (2 * D * ((2 * h + 1) * 1)))

theorem adeg_mono {D D' s s' h h' : ℕ} (h1 : D ≤ D') (h2 : s ≤ s') (h3 : h ≤ h') :
    adeg D s h ≤ adeg D' s' h' := by
  unfold adeg regDeg; gcongr

theorem pf_atest (h : ℕ) : (atest P h) ∈ pf A (adeg P.D (Fintype.card (Pl P.pr)) h) := by
  have hp : ∀ j ≤ 2 * h + 1, (fun g => pseq P g j) ∈
      pf A (Fintype.card (Pl P.pr) * (2 * P.D * ((2 * h + 1) * 1))) := fun j hj => by
    have := pf.prod (univ : Finset (Pl P.pr)) fun σ _ =>
      pf.pow (pf.mono (Nat.mul_le_mul_right 1 hj) ((pfm_lrep σ).pow j).trace) (2 * P.D)
    rwa [card_univ] at this
  have hD : regDeg (nrP P) ≤ regDeg P.D := by
    have : nrP P ≤ P.D := Nat.sub_le _ _
    unfold regDeg; gcongr
  exact pf.mul (pf.mono hD (pf_regTest (pfm_lrep _) _ _))
    (pf.hank (s := fun g => dseq (pseq P g)) fun n hn => pf.sub (hp _ (by omega)) (hp _ (by omega)))


variable (P) in
/-- The largest size of a nonvanishing Hankel determinant. -/
def hmax : ℕ := Nat.findGreatest (fun h => ∃ g, atest P h g ≠ 0)
  (nmax P.D (Fintype.card (Pl P.pr)))


theorem exists_atest : ∃ g, atest P (hmax P) g ≠ 0 := by
  obtain ⟨g, hg⟩ := exists_regTest P
  exact Nat.findGreatest_spec (P := fun h => ∃ g, atest P h g ≠ 0) (Nat.zero_le _)
    ⟨g, mul_ne_zero hg (by simp [hank])⟩


theorem le_hmax {h : ℕ} (hh : h ≤ nmax P.D (Fintype.card (Pl P.pr))) {g : A.G}
    (hg : atest P h g ≠ 0) : h ≤ hmax P :=
  Nat.le_findGreatest (P := fun h => ∃ g, atest P h g ≠ 0) hh ⟨g, hg⟩

theorem card_tup_le {S : RSys} {F : Type} [Field F] {c : Bracket P.D F} (R : RFr S c) :
    Fintype.card (Pl P.pr × Fin (2 * P.D) → S.Ix) ≤ nmax P.D (Fintype.card (Pl P.pr)) := by
  rw [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, R.card_eq,
    Fintype.card_prod, Fintype.card_fin, nmax]

/-- An element passing the combined test has anisotropic centralizer. -/
theorem aniso_of_atest {r : Rat P} {γ : P.Γ} (G : TorOf r γ) (hm : G.S.m = nrP P)
    (ht : atest P (hmax P) γ ≠ 0) : G.Aniso := by
  by_cases hall : ∀ σ : P.k →+* ℂ, σ ∈ plSet P.pr
  swap
  · push Not at hall
    obtain ⟨σ, hσ⟩ := hall
    obtain ⟨τ, hτ⟩ := exists_ext_SF (r.σ γ) σ
    exact G.aniso_of_norm fun w hw i => norm_eq_one_of_notMem G (hτ ▸ hσ) hw i
  by_contra hA
  choose τ hτ using fun σ : Pl P.pr => exists_ext_SF (r.σ γ) σ
  let e : Pl P.pr ≃ (P.k →+* ℂ) := Equiv.subtypeUnivEquiv fun σ => mem_plSet.1 (hall σ)
  have hr := G.R.r_pos P.simple.1
  have hcard := G.R.card_eq
  have hseq : pseq P γ = fun j => ∑ f, G.nu τ (2 * P.D) f ^ j := funext fun j => by
    simp only [GTor.nu]
    rw [← prod_pow_sum (fun σ a => τ σ (G.lamI a))]
    refine prod_congr rfl fun σ _ => ?_
    rw [lrep, locRep_rat, ← Matrix.map_pow, OrbitGeom.trace_map', ← hτ σ, RingHom.comp_apply,
      G.trace_powI]
    simp
  have h1 := (mul_ne_zero_iff.1 ht).2
  rw [hseq] at h1
  obtain ⟨y, hy, hmore⟩ := G.exists_more_nodes (τ := τ) (M := 2 * P.D) (isIntegral_rat r γ) hr
    (by omega) e hτ hA
  let d : Pl P.pr → G.S.Ix → ℂ := fun σ a => wform (G.bas (τ σ)) (G.S.wt a) ((σ : P.k →+* ℂ) ∘ y)
  have hd : ∀ σ, adσ σ (G.Q *ᵥ y) = (G.bas (τ σ)).dg (d σ) := fun σ => G.ad_Q (hτ σ) y
  have hcls : ∀ σ a b, G.S.cls a = G.S.cls b → d σ a = d σ b := fun σ a b h => by
    simp only [d, G.S.wt_eq_of_cls h]
  have hx : hgram (G.S.m + 1) (ad P.ck (G.Q *ᵥ y)) ≠ 0 := fun h0 => by
    have := (G.S.hank_iff hr _ (hcls (pl0 P))).2 (hy (pl0 P))
    rw [← hgram_dg (G.bas (τ (pl0 P))), ← hd, adσ, ← map_hgram, h0, map_zero] at this
    exact this rfl
  have hev : (G.R.map (τ (pl0 P))).dg (G.S.evI fun j =>
      (G.bas (τ (pl0 P))).co (.inl j) ((pl0 P : P.k →+* ℂ) ∘ y)) = adσ (pl0 P) (G.Q *ᵥ y) := by
    rw [hd]; congr 1; ext a; rw [RSys.evI_eq']; exact (wform_apply _ _ _).symm
  let Λ : (Pl P.pr × Fin (2 * P.D) → G.S.Ix) → ℂ := fun f => G.Lam τ (2 * P.D) f y
  obtain ⟨t, ht1, ht2⟩ := ((eventually_regTest (pl0 P) _ hev.symm hx).and
    (eventually_exp_inj fun o : Option _ => o.elim 0 Λ)).exists
  let v := fun f => Complex.exp (t * Λ f)
  have hlt := hmore v (fun f f' h => ht2 (some f) (some f') h)
    fun f h => ht2 (some f) none (by simpa [v] using h)
  have hseq' : pseq P (crv (G.Q *ᵥ y) t) = fun j => ∑ f, v f ^ j := funext fun j => by
    have : ∀ f, v f = ∏ p : Pl P.pr × Fin (2 * P.D), Complex.exp (t * d p.1 (f p)) := fun f => by
      simp only [v, Λ, G.Lam_apply, hτ, mul_sum, Complex.exp_sum, Fintype.prod_prod_type, d]
    simp only [this]
    rw [← prod_pow_sum (fun σ a => Complex.exp (t * d σ a))]
    simp [pseq, lrep_crv_dg _ _ (hd _), DBas.dg_pow, DBas.trace_dg]
  refine (not_le.2 ((le_card_nodes h1).trans_lt hlt))
    (le_hmax ((card_nodes_le v).trans (card_tup_le G.R)) (g := crv (G.Q *ᵥ y) t) ?_)
  rw [atest, rtest, hseq', ← hm]
  exact mul_ne_zero ht1 (hank_nodes v)

end

end LieArith
