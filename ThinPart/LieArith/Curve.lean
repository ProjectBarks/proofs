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

public import ThinPart.LieArith.PFun
public import ThinPart.LieArith.GTor

@[expose] public section

set_option linter.all false

set_option autoImplicit false
set_option linter.all false

namespace LieArith

open Module Finset Matrix ThinPart

noncomputable section

/-! # One-parameter groups and the existence of strongly regular elements -/

open Shared GapTheory Filter Topology
open OrbitGeom (Pl)

section Gen
variable {D : ℕ} {k : Type} [Field k] [NumberField k] {c : Bracket D k}

/-- An extension of a complex embedding to a splitting field. -/
theorem exists_ext_SF (g : Mat D k) (σ : k →+* ℂ) :
    ∃ τ : SF g →+* ℂ, τ.comp (algebraMap k (SF g)) = σ := by
  let := σ.toAlgebra
  let f : SF g →ₐ[k] ℂ := Polynomial.IsSplittingField.lift (SF g) g.charpoly
    (IsAlgClosed.splits _)
  exact ⟨f, f.comp_algebraMap⟩

/-- `exists_gtor` with the rank read off over `ℂ`. -/
theorem exists_gtorC (hc : IsSemisimple c) (hD : 0 < D) (σ : k →+* ℂ) {g : (Mat D k)ˣ}
    (hg : g ∈ autGroup c) (ht : regTest c (sbrAt hc σ).nr g ≠ 0) :
    ∃ G : GTor hc (SF (g : Mat D k)) g, G.C.S.m = (sbrAt hc σ).nr := by
  let L := SF (g : Mat D k)
  obtain ⟨f, hf⟩ := exists_ext_SF (g : Mat D k) σ
  have hc' := isSemisimple_map (algebraMap k L) hc
  have key : ∀ (f' : k →+* ℂ), f.comp (algebraMap k L) = f' →
      ∀ hc'' : IsSemisimple (c.map (algebraMap k L)), (sbrAt hc'' f).nr = (sbrAt hc f').nr := by
    rintro _ rfl _; rfl
  have hn := key _ hf hc'
  obtain ⟨C, w, -, h2, h3, h4⟩ := exists_splitC (hc := hc') (f := f) hD
    (g := upUf (algebraMap k L) g) (preserves_map _ hg)
    (by rw [hn, coe_upUf, regTest_map hc]; exact (map_ne_zero _).2 ht)
    (fun l hl => by
      rw [coe_upUf, charpoly_map, charpoly_map] at hl
      exact (Polynomial.IsSplittingField.splits L (g : Mat D k).charpoly).mem_range_of_isRoot
        ((g : Mat D k).charpoly_monic.map _).ne_zero hl)
  exact ⟨⟨C, w, h3, (congrArg Units.val h4).symm⟩, h2.trans hn⟩

/-- If the Hankel determinant of `ad` is nonzero somewhere over an extension, it is nonzero
at a rational point. -/
theorem exists_hgram_ad_ne {K : Type} [Field K] (f : k →+* K) {m : ℕ} {y : Vec D K}
    (hy : hgram m (ad (c.map f) y) ≠ 0) : ∃ x : Vec D k, hgram m (ad c x) ≠ 0 := by
  let p : MvPolynomial (Fin D) k := hgram m (ad (c.map MvPolynomial.C) MvPolynomial.X)
  have hp : ∀ {K : Type} [Field K] (f : k →+* K) (y : Vec D K),
      MvPolynomial.eval₂ f y p = hgram m (ad (c.map f) y) := fun f y => by
    change MvPolynomial.eval₂Hom f y (hgram m _) = _
    rw [map_hgram]
    congr 1
    ext l j
    simp [ad, Bracket.map]
  by_contra! h
  have : p = 0 := MvPolynomial.funext fun x => by
    rw [map_zero, ← h x]; exact hp (RingHom.id k) x
  rw [← hp, this, MvPolynomial.eval₂_zero] at hy
  exact hy rfl

end Gen

theorem lproj_one {D : ℕ} {F : Type} [Field F] {c : Bracket D F} (hc : IsSemisimple c) :
    lproj c 1 = 0 := by
  refine LevelTheory.Ad.kil_ext hc fun y => ?_
  rw [LevelTheory.Ad.kil_proj hc, one_mul, ← LevelTheory.Ad.kilL_apply, map_zero, LinearMap.zero_apply]
  conv_lhs => rw [← LevelTheory.Ad.casimir_apply hc y]
  rw [← adL_apply, map_sum, trace_sum]
  refine sum_eq_zero fun i _ => ?_
  rw [adL_apply, ad_br hc, trace_sub, trace_mul_comm, sub_self]

theorem continuous_hgram {D : ℕ} (m : ℕ) : Continuous fun M : Mat D ℂ => hgram m M :=
  Continuous.matrix_det (continuous_matrix fun i j =>
    (continuous_id.pow ((i : ℕ) + j)).matrix_trace)

theorem continuous_adL {D : ℕ} (c : Bracket D ℂ) : Continuous (adL c) :=
  (adL c).continuous_of_finiteDimensional

theorem continuous_lproj {D : ℕ} (c : Bracket D ℂ) : Continuous (lproj c) :=
  (lproj c).continuous_of_finiteDimensional

variable {A : Amb} {P : Arith A}

/-- The one-parameter group through a rational vector. -/
abbrev crv (x : Vec P.D P.k) (t : ℝ) : A.G := curveG A (P.φ x) t

theorem lrep_crv (σ : Pl P.pr) (x : Vec P.D P.k) (t : ℝ) :
    lrep σ (crv x t) = locL σ (NormedSpace.exp (t • ad A.c (P.φ x))) := by
  rw [← ad_smul]; rfl

theorem locL_pow (σ : Pl P.pr) (x : Vec P.D P.k) (n : ℕ) :
    locL σ (ad A.c (P.φ x) ^ n) = adσ σ x ^ n := by
  rw [← P.pr.real_ad, ← map_pow]
  rw [adσ, ← Matrix.map_pow]
  exact (OrbitGeom.blk (multFree P) σ).loc_ρ _

theorem tendsto_crv (σ : Pl P.pr) (x : Vec P.D P.k) :
    Tendsto (fun t : ℝ => (t : ℂ)⁻¹ • (lrep σ (crv x t) - 1)) (𝓝[≠] 0) (𝓝 (adσ σ x)) := by
  have h1 := ((locL σ).continuous_of_finiteDimensional.tendsto _).comp
    (tendsto_mexp_slope (ad A.c (P.φ x)))
  rw [locL_ad] at h1
  refine h1.congr fun t => ?_
  change locL σ (t⁻¹ • (_ - 1)) = _
  rw [map_smul, map_sub, lrep_crv, show locL σ 1 = 1 from map_one (lrep σ),
    ← Complex.ofReal_inv]
  rfl

/-- The exponential of a diagonal matrix. -/
theorem lrep_crv_dg {ι : Type} [Fintype ι] [DecidableEq ι] (σ : Pl P.pr) (B : DBas ι P.D ℂ)
    {x : Vec P.D P.k} {d : ι → ℂ} (hd : adσ σ x = B.dg d) (t : ℝ) :
    lrep σ (crv x t) = B.dg fun a => Complex.exp (t * d a) := by
  rw [lrep_crv]
  have h1 := (hasSum_mexp (t • ad A.c (P.φ x))).map (locL σ).toAddMonoidHom
    (locL σ).continuous_of_finiteDimensional
  let L : (ι → ℂ) →ₗ[ℂ] Mat P.D ℂ :=
    { toFun := B.dg
      map_add' := fun a b => (B.dg_add a b).symm
      map_smul' := fun r a => (B.dg_smul r a).symm }
  have h2 : HasSum (fun n : ℕ => fun a => ((t : ℂ) * d a) ^ n / n.factorial)
      fun a => Complex.exp (t * d a) := Pi.hasSum.2 fun a => by
    rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp _
  have h3 : HasSum (fun n : ℕ => B.dg fun a => ((t : ℂ) * d a) ^ n / n.factorial)
      (B.dg fun a => Complex.exp (t * d a)) :=
    h2.map L.toAddMonoidHom L.continuous_of_finiteDimensional
  have h4 : (⇑(locL σ).toAddMonoidHom ∘ fun k : ℕ => ((k.factorial : ℝ)⁻¹) •
      (t • ad A.c (P.φ x)) ^ k) = fun n : ℕ => B.dg fun a => ((t : ℂ) * d a) ^ n / n.factorial := by
    funext n
    change locL σ (_ • _) = _
    rw [map_smul, _root_.smul_pow, map_smul, locL_pow, hd, B.dg_pow,
      ← Complex.coe_smul, ← Complex.coe_smul, B.dg_smul, B.dg_smul]
    congr 1
    ext a
    simp [mul_pow]; ring
  rw [h4] at h1
  exact h1.unique h3

/-- Exponentials separate finitely many numbers near `0`. -/
theorem eventually_exp_inj {ι : Type} [Finite ι] (a : ι → ℂ) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ i j, Complex.exp (t * a i) = Complex.exp (t * a j) → a i = a j := by
  simp only [eventually_all]
  intro i j
  by_cases hij : a i = a j
  · exact Eventually.of_forall fun _ _ => hij
  have hd : a i - a j ≠ 0 := sub_ne_zero.2 hij
  have hc : Tendsto (fun t : ℝ => ‖(t : ℂ) * (a i - a j)‖) (𝓝[≠] 0) (𝓝 0) := by
    have : Continuous fun t : ℝ => ‖(t : ℂ) * (a i - a j)‖ := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [hc.eventually (gt_mem_nhds one_pos), self_mem_nhdsWithin] with t ht ht0 e
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e
  have e' : (t : ℂ) * (a i - a j) = n * (2 * Real.pi * Complex.I) := by
    linear_combination hn
  rw [e'] at ht
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [Int.cast_zero, zero_mul, mul_eq_zero, Complex.ofReal_eq_zero] at e'
    exact absurd (e'.resolve_left ht0) hd
  · have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
    simp only [norm_mul, Complex.norm_intCast, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_ofNat] at ht
    nlinarith [Real.pi_gt_three]

theorem eventually_proj_of {D : ℕ} {c : Bracket D ℂ} (hc : IsSemisimple c) {m : ℕ}
    {y : Vec D ℂ} (h0 : hgram (m + 1) (ad c y) ≠ 0) {E : ℝ → Mat D ℂ}
    (hE : Tendsto (fun t : ℝ => (t : ℂ)⁻¹ • (E t - 1)) (𝓝[≠] 0) (𝓝 (ad c y))) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), hgram (m + 1) (ad c (lproj c (E t))) ≠ 0 := by
  have hcont : Continuous fun M : Mat D ℂ => hgram (m + 1) (ad c (lproj c M)) :=
    (continuous_hgram (m + 1)).comp ((continuous_adL c).comp (continuous_lproj c))
  have h2 := (hcont.tendsto (ad c y)).comp hE
  rw [LevelTheory.Ad.proj_ad hc] at h2
  filter_upwards [h2.eventually_ne h0] with t ht2
  change hgram (m + 1) (ad c (lproj c ((t : ℂ)⁻¹ • (E t - 1)))) ≠ 0 at ht2
  rw [map_smul, map_sub, lproj_one hc, sub_zero, ad_smul, hgram_smul] at ht2
  exact right_ne_zero_of_mul ht2

/-- The regularity test holds near `1` on the curve through a regular vector. -/
theorem eventually_regTest (σ : Pl P.pr) {S : RSys} {c : Bracket P.D ℂ} (R : RFr S c)
    {x : Vec P.D P.k} {u : Fin S.r → ℂ} (hd : adσ σ x = R.dg (S.evI u))
    (hx : hgram (S.m + 1) (ad P.ck x) ≠ 0) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), regTest (P.ck.map (σ : P.k →+* ℂ)) S.m (lrep σ (crv x t)) ≠ 0 := by
  have hr := R.r_pos P.simple.1
  have hv : ∀ a b, S.cls a = S.cls b → S.evI u a = S.evI u b := fun a b h => by
    rcases a with a | a <;> rcases b with b | b <;> simp_all [RSys.cls, RSys.evI]
  have h0 : hgram (S.m + 1) (ad (P.ck.map (σ : P.k →+* ℂ)) ((σ : P.k →+* ℂ) ∘ x)) ≠ 0 := by
    rw [ad_map, ← map_hgram]; exact (map_ne_zero _).2 hx
  have hsep : ∀ a b, S.evI u a = S.evI u b → S.cls a = S.cls b := by
    rw [ad_map, ← adσ, hd, hgram_dg] at h0
    exact (S.hank_iff hr _ hv).1 h0
  have hE := tendsto_crv σ x
  rw [adσ, ← ad_map] at hE
  filter_upwards [eventually_proj_of (isSemisimple_map _ P.simple.2.1) h0
    (E := fun t => lrep σ (crv x t)) hE, eventually_exp_inj (S.evI u)] with t h1 h2
  refine mul_ne_zero h1 ?_
  rw [lrep_crv_dg σ _ hd, hgram_dg]
  exact (S.hank_iff hr _ fun a b h => by rw [hv a b h]).2 fun a b h => hsep a b (h2 a b h)

/-- A fixed place of `P`. -/
def pl0 (P : Arith A) : Pl P.pr := (nonempty_pl P).some

/-- The number of roots of `P`. -/
def nrP (P : Arith A) : ℕ := (sbrAt P.simple.2.1 (pl0 P : P.k →+* ℂ)).nr

theorem exists_regTest (P : Arith A) :
    ∃ g, regTest (P.ck.map (pl0 P : P.k →+* ℂ)) (nrP P) (lrep (pl0 P) g) ≠ 0 := by
  obtain ⟨S, R, -, hm⟩ := exists_rfr (sbrAt P.simple.2.1 (pl0 P : P.k →+* ℂ))
  have := (R.hgram_gen (R.r_pos P.simple.1)).1
  rw [hm] at this
  obtain ⟨x, hx⟩ := exists_hgram_ad_ne _ this
  obtain ⟨S, R, u, -, hm, e⟩ := exists_rfr_of_hgram
    (B := sbrAt P.simple.2.1 (pl0 P : P.k →+* ℂ)) (x := (pl0 P : P.k →+* ℂ) ∘ x) (by
      change hgram _ (ad (P.ck.map (pl0 P : P.k →+* ℂ)) ((pl0 P : P.k →+* ℂ) ∘ x)) ≠ 0
      rw [ad_map, ← map_hgram]; exact (map_ne_zero _).2 hx)
  have hd : adσ (pl0 P) x = R.dg (S.evI u) := by rw [← R.ad_cart, ← e, adσ, ← ad_map]
  rw [← hm] at hx
  obtain ⟨t, ht⟩ := (eventually_regTest (pl0 P) R hd hx).exists
  rw [hm] at ht
  exact ⟨_, ht⟩

/-- The unit attached to an element of the lattice. -/
abbrev ratU (r : Rat P) (γ : P.Γ) : (Mat P.D P.k)ˣ := r.σ.toHomUnits γ

/-- The torus of an element of the lattice. -/
abbrev TorOf (r : Rat P) (γ : P.Γ) : Type := GTor P.simple.2.1 (SF (r.σ γ)) (r.σ γ)

theorem regTest_rat (r : Rat P) (γ : P.Γ) (h : regTest P.ck (nrP P) (r.σ γ) ≠ 0) :
    ∃ G : TorOf r γ, G.S.m = nrP P :=
  exists_gtorC (g := ratU r γ) _ P.simple.1 _ (r.aut γ) h

theorem regTest_lrep (r : Rat P) (γ : P.Γ) (m : ℕ) :
    regTest (P.ck.map (pl0 P : P.k →+* ℂ)) m (lrep (pl0 P) γ) =
      (pl0 P : P.k →+* ℂ) (regTest P.ck m (r.σ γ)) := by
  rw [lrep, locRep_rat, regTest_map P.simple.2.1]

/-- A short strongly regular element. -/
theorem exists_short_reg (r : Rat P) {q : ℕ} (hq : regDeg A.n ≤ q) {R : ℝ} (hR : 0 ≤ R)
    {x : A.G} (hx : x ∈ r.goodR q R) :
    ∃ γ : P.Γ, A.disp γ x ≤ lenR A q * R ∧ Nonempty (TorOf r γ) := by
  have hm : regDeg (nrP P) ≤ q := by
    have : nrP P ≤ A.n := (Nat.sub_le _ _).trans (dim_le_n P)
    refine le_trans ?_ hq
    unfold regDeg; gcongr
  obtain ⟨γ, h1, h2⟩ := exists_of_pf r hR hx (pf.mono hm (pf_regTest (pfm_lrep _) _ _))
    (exists_regTest P)
  rw [regTest_lrep] at h2
  obtain ⟨G, -⟩ := regTest_rat r γ ((map_ne_zero _).1 h2)
  exact ⟨γ, h1, ⟨G⟩⟩

end

end LieArith
