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

public import ThinPart.LevelTheory.TorWall
public import ThinPart.LevelTheory.RegHt
public import ThinPart.LevelTheory.LapPow
public import ThinPart.Shared.Level

@[expose] public section

set_option linter.all false

/-!
# Short families whose `e`-th powers are regular and span

A probe whose tuples `u : Fin (n + 1) → Γ` have `e`-th powers with nonzero `lapDet` and whose
first member has an `e`-th power passing the regularity test. The part on one-parameter
groups is copied from `ThinPart.LieArith.Curve`.
-/

set_option autoImplicit false
set_option linter.all false

namespace LevelTheory.Loc

open Module Finset Matrix ThinPart Filter Topology Shared GapTheory
open LieArith (hgram hank map_hgram hgram_smul hgram_dg regTest regTest_map lproj SBr RSys RFr
  DBas autGroup sbrAt adL adL_apply ad_br ad_smul ad_map isSemisimple_map exists_rfr
  exists_rfr_of_hgram)
open OrbitGeom (Pl)

noncomputable section

/-- The number of roots is invariant under extension of scalars. -/
theorem nr_sbrAt {D : ℕ} {F K : Type} [Field F] [CharZero F] [Field K] [CharZero K]
    [IsAlgClosed K] {c : Bracket D F} (hc : IsSemisimple c) (f : F →+* K) {m : ℕ}
    (hD : 0 < D) (hm : NoMoreP c m) {x : Vec D F} (hx : hgram (m + 1) (ad c x) ≠ 0) :
    (sbrAt hc f).nr = m :=
  nr_eq (sbrAt hc f) hD (hm.map f).noMore (x := f ∘ x) (by
    change hgram _ (ad (c.map f) (f ∘ x)) ≠ 0
    rw [ad_map, ← map_hgram]; exact (map_ne_zero _).2 hx)

section Gen
variable {D : ℕ} {k : Type} [Field k] [NumberField k] {c : Bracket D k}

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
  refine Ad.kil_ext hc fun y => ?_
  rw [Ad.kil_proj hc, one_mul, ← Ad.kilL_apply, map_zero, LinearMap.zero_apply]
  conv_lhs => rw [← Ad.casimir_apply hc y]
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

/-- The block representation at an embedding. -/
abbrev lrep (σ : Pl P.pr) : A.G →* Mat P.D ℂ := OrbitGeom.locRep (multFree P) σ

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
  rw [Ad.proj_ad hc] at h2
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

theorem exists_crv (P : Arith A) : ∃ x : Vec P.D P.k, ∀ᶠ t in 𝓝[≠] (0 : ℝ),
    regTest (P.ck.map (pl0 P : P.k →+* ℂ)) (nrP P) (lrep (pl0 P) (crv x t)) ≠ 0 := by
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
  have ht := eventually_regTest (pl0 P) R hd hx
  exact ⟨x, (congrArg (fun m => ∀ᶠ t in 𝓝[≠] (0 : ℝ),
    regTest (P.ck.map (pl0 P : P.k →+* ℂ)) m (lrep (pl0 P) (crv x t)) ≠ 0) hm).mp ht⟩

/-! ### The number of roots -/

theorem nrP_le (P : Arith A) : nrP P ≤ P.D := Nat.sub_le _ _

theorem noMoreP_nrP (P : Arith A) : NoMoreP P.ck (nrP P) :=
  NoMoreP.of_map (pl0 P : P.k →+* ℂ) (RingHom.injective _)
    (noMore_nr (sbrAt P.simple.2.1 (pl0 P : P.k →+* ℂ))).poly

theorem nr_eq_nrP {g : Mat P.D P.k} (h : regTest P.ck (nrP P) g ≠ 0) (σ : P.k →+* ℂ) :
    (sbrAt P.simple.2.1 σ).nr = nrP P :=
  nr_sbrAt _ σ P.simple.1 (noMoreP_nrP P) (mul_ne_zero_iff.1 h).1

theorem regTest_lrep (r : Rat P) (γ : P.Γ) (m : ℕ) :
    regTest (P.ck.map (pl0 P : P.k →+* ℂ)) m (lrep (pl0 P) γ) =
      (pl0 P : P.k →+* ℂ) (regTest P.ck m (r.σ γ)) := by
  rw [lrep, locRep_rat, regTest_map P.simple.2.1]

/-! ### Degree -/

section Deg
variable {F G : Type} [Field F] [Group G] {D : ℕ} (ρ : G →* Mat D F) {q : ℕ}
  {M : G → Mat D F}

theorem polyFun_mpow (h : M ∈ polyFun F ρ q (Mat D F)) (n : ℕ) :
    (fun g => M g ^ n) ∈ polyFun F ρ (n * q) (Mat D F) := by
  induction n with
  | zero => simpa using polyFun_const (ρ := ρ) (F := F) (q := 0) (1 : Mat D F)
  | succ n ih =>
    rw [Nat.succ_mul]
    exact polyFun_congr (polyFun_mulB ih h) fun g => (pow_succ _ _).symm

theorem polyFun_hgram (h : M ∈ polyFun F ρ q (Mat D F)) (m : ℕ) :
    (fun g => hgram m (M g)) ∈ polyFun F ρ (m * (2 * m * q)) F := by
  have := polyFun_det (F := F) (ρ := ρ) (q := 2 * m * q)
    (M := fun g => Matrix.of fun i j : Fin m => (M g ^ ((i : ℕ) + j)).trace) fun i j =>
      polyFun_mono (Nat.mul_le_mul_right _ (by have := i.2; have := j.2; omega))
        (polyFun_map (polyFun_mpow ρ h _) (traceLinearMap (Fin D) F F))
  rwa [Fintype.card_fin] at this

/-- The degree of the regularity test of `e`-th powers. -/
def regDegP (m e : ℕ) : ℕ := (m + 1) * (2 * (m + 1) * e) + (m + 1) * (2 * (m + 1) * e)

theorem polyFun_regTest (c : Bracket D F) (m e : ℕ) :
    (fun g => regTest c m (ρ (g ^ e))) ∈ polyFun F ρ (regDegP m e) F :=
  polyFun_mul (polyFun_hgram ρ (polyFun_map (polyFun_pow_pos ρ e) (adL c ∘ₗ lproj c)) _)
    (polyFun_hgram ρ (polyFun_pow_pos ρ e) _)

theorem lapDet_cons {n : ℕ} (g : G) (t : Fin n → G) :
    lapDet ρ (Fin.cons g t) = (lap1Mat ρ g + lapMat ρ t).det := by
  rw [lapDet, lapMat, lapMat, Fin.sum_univ_succ, add_assoc]; rfl

end Deg

/-! ### The joint witness -/

theorem crv_pow (x : Vec P.D P.k) (t : ℝ) (e : ℕ) : crv x t ^ e = crv x (e * t) :=
  rep_coords_injective (by
    rw [map_pow]
    change (coords A).cj (NormedSpace.exp (ad A.c (t • P.φ x))) ^ e =
      (coords A).cj (NormedSpace.exp (ad A.c ((e * t) • P.φ x)))
    rw [← map_pow, ← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, ad_smul, ad_smul, smul_smul])

theorem lrep_crv_inv (σ : Pl P.pr) (x : Vec P.D P.k) (t : ℝ) :
    lrep σ (crv x t)⁻¹ = lrep σ (crv x (-t)) := by
  refine (left_inv_eq_right_inv (a := lrep σ (crv x t)) ?_ ?_)
  · rw [← map_mul, inv_mul_cancel, map_one]
  · rw [← map_mul, show crv x t * crv x (-t) = 1 from rep_coords_injective ?_, map_one]
    rw [map_mul, map_one]
    change (coords A).cj (NormedSpace.exp (ad A.c (t • P.φ x))) *
      (coords A).cj (NormedSpace.exp (ad A.c ((-t) • P.φ x))) = 1
    rw [← map_mul, ad_smul, ad_smul, neg_smul, ← Matrix.exp_add_of_commute _ _
      (Commute.neg_right (Commute.refl (t • ad A.c (P.φ x)))), add_neg_cancel,
      NormedSpace.exp_zero, map_one]

theorem continuous_lrep_crv (σ : Pl P.pr) (x : Vec P.D P.k) :
    Continuous fun t : ℝ => lrep σ (crv x t) := by
  simp only [lrep_crv]
  refine (locL σ).continuous_of_finiteDimensional.comp ?_
  open scoped Matrix.Norms.Operator in
  exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)

theorem lrep_crv_zero (σ : Pl P.pr) (x : Vec P.D P.k) : lrep σ (crv x 0) = 1 := by
  rw [lrep_crv, zero_smul, NormedSpace.exp_zero]; exact map_one (lrep σ)

theorem eventually_lapDet (σ : Pl P.pr) (x : Vec P.D P.k) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), lapDet (lrep σ) (Fin.cons (crv x t) (cartanTuple A)) ≠ 0 := by
  simp only [lapDet_cons, lap1Mat, lrep_crv_inv]
  have h1 := continuous_lrep_crv σ x
  have h2 : Continuous fun t : ℝ => lrep σ (crv x (-t)) := h1.comp continuous_neg
  have hs : ∀ {f g : ℝ → Mat P.D ℂ}, Continuous f → Continuous g →
      Continuous fun t => sand (f t) (g t) := fun hf hg =>
    continuous_matrix fun a b => (hf.matrix_elem _ _).mul (hg.matrix_elem _ _)
  have hc : Continuous fun t : ℝ => ((sand (lrep σ (crv x t)) (lrep σ (crv x (-t))) - 1) +
      (sand (lrep σ (crv x (-t))) (lrep σ (crv x t)) - 1) +
      lapMat (lrep σ) (cartanTuple A)).det :=
    ((((hs h1 h2).sub continuous_const).add ((hs h2 h1).sub continuous_const)).add
      continuous_const).matrix_det
  refine (hc.tendsto 0 |>.eventually_ne ?_).filter_mono nhdsWithin_le_nhds
  have : sand (1 : Mat P.D ℂ) 1 = 1 := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [sand, of_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases h : a = c <;> by_cases h' : b = d <;> simp [h, h', eq_comm (a := d)]
  simpa [lrep_crv_zero, this, lapDet] using lapDet_cartanTuple σ

/-- The test passed by a tuple. -/
def witTest {F G : Type} [Field F] [Group G] {D n : ℕ} (ρ : G →* Mat D F) (c : Bracket D F)
    (m e : ℕ) (u : Fin (n + 1) → G) : F :=
  lapDet ρ (fun i => u i ^ e) * regTest c m (ρ (u 0 ^ e))

/-- The degree of `witTest`. -/
def witDeg (n e : ℕ) : ℕ := lapDegPow n e + regDegP n e

theorem polyFun_witTest {F G : Type} [Field F] [Group G] {D n N : ℕ} (ρ : G →* Mat D F)
    (c : Bracket D F) {m : ℕ} (e : ℕ) (hD : D ≤ N) (hm : m ≤ N) (v : Fin (n + 1) → G)
    (i : Fin (n + 1)) :
    (fun g => witTest ρ c m e (Function.update v i g)) ∈ polyFun F ρ (witDeg N e) F := by
  have h1 : lapDegPow D e ≤ lapDegPow N e := by unfold lapDegPow; gcongr
  have h2 : regDegP m e ≤ regDegP N e := by unfold regDegP; gcongr
  refine polyFun_mul (polyFun_mono h1 (polyFun_lapDet_pow ρ e v i)) ?_
  by_cases hi : i = 0
  · subst hi
    simpa using polyFun_mono h2 (polyFun_regTest ρ c m e)
  · simpa [Function.update_of_ne (Ne.symm hi)] using
      polyFun_const (F := F) (ρ := ρ) (q := regDegP N e) (regTest c m (ρ (v 0 ^ e)))

theorem exists_witTest (r : Rat P) {e : ℕ} (he : 0 < e) :
    ∃ u : Fin (A.n + 1) → P.Γ, witTest r.σ P.ck (nrP P) e u ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_crv P
  choose g hg using exists_root_cartanTuple (A := A) he
  have he' : (e : ℝ) ≠ 0 := by exact_mod_cast he.ne'
  have hsc : Tendsto (fun t : ℝ => e * t) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Continuous fun t : ℝ => e * t := continuous_const.mul continuous_id
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun t ht => mul_ne_zero he' ht
  obtain ⟨t, h1, h2⟩ := (hsc.eventually (hx.and (eventually_lapDet (pl0 P) x))).exists
  have hpow := crv_pow x t e
  refine exists_tuple_rat r (pl0 P) (f := witTest (lrep (pl0 P))
    (P.ck.map (pl0 P : P.k →+* ℂ)) (nrP P) e)
    (polyFun_witTest _ _ e le_rfl (nrP_le P)) (fun u => ?_) ⟨Fin.cons (crv x t) g, ?_⟩
  · rw [witTest, witTest, map_mul, ← Subgroup.coe_pow, regTest_lrep,
      ← lapDet_map r.σ (pl0 P : P.k →+* ℂ) ((lrep (pl0 P)).comp P.Γ.subtype) (locRep_rat r),
      lapDet_comp]; rfl
  · have : (fun i => (Fin.cons (crv x t) g : Fin (A.n + 1) → A.G) i ^ e) =
        Fin.cons (crv x (e * t)) (cartanTuple A) := funext fun i =>
      Fin.cases (by simpa using hpow) (fun j => by simpa using hg j) i
    rw [witTest, this, Fin.cons_zero, hpow]
    exact mul_ne_zero h2 h1

/-- **The probe.** -/
def witProbe (A : Amb) {e : ℕ} (he : 0 < e) : ProbeR A fun _ => True where
  q := witDeg A.n e
  M := A.n + 1
  len := goodLen A (witDeg A.n e)
  len_nonneg := Nat.cast_nonneg _
  ok {P} r u := witTest r.σ P.ck (nrP P) e u ≠ 0
  avail {P} r _ R x hR hx := by
    obtain ⟨u, hu, h⟩ := exists_tuple_of_good r hR (r.goodR_subset _ _ hx)
      (polyFun_witTest r.σ P.ck e (dim_le_n P) ((nrP_le P).trans (dim_le_n P)))
      (exists_witTest r he)
    exact ⟨u, h, fun i => (hu i).trans (mul_le_mul_of_nonneg_left
      (by linarith [P.one_le_deg]) (Nat.cast_nonneg _))⟩

end

end LevelTheory.Loc
