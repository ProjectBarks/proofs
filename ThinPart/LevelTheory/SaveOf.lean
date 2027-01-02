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

public import ThinPart.LevelTheory.CoreLvl
public import ThinPart.LevelTheory.LapPow

@[expose] public section

set_option linter.all false

/-!
# `SaveC` from a saving on the top layers

Given `CoreC` and a probe `U` whose tuples `u` have `e`-th powers with nonzero `lapDet` and
satisfy the top-layer bound at all good primes of every core outside a set of controlled
cost, `SaveC` follows.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.openClassical false

namespace LevelTheory

open Matrix Finset Real NumberField Place ThinPart Shared
open OrbitGeom (EFam RichFam famSet displ OrbLe SepLe exists_richFam richLen trProf)
open scoped Classical

noncomputable section

variable {A : Amb} {P : Arith A}

/-! ### Height of `lapDet` -/

theorem displ_inv (g x : A.G) : displ g⁻¹ x = displ g x := by
  unfold displ
  rw [show x⁻¹ * (g⁻¹ * x) = (x⁻¹ * (g * x))⁻¹ by group, (OrbitGeom.opLen A.c).len_inv]

theorem displ_pow_le {g x : A.G} {R : ℝ} (h : displ g x ≤ R) (e : ℕ) :
    displ (g ^ e) x ≤ e * R := by
  induction e with
  | zero => simp [displ, (OrbitGeom.opLen A.c).len_one]
  | succ e ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (OrbitGeom.displ_mul_le _ _ _).trans (add_le_add ih h)

theorem displ_lapWords_le {ι : Type} [Fintype ι] {b : Fin P.D × Fin P.D → P.Γ} {t : ι → P.Γ}
    {x : A.G} {R : ℝ} (hR : 0 ≤ R) (hb : ∀ i, displ (b i : A.G) x ≤ R)
    (ht : ∀ i, displ (t i : A.G) x ≤ R) (e : ℕ) {w : P.Γ}
    (hw : w ∈ lapWords b fun i => t i ^ e) : displ (w : A.G) x ≤ (2 + 2 * e) * R := by
  have he : (0 : ℝ) ≤ e * R := by positivity
  have hp : ∀ i, displ ((t i : A.G) ^ e) x ≤ e * R := fun i => displ_pow_le (ht i) e
  have hi : ∀ i, displ ((t i : A.G) ^ e)⁻¹ x ≤ e * R := fun i => (displ_inv _ _).trans_le (hp i)
  have m : ∀ {g h : A.G} {S T : ℝ}, displ g x ≤ S → displ h x ≤ T → displ (g * h) x ≤ S + T :=
    fun hg hh => (OrbitGeom.displ_mul_le _ _ x).trans (add_le_add hg hh)
  rcases hw with ⟨i, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, j, l, rfl | rfl⟩
  · linarith [hb i]
  · exact (m (hb i) (hb j)).trans (by linarith)
  · exact (m (hb i) (m (m (hp l) (hb j)) (hi l))).trans (by linarith)
  · exact (m (hb i) (m (m (hi l) (hb j)) (hp l))).trans (by linarith)

/-- The constant in the height bound. -/
def htC (n m e : ℕ) : ℝ := lapConst n m + (n * n * 2 : ℕ) * (n * (2 + 2 * e))

theorem htC_nonneg (n m e : ℕ) : 0 ≤ htC n m e := by unfold htC lapConst; positivity

theorem logN_lapDet_rat_le (r : Rat P) {ι : Type} [Fintype ι] {b : Fin P.D × Fin P.D → P.Γ}
    {t : ι → P.Γ} (e : ℕ) {x : A.G} {R : ℝ} (hR : 0 ≤ R) (hb : ∀ i, displ (b i : A.G) x ≤ R)
    (ht : ∀ i, displ (t i : A.G) x ≤ R) (hd : OrbitGeom.disc (fun i => r.σ (b i)) ≠ 0)
    {a : 𝓞 P.k} (ha : a ≠ 0) (hat : (a : P.k) = lapDet r.σ fun i => t i ^ e) :
    logN a ≤ htC A.n (Fintype.card ι) e * (R + P.deg) := by
  obtain ⟨Q⟩ := OrbitGeom.nonempty_compl P.simple P.proj
  have hR' : 0 ≤ (2 + 2 * e) * R := by positivity
  refine (logN_lapDet_le r.σ b _ ha hat hd (fun i j => r.integral _) _ (OrbitGeom.trProf_nonneg _ hR')
    fun σ w hw => OrbitGeom.tr_le_of Q r (displ_lapWords_le hR hb ht e hw) σ).trans ?_
  have hD : ((P.D * P.D : ℕ) : ℝ) ≤ (A.n * A.n : ℕ) :=
    Nat.cast_le.2 (Nat.mul_le_mul (GapTheory.dim_le_n P) (GapTheory.dim_le_n P))
  have h1 : lapConst P.D (Fintype.card ι) ≤ lapConst A.n (Fintype.card ι) := by
    have := GapTheory.dim_le_n P
    unfold lapConst; gcongr
  have h2 := OrbitGeom.sum_trProf_le (GapTheory.multFree P) hR'
  have h3 : 0 ≤ ∑ σ, trProf P.pr ((2 + 2 * e) * R) σ :=
    sum_nonneg fun σ _ => OrbitGeom.trProf_nonneg _ hR' σ
  have hdeg := P.one_le_deg
  have hn : (0 : ℝ) ≤ A.n := Nat.cast_nonneg _
  have hc : 0 ≤ lapConst A.n (Fintype.card ι) := by unfold lapConst; positivity
  have h4 : ∑ σ, trProf P.pr ((2 + 2 * e) * R) σ ≤ A.n * (2 + 2 * e) * (R + P.deg) := by
    refine h2.trans ?_
    change _ * P.deg + _ ≤ _
    nlinarith [mul_nonneg (mul_nonneg hn (Nat.cast_nonneg (α := ℝ) e)) (zero_le_one.trans hdeg),
      mul_nonneg hn (zero_le_one.trans hdeg)]
  have h5 : ((P.D * P.D * 2 : ℕ) : ℝ) ≤ (A.n * A.n * 2 : ℕ) := by push_cast at *; linarith
  have h6 := mul_le_mul h5 h4 h3 (Nat.cast_nonneg _)
  have h7 : (Module.finrank ℚ P.k : ℝ) * lapConst P.D (Fintype.card ι) ≤
      lapConst A.n (Fintype.card ι) * (R + P.deg) := by
    change P.deg * _ ≤ _
    nlinarith
  unfold htC; linarith
/-! ### Families carrying two tuples -/

/-- The first tuple carried by a family. -/
def fstT {M N : ℕ} {X : Type} (t : EFam P.D (M + N) X) : Fin M → X :=
  fun i => t (.inr (.inr (Fin.castAdd N i)))

/-- The second tuple carried by a family. -/
def sndT {M N : ℕ} {X : Type} (t : EFam P.D (M + N) X) : Fin N → X :=
  fun i => t (.inr (.inr (Fin.natAdd M i)))

/-- A family carrying two tuples. -/
def withT {M N : ℕ} {X : Type} (t : EFam P.D 0 X) (s : Fin M → X) (u : Fin N → X) :
    EFam P.D (M + N) X := Sum.elim (fun i => t (.inl i))
      (Sum.elim (fun i => t (.inr (.inl i))) (Fin.append s u))

theorem richFam_withT {M N : ℕ} (r : Rat P) {t : EFam P.D 0 P.Γ} (h : RichFam P.ck r.σ t)
    (s : Fin M → P.Γ) (u : Fin N → P.Γ) : RichFam P.ck r.σ (withT t s u) := by
  refine ⟨h.1, eq_top_iff.2 (h.2.1 ▸ Submodule.span_mono (Set.image_mono ?_)), fun z =>
    Submodule.span_mono (Set.image_mono ?_) (h.2.2 z)⟩ <;>
  · rintro _ ⟨i | i | i, rfl⟩
    exacts [⟨.inl i, rfl⟩, ⟨.inr (.inl i), rfl⟩, i.elim0]

theorem mem_famSet_withT {M N : ℕ} {t : EFam P.D 0 P.Γ} {s : Fin M → P.Γ} {u : Fin N → P.Γ}
    {x : A.G} {R : ℝ} (ht : x ∈ famSet t R) (hs : x ∈ famSet s R) (hu : x ∈ famSet u R) :
    x ∈ famSet (withT t s u) R := by
  rintro (i | i | i)
  exacts [ht (.inl i), ht (.inr (.inl i)),
    Fin.addCases (fun i => by simpa [withT] using hs i) (fun i => by simpa [withT] using hu i) i]

/-! ### The reduction -/

/-- The input on the top layers for cores of exponent `e`. -/
def TopC (A : Amb) (e : ℕ) : Prop :=
  ∃ (U : ProbeR A fun _ => True) (par : TopPar) (K B : ℝ), 0 ≤ K ∧ 0 ≤ B ∧
    ∀ (P : Arith A) (r : Rat P) (u : Fin U.M → P.Γ), U.ok r u →
      lapDet r.σ (fun i => u i ^ e) ≠ 0 ∧
      ∀ R : ℝ, 0 ≤ R → ∀ x ∈ famSet u R, r.Seen R x → ∀ (E : ℝ) (C : Core r e E),
        ∃ good : Plc P.k → Prop,
          ∑ v ∈ C.S.filter (fun v => v ∉ C.bad ∧ ¬ good v), logq v ≤
            K * (R + P.deg) + B * log P.dsc ∧
          (CoreX.sys C).Top (fun i => CoreX.lift C (u i)) par fun v => v ∉ C.bad ∧ good v

/-- The reduction of `OrbitGeom.OrbLe.of_subgroup`, with the subgroup chosen for one
representative of the orbit. -/
theorem orbLe_of_each {r : Rat P} {N e : ℕ} {W : EFam P.D N P.Γ → Prop} {R I m : ℝ}
    (hI0 : 0 ≤ I) (hm0 : 0 ≤ m)
    (h : ∀ t, W t → RichFam P.ck r.σ t → ∀ x ∈ famSet t R, ∃ Λ : Subgroup A.G,
      SepLe (OrbitGeom.normz r) Λ I ∧ (∀ g ∈ r.over, g ^ e ∈ Λ) ∧
      ∀ s, W s → RichFam P.ck r.σ s → ∀ y ∈ famSet s R,
        SepLe (OrbitGeom.fixIn Λ e s) (P.Γ ⊓ Λ) m) : OrbLe r W R (I * m) := by
  intro H hH hsep hc
  rcases H.eq_empty_or_nonempty with rfl | ⟨t, ht⟩
  · simpa using mul_nonneg hI0 hm0
  obtain ⟨h1, h2, x, hx⟩ := hH t ht
  obtain ⟨Λ, hI, he, hm⟩ := h t h1 h2 x hx
  exact OrbLe.of_subgroup Λ e hI0 hm0 hI (fun s _ i => he _ (OrbitGeom.le_normz r (s i).2))
    (fun s hs hr ⟨y, hy⟩ => hm s hs hr y hy) H hH hsep hc

open CoreX in
/-- The bound for one family and one core. -/
theorem sepLe_core (r : Rat P) {e M : ℕ} {E : ℝ} (C : Core r e E) {par : TopPar} {B₀ : ℝ}
    (hB₀ : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (G : Type) [Group G]
      (Y : LatRep K n G) (Z : LvlSys Y) (ι : Type) [Fintype ι] (t : ι → G) (a : 𝓞 K), a ≠ 0 →
      (a : K) = lapDet Y.ρ t → ∀ good : Prime' K → Prop, Z.Top t par good →
      ∀ H : Subgroup G, (∀ g, (∀ v ∈ Z.S, g ∈ Z.dp v) → g ∈ H) → (∀ i, t i ∈ H) →
      FixB ⊤ H (gen t) (B₀ * Module.finrank ℚ K + 2 * (n * n : ℕ) * logN a +
        Z.exempt good + (1 - par.α / 2) * log H.index))
    {N : ℕ} {t : EFam P.D N P.Γ} (ht : RichFam P.ck r.σ t) {u : Fin M → P.Γ}
    (hu : ∀ i, ∃ j, t j = u i) {R : ℝ} (hR : 0 ≤ R) {x : A.G} (hx : x ∈ famSet t R)
    (hidx : r.idx ≠ 0) (h0 : lapDet r.σ (fun i => u i ^ e) ≠ 0)
    {good : Plc P.k → Prop} {F : ℝ}
    (hF : ∑ v ∈ C.S.filter (fun v => v ∉ C.bad ∧ ¬ good v), logq v ≤ F)
    (htop : (sys C).Top (fun i => lift C (u i)) par fun v => v ∉ C.bad ∧ good v) :
    SepLe (OrbitGeom.fixIn C.proj.range e t) (P.Γ ⊓ C.proj.range)
      (exp (B₀ * P.deg + 2 * (A.n * A.n : ℕ) * (htC A.n M e * (R + P.deg)) +
        (A.n * A.n + 1 : ℕ) * E + (2 * (A.n * A.n + e) : ℕ) * F +
        (1 - par.α / 2) * log r.idx)) := by
  obtain ⟨a, ha'⟩ := (lat C).exists_int_lapDet fun i => lift C (u i)
  have ha'' := ha'.trans (lapDet_lift C u)
  have ha : a ≠ 0 := fun h => h0 (by rw [← ha'', h]; simp)
  have hfix := hB₀ _ _ _ _ (sys C) _ _ a ha ha' _ htop (pre C) (mem_pre_of_dp C)
    fun i => lift_mem C _
  refine sepLe C hu (hfix.mono ?_)
  have hux : ∀ i, displ (u i : A.G) x ≤ R := fun i => by
    obtain ⟨j, hj⟩ := hu i; exact hj ▸ hx j
  have h1 := logN_lapDet_rat_le r e hR (b := fun i => t (.inl i)) (fun i => hx _) hux ht.1 ha ha''
  rw [Fintype.card_fin] at h1
  have hD : ((P.D * P.D : ℕ) : ℝ) ≤ (A.n * A.n : ℕ) :=
    Nat.cast_le.2 (Nat.mul_le_mul (GapTheory.dim_le_n P) (GapTheory.dim_le_n P))
  have h2 : 2 * ((P.D * P.D : ℕ) : ℝ) * logN a ≤
      2 * (A.n * A.n : ℕ) * (htC A.n M e * (R + P.deg)) :=
    mul_le_mul (by linarith) h1 (log_natCast_nonneg _) (by positivity)
  have h3 : (sys C).exempt (fun v => v ∉ C.bad ∧ good v) ≤
      ∑ v ∈ C.S.filter (· ∈ C.bad), (sys C).triv v +
        (2 * (A.n * A.n + e) : ℕ) * ∑ v ∈ C.S.filter (fun v => v ∉ C.bad ∧ ¬ good v), logq v := by
    rw [LvlSys.exempt, mul_sum, sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun v hv => ?_
    by_cases hb : v ∈ C.bad
    · simpa [hb] 
    · by_cases hg : good v
      · simp [hb, hg]
      · simpa [hb, hg] using triv_le C hv hb
  have h4 := sum_triv_bad_le C
  have h5 := mul_le_mul_of_nonneg_left hF (Nat.cast_nonneg (α := ℝ) (2 * (A.n * A.n + e)))
  obtain ⟨hi0, hi⟩ := index_pre_le C hidx
  have h6 := mul_le_mul_of_nonneg_left (log_le_log (Nat.cast_pos.2 (Nat.pos_of_ne_zero hi0))
    (Nat.cast_le.2 hi)) (show 0 ≤ 1 - par.α / 2 by linarith [par.α_le])
  change _ + _ + _ + _ ≤ _
  have : B₀ * (Module.finrank ℚ P.k : ℝ) = B₀ * P.deg := rfl
  linarith

/-- **`SaveC` from `CoreC` and the top-layer input.** -/
theorem save_of_top (A : Amb) (h : CoreC A) (htop : ∀ e, 0 < e → TopC A e) : SaveC A := by
  obtain ⟨T, e, C₀, B₀, he, hC₀, hB₀, hcore⟩ := h
  obtain ⟨U, par, K, B₁, hK, hB₁, hU⟩ := htop e he
  obtain ⟨B₂, hB₂, hlev⟩ := LvlSys.exists_level_le par
  set L : ℝ := T.len + U.len + richLen A.n with hL
  have hT := T.len_nonneg
  have hU0 := U.len_nonneg
  have hr0 : (0 : ℝ) ≤ richLen A.n := Nat.cast_nonneg _
  set c₁ : ℝ := 2 * (A.n * A.n : ℕ) * htC A.n U.M e
  set c₂ : ℝ := 1 + (A.n * A.n + 1 : ℕ)
  set c₃ : ℝ := ((2 * (A.n * A.n + e) : ℕ) : ℝ)
  have hc₁ : 0 ≤ c₁ := mul_nonneg (by positivity) (htC_nonneg _ _ _)
  have hc₂ : (0 : ℝ) ≤ c₂ := by positivity
  have hc₃ : (0 : ℝ) ≤ c₃ := Nat.cast_nonneg _
  refine ⟨max 2 (max T.q U.q), T.M + U.M, L, B₂ + c₁ + c₂ * C₀ + c₃ * K, c₂ * B₀ + c₃ * B₁,
    par.α / 2, by positivity, by positivity, by positivity, half_pos par.α_pos,
    fun P r => ⟨fun t => T.ok r (fstT t) ∧ U.ok r (sndT t), fun R hR x hx => ?_,
      fun R hR hidx => ?_⟩⟩
  · have hd := P.one_le_deg
    have hu : 0 ≤ R + P.deg := by linarith
    have hle : ∀ c, c ≤ L → c * (R + P.deg) ≤ L * (R + P.deg) := fun c hc =>
      mul_le_mul_of_nonneg_right hc hu
    obtain ⟨t, ht, -, htx⟩ := exists_richFam r (N := 0) (le_max_left _ _) hR
      (r.goodR_subset _ _ hx)
    obtain ⟨s, hs, hsx⟩ := T.avail r trivial R x hR
      (r.goodR_anti (le_max_of_le_right (le_max_left _ _)) R hx)
    obtain ⟨u, hu', hux⟩ := U.avail r trivial R x hR
      (r.goodR_anti (le_max_of_le_right (le_max_right _ _)) R hx)
    refine ⟨withT t s u, ⟨?_, ?_⟩, richFam_withT r ht s u, mem_famSet_withT ?_
      (famSet_mono (hle _ (by linarith)) hsx) (famSet_mono (hle _ (by linarith)) hux)⟩
    · rwa [show fstT (withT t s u) = s from funext fun i => by simp [fstT, withT]]
    · rwa [show sndT (withT t s u) = u from funext fun i => by simp [sndT, withT]]
    · refine famSet_mono (le_trans ?_ (hle (richLen A.n) (by linarith))) htx
      exact mul_le_mul (richLen_le P) (by linarith) hR hr0
  · have hd := P.one_le_deg
    have hδ : 0 < P.dsc := one_pos.trans_le P.one_le_dsc
    have hJ : (0 : ℝ) < r.idx := Nat.cast_pos.2 (Nat.pos_of_ne_zero hidx)
    set E := C₀ * (R + P.deg) + B₀ * log P.dsc
    set F := K * (R + P.deg) + B₁ * log P.dsc
    set Q := B₂ * P.deg + 2 * (A.n * A.n : ℕ) * (htC A.n U.M e * (R + P.deg)) +
        (A.n * A.n + 1 : ℕ) * E + (2 * (A.n * A.n + e) : ℕ) * F +
        (1 - par.α / 2) * log r.idx
    refine (orbLe_of_each (e := e) (exp_pos E).le (exp_pos Q).le fun t ht hr x hx => ?_).mono
      (fun _ h => h) le_rfl ?_
    · obtain ⟨C⟩ := hcore P r _ R hR ht.1 ⟨x, fun i => hx _, _, t, hr, hx⟩
      refine ⟨_, CoreX.sepLe_idx C, C.pow_mem, fun s hs hrs y hy => ?_⟩
      obtain ⟨h0, hs'⟩ := hU P r _ hs.2
      obtain ⟨good, hF, hg⟩ := hs' R hR y (fun i => hy _) ⟨_, s, hrs, hy⟩ E C
      exact sepLe_core r C hlev hrs (fun i => ⟨_, rfl⟩) hR hy hidx h0 hF hg
    · rw [← exp_add, rpow_def_of_pos hδ, rpow_def_of_pos hJ, ← exp_add, ← exp_add]
      refine exp_le_exp.2 ?_
      have := mul_nonneg hB₂ hR
      simp only [Q, E, F, c₁, c₂, c₃]; push_cast; linarith

end

end LevelTheory
