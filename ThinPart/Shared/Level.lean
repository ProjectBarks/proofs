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

public import ThinPart.Shared.Glue
public import ThinPart.Shared.Assemble
public import ThinPart.GapTheory.PolyDense

@[expose] public section

set_option linter.all false

/-!
# Further contracts: real fullness and an unconditional level bound

`Rat.goodR q R` is the set of points at which the short elements fill the *real* envelope of
`Γ` in the `q`-th tensor power. It is contained in `r.good q R`, and effective reduction holds
for it. Functions mixing several archimedean places, such as norms from `k` to `ℚ`, are
available there.

`ProbeR` and `BaseR` are `Probe` and `BaseC` with availability asked only on `goodR`.
`SaveC` replaces `ExcessC` and `LevelC`: it has no hypothesis on the excess.
`goodR_of_save` and `conclude_of_contractsR` derive the main theorem.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Shared

open MeasureTheory Matrix ThinPart Real OrbitGeom
open GapTheory (env envTop wordR coords SlotI tpow tpowHom)
open scoped ENNReal Pointwise

noncomputable section

variable {A : Amb} {P : Arith A}

/-! ## Real fullness -/

/-- The real tensor power representation of `Γ`. -/
abbrev Arith.tensR (P : Arith A) (q : ℕ) := (wordR (coords A).rep q).comp P.Γ.subtype

/-- Points at which the short elements fill the real envelope of `Γ`. -/
def Rat.goodR (_r : Rat P) (q : ℕ) (R : ℝ) : Set A.G :=
  {x | env ℝ (P.tensR q) (P.short R x) = envTop ℝ (P.tensR q)}

theorem Rat.goodR_subset (r : Rat P) (q : ℕ) (R : ℝ) : r.goodR q R ⊆ r.good q R :=
  fun _ hx => GapTheory.env_tens_eq_top r hx

theorem Rat.goodR_mono (r : Rat P) (q : ℕ) {R R' : ℝ} (h : R ≤ R') :
    r.goodR q R ⊆ r.goodR q R' := fun _ hx =>
  le_antisymm GapTheory.env_le_envTop
    (le_trans (le_of_eq hx.symm) (GapTheory.env_mono fun _ hg => le_trans hg h))

/-- Padding an index by the trivial slot. -/
def padIdx {m : Type} (q : ℕ) (f : Fin q → SlotI m) {q' : ℕ} (i : Fin q') : SlotI m :=
  if h : i.1 < q then f ⟨i.1, h⟩ else .inl ()

theorem tpow_padIdx {G m : Type} [Group G] [Fintype m] [DecidableEq m]
    (ρ : G →* Matrix m m ℝ) {q q' : ℕ} (hq : q ≤ q') (g : G) (f f' : Fin q → SlotI m) :
    wordR ρ q' g (padIdx q f) (padIdx q f') = wordR ρ q g f f' := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hq
  change ∏ i, GapTheory.slotR ρ g (padIdx q f i) (padIdx q f' i) =
    ∏ i, GapTheory.slotR ρ g (f i) (f' i)
  rw [Fin.prod_univ_add]
  have h1 : ∀ i : Fin q, padIdx q f (Fin.castAdd j i) = f i := fun i => by simp [padIdx]
  have h2 : ∀ i : Fin q, padIdx q f' (Fin.castAdd j i) = f' i := fun i => by simp [padIdx]
  have h3 : ∀ (f : Fin q → SlotI m) (i : Fin j), padIdx q f (Fin.natAdd q i) = .inl () :=
    fun f i => by simp [padIdx]
  simp only [h1, h2, h3]
  have h4 : GapTheory.slotR ρ g (.inl ()) (.inl ()) = 1 := rfl
  simp [h4]

theorem Rat.goodR_anti (r : Rat P) {q q' : ℕ} (hq : q ≤ q') (R : ℝ) :
    r.goodR q' R ⊆ r.goodR q R := by
  intro x hx
  let φ : Matrix (Fin q' → SlotI (Fin A.n)) (Fin q' → SlotI (Fin A.n)) ℝ →ₗ[ℝ]
      Matrix (Fin q → SlotI (Fin A.n)) (Fin q → SlotI (Fin A.n)) ℝ :=
    { toFun := fun M => M.submatrix (padIdx (q' := q') q) (padIdx (q' := q') q)
      map_add' := fun M M' => rfl
      map_smul' := fun c M => rfl }
  have hφ : ∀ g, φ (P.tensR q' g) = P.tensR q g := fun g =>
    Matrix.ext fun f f' => tpow_padIdx _ hq _ f f'
  refine le_antisymm GapTheory.env_le_envTop (Submodule.span_le.2 ?_)
  rintro _ ⟨g, rfl⟩
  have hg := GapTheory.mem_envTop (F := ℝ) (ρ := P.tensR q') g
  rw [← show env ℝ (P.tensR q') (P.short R x) = _ from hx] at hg
  have := Submodule.mem_map_of_mem (f := φ) hg
  rw [env, Submodule.map_span, ← Set.image_comp, hφ] at this
  rwa [show φ ∘ P.tensR q' = P.tensR q from funext hφ] at this

/-- The length of the products needed at a point of `goodR`. -/
def lenR (A : Amb) (q : ℕ) : ℕ :=
  Module.finrank ℝ (Matrix (Fin q → SlotI (Fin A.n)) (Fin q → SlotI (Fin A.n)) ℝ)

/-- At a point of `goodR`, the real tensor powers of products of `lenR A q` short elements
span those of all elements of `G`. -/
theorem Rat.span_goodR (r : Rat P) {q : ℕ} {R : ℝ} (hR : 0 ≤ R) {x : A.G}
    (hx : x ∈ r.goodR q R) (g : A.G) :
    wordR (coords A).rep q g ∈ Submodule.span ℝ
      ((fun γ : P.Γ => P.tensR q γ) '' (P.short R x ^ lenR A q)) := by
  have h := GapTheory.wordR_mem_envTop P.toLat q g
  rw [← show env ℝ (P.tensR q) (P.short R x) = _ from hx,
    GapTheory.env_eq_span_pow (GapTheory.one_mem_short' hR x) (n := lenR A q)
      (Submodule.finrank_le _)] at h
  exact h

/-- **Escape at a point of `goodR`.** A real function on tuples of elements of `G` that is
linear in the `q`-th tensor power of each variable and does not vanish identically is nonzero
at a tuple of elements of `Γ` moving `x` by at most `lenR A q * R`. -/
theorem Rat.exists_tuple_goodR (r : Rat P) {ι : Type} [Fintype ι] [DecidableEq ι] {q : ℕ}
    {R : ℝ} (hR : 0 ≤ R) {x : A.G} (hx : x ∈ r.goodR q R) {f : (ι → A.G) → ℝ}
    (h : ∀ v i, ∃ ℓ : Matrix (Fin q → SlotI (Fin A.n)) (Fin q → SlotI (Fin A.n)) ℝ →ₗ[ℝ] ℝ,
      ∀ g, ℓ (wordR (coords A).rep q g) = f (Function.update v i g))
    (hne : ∃ v, f v ≠ 0) :
    ∃ v : ι → P.Γ, (∀ i, A.disp (v i) x ≤ lenR A q * R) ∧ f (fun i => v i) ≠ 0 := by
  obtain ⟨v, hv, hf⟩ := GapTheory.exists_tuple_of_span (wordR (coords A).rep q)
    (T := Subtype.val '' (P.short R x ^ lenR A q))
    (fun g => by rw [← Set.image_comp]; exact r.span_goodR hR hx g) h hne
  choose w hw hwv using hv
  exact ⟨w, fun i => GapTheory.disp_le_of_mem_pow (hw i),
    by rwa [show (fun i => (w i : A.G)) = v from funext hwv]⟩

/-- Effective reduction for `goodR`. -/
def ReductionR (A : Amb) : Prop :=
  ∀ q : ℕ, ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
    ∀ (P : Arith A) (r : Rat P) (R L : ℝ), 0 ≤ R → 1 ≤ L →
      P.meas (P.thin R) ≤ P.meas (r.goodR q (C * (R + L))) +
        ENNReal.ofReal (C * exp (-δ * L)) * P.vol

/-- The arithmetic bound on `goodR`. -/
def GoodR (A : Amb) : Prop :=
  ∃ (q : ℕ) (C α : ℝ), 0 ≤ C ∧ 0 < α ∧
    ∀ (P : Arith A) (r : Rat P) (R : ℝ), 0 ≤ R →
      P.meas (r.goodR q R) ≤ ENNReal.ofReal (exp (C * (R + P.deg)) * P.vol.toReal ^ (1 - α))

open GapTheory in
theorem reductionR (A : Amb) : ReductionR A := by
  intro q
  let := A.pdist
  have : NbhdMeas A.G := NbhdMeas.of_continuous (continuous_dst A)
  let J := max 1 (Module.finrank ℝ (Matrix (Fin q → SlotI (Fin A.n)) (Fin q → SlotI (Fin A.n)) ℝ))
  obtain ⟨C, δ, hC, hδ, hsc, H⟩ := (cartanFam A).exists_reduction.{0, 0, 0}
    (Transport.word (coords A).rep q) (measurable_wordR A q) (opLen A.c).len
    (fun x g => by change (opLen A.c).len _ ≤ _; rw [inv_mul_cancel_left])
    dst_mul_left measurable_disp J
  refine ⟨C, δ, hC, hδ, fun P r R L hR hL => ?_⟩
  have := A.haar.1
  have := countable_lat P.toLat
  have := isMulRightInvariant_lat P.toLat
  have : IsFiniteMeasure (A.μ.restrict P.F) := isFiniteMeasure_restrict.2 P.fin
  have hJ : Module.finrank ℝ (envTop ℝ ((wordR (coords A).rep q).comp P.Γ.subtype)) ≤ J :=
    (Submodule.finrank_le _).trans (le_max_right _ _)
  have hL0 : 0 < L := one_pos.trans_le hL
  refine (H (latData P.toLat) (wordBridge r q) hJ (finite_short P.toLat) R L hR hL0).trans ?_
  refine add_le_add (measure_mono fun x hx => r.goodR_mono q ?_ hx) le_rfl
  have h1 : (1 : ℝ) ≤ J := by exact_mod_cast le_max_left 1 _
  exact (le_mul_of_one_le_left (by positivity) h1).trans (hsc R L hR hL0.le)

/-! ## Probes on `goodR` -/

/-- A `Probe` whose tuples need only be available at points of `goodR`. -/
structure ProbeR (A : Amb) (S : ℕ → Prop) where
  q : ℕ
  M : ℕ
  len : ℝ
  len_nonneg : 0 ≤ len
  ok : ∀ {P : Arith A}, Rat P → (Fin M → P.Γ) → Prop
  avail : ∀ {P : Arith A} (r : Rat P), S P.D → ∀ (R : ℝ) (x : A.G), 0 ≤ R → x ∈ r.goodR q R →
    ∃ s, ok r s ∧ x ∈ famSet s (len * (R + P.deg))

/-- Every probe is available on `goodR`. -/
def Probe.toR {S : ℕ → Prop} (T : Probe A S) : ProbeR A S :=
  ⟨T.q, T.M, T.len, T.len_nonneg, T.ok, fun r hS R x hR hx =>
    T.avail r hS R x hR (r.goodR_subset _ _ hx)⟩

/-- `x` is moved by at most `R` by a rich family and by a tuple passing the probe. -/
def ProbeR.At {S : ℕ → Prop} (T : ProbeR A S) (r : Rat P) (R : ℝ) (x : A.G) : Prop :=
  r.Seen R x ∧ ∃ s, T.ok r s ∧ x ∈ famSet s R

/-- **Base**, with a probe on `goodR`. -/
def BaseR (A : Amb) (S : ℕ → Prop) : Prop :=
  ∃ (T : ProbeR A S) (C β : ℝ), 0 ≤ C ∧ 0 < β ∧
    ∀ (P : Arith A) (r : Rat P), S P.D → ∀ (R : ℝ) (x : A.G), 0 ≤ R → T.At r R x →
      r.idx ≠ 0 ∧ (r.idx : ℝ) * P.dsc ^ β ≤ exp (C * (R + P.deg)) * P.vol.toReal

theorem BaseC.toR {S : ℕ → Prop} (h : BaseC A S) : BaseR A S :=
  let ⟨T, C, β, h⟩ := h; ⟨T.toR, C, β, h⟩

theorem BaseR.mono {S S' : ℕ → Prop} (h : BaseR A S) (hS : ∀ D, S' D → S D) : BaseR A S' := by
  obtain ⟨T, C, β, hC, hβ, h⟩ := h
  exact ⟨⟨T.q, T.M, T.len, T.len_nonneg, T.ok, fun r hr => T.avail r (hS _ hr)⟩, C, β, hC, hβ,
    fun P r hr => h P r (hS _ hr)⟩

/-- The union of two probes on complementary ranges. -/
def ProbeR.union {S S' : ℕ → Prop} (T : ProbeR A S) (T' : ProbeR A S') :
    ProbeR A fun D => S D ∨ S' D where
  q := max T.q T'.q
  M := T.M + T'.M
  len := max T.len T'.len
  len_nonneg := le_max_of_le_left T.len_nonneg
  ok {P} r s := open Classical in
    if S P.D then T.ok r fun i => s (Fin.castAdd _ i) else T'.ok r fun i => s (Fin.natAdd _ i)
  avail {P} r hS R x hR hx := by
    classical
    have hd := P.one_le_deg
    have hpos : 0 ≤ R + P.deg := by linarith
    have h0 : (0 : ℝ) ≤ max T.len T'.len * (R + P.deg) :=
      mul_nonneg (le_max_of_le_left T.len_nonneg) hpos
    by_cases h : S P.D
    · obtain ⟨s, hs, hsx⟩ := T.avail r h R x hR (r.goodR_anti (le_max_left _ _) R hx)
      refine ⟨Fin.append s fun _ => 1, by simpa [h] using hs, fun i => ?_⟩
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simpa using (hsx i).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos)
      · simpa [displ, (opLen A.c).len_one] using h0
    · obtain ⟨s, hs, hsx⟩ := T'.avail r (hS.resolve_left h) R x hR
        (r.goodR_anti (le_max_right _ _) R hx)
      refine ⟨Fin.append (fun _ => 1) s, by simpa [h] using hs, fun i => ?_⟩
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simpa [displ, (opLen A.c).len_one] using h0
      · simpa using (hsx i).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hpos)

theorem BaseR.union {S S' : ℕ → Prop} (h : BaseR A S) (h' : BaseR A S') :
    BaseR A fun D => S D ∨ S' D := by
  classical
  obtain ⟨T, C, β, hC, hβ, h⟩ := h
  obtain ⟨T', C', β', hC', hβ', h'⟩ := h'
  refine ⟨T.union T', C + C', min β β', by positivity, lt_min hβ hβ', ?_⟩
  rintro P r hS R x hR ⟨hseen, s, hs, hsx⟩
  have hd := P.one_le_deg
  have key : ∀ c γ : ℝ, c ≤ C + C' → min β β' ≤ γ →
      (r.idx ≠ 0 ∧ (r.idx : ℝ) * P.dsc ^ γ ≤ exp (c * (R + P.deg)) * P.vol.toReal) →
      r.idx ≠ 0 ∧ (r.idx : ℝ) * P.dsc ^ min β β' ≤
        exp ((C + C') * (R + P.deg)) * P.vol.toReal := by
    rintro c γ hc hγ ⟨h0, hle⟩
    refine ⟨h0, le_trans ?_ (hle.trans ?_)⟩
    · exact mul_le_mul_of_nonneg_left (rpow_mono_dsc P hγ) (Nat.cast_nonneg _)
    · gcongr
  by_cases hc : S P.D
  · have hs' : T.ok r fun i => s (Fin.castAdd _ i) := by
      simpa [ProbeR.union, hc] using hs
    exact key C β (by linarith) (min_le_left _ _)
      (h P r hc R x hR ⟨hseen, _, hs', fun i => hsx _⟩)
  · have hs' : T'.ok r fun i => s (Fin.natAdd _ i) := by
      simpa [ProbeR.union, hc] using hs
    exact key C' β' (by linarith) (min_le_right _ _)
      (h' P r (hS.resolve_left hc) R x hR ⟨hseen, _, hs', fun i => hsx _⟩)

/-! ## The unconditional level bound -/

/-- **Level.** Inside one orbit of `Δ`, the number of `Γ`-orbits of admissible families saves
a power of `[Δ : Γ]`, up to any fixed power of `δ`. -/
def SaveC (A : Amb) : Prop :=
  ∃ (q N : ℕ) (L C ε a : ℝ), 0 ≤ L ∧ 0 ≤ C ∧ 0 ≤ ε ∧ 0 < a ∧
    ∀ (P : Arith A) (r : Rat P), ∃ W : EFam P.D N P.Γ → Prop,
      (∀ R : ℝ, 0 ≤ R → r.goodR q R ⊆ richSet r W (L * (R + P.deg))) ∧
      ∀ R : ℝ, 0 ≤ R → r.idx ≠ 0 →
        OrbLe r W R (exp (C * (R + P.deg)) * P.dsc ^ ε * (r.idx : ℝ) ^ (1 - a))

theorem goodR_of_save (hL : SaveC A) (hB : BaseR A fun _ => True) : GoodR A := by
  obtain ⟨q, N, L, C₁, ε, a, hL0, hC₁, hε, ha, hL⟩ := hL
  obtain ⟨T, C₃, β, hC₃, hβ, hB⟩ := hB
  obtain ⟨s, α, -, -, hα, hnum⟩ := interp_log hε le_rfl ha le_rfl hβ
  obtain ⟨K, hK, hvol⟩ := exists_meas_richSet_le A N
  set L' : ℝ := L + T.len + richLen A.n with hL'
  have hT := T.len_nonneg
  have hr0 : (0 : ℝ) ≤ richLen A.n := Nat.cast_nonneg _
  have hL'0 : 0 ≤ L' := by positivity
  refine ⟨max 2 (max q T.q), (C₁ + C₃) * (L' + 1) + K * (L + 1), α, by positivity, hα,
    fun P r R hR => ?_⟩
  have hd := P.one_le_deg
  rcases (r.goodR (max 2 (max q T.q)) R).eq_empty_or_nonempty with h0 | ⟨x, hx⟩
  · rw [h0]; simp [Lat.meas]
  obtain ⟨W, hW, hO⟩ := hL P r
  have hu : 0 ≤ R + P.deg := by linarith
  set R' := L' * (R + P.deg) with hR'
  have hR'0 : 0 ≤ R' := by positivity
  have hle : ∀ c, c ≤ L' → c * (R + P.deg) ≤ R' := fun c hc =>
    mul_le_mul_of_nonneg_right hc hu
  have hseen : r.Seen R' x :=
    (r.seen_of_good (le_max_left _ _) hR (r.goodR_subset _ _ hx)).mono
      (hle _ (by rw [hL']; linarith))
  obtain ⟨t, ht, htx⟩ := T.avail r trivial R x hR
    (r.goodR_anti (le_max_of_le_right (le_max_right _ _)) R hx)
  obtain ⟨h0, hV⟩ := hB P r trivial R' x hR'0
    ⟨hseen, t, ht, famSet_mono (hle _ (by rw [hL']; linarith)) htx⟩
  set u := R' + P.deg with hu'
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ (L' + 1) * (R + P.deg) := by rw [hu', hR']; nlinarith
  have hδ : 1 ≤ P.dsc := P.one_le_dsc
  have hδ0 : 0 < P.dsc := by linarith
  have hJ : (1 : ℝ) ≤ r.idx := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
  have hJ0 : (0 : ℝ) < r.idx := by linarith
  have hlδ : 0 ≤ log P.dsc := log_nonneg hδ
  have hlJ : 0 ≤ log r.idx := log_nonneg hJ
  have hV0 : 0 < P.vol.toReal := by
    have : 0 < exp (C₃ * u) * P.vol.toReal := lt_of_lt_of_le (by positivity) hV
    exact pos_of_mul_pos_right this (exp_pos _).le
  have hlV : log r.idx + β * log P.dsc ≤ C₃ * u + log P.vol.toReal := by
    have := log_le_log (by positivity) hV
    rwa [log_mul hJ0.ne' (by positivity), log_rpow hδ0, log_mul (exp_pos _).ne' hV0.ne',
      log_exp] at this
  have key := hnum (C₁ * u) 0 (C₃ * u) _ 0 _ _ (by positivity) le_rfl
    (by positivity) hlδ hlJ (by simp) hlV
  set m := exp ((C₁ + C₃) * (L' + 1) * (R + P.deg)) * P.vol.toReal ^ (1 - α) with hm
  have hm0 : 0 ≤ m := by positivity
  have hfin : exp (C₁ * u + 0 * 0 + C₃ * u + (1 - α) * log P.vol.toReal) ≤ m := by
    rw [hm, exp_add, rpow_def_of_pos hV0, mul_comm (log _)]
    gcongr
    have : 0 ≤ C₁ + C₃ := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hu1 this]
  have hLR : L * (R + P.deg) ≤ R' := hle _ (by rw [hL']; linarith)
  have horb : OrbLe r W (L * (R + P.deg)) m := by
    rcases min_le_iff.1 key with hk | hk
    · refine (orbLe_idx r W R' h0).mono (fun _ h => h) hLR (le_trans ?_ hfin)
      rwa [← exp_log hJ0, exp_le_exp]
    · refine (hO R' hR'0 h0).mono (fun _ h => h) hLR (le_trans (le_of_eq ?_)
        ((exp_le_exp.2 hk).trans hfin))
      rw [exp_add, exp_add, exp_add, rpow_def_of_pos hδ0,
        rpow_def_of_pos hJ0, mul_comm ε, mul_comm (1 - a)]
      simp [hu']
  have hsub := (r.goodR_anti (le_max_of_le_right (le_max_left q T.q) : q ≤ max 2 (max q T.q))
    R).trans (hW R hR)
  refine (measure_mono hsub).trans ((hvol P r W _ _ (by positivity) hm0 horb).trans ?_)
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hm, mul_right_comm, ← exp_add]
  gcongr
  nlinarith [mul_nonneg hK hR]

/-! ## The main theorem -/

/-- The bound in one ambient group. -/
theorem Amb.power_savingR (A : Amb) (hrat : RationalC A) (hred : ReductionR A)
    (hdeg : DegreeC A) (hgood : GoodR A) :
    ∃ α β V₀ : ℝ, 0 < α ∧ 0 < β ∧ 0 < V₀ ∧ ∀ P : Arith A, V₀ ≤ P.vol.toReal →
      A.μ (P.F ∩ thinPart A.c A.K A.Q P.Γ (β * log P.vol.toReal)) ≤
        ENNReal.ofReal (P.vol.toReal ^ (1 - α)) := by
  obtain ⟨q, C₁, α₀, hC₁, hα₀, hg⟩ := hgood
  obtain ⟨C₂, δ, hC₂, hδ, hr⟩ := hred q
  obtain ⟨η, c, C₃, D₀, hη, hc, hC₃, hd⟩ := hdeg
  obtain ⟨C, hC, hsub⟩ := OrbitGeom.exists_thinPart_subset A.adm.2.1 A.maxc A.metric
  let r : ∀ P : Arith A, Rat P := fun P => (hrat P).some
  obtain ⟨α, β, V₀, hα, hβ, hV₀, h⟩ := GapTheory.power_saving_of_bounds' (ι := Arith A)
    (fun P => P.vol) (fun P => P.deg) (fun P => P.deg ≤ D₀)
    (fun P R => P.meas (P.thin R)) (fun P R => P.meas ((r P).goodR q R)) (D₀ := D₀)
    hC₁ hα₀ hC₂.le hδ hC₃ hc hη (fun P => P.fin) (fun P => Nat.cast_nonneg _)
    (fun P a b hab => measure_mono fun x ⟨g, hg, hx⟩ => ⟨g, hg, hx.trans hab⟩)
    (fun P R => (measure_mono (Set.subset_univ _)).trans_eq (Measure.restrict_apply_univ _))
    (fun P R hR => hg P (r P) R hR) (fun P R L hR hL => hr P (r P) R L hR hL)
    (fun P h => h) (fun P h => (hd P (r P)).resolve_left h)
  refine ⟨α, β / C, max V₀ (exp (C / β)), hα, by positivity, lt_max_of_lt_left hV₀,
    fun P hP => ?_⟩
  have h1 : V₀ ≤ P.vol.toReal := (le_max_left _ _).trans hP
  have h2 : exp (C / β) ≤ P.vol.toReal := (le_max_right _ _).trans hP
  have h3 : C / β ≤ log P.vol.toReal := (le_log_iff_exp_le ((exp_pos _).trans_le h2)).2 h2
  have h4 : C ≤ β * log P.vol.toReal := by
    rw [div_le_iff₀ hβ] at h3; linarith
  have h5 := h P ((ENNReal.ofReal_le_iff_le_toReal P.fin).2 h1)
  refine le_trans ?_ h5
  have hR : 0 ≤ β / C * log P.vol.toReal := by
    have : 0 ≤ log P.vol.toReal := le_trans (by positivity) h3
    positivity
  have hle : C * (β / C * log P.vol.toReal + 1) ≤ 2 * (β * log P.vol.toReal) := by
    have : C * (β / C * log P.vol.toReal + 1) = β * log P.vol.toReal + C := by field_simp
    rw [this]
    linarith
  calc A.μ (P.F ∩ thinPart A.c A.K A.Q P.Γ (β / C * log P.vol.toReal))
      ≤ A.μ (P.F ∩ P.thin (2 * (β * log P.vol.toReal))) := by
        refine measure_mono (Set.inter_subset_inter_right _ ?_)
        rintro x hx
        obtain ⟨g, hg, hx⟩ := hsub P.Γ _ hR hx
        exact ⟨g, hg, hx.trans hle⟩
    _ ≤ P.meas (P.thin (2 * (β * log P.vol.toReal))) := by
        rw [Set.inter_comm]; exact Measure.le_restrict_apply _ _

/-- The main theorem from the top-level contracts. -/
theorem conclude_of_contractsR (hrat : ∀ A, RationalC A) (hred : ∀ A, ReductionR A)
    (hdeg : ∀ A, DegreeC A) (hgood : ∀ A, GoodR A) : _root_.ThinPart.PowerSaving := by
  intro n c hadm K hK μ hμ Q hQ hN
  obtain ⟨α, β, V₀, hα, hβ, hV₀, h⟩ := Amb.power_savingR ⟨n, c, hadm, K, hK, μ, hμ, Q, hQ, hN⟩
    (hrat _) (hred _) (hdeg _) (hgood _)
  refine ⟨α, β, V₀, hα, hβ, hV₀, ?_⟩
  rintro Γ ⟨k, _, _, D, ck, φ, m, ρ, N, hs, hp, hf, hN0, hcont⟩ hdisc F hF hfin hV
  exact h { Γ := Γ, discrete := hdisc, F := F, dom := hF, fin := hfin, k := k, D := D, ck := ck,
            φ := φ, m := m, ρ := ρ, N := N, simple := hs, proj := hp, faithful := hf,
            N_pos := hN0, contains := hcont } hV

end

end Shared
