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

public import SuperApproximation.Expansion.Reduction
public import SuperApproximation.Gap.Averaging

/-!
# From super-approximation to a spectral gap on the profinite closure

`spectralGap_of_superApprox : SuperApprox q₀ Ω → SpectralGap q₀ Ω`. The closure of `Γ` in
`∏_{p ∤ q₀} GL_d(ℤ_p)` is the inverse limit of the reductions modulo
`(∏_{p ≤ n, p ∤ q₀} p) ^ n`.
-/

@[expose] public section

set_option linter.all false

namespace Expansion.ProfiniteGap

open SuperApproximation MeasureTheory Finset
open scoped InnerProductSpace

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

/-! ### Abstract lemmas -/

/-- A surjection `g : Γ →* G` extends along `j : Γ →* C` when it has the same kernel as a
homomorphism `f` on `C` whose values are all attained on `Γ`. -/
theorem exists_extend {Γ C G H : Type*} [Group Γ] [Group C] [Group G] [Group H]
    (j : Γ →* C) (f : C →* H) (g : Γ →* G) (hg : Function.Surjective g)
    (hf : ∀ x, ∃ y, f (j y) = f x) (hker : ∀ y, f (j y) = 1 ↔ g y = 1) :
    ∃ π : C →* G, (∀ y, π (j y) = g y) ∧ ∀ x x', π x = π x' ↔ f x = f x' := by
  have heq : ∀ y y', f (j y) = f (j y') ↔ g y = g y' := fun y y' => by
    rw [← inv_mul_eq_one, ← inv_mul_eq_one (a := g y), ← map_inv, ← map_inv, ← map_inv,
      ← map_mul, ← map_mul, ← map_mul, hker]
  choose r hr using hf
  have hr' : ∀ y, g (r (j y)) = g y := fun y => (heq _ _).1 (hr _)
  refine ⟨⟨⟨fun x => g (r x), ?_⟩, fun x x' => ?_⟩, hr', fun x x' => ?_⟩
  · change g (r 1) = 1
    rw [← hker, hr, map_one]
  · change g (r (x * x')) = g (r x) * g (r x')
    rw [← map_mul, ← heq, hr, map_mul, map_mul, map_mul, hr, hr]
  · change g (r x) = g (r x') ↔ _
    rw [← heq, hr, hr]

/-- On a compact group, a separating family of finite quotients with closed fibres generates
the Borel σ-algebra. -/
theorem borel_le_of_separating {C : Type*} [TopologicalSpace C] [CompactSpace C]
    [m : MeasurableSpace C] [BorelSpace C] {G : ℕ → Type} [∀ n, Finite (G n)]
    (π : ∀ n, C → G n)
    (hcl : ∀ n a, IsClosed (π n ⁻¹' {a}))
    (hsep : ∀ x y, (∀ n, π n x = π n y) → x = y) :
    m ≤ MeasurableSpace.generateFrom {S | ∃ n, ∃ A : Set (G n), S = π n ⁻¹' A} := by
  let _ : ∀ n, TopologicalSpace (G n) := fun _ => ⊥
  have _ : ∀ n, DiscreteTopology (G n) := fun _ => ⟨rfl⟩
  let _ : ∀ n, MeasurableSpace (G n) := fun _ => ⊤
  have _ : ∀ n, BorelSpace (G n) := fun n => ⟨(eq_top_iff.2 fun A _ =>
    MeasurableSpace.measurableSet_generateFrom (isOpen_discrete A)).symm⟩
  let Φ : C → ∀ n, G n := fun x n => π n x
  have hcont : Continuous Φ := continuous_pi fun n => continuous_discrete_rng.2 fun a => by
    rw [← isClosed_compl_iff, ← Set.preimage_compl, ← Set.biUnion_preimage_singleton]
    exact (Set.toFinite _).isClosed_biUnion fun b _ => hcl n b
  have hind := (hcont.isClosedEmbedding fun x y h => hsep x y (congrFun h)).isInducing
  have e : m = MeasurableSpace.comap Φ (⨆ n, MeasurableSpace.comap (fun f => f n) ⊤) := by
    rw [BorelSpace.measurable_eq (α := C), hind.eq_induced, borel_comap,
      ← BorelSpace.measurable_eq (α := ∀ n, G n)]
    rfl
  refine e.le.trans ?_
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun n => ?_
  rw [MeasurableSpace.comap_comp]
  rintro _ ⟨A, -, rfl⟩
  exact MeasurableSpace.measurableSet_generateFrom ⟨n, A, rfl⟩

/-! ### The embedding into the product of the `GL_d(ℤ_p)` -/

variable {q₀ d : ℕ}

theorem coprime_off (p : PrimesOff q₀) : p.1.Coprime q₀ :=
  (Nat.Prime.coprime_iff_not_dvd p.2.1).2 p.2.2

theorem coprime_off_pow (p : PrimesOff q₀) (k : ℕ) : (p.1 ^ k).Coprime q₀ :=
  (coprime_off p).pow_left k

theorem norm_rat_le_one (p : PrimesOff q₀) {x : ℚ} (hx : InSInt q₀ x) : ‖(x : ℚ_[p.1])‖ ≤ 1 := by
  have hden : ‖(x.den : ℚ_[p.1])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.2 (coprime_den hx (coprime_off p)).symm
  have := congrArg (fun r : ℚ => ‖(r : ℚ_[p.1])‖) (num_eq x)
  simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast, norm_mul, hden, mul_one] at this
  rw [← this]
  exact Padic.norm_int_le_one _

/-- The embedding `ℤ[1/q₀] → ℤ_p`. -/
def sintPadic (p : PrimesOff q₀) : sint q₀ →+* ℤ_[p.1] where
  toFun x := ⟨((x : ℚ) : ℚ_[p.1]), norm_rat_le_one p x.2⟩
  map_one' := Subtype.ext (Rat.cast_one)
  map_mul' x y := Subtype.ext (Rat.cast_mul _ _)
  map_zero' := Subtype.ext (Rat.cast_zero)
  map_add' x y := Subtype.ext (Rat.cast_add _ _)

/-- Reduction modulo `p ^ k` through `ℤ_p` is the usual reduction. -/
theorem toZModPow_eq_ratMod (p : PrimesOff q₀) (k : ℕ) {x : ℚ} (hx : InSInt q₀ x)
    (z : ℤ_[p.1]) (hz : (z : ℚ_[p.1]) = x) :
    PadicInt.toZModPow k z = ratMod (p.1 ^ k) x := by
  have e : z * (x.den : ℤ_[p.1]) = (x.num : ℤ_[p.1]) := by
    apply PadicInt.ext
    rw [PadicInt.coe_mul, PadicInt.coe_natCast, PadicInt.coe_intCast, hz]
    exact_mod_cast (congrArg (Rat.cast : ℚ → ℚ_[p.1]) (num_eq x)).symm
  have := congrArg (PadicInt.toZModPow k) e
  rw [map_mul, map_natCast, map_intCast] at this
  exact ((ratMod_eq_iff (coprime_den hx (coprime_off_pow p k)) _).2 this.symm).symm

instance (p : PrimesOff q₀) : CompactSpace (Matrix (Fin d) (Fin d) ℤ_[p.1]) :=
  inferInstanceAs (CompactSpace (Fin d → Fin d → ℤ_[p.1]))

/-- The embedding of a subgroup of `GL_d(ℤ[1/q₀])` into `GL_d(ℤ_p)`. -/
def embedAt {Γ : Subgroup (GL (Fin d) ℚ)} (hΓ : Γ ≤ glS q₀ d) (p : PrimesOff q₀) :
    Γ →* GL (Fin d) ℤ_[p.1] :=
  MonoidHom.toHomUnits
    { toFun := fun g : Γ => (liftMat ((g : GL (Fin d) ℚ) : Matrix (Fin d) (Fin d) ℚ)
        fun i j => (hΓ g.2 i j).1).map (sintPadic p)
      map_one' := by
        ext i j
        change (((((1 : GL (Fin d) ℚ) : Matrix (Fin d) (Fin d) ℚ) i j : ℚ)) : ℚ_[p.1]) =
          (((1 : Matrix (Fin d) (Fin d) ℤ_[p.1]) i j : ℤ_[p.1]) : ℚ_[p.1])
        rw [Units.val_one, Matrix.one_apply, Matrix.one_apply]
        split_ifs <;> simp
      map_mul' := fun g h => by
        rw [← Matrix.map_mul]
        congr 1
        refine Matrix.map_injective (f := (sint q₀).subtype) Subtype.val_injective ?_
        change _ = (RingHom.mapMatrix (sint q₀).subtype) _
        rw [map_mul]; rfl }

/-- The embedding of a subgroup of `GL_d(ℤ[1/q₀])` into `∏_{p ∤ q₀} GL_d(ℤ_p)`. -/
def embed {Γ : Subgroup (GL (Fin d) ℚ)} (hΓ : Γ ≤ glS q₀ d) : Γ →* ProfiniteGL q₀ d where
  toFun g p := embedAt hΓ p g
  map_one' := funext fun p => map_one _
  map_mul' g h := funext fun p => map_mul _ _ _

theorem isEmbedding_embed {Γ : Subgroup (GL (Fin d) ℚ)} (hΓ : Γ ≤ glS q₀ d) :
    IsEmbedding (embed hΓ) := fun _ _ _ _ => rfl

/-! ### Reduction at level `n` -/

/-- The primes `p ≤ n` not dividing `q₀`. -/
abbrev Lev (q₀ n : ℕ) : Type := {p : PrimesOff q₀ // p.1 ≤ n}

instance (q₀ n : ℕ) : Finite (Lev q₀ n) :=
  Finite.of_injective (fun p : Lev q₀ n => (⟨p.1.1, Nat.lt_succ_of_le p.2⟩ : Fin (n + 1)))
    fun _ _ h => Subtype.ext (Subtype.ext (congrArg Fin.val h))

instance (q₀ n : ℕ) : Fintype (Lev q₀ n) := Fintype.ofFinite _

/-- The modulus `(∏_{p ≤ n, p ∤ q₀} p) ^ n`. -/
def modulus (q₀ n : ℕ) : ℕ := ∏ p : Lev q₀ n, p.1.1 ^ n

instance (q₀ n : ℕ) : NeZero (modulus q₀ n) :=
  ⟨prod_ne_zero_iff.2 fun p _ => pow_ne_zero _ p.1.2.1.ne_zero⟩

theorem coprime_modulus (q₀ n : ℕ) : (modulus q₀ n).Coprime q₀ :=
  Nat.Coprime.prod_left fun p _ => coprime_off_pow p.1 n

theorem ratMod_eq_zero_iff {q : ℕ} {x : ℚ} (hx : x.den.Coprime q) :
    ratMod q x = 0 ↔ (q : ℤ) ∣ x.num := by
  rw [ratMod_eq_iff hx, zero_mul, ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem ratMod_modulus_eq_zero_iff {n : ℕ} {x : ℚ} (hx : InSInt q₀ x) :
    ratMod (modulus q₀ n) x = 0 ↔ ∀ p : Lev q₀ n, ratMod (p.1.1 ^ n) x = 0 := by
  simp only [ratMod_eq_zero_iff (coprime_den hx (coprime_modulus q₀ n)),
    fun p : PrimesOff q₀ => ratMod_eq_zero_iff (coprime_den hx (coprime_off_pow p n))]
  constructor
  · intro h p
    exact (Int.natCast_dvd_natCast.2 (dvd_prod_of_mem (fun p : Lev q₀ n => p.1.1 ^ n)
      (mem_univ p))).trans h
  · intro h
    rw [modulus, Nat.cast_prod]
    refine Fintype.prod_dvd_of_coprime (fun p r hpr => ?_) h
    have hne : p.1.1 ≠ r.1.1 := fun e => hpr (Subtype.ext (Subtype.ext e))
    exact Nat.isCoprime_iff_coprime.2
      (((Nat.coprime_primes p.1.2.1 r.1.2.1).2 hne).pow n n)

/-- `red q g = 1` entrywise. -/
theorem red_eq_one_iff {q : ℕ} (hq : q.Coprime q₀) {g : GL (Fin d) ℚ} (hg : g ∈ glS q₀ d) :
    red q g = 1 ↔ ∀ i j, ratMod q ((g : Matrix (Fin d) (Fin d) ℚ) i j -
      (1 : Matrix (Fin d) (Fin d) ℚ) i j) = 0 := by
  rw [← red_one (q := q) (d := d), ← Matrix.ext_iff]
  refine forall₂_congr fun i j => ?_
  let a : sint q₀ := ⟨_, (hg i j).1⟩
  let b : sint q₀ := ⟨_, ((glS q₀ d).one_mem i j).1⟩
  change sintMod hq a = sintMod hq b ↔ sintMod hq (a - b) = 0
  rw [map_sub, sub_eq_zero]

theorem isClosed_toZModPow {p : ℕ} [Fact p.Prime] (k : ℕ) (a : ZMod (p ^ k)) :
    IsClosed {z : ℤ_[p] | PadicInt.toZModPow k z = a} := by
  rcases Set.eq_empty_or_nonempty {z : ℤ_[p] | PadicInt.toZModPow k z = a} with h | ⟨w, hw⟩
  · rw [h]; exact isClosed_empty
  have : {z : ℤ_[p] | PadicInt.toZModPow k z = a} = Metric.closedBall w ((p : ℝ) ^ (-k : ℤ)) := by
    ext z
    change _ ↔ dist z w ≤ _
    rw [dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow,
      RingHom.mem_ker, map_sub, sub_eq_zero]
    rw [show PadicInt.toZModPow k w = a from hw]; rfl
  rw [this]; exact Metric.isClosed_closedBall

/-- Reduction modulo `p ^ n` at all primes `p ≤ n`. -/
def redLev (q₀ d n : ℕ) :
    ProfiniteGL q₀ d →* ((p : Lev q₀ n) → GL (Fin d) (ZMod (p.1.1 ^ n))) where
  toFun x p := Matrix.GeneralLinearGroup.map (PadicInt.toZModPow n) (x p.1)
  map_one' := funext fun _ => map_one _
  map_mul' _ _ := funext fun _ => map_mul _ _ _

theorem redLev_eq_iff {n : ℕ} (x y : ProfiniteGL q₀ d) :
    redLev q₀ d n x = redLev q₀ d n y ↔ ∀ (p : Lev q₀ n) (i j : Fin d),
      PadicInt.toZModPow n ((x p.1 : Matrix (Fin d) (Fin d) ℤ_[p.1.1]) i j) =
        PadicInt.toZModPow n ((y p.1 : Matrix (Fin d) (Fin d) ℤ_[p.1.1]) i j) :=
  ⟨fun h p i j => congrArg (fun f => ((f p : GL (Fin d) (ZMod (p.1.1 ^ n))) :
      Matrix (Fin d) (Fin d) (ZMod (p.1.1 ^ n))) i j) h,
    fun h => funext fun p => Units.ext (Matrix.ext (h p))⟩

theorem isClosed_redLev {n : ℕ} (y : ProfiniteGL q₀ d) :
    IsClosed {x | redLev q₀ d n x = redLev q₀ d n y} := by
  have : {x | redLev q₀ d n x = redLev q₀ d n y} = ⋂ (p : Lev q₀ n), ⋂ (i : Fin d),
      ⋂ (j : Fin d), (fun x : ProfiniteGL q₀ d =>
        (x p.1 : Matrix (Fin d) (Fin d) ℤ_[p.1.1]) i j) ⁻¹'
        {z | PadicInt.toZModPow n z =
          PadicInt.toZModPow n ((y p.1 : Matrix (Fin d) (Fin d) ℤ_[p.1.1]) i j)} := by
    ext x; simp only [Set.mem_iInter]; exact redLev_eq_iff x y
  rw [this]
  refine isClosed_iInter fun p => isClosed_iInter fun i => isClosed_iInter fun j => ?_
  have hc : Continuous fun x : ProfiniteGL q₀ d =>
      (x p.1 : Matrix (Fin d) (Fin d) ℤ_[p.1.1]) i j :=
    (Units.continuous_val.comp (continuous_apply p.1)).matrix_elem i j
  exact IsClosed.preimage hc (isClosed_toZModPow n _)

theorem redLev_mono {m n : ℕ} (hmn : m ≤ n) {x y : ProfiniteGL q₀ d}
    (h : redLev q₀ d n x = redLev q₀ d n y) : redLev q₀ d m x = redLev q₀ d m y := by
  rw [redLev_eq_iff] at h ⊢
  intro p i j
  rw [← PadicInt.cast_toZModPow m n hmn, ← PadicInt.cast_toZModPow m n hmn
    ((y p.1 : Matrix (Fin d) (Fin d) ℤ_[p.1.1]) i j), h ⟨p.1, p.2.trans hmn⟩ i j]

theorem redLev_sep {x y : ProfiniteGL q₀ d}
    (h : ∀ n, redLev q₀ d n x = redLev q₀ d n y) : x = y := by
  funext p
  refine Units.ext (Matrix.ext fun i j => PadicInt.ext_of_toZModPow.1 fun k => ?_)
  have := (redLev_eq_iff x y).1 (h (max k p.1)) ⟨p, le_max_right k p.1⟩ i j
  rw [← PadicInt.cast_toZModPow k (max k p.1) (le_max_left _ _),
    ← PadicInt.cast_toZModPow k (max k p.1) (le_max_left _ _)
      ((y p : Matrix (Fin d) (Fin d) ℤ_[p.1]) i j), this]

theorem redLev_ker {Γ : Subgroup (GL (Fin d) ℚ)} (hΓ : Γ ≤ glS q₀ d)
    {ι : Γ →* ProfiniteGL q₀ d} (hι : IsEmbedding ι) (n : ℕ) (g : Γ) :
    redLev q₀ d n (ι g) = 1 ↔ redHom hΓ (coprime_modulus q₀ n) g = 1 := by
  have h1 : ∀ (p : PrimesOff q₀) (i j : Fin d),
      PadicInt.toZModPow n ((ι g p : Matrix (Fin d) (Fin d) ℤ_[p.1]) i j) =
        red (p.1 ^ n) (g : GL (Fin d) ℚ) i j := fun p i j =>
    toZModPow_eq_ratMod p n (hΓ g.2 i j).1 _ (hι g p i j)
  have h2 : ∀ p : Lev q₀ n, redLev q₀ d n (ι g) p = redHom hΓ (coprime_off_pow p.1 n) g :=
    fun p => Units.ext (Matrix.ext (h1 p.1))
  have h3 : ∀ {q : ℕ} (hq : q.Coprime q₀), redHom hΓ hq g = 1 ↔
      red q (g : GL (Fin d) ℚ) = 1 := fun _ => Units.ext_iff
  rw [funext_iff, h3, red_eq_one_iff (coprime_modulus q₀ n) (hΓ g.2)]
  simp only [h2, Pi.one_apply, h3, fun p : Lev q₀ n =>
    red_eq_one_iff (coprime_off_pow p.1 n) (hΓ g.2)]
  have h4 : ∀ i j, InSInt q₀ (((g : GL (Fin d) ℚ) : Matrix (Fin d) (Fin d) ℚ) i j -
      (1 : Matrix (Fin d) (Fin d) ℚ) i j) := fun i j =>
    (sint q₀).sub_mem (hΓ g.2 i j).1 ((glS q₀ d).one_mem i j).1
  simp only [fun i j => ratMod_modulus_eq_zero_iff (n := n) (h4 i j)]
  exact ⟨fun h i j p => h p i j, fun h p i j => h i j p⟩

/-! ### The main theorem -/

variable {Ω : Finset (GL (Fin d) ℚ)}

/-- The uniform gap on the finite quotients given by Cheeger constant `c`. -/
def gapConst (Ω : Finset (GL (Fin d) ℚ)) (c : ℝ) : ℝ := min 1 ((c / #Ω) ^ 2 / (8 * #Ω))

theorem gap_qlaw (hΩ : ∀ g ∈ Ω, InGL q₀ g) (hne : Ω.Nonempty) {c : ℝ} (hc : 0 < c)
    {q : ℕ} [NeZero q] (hq : q.Coprime q₀) (H : CayleyExpands (qgens hΩ hq) c) :
    Gap (qlaw hΩ hq) (gapConst Ω c) := by
  have := gap_push_of_expands (card_pos.1 (card_gens (Ω := Ω) ▸ hne.card_pos)) (proj hΩ hq)
    hc.le H
  rw [card_gens] at this
  exact this.mono (min_le_right _ _)

theorem push_gens {G : Type*} [Fintype G] [Group G] [DecidableEq G] (φ : gen Ω → G) :
    push univ (fun s : Ω => φ ⟨s.1, Subgroup.subset_closure s.2⟩) = push (gens Ω) φ := by
  funext x
  unfold push
  rw [gens, filter_image, card_image_of_injective, card_image_of_injective] <;>
    first | rfl | (intro a b h; exact Subtype.ext (congrArg (fun g : gen Ω => (g : GL (Fin d) ℚ)) h))

/-- The gap on the closure, for a fixed embedding and closure. -/
theorem hasGap_of_superApprox (hΩ : ∀ g ∈ Ω, InGL q₀ g) (hs : ∀ g ∈ Ω, g⁻¹ ∈ Ω)
    (hne : Ω.Nonempty) {c : ℝ} (hc : 0 < c)
    (H : ∀ q : ℕ, ∀ [NeZero q], ∀ hq : q.Coprime q₀, CayleyExpands (qgens hΩ hq) c)
    {ι : gen Ω →* ProfiniteGL q₀ d} (hι : IsEmbedding ι)
    (C : Subgroup (ProfiniteGL q₀ d)) (hC : (C : Set _) = closure (Set.range ι))
    (j : gen Ω →* C) (hj : ∀ g, (j g : ProfiniteGL q₀ d) = ι g)
    [CompactSpace C] [MeasurableSpace C] [BorelSpace C]
    (μ : Measure C) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] :
    (∃ T, IsAveraging Ω μ j T) ∧ ∀ T, IsAveraging Ω μ j T → HasGap T := by
  have : Nonempty Ω := hne.to_subtype
  let s : Ω → C := fun s => j ⟨s.1, Subgroup.subset_closure s.2⟩
  have hT : IsAveraging Ω μ j (avgOp μ s) := fun f => by
    simpa [s] using coeFn_avgOp (μ := μ) s f
  refine ⟨⟨_, hT⟩, fun T hT' => ?_⟩
  obtain rfl : T = avgOp μ s := ContinuousLinearMap.ext fun f =>
    Lp.ext ((hT' f).trans (hT f).symm)
  let f : ∀ n, C →* ((p : Lev q₀ n) → GL (Fin d) (ZMod (p.1.1 ^ n))) :=
    fun n => (redLev q₀ d n).comp C.subtype
  have hcl : ∀ n (y : C), IsClosed {x : C | f n x = f n y} := fun n y =>
    (isClosed_redLev (n := n) (y : ProfiniteGL q₀ d)).preimage continuous_subtype_val
  have hdense : ∀ n (x : C), ∃ y, f n (j y) = f n x := fun n x => by
    have hsub : closure (Set.range ι) ⊆ ⋃ y, {z | redLev q₀ d n z = redLev q₀ d n (ι y)} := by
      refine closure_minimal (by rintro _ ⟨y, rfl⟩; exact Set.mem_iUnion.2 ⟨y, rfl⟩) ?_
      have : (⋃ y, {z | redLev q₀ d n z = redLev q₀ d n (ι y)}) =
          ⋃ a ∈ Set.range fun y => redLev q₀ d n (ι y), {z | redLev q₀ d n z = a} := by
        ext z; simp [eq_comm]
      rw [this]
      refine (Set.toFinite _).isClosed_biUnion ?_
      rintro _ ⟨y, rfl⟩
      exact isClosed_redLev _
    have hx : (x : ProfiniteGL q₀ d) ∈ closure (Set.range ι) := hC ▸ x.2
    obtain ⟨y, hy⟩ := Set.mem_iUnion.1 (hsub hx)
    exact ⟨y, by change redLev q₀ d n (j y) = _; rw [hj]; exact Eq.symm hy⟩
  have hext := fun n => exists_extend j (f n) (proj hΩ (coprime_modulus q₀ n))
    (proj_surjective _ _) (hdense n) fun y => by
      change redLev q₀ d n (j y) = 1 ↔ _
      rw [hj, redLev_ker (gen_le hΩ) hι]
      exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  choose π hπ hπf using hext
  have hfib : ∀ n a, IsClosed (π n ⁻¹' {a}) := fun n a => by
    obtain ⟨y, rfl⟩ := proj_surjective hΩ _ a
    convert hcl n (j y) using 1
    ext x
    change π n x = _ ↔ _
    rw [← hπ]; exact hπf n x _
  let F : ℕ → FinQuot C := fun n =>
    { G := Q hΩ (coprime_modulus q₀ n)
      π := π n
      surj := fun a => by
        obtain ⟨y, rfl⟩ := proj_surjective hΩ _ a
        exact ⟨j y, hπ n y⟩
      meas := fun a => (hfib n a).measurableSet }
  let inv : Ω ≃ Ω := ⟨fun s => ⟨s.1⁻¹, hs _ s.2⟩, fun s => ⟨s.1⁻¹, hs _ s.2⟩,
    fun s => Subtype.ext (inv_inv _), fun s => Subtype.ext (inv_inv _)⟩
  have hpos : 0 < gapConst Ω c := by
    have : (0 : ℝ) < #Ω := Nat.cast_pos.2 hne.card_pos
    unfold gapConst; positivity
  have D := gapData_of_quotients (μ := μ) s inv (fun t => map_inv j ⟨t.1, Subgroup.subset_closure t.2⟩) F
    (fun m n hmn x y h => (hπf m x y).2 (redLev_mono hmn ((hπf n x y).1 h)))
    (borel_le_of_separating (fun n => π n) hfib fun x y h =>
      Subtype.ext (redLev_sep fun n => (hπf n x y).1 (h n)))
    hpos (min_le_left _ _) fun n => by
      have : (fun i => (F n).π (s i)) = fun i : Ω =>
          proj hΩ (coprime_modulus q₀ n) ⟨i.1, Subgroup.subset_closure i.2⟩ :=
        funext fun i => hπ n _
      change Gap (push univ fun i => π n (s i)) _
      rw [show (fun i => π n (s i)) = _ from this, push_gens]
      exact gap_qlaw hΩ hne hc _ (H _ _)
  exact ⟨⟨_, by linarith, fun l hl hl1 => D.spectrum_le hl hl1⟩,
    ⟨_, by linarith, fun g hg => D.lazy (hg _ 1 coeFn_one')⟩⟩

/-- Super-approximation implies a spectral gap on the profinite closure. -/
theorem spectralGap_of_superApprox (hΩ : ∀ g ∈ Ω, InGL q₀ g) (hs : ∀ g ∈ Ω, g⁻¹ ∈ Ω)
    (hinf : Infinite (gen Ω)) (H : SuperApprox q₀ Ω) : SpectralGap q₀ Ω := by
  have hne : Ω.Nonempty := by
    rcases Ω.eq_empty_or_nonempty with rfl | h
    · have : gen (∅ : Finset (GL (Fin d) ℚ)) = ⊥ := by simp
      rw [this] at hinf
      exact (not_finite (⊥ : Subgroup (GL (Fin d) ℚ))).elim
    · exact h
  obtain ⟨c, hc, H⟩ := (superApprox_iff hΩ).1 H
  refine ⟨⟨embed (gen_le hΩ), isEmbedding_embed _⟩, fun ι hι =>
    ⟨⟨ι.range.topologicalClosure, rfl⟩, fun C hC => ?_⟩⟩
  intro j hj
  let _ : MeasurableSpace C := borel C
  have _ : BorelSpace C := ⟨rfl⟩
  have _ : CompactSpace C := isCompact_iff_compactSpace.1 (by
    rw [hC]; exact isClosed_closure.isCompact)
  let j' : gen Ω →* C :=
    { toFun := j
      map_one' := Subtype.ext (by rw [hj, map_one]; rfl)
      map_mul' := fun g h => Subtype.ext (by rw [hj, map_mul, Subgroup.coe_mul, hj, hj]) }
  refine ⟨⟨Measure.haarMeasure ⊤, ⟨Measure.haarMeasure_self⟩, inferInstance⟩,
    fun μ _ _ => hasGap_of_superApprox hΩ hs hne hc H hι C hC j' hj μ⟩

end

end Expansion.ProfiniteGap
