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

public import ThinPart.GapTheory.TensorPow
public import ThinPart.GapTheory.FiniteWalk

@[expose] public section

set_option linter.all false

/-!
# A uniform gap from a Cartan family

`CartanFam ι ρ` is a finite family of symmetric matrices `A i` whose exponentials lie in the
image of `ρ`, each a combination of triple brackets of members, such that conjugation by `ρ g`
maps every `A i` into the span of the `A j` and their brackets.  This is the situation of a
semisimple Lie group without compact factors in a self-adjoint realization, `A` being a basis
of the symmetric part of its Lie algebra.  The group need not be connected.

For such data there is a finite symmetric walk on `G` and a ratio function attached to each
subspace, equivariant and depending only on the subspace, whose average over the walk is
bounded by `l < 1` whenever some `A i` does not preserve the subspace.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace GapTheory

open Matrix Submodule MeasureTheory Set
open Real (exp_pos exp_neg log log_div log_mul)
open NormedSpace (exp)
open scoped ENNReal

variable {G n ι : Type*} [Group G] [Fintype n] [DecidableEq n] [Fintype ι]

/-- Conjugation by `ρ g` as a linear map. -/
def conjLin (ρ : G →* Matrix n n ℝ) (g : G) : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ :=
  LinearMap.mulRight ℝ (ρ g⁻¹) ∘ₗ LinearMap.mulLeft ℝ (ρ g)

theorem conjLin_apply (ρ : G →* Matrix n n ℝ) (g : G) (X : Matrix n n ℝ) :
    conjLin ρ g X = ρ g * X * ρ g⁻¹ := rfl

theorem rep_mul_inv (ρ : G →* Matrix n n ℝ) (g : G) : ρ g * ρ g⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel, map_one]

theorem rep_inv_mul (ρ : G →* Matrix n n ℝ) (g : G) : ρ g⁻¹ * ρ g = 1 := by
  rw [← map_mul, inv_mul_cancel, map_one]

theorem conjLin_mul (ρ : G →* Matrix n n ℝ) (g : G) (X Y : Matrix n n ℝ) :
    conjLin ρ g (X * Y) = conjLin ρ g X * conjLin ρ g Y := by
  simp only [conjLin_apply, mul_assoc]
  rw [← mul_assoc (ρ g⁻¹), rep_inv_mul, one_mul]

theorem conjLin_brk (ρ : G →* Matrix n n ℝ) (g : G) (X Y : Matrix n n ℝ) :
    conjLin ρ g (brk X Y) = brk (conjLin ρ g X) (conjLin ρ g Y) := by
  rw [brk, brk, map_sub, conjLin_mul, conjLin_mul]

theorem rep_mul_eq_conj (ρ : G →* Matrix n n ℝ) (g : G) (X : Matrix n n ℝ) :
    ρ g * X = conjLin ρ g X * ρ g := by
  rw [conjLin_apply, mul_assoc _ (ρ g⁻¹), rep_inv_mul, mul_one]

theorem mul_rep_eq_conj (ρ : G →* Matrix n n ℝ) (g : G) (X : Matrix n n ℝ) :
    X * ρ g = ρ g * conjLin ρ g⁻¹ X := by
  rw [conjLin_apply, inv_inv, ← mul_assoc, ← mul_assoc, rep_mul_inv, one_mul]

theorem conjLin_eq {ρ : G →* Matrix n n ℝ} {g : G} {X Y : Matrix n n ℝ}
    (h : ρ g * X = Y * ρ g) : conjLin ρ g X = Y := by
  rw [conjLin_apply, h, mul_assoc, rep_mul_inv, mul_one]

variable (ι) in
/-- A Cartan family for the representation `ρ`. -/
structure CartanFam (ρ : G →* Matrix n n ℝ) where
  A : ι → Matrix n n ℝ
  symm : ∀ i, (A i)ᵀ = A i
  gen3 : Generated3 A
  ex : ι → ℝ → G
  ex_spec : ∀ i t, ρ (ex i t) = exp (t • A i)
  conj : ∀ g i, conjLin ρ g (A i) ∈ lieSpan A

theorem rep_inv_eq {ρ : G →* Matrix n n ℝ} {g : G} {X : Matrix n n ℝ} (h : ρ g = exp X) :
    ρ g⁻¹ = exp (-X) := by
  calc ρ g⁻¹ = ρ g⁻¹ * (exp X * exp (-X)) := by rw [mexp_add_neg, mul_one]
    _ = exp (-X) := by rw [← h, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]

theorem rep_mulVec_ne_zero (ρ : G →* Matrix n n ℝ) (g : G) {u : n → ℝ} (hu : u ≠ 0) :
    ρ g *ᵥ u ≠ 0 := fun h => hu (by
  simpa [mulVec_mulVec, ← map_mul] using congrArg (ρ g⁻¹ *ᵥ ·) h)

/-- The logarithmic ratio weight. -/
noncomputable def lwt (σ a b : ℝ) : ℝ := Real.exp (-σ * (log a - log b))

theorem lwt_pos (σ a b : ℝ) : 0 < lwt σ a b := exp_pos _

theorem lwt_inv (σ a b : ℝ) : (lwt σ a b)⁻¹ = lwt σ b a := by
  rw [lwt, lwt, ← exp_neg]; congr 1; ring

theorem lwt_eq_nwt (σ : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : lwt σ a b = nwt σ (a / b) := by
  rw [lwt, nwt, log_div ha.ne' hb.ne']

theorem lwt_smul (σ : ℝ) {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    lwt σ (c * a) (c * b) = lwt σ a b := by
  rw [lwt, lwt, log_mul hc.ne' ha.ne', log_mul hc.ne' hb.ne']; congr 2; ring

/-- The ratio attached to a vector `w`; it is `1` when `w = 0`. -/
noncomputable def vratio (τ : G →* Matrix n n ℝ) (σ : ℝ) (w : n → ℝ) (x y : G) : ℝ :=
  lwt σ (nsq (τ y⁻¹ *ᵥ w)) (nsq (τ x⁻¹ *ᵥ w))

theorem vratio_smul (τ : G →* Matrix n n ℝ) (σ : ℝ) {c : ℝ} (hc : c ≠ 0) (w : n → ℝ) (x y : G) :
    vratio τ σ (c • w) x y = vratio τ σ w x y := by
  by_cases hw : w = 0
  · simp [hw]
  rw [vratio, vratio, mulVec_smul, mulVec_smul, nsq_smul, nsq_smul]
  exact lwt_smul σ (nsq_pos (rep_mulVec_ne_zero τ _ hw)) (nsq_pos (rep_mulVec_ne_zero τ _ hw))
    (by positivity)

theorem vratio_equiv (τ : G →* Matrix n n ℝ) (σ : ℝ) (g : G) (w : n → ℝ) (x y : G) :
    vratio τ σ (τ g *ᵥ w) (g * x) (g * y) = vratio τ σ w x y := by
  simp [vratio, mulVec_mulVec, ← map_mul]

/-! ### The walk -/

/-- Steps of the walk: the chosen elements, their inverses, and the identity. -/
abbrev Step (F : Finset (ι × ℝ)) := Option F × Bool

/-- The element of `G` for a step. -/
def stepElt (ex : ι → ℝ → G) {F : Finset (ι × ℝ)} : Step F → G
  | (none, _) => 1
  | (some p, true) => ex p.1.1 p.1.2
  | (some p, false) => (ex p.1.1 p.1.2)⁻¹

theorem stepElt_not (ex : ι → ℝ → G) {F : Finset (ι × ℝ)} (s : Step F) :
    stepElt ex (s.1, !s.2) = (stepElt ex s)⁻¹ := by
  obtain ⟨_ | p, _ | _⟩ := s <;> simp [stepElt]

theorem sum_step {F : Finset (ι × ℝ)} (f : Step F → ℝ) :
    ∑ s, f s = f (none, true) + f (none, false) + ∑ p : F, (f (some p, true) + f (some p, false)) := by
  rw [Fintype.sum_prod_type, Fintype.sum_option]; simp

theorem card_step (F : Finset (ι × ℝ)) : (Fintype.card (Step F) : ℝ) = 2 * F.card + 2 := by
  simp [Step]; ring

section One

variable {τ : G →* Matrix n n ℝ} {B : ι → Matrix n n ℝ} {ex : ι → ℝ → G}

/-- Contraction for one representation along the steps in `F`. -/
theorem exists_step_contraction (hB : ∀ i, (B i)ᵀ = B i)
    (hex : ∀ i t, τ (ex i t) = exp (t • B i)) (had : ∀ g, Pres (τ g) (movA B)) {F : Finset (ι × ℝ)}
    (hF : ∀ u ∈ movA B, u ≠ 0 →
      ∃ p ∈ F, ¬ Par (exp (p.2 • B p.1) *ᵥ u) (exp (-(p.2 • B p.1)) *ᵥ u)) :
    ∃ σ l : ℝ, 0 ≤ l ∧ l < 1 ∧ ∀ w ∈ movA B, w ≠ 0 → ∀ x : G,
      ∑ s : Step F, vratio τ σ w x (x * stepElt ex s) ≤ Fintype.card (Step F) * l := by
  obtain ⟨σ, l, -, hl0, hl1, hl⟩ := exists_contraction (fun p : F => exp (p.1.2 • B p.1.1))
    (fun p : F => exp (-(p.1.2 • B p.1.1))) (fun p u => dot_mexp_pair hB _ _ u) (movA B)
    fun u hu hu0 => let ⟨p, hp, h⟩ := hF u hu hu0; ⟨⟨p, hp⟩, h⟩
  rw [Fintype.card_coe] at hl
  have hm : (0 : ℝ) ≤ F.card := Nat.cast_nonneg _
  by_cases hF0 : F.card = 0
  · refine ⟨σ, 0, le_rfl, one_pos, fun w hw hw0 x => ?_⟩
    obtain ⟨p, hp, -⟩ := hF w hw hw0
    rw [Finset.card_eq_zero.1 hF0] at hp; simp at hp
  have hm' : (0 : ℝ) < F.card := by exact_mod_cast Nat.pos_of_ne_zero hF0
  refine ⟨σ, (F.card * l + 1) / (F.card + 1), by positivity, ?_, fun w hw hw0 x => ?_⟩
  · rw [div_lt_one (by positivity)]; nlinarith
  set u := τ x⁻¹ *ᵥ w with hu
  have hu0 : u ≠ 0 := rep_mulVec_ne_zero τ _ hw0
  have hum : u ∈ movA B := had x⁻¹ _ hw
  have hstep : ∀ g : G, vratio τ σ w x (x * g) = nwt σ (nsq (τ g⁻¹ *ᵥ u) / nsq u) := fun g => by
    rw [vratio, _root_.mul_inv_rev, map_mul, ← mulVec_mulVec]
    exact lwt_eq_nwt σ (nsq_pos (rep_mulVec_ne_zero τ _ hu0)) (nsq_pos hu0)
  have h1 : vratio τ σ w x (x * 1) = 1 := by simp [vratio, lwt]
  rw [sum_step, card_step]
  simp only [stepElt, h1]
  have h2 := hl u hum hu0
  have e : 2 * (F.card : ℝ) + 2 = 2 * (F.card + 1) := by ring
  rw [e, mul_assoc, mul_div_cancel₀ _ (by positivity)]
  have h3 : ∑ p : F, (vratio τ σ w x (x * ex p.1.1 p.1.2) +
      vratio τ σ w x (x * (ex p.1.1 p.1.2)⁻¹)) ≤ 2 * F.card * l := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun p _ => ?_)) h2
    rw [hstep, hstep, inv_inv, rep_inv_eq (hex _ _), hex, add_comm]
  linarith

end One

/-! ### Subspaces -/

/-- `g` carries the subspace `W` onto `W'`. -/
def Carries (ρ : G →* Matrix n n ℝ) (g : G) (W W' : Submodule ℝ (n → ℝ)) : Prop :=
  ∀ v, ρ g *ᵥ v ∈ W' ↔ v ∈ W

theorem Carries.refl (ρ : G →* Matrix n n ℝ) (W : Submodule ℝ (n → ℝ)) : Carries ρ 1 W W := by
  intro v; simp

theorem rep_mulVec_inv (ρ : G →* Matrix n n ℝ) (g : G) (v : n → ℝ) :
    ρ g⁻¹ *ᵥ (ρ g *ᵥ v) = v := by rw [mulVec_mulVec, rep_inv_mul, one_mulVec]

theorem rep_mulVec_inv' (ρ : G →* Matrix n n ℝ) (g : G) (v : n → ℝ) :
    ρ g *ᵥ (ρ g⁻¹ *ᵥ v) = v := by rw [mulVec_mulVec, rep_mul_inv, one_mulVec]

theorem carries_of_pres {ρ : G →* Matrix n n ℝ} {W : Submodule ℝ (n → ℝ)}
    (h : ∀ g, Pres (ρ g) W) (g : G) : Carries ρ g W W :=
  fun v => ⟨fun hv => rep_mulVec_inv ρ g v ▸ h g⁻¹ _ hv, h g v⟩

theorem carries_map (ρ : G →* Matrix n n ℝ) (g : G) (W : Submodule ℝ (n → ℝ)) :
    Carries ρ g W (W.map (ρ g).mulVecLin) := by
  intro v
  constructor
  · rintro ⟨w, hw, e⟩
    have := congrArg (ρ g⁻¹ *ᵥ ·) e
    simp only [mulVecLin_apply, rep_mulVec_inv] at this
    rwa [← this]
  · exact fun hv => ⟨v, hv, rfl⟩

theorem Carries.finrank_eq {ρ : G →* Matrix n n ℝ} {g : G} {W W' : Submodule ℝ (n → ℝ)}
    (h : Carries ρ g W W') : Module.finrank ℝ W' = Module.finrank ℝ W := by
  have hinj : Function.Injective (ρ g).mulVecLin := fun a b hab => by
    have := congrArg (ρ g⁻¹ *ᵥ ·) hab
    simpa [mulVec_mulVec, ← map_mul] using this
  have : W' = W.map (ρ g).mulVecLin := by
    ext v
    constructor
    · intro hv
      have e : ρ g *ᵥ (ρ g⁻¹ *ᵥ v) = v := by simp [mulVec_mulVec, ← map_mul]
      exact ⟨_, (h _).1 (e.symm ▸ hv), e⟩
    · rintro ⟨w, hw, rfl⟩; exact (h w).2 hw
  rw [this]; exact (equivMapOfInjective _ hinj W).finrank_eq.symm

theorem exists_frame {W : Submodule ℝ (n → ℝ)} {k : ℕ} (hk : Module.finrank ℝ W = k) :
    ∃ e : Fin k → n → ℝ, LinearIndependent ℝ e ∧ span ℝ (Set.range e) = W := by
  subst hk; exact ⟨frame W, frame_indep W, span_frame W⟩

/-- A basis of `W` indexed by `Fin k`, when `k` is the dimension. -/
noncomputable def frameK (k : ℕ) (W : Submodule ℝ (n → ℝ)) : Fin k → n → ℝ :=
  open Classical in if h : Module.finrank ℝ W = k then (exists_frame h).choose else 0

theorem frameK_spec {W : Submodule ℝ (n → ℝ)} {k : ℕ} (hk : Module.finrank ℝ W = k) :
    LinearIndependent ℝ (frameK k W) ∧ span ℝ (Set.range (frameK k W)) = W := by
  rw [frameK, dite_eq_left hk]; exact (exists_frame hk).choose_spec

theorem indep_mulVec (ρ : G →* Matrix n n ℝ) (g : G) {κ : Type*} {e : κ → n → ℝ}
    (he : LinearIndependent ℝ e) : LinearIndependent ℝ fun i => ρ g *ᵥ e i := by
  refine he.map' (ρ g).mulVecLin (LinearMap.ker_eq_bot'.2 fun v hv => ?_)
  by_contra h; exact rep_mulVec_ne_zero ρ g h hv

theorem plk_smul_of_span {κ : Type*} [Fintype κ] [DecidableEq κ] {e e' : κ → n → ℝ}
    (he' : LinearIndependent ℝ e') (h : span ℝ (Set.range e') ≤ span ℝ (Set.range e)) :
    ∃ c : ℝ, c ≠ 0 ∧ plk e' = c • plk e := by
  obtain ⟨C, rfl⟩ := exists_comb fun i => h (subset_span ⟨i, rfl⟩)
  refine ⟨C.det, fun h0 => plk_ne_zero he' ?_, plk_comb C e⟩
  rw [plk_comb, h0, zero_smul]

theorem span_mulVec_le {ρ : G →* Matrix n n ℝ} {g : G} {W W' : Submodule ℝ (n → ℝ)}
    (h : Carries ρ g W W') {κ : Type*} {e : κ → n → ℝ} (he : span ℝ (Set.range e) = W) :
    span ℝ (Set.range fun i => ρ g *ᵥ e i) ≤ W' := by
  rw [span_le]; rintro _ ⟨i, rfl⟩
  exact (h _).2 (he ▸ subset_span ⟨i, rfl⟩)

namespace CartanFam

variable {ρ : G →* Matrix n n ℝ} (C : CartanFam ι ρ)

/-- The action on the `k`-th tensor power. -/
def trep (ρ : G →* Matrix n n ℝ) (k : ℕ) : G →* Matrix (Fin k → n) (Fin k → n) ℝ :=
  (tpowHom (Fin k)).comp ρ

/-- The derived action of the family on the `k`-th tensor power. -/
def tA (k : ℕ) : ι → Matrix (Fin k → n) (Fin k → n) ℝ := fun i => tder (Fin k) (C.A i)

theorem tA_symm (k : ℕ) (i : ι) : (C.tA k i)ᵀ = C.tA k i := by rw [tA, tder_transpose, C.symm]

theorem tA_gen3 (k : ℕ) : Generated3 (C.tA k) := C.gen3.map _ tder_brk

theorem trep_ex (k : ℕ) (i : ι) (t : ℝ) : trep ρ k (C.ex i t) = exp (t • C.tA k i) := by
  rw [trep, MonoidHom.comp_apply, C.ex_spec, tpowHom_mexp, map_smul]; rfl

theorem trep_mul_tA (k : ℕ) (g : G) (i : ι) :
    ∃ X ∈ lieSpan (C.tA k), trep ρ k g * C.tA k i = X * trep ρ k g :=
  ⟨_, map_mem_lieSpan _ tder_brk (C.conj g i), tpowHom_mul_tder (rep_mul_eq_conj ρ g _)⟩

theorem tA_mul_trep (k : ℕ) (g : G) (i : ι) :
    ∃ X ∈ lieSpan (C.tA k), C.tA k i * trep ρ k g = trep ρ k g * X :=
  ⟨_, map_mem_lieSpan _ tder_brk (C.conj g⁻¹ i),
    (tpowHom_mul_tder (mul_rep_eq_conj ρ g _).symm).symm⟩

theorem pres_mov (k : ℕ) (g : G) : Pres (trep ρ k g) (movA (C.tA k)) :=
  pres_mov_of_conj (C.trep_mul_tA k g)

theorem pres_fix (k : ℕ) (g : G) : Pres (trep ρ k g) (fixA (C.tA k)) :=
  pres_fix_of_conj (C.tA_mul_trep k g)

/-- Some member of the family does not preserve `W`. -/
def Moves (W : Submodule ℝ (n → ℝ)) : Prop := ∃ i, ¬ Pres (C.A i) W

theorem not_moves {W : Submodule ℝ (n → ℝ)} : ¬ C.Moves W ↔ ∀ i, Pres (C.A i) W := by
  simp [Moves]

theorem pres_of_not_moves {W : Submodule ℝ (n → ℝ)} (h : ¬ C.Moves W) {X : Matrix n n ℝ}
    (hX : X ∈ lieSpan C.A) : Pres X W := pres_of_mem_lieSpan (C.not_moves.1 h) hX

/-- The moving part of the Plücker vector. -/
noncomputable def vec (k : ℕ) (W : Submodule ℝ (n → ℝ)) : (Fin k → n) → ℝ :=
  movPart (C.tA k) (plk (frameK k W))

theorem vec_carries {k : ℕ} {g : G} {W W' : Submodule ℝ (n → ℝ)} (hk : Module.finrank ℝ W = k)
    (h : Carries ρ g W W') : ∃ c : ℝ, c ≠ 0 ∧ C.vec k W' = c • (trep ρ k g *ᵥ C.vec k W) := by
  obtain ⟨h1, h2⟩ := frameK_spec hk
  obtain ⟨h1', h2'⟩ := frameK_spec (h.finrank_eq.trans hk)
  have hle := span_mulVec_le h h2
  rw [← h2'] at hle
  obtain ⟨c, hc, hpl⟩ := plk_smul_of_span (indep_mulVec ρ g h1) hle
  refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
  rw [vec, vec, ← movPart_mulVec (C.tA_symm k) (C.pres_mov k g) (C.pres_fix k g), trep, MonoidHom.comp_apply,
    tpowHom_mulVec_plk, hpl, movPart_smul (C.tA_symm k), smul_smul, inv_mul_cancel₀ hc, one_smul]

theorem vec_ne_zero {k : ℕ} {W : Submodule ℝ (n → ℝ)} (hk : Module.finrank ℝ W = k)
    (hW : C.Moves W) : C.vec k W ≠ 0 := by
  intro h0
  obtain ⟨i, hi⟩ := hW
  obtain ⟨h1, h2⟩ := frameK_spec hk
  have hfix := mem_fixA.1 (mem_fixA_of_movPart_eq_zero (C.tA_symm k) h0) i
  refine hi fun v hv => mulVec_mem_of_mexp hv fun t => ?_
  have := mexp_mulVec_of_eq_zero (A := t • C.tA k i) (by rw [smul_mulVec, hfix, smul_zero])
  rw [tA, ← map_smul, ← tpowHom_mexp, tpowHom_mulVec_plk] at this
  have hle : (span ℝ (Set.range (frameK k W))).map (exp (t • C.A i)).mulVecLin ≤ W := by
    rw [map_span, span_le]
    rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
    have := mem_span_of_plk h1 one_ne_zero (this.trans (one_smul ℝ _).symm) l
    rwa [h2] at this
  rw [h2] at hle
  exact hle ⟨v, hv, rfl⟩

/-- The ratio attached to a subspace. -/
noncomputable def sratio (σ : ℕ → ℝ) (W : Submodule ℝ (n → ℝ)) (x y : G) : ℝ :=
  vratio (trep ρ (Module.finrank ℝ W)) (σ (Module.finrank ℝ W))
    (C.vec (Module.finrank ℝ W) W) x y

theorem sratio_eq (σ : ℕ → ℝ) {W : Submodule ℝ (n → ℝ)} {k : ℕ} (hk : Module.finrank ℝ W = k)
    (x y : G) : C.sratio σ W x y = vratio (trep ρ k) (σ k) (C.vec k W) x y := by
  subst hk; rfl

theorem sratio_carries (σ : ℕ → ℝ) {g : G} {W W' : Submodule ℝ (n → ℝ)}
    (h : Carries ρ g W W') (x y : G) : C.sratio σ W' (g * x) (g * y) = C.sratio σ W x y := by
  obtain ⟨c, hc, hv⟩ := C.vec_carries rfl h
  rw [C.sratio_eq σ h.finrank_eq, hv, vratio_smul _ _ hc, vratio_equiv]; rfl

theorem sratio_pos (σ : ℕ → ℝ) (W : Submodule ℝ (n → ℝ)) (x y : G) : 0 < C.sratio σ W x y :=
  lwt_pos _ _ _

theorem sratio_inv (σ : ℕ → ℝ) (W : Submodule ℝ (n → ℝ)) (x y : G) :
    (C.sratio σ W x y)⁻¹ = C.sratio σ W y x := lwt_inv _ _ _

theorem measurable_sratio [MeasurableSpace G] [MeasurableInv G] [MeasurableMul G]
    (hρ : ∀ i j, Measurable fun x => ρ x i j) (σ : ℕ → ℝ) (W : Submodule ℝ (n → ℝ)) (g : G) :
    Measurable fun x => C.sratio σ W x (x * g) := by
  have hm : ∀ w : (Fin (Module.finrank ℝ W) → n) → ℝ,
      Measurable fun x : G => nsq (trep ρ _ x⁻¹ *ᵥ w) := fun w => by
    simp only [nsq, dotProduct, mulVec, trep, MonoidHom.comp_apply, tpowHom_apply, tpow_apply]
    refine Finset.measurable_fun_sum _ fun f _ => ?_
    have : Measurable fun x : G => ∑ f', (∏ i, ρ x⁻¹ (f i) (f' i)) * w f' :=
      Finset.measurable_fun_sum _ fun f' _ =>
        (Finset.measurable_fun_prod _ fun i _ => (hρ _ _).comp measurable_inv).mul_const _
    exact this.mul this
  simp only [sratio, vratio, lwt]
  exact ((((hm _).comp (measurable_mul_const g)).log.sub (hm _).log).const_mul _).exp

/-- **Uniform contraction over all non-invariant subspaces.** -/
theorem exists_walk : ∃ (F : Finset (ι × ℝ)) (σ : ℕ → ℝ) (l : ℝ), 0 < l ∧ l < 1 ∧
    ∀ W : Submodule ℝ (n → ℝ), C.Moves W → ∀ x : G,
      ∑ s : Step F, C.sratio σ W x (x * stepElt C.ex s) ≤ Fintype.card (Step F) * l := by
  classical
  let K := Fin (Fintype.card n + 1)
  have hK : ∀ W : Submodule ℝ (n → ℝ), Module.finrank ℝ W < Fintype.card n + 1 := fun W =>
    Nat.lt_succ_of_le ((finrank_le W).trans (by simp))
  choose F hF using fun k : K => exists_finite_detect (C.tA_symm k) (C.tA_gen3 k)
  let FF : Finset (ι × ℝ) := Finset.univ.biUnion F
  choose σ l hl0 hl1 hl using fun k : K => exists_step_contraction (F := FF) (C.tA_symm k)
    (C.trep_ex k) (C.pres_mov k) fun u hu hu0 =>
      let ⟨p, hp, h⟩ := hF k u hu hu0; ⟨p, Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, hp⟩, h⟩
  let L : ℝ := Finset.univ.fold max (1 / 2) l
  have hL : L < 1 := (Finset.fold_max_lt _).2 ⟨by norm_num, fun k _ => hl1 k⟩
  have hL0 : 1 / 2 ≤ L := (Finset.le_fold_max _).2 (Or.inl le_rfl)
  refine ⟨FF, fun k => if h : k < Fintype.card n + 1 then σ ⟨k, h⟩ else 0, L, by linarith, hL,
    fun W hW x => ?_⟩
  simp only [sratio, dite_eq_left (hK W)]
  refine (hl ⟨_, hK W⟩ _ (movPart_mem (C.tA_symm _) _) (C.vec_ne_zero rfl hW) x).trans ?_
  gcongr
  exact (Finset.le_fold_max _).2 (Or.inr ⟨_, Finset.mem_univ _, le_rfl⟩)

/-- If `ρ(G)` lies in the closure of the monoid generated by exponentials of `lieSpan A`, every
subspace not preserved by `G` is moved by the family. -/
theorem moves_of_generated
    (hgen : ∀ g, ρ g ∈ closure
      (Submonoid.closure (exp '' (lieSpan C.A : Set (Matrix n n ℝ))) : Set (Matrix n n ℝ)))
    {W : Submodule ℝ (n → ℝ)} (hW : ∃ g, ¬ Carries ρ g W W) : C.Moves W := by
  by_contra hm
  obtain ⟨g, hg⟩ := hW
  refine hg (carries_of_pres (fun g => ?_) g)
  have hcl : IsClosed {M : Matrix n n ℝ | Pres M W} := by
    simp only [Pres, Set.ofPred_forall]
    exact isClosed_iInter fun v => isClosed_iInter fun _ =>
      W.isClosed_of_finiteDimensional.preimage (continuous_id.matrix_mulVec continuous_const)
  refine closure_minimal (t := {M : Matrix n n ℝ | Pres M W}) ?_ hcl (hgen g)
  intro M hM
  induction hM using Submonoid.closure_induction with
  | mem M hM =>
    obtain ⟨X, hX, rfl⟩ := hM
    exact fun v hv => mexp_mulVec_mem (C.pres_of_not_moves hm hX) hv
  | one => intro v hv; rwa [one_mulVec]
  | mul a b _ _ ha hb => exact Pres.mul ha hb

end CartanFam

end GapTheory
