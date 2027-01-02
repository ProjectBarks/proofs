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

public import ThinPart.GapTheory.HeightGap

@[expose] public section

set_option linter.all false

/-!
# Nonvanishing of the defect by first-order expansion

Let `ρ : G →* B` be a representation in a normed algebra and `γ` a curve in `G` through `1` with
nonzero velocity.  Along the curve, every tree of commutators has, for suitable fixed
conjugators, a nonzero leading term, provided that for nonzero `L`, `M` in the Lie algebra some
conjugate of `M` does not commute with `L`.  Pairing with a suitable fixed element then gives a
nonzero defect.  `exists_defect_ne_of_dense` transfers this to a subgroup whose image spans.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace GapTheory

open Filter Topology CTree

/-- The bracket in an associative algebra. -/
def lie {B : Type*} [Ring B] (x y : B) : B := x * y - y * x

section Lead

variable (𝕜 : Type*) {B : Type*} [RCLike 𝕜] [NormedRing B] [NormedAlgebra 𝕜 B]

/-- `f t = 1 + t^e L + o(t^e)` as `t → 0⁺`. -/
def Lead (f : ℝ → B) (e : ℕ) (L : B) : Prop :=
  Tendsto (fun t : ℝ => (((t ^ e)⁻¹ : ℝ) : 𝕜) • (f t - 1)) (𝓝[>] 0) (𝓝 L)

theorem tendsto_pow_zero {e : ℕ} (he : 0 < e) :
    Tendsto (fun t : ℝ => ((t ^ e : ℝ) : 𝕜)) (𝓝[>] 0) (𝓝 0) := by
  have : Tendsto (fun t : ℝ => ((t ^ e : ℝ) : 𝕜)) (𝓝 0) (𝓝 (((0 : ℝ) ^ e : ℝ) : 𝕜)) :=
    ((RCLike.continuous_ofReal.comp (continuous_pow e)).tendsto 0)
  rw [zero_pow he.ne', RCLike.ofReal_zero] at this
  exact this.mono_left nhdsWithin_le_nhds

theorem smul_cancel_pow {t : ℝ} (ht : 0 < t) (e : ℕ) (x : B) :
    ((t ^ e : ℝ) : 𝕜) • ((((t ^ e)⁻¹ : ℝ) : 𝕜) • x) = x := by
  rw [smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ (pow_ne_zero _ ht.ne'), RCLike.ofReal_one,
    one_smul]

variable {𝕜}

theorem Lead.tendsto_one {f : ℝ → B} {e : ℕ} {L : B} (he : 0 < e) (h : Lead 𝕜 f e L) :
    Tendsto f (𝓝[>] 0) (𝓝 1) := by
  have := ((tendsto_pow_zero 𝕜 he).smul h).add_const (1 : B)
  rw [zero_smul, zero_add] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [smul_cancel_pow 𝕜 ht, sub_add_cancel]

/-- A curve through `1` differentiable at `0` has its derivative as leading term. -/
theorem Lead.of_hasDerivAt [NormedSpace ℝ B] [IsScalarTower ℝ 𝕜 B] {f : ℝ → B} {L : B}
    (h0 : f 0 = 1) (h : HasDerivAt f L 0) : Lead 𝕜 f 1 L := by
  refine h.tendsto_slope_zero_right.congr fun t => ?_
  rw [zero_add, h0, pow_one, ← algebraMap_smul 𝕜 t⁻¹ (f t - 1)]

variable {G : Type*} [Group G] {ρ : G →* B}

theorem mul_inv_cancel_rep (ρ : G →* B) (g : G) : ρ g * ρ g⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel, map_one]

theorem inv_mul_cancel_rep (ρ : G →* B) (g : G) : ρ g⁻¹ * ρ g = 1 := by
  rw [← map_mul, inv_mul_cancel, map_one]

theorem inv_tendsto_one {f : ℝ → G} (h : Tendsto (fun t => ρ (f t)) (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun t => ρ (f t)⁻¹) (𝓝[>] 0) (𝓝 1) := by
  have h0 : Tendsto (fun t => ‖ρ (f t) - 1‖) (𝓝[>] 0) (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.1 h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h2 : Tendsto (fun t => 2 * ‖(1 : B)‖ * ‖ρ (f t) - 1‖) (𝓝[>] 0) (𝓝 0) := by
    simpa using h0.const_mul (2 * ‖(1 : B)‖)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h2
  filter_upwards [h0.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with t ht
  have e : ρ (f t)⁻¹ - 1 = -(ρ (f t)⁻¹ * (ρ (f t) - 1)) := by
    rw [mul_sub, inv_mul_cancel_rep, mul_one, neg_sub]
  have h3 : ‖ρ (f t)⁻¹ - 1‖ ≤ ‖ρ (f t)⁻¹‖ * ‖ρ (f t) - 1‖ := by
    rw [e, norm_neg]; exact norm_mul_le _ _
  have h4 : ‖ρ (f t)⁻¹‖ ≤ ‖ρ (f t)⁻¹ - 1‖ + ‖(1 : B)‖ := by
    simpa using norm_add_le (ρ (f t)⁻¹ - 1) 1
  have h5 : ‖ρ (f t)⁻¹‖ ≤ 2 * ‖(1 : B)‖ := by nlinarith [norm_nonneg (ρ (f t)⁻¹)]
  exact h3.trans (mul_le_mul_of_nonneg_right h5 (norm_nonneg _))

theorem Lead.mul {f g : ℝ → B} {e : ℕ} {L M : B} (he : 0 < e) (hf : Lead 𝕜 f e L)
    (hg : Lead 𝕜 g e M) : Lead 𝕜 (fun t => f t * g t) e (L + M) := by
  have := (Tendsto.mul hf (hg.tendsto_one he)).add hg
  rw [mul_one] at this
  refine this.congr fun t => ?_
  rw [smul_mul_assoc, ← smul_add]
  congr 1; noncomm_ring

theorem Lead.pow {f : ℝ → G} {e : ℕ} {L : B} (he : 0 < e) (hf : Lead 𝕜 (fun t => ρ (f t)) e L)
    (m : ℕ) : Lead 𝕜 (fun t => ρ (f t ^ m)) e ((m : 𝕜) • L) := by
  induction m with
  | zero => simp [Lead]
  | succ m ih =>
    simp only [pow_succ, map_mul, Nat.cast_succ, add_smul, one_smul]
    exact ih.mul he hf

theorem Lead.cnj {f : ℝ → G} {e : ℕ} {L : B} (hf : Lead 𝕜 (fun t => ρ (f t)) e L) (c : G) :
    Lead 𝕜 (fun t => ρ (cnj c (f t))) e (ρ c * L * ρ c⁻¹) := by
  refine ((Tendsto.const_mul (ρ c) hf).mul_const (ρ c⁻¹)).congr fun t => ?_
  rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, mul_inv_cancel_rep]
  simp [GapTheory.cnj]

theorem Lead.comm {f g : ℝ → G} {e e' : ℕ} {L M : B} (he : 0 < e) (he' : 0 < e')
    (hf : Lead 𝕜 (fun t => ρ (f t)) e L) (hg : Lead 𝕜 (fun t => ρ (g t)) e' M) :
    Lead 𝕜 (fun t => ρ (comm (f t) (g t))) (e + e') (lie L M) := by
  have h := (((Tendsto.mul hf hg).sub (Tendsto.mul hg hf)).mul
    (inv_tendsto_one (hf.tendsto_one he))).mul (inv_tendsto_one (hg.tendsto_one he'))
  rw [mul_one, mul_one] at h
  refine h.congr fun t => ?_
  have e1 : (ρ (f t) - 1) * (ρ (g t) - 1) - (ρ (g t) - 1) * (ρ (f t) - 1) =
      ρ (f t) * ρ (g t) - ρ (g t) * ρ (f t) := by noncomm_ring
  have e2 : ρ (GapTheory.comm (f t) (g t)) - 1 =
      (ρ (f t) * ρ (g t) - ρ (g t) * ρ (f t)) * ρ (f t)⁻¹ * ρ (g t)⁻¹ := by
    rw [sub_mul, sub_mul, mul_assoc (ρ (g t)), mul_inv_cancel_rep, mul_one, mul_inv_cancel_rep]
    simp [GapTheory.comm]
  rw [e2, ← e1, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (((t ^ e')⁻¹ : ℝ) : 𝕜),
    ← smul_sub, smul_mul_assoc, smul_mul_assoc, ← RCLike.ofReal_mul, ← mul_inv, ← pow_add]

/-! ### The witness -/

variable (ρ) in
/-- Infinitesimal data producing a witness.  `𝔤` is the set of admissible leading terms. -/
structure InfData (tr : B →L[𝕜] 𝕜) where
  𝔤 : Set B
  curve : ℝ → G
  X : B
  mem : X ∈ 𝔤
  ne : X ≠ 0
  lead : Lead 𝕜 (fun t => ρ (curve t)) 1 X
  nsmul_mem : ∀ L ∈ 𝔤, ∀ m : ℕ, 0 < m → (m : 𝕜) • L ∈ 𝔤
  step : ∀ L ∈ 𝔤, ∀ M ∈ 𝔤, L ≠ 0 → M ≠ 0 →
    ∃ c : G, lie L (ρ c * M * ρ c⁻¹) ∈ 𝔤 ∧ lie L (ρ c * M * ρ c⁻¹) ≠ 0
  detect : ∀ L ∈ 𝔤, L ≠ 0 → ∃ u : G, tr (L * ρ u) ≠ 0

namespace InfData

variable {tr : B →L[𝕜] 𝕜} (I : InfData ρ tr)

/-- Curves with a nonzero admissible leading term. -/
def Good (f : ℝ → G) : Prop :=
  ∃ e L, 0 < e ∧ L ∈ I.𝔤 ∧ L ≠ 0 ∧ Lead 𝕜 (fun t => ρ (f t)) e L

theorem good_step {f g : ℝ → G} (hf : I.Good f) (hg : I.Good g) :
    ∃ c : ℝ → G, I.Good (comm f (cnj c g)) := by
  obtain ⟨e, L, he, hL, hL0, hf⟩ := hf
  obtain ⟨e', M, he', hM, hM0, hg⟩ := hg
  obtain ⟨c, hc, hc0⟩ := I.step L hL M hM hL0 hM0
  exact ⟨fun _ => c, e + e', _, by omega, hc, hc0, hf.comm he he' (hg.cnj c)⟩

theorem greedy : Greedy I.curve I.Good where
  leaf m hm := by
    have h : I.Good (I.curve ^ m) :=
      ⟨1, _, one_pos, I.nsmul_mem _ I.mem m hm,
        smul_ne_zero (Nat.cast_ne_zero.2 hm.ne') I.ne, I.lead.pow one_pos m⟩
    exact I.good_step h h
  node _ _ := I.good_step

include I in
/-- **Existence of a witness.** -/
theorem exists_defect_ne {t : CTree} (hnd : t.vars.Nodup) (hpos : t.Pos) :
    ∃ v : ℕ → G, t.defect (fun g => tr (ρ g)) v ≠ 0 := by
  obtain ⟨v, e, L, he, hL, hL0, hv⟩ := exists_good I.greedy t hnd hpos
  obtain ⟨u, hu⟩ := I.detect L hL hL0
  have hlim := (tr.continuous.tendsto _).comp (Tendsto.mul_const (ρ u) hv)
  obtain ⟨τ, hτ⟩ := (hlim.eventually_ne hu).exists
  refine ⟨fun i => Nat.casesOn i (I.curve τ) fun j => Nat.casesOn j u fun c => v c τ, ?_⟩
  have hval : t.val (fun i => Nat.casesOn i (I.curve τ) fun j => Nat.casesOn j u fun c => v c τ) =
      t.eval I.curve v τ :=
    (map_eval (Pi.evalMonoidHom (fun _ => G) τ) I.curve v t).symm
  intro h
  apply hτ
  rw [defect, hval] at h
  change tr (ρ (t.eval I.curve v τ * u)) - tr (ρ u) = 0 at h
  rw [map_mul, ← map_sub, ← sub_one_mul] at h
  simp [h]

end InfData

/-! ### Sufficient conditions -/

/-- If the conjugates of `M` span a space containing an element not commuting with `L`, some
conjugate of `M` does not commute with `L`. -/
theorem exists_lie_conj_ne {L M M' : B}
    (hspan : M' ∈ Submodule.span 𝕜 (Set.range fun c : G => ρ c * M * ρ c⁻¹))
    (h : lie L M' ≠ 0) : ∃ c : G, lie L (ρ c * M * ρ c⁻¹) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  apply h
  have : Submodule.span 𝕜 (Set.range fun c : G => ρ c * M * ρ c⁻¹) ≤
      LinearMap.ker (bracket 𝕜 B L) := by
    rw [Submodule.span_le]; rintro _ ⟨c, rfl⟩; exact hcon c
  exact this hspan

/-- If `M` is in the span of velocities of curves and pairs nontrivially with `L`, some group
element pairs nontrivially with `L`. -/
theorem exists_trace_mul_ne (tr : B →L[𝕜] 𝕜) {L M : B} {V : Set B}
    (hV : ∀ Y ∈ V, ∃ (f : ℝ → G) (e : ℕ), Lead 𝕜 (fun t => ρ (f t)) e Y)
    (hM : M ∈ Submodule.span 𝕜 V) (h : tr (L * M) ≠ 0) : ∃ u : G, tr (L * ρ u) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  apply h
  have h1 : tr L = 0 := by simpa using hcon 1
  have : Submodule.span 𝕜 V ≤ LinearMap.ker ((tr : B →ₗ[𝕜] 𝕜) ∘ₗ LinearMap.mulLeft 𝕜 L) := by
    rw [Submodule.span_le]
    intro Y hY
    obtain ⟨f, e, hf⟩ := hV Y hY
    have hlim := (tr.continuous.tendsto _).comp (Tendsto.const_mul L hf)
    refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun t => ?_)
    simp [mul_sub, hcon, h1]
  exact this hM

end Lead

/-- Transfer of a witness from `G` to a subgroup whose image spans. -/
theorem exists_defect_ne_of_dense {F G Γ B : Type*} [Field F] [Group G] [Group Γ] [Ring B]
    [Algebra F B] (ρ : G →* B) (tr : B →ₗ[F] F) (n : ℕ) (ι : Γ →* G)
    (hdense : ∀ g, wordRep F ρ ((lawFor n).len + 1) g ∈
      envTop F ((wordRep F ρ ((lawFor n).len + 1)).comp ι))
    (h : ∃ v, (lawFor n).defect (fun g => tr (ρ g)) v ≠ 0) :
    ∃ v, (lawFor n).defect (fun g => tr (ρ (ι g))) v ≠ 0 := by
  obtain ⟨v, hv, hne⟩ := exists_defect_ne_of_span ρ tr (lawFor n) le_rfl (T := Set.range ι)
    ⟨1, rfl⟩ (fun g => by rw [← Set.range_comp]; exact hdense g) h
  choose w hw using hv
  refine ⟨w, fun h0 => hne ?_⟩
  obtain rfl : (fun i => ι (w i)) = v := funext hw
  exact (map_defect (lawFor n) ι (fun g => tr (ρ (ι g))) (fun g => tr (ρ g)) id
    (fun _ _ => rfl) (fun _ => rfl) w).trans h0

/-- Transfer of a witness to the integral traces. -/
theorem ArithTrace.exists_defect_ne {F K Γ B : Type*} [Field F] [Field K] [NumberField K]
    [Group Γ] [Ring B] [Algebra F B] {n : ℕ} (D : ArithTrace K Γ n) (ρ : Γ →* B)
    (tr : B →ₗ[F] F) (e : K →+* F) (htr : ∀ g, tr (ρ g) = e (D.tr g))
    (h : ∃ v, (lawFor n).defect (fun g => tr (ρ g)) v ≠ 0) :
    ∃ v, (lawFor n).defect D.tr v ≠ 0 := by
  obtain ⟨v, hv⟩ := h
  refine ⟨v, fun h0 => hv ?_⟩
  have := map_defect (lawFor n) (MonoidHom.id Γ) D.tr (fun g => tr (ρ g))
    (fun z => e (z : K)) (fun a b => by simp) htr v
  simp only [MonoidHom.id_apply] at this
  rw [this, h0]; simp

end GapTheory
