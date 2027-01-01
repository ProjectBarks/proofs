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

public import QuaternionKernel.Approx.Main

/-!
# Coordinate topology on quaternion algebras and mixed weak approximation
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace Semilocal

open QuaternionKernel NumberField Filter Topology
open QuaternionKernel.Algebra (Q sc coord ofCoord qinv emb qemb pi)
open QuaternionKernel.Approx (pure bil sqn cj)

noncomputable section

section Topo

variable {F : Type} [NormedField F] {a b : F}

instance qtop : TopologicalSpace (Q F a b) := .induced coord inferInstance

theorem continuous_coord : Continuous (coord : Q F a b → Fin 4 → F) := continuous_induced_dom

theorem continuous_q_iff {Y : Type*} [TopologicalSpace Y] {f : Y → Q F a b} :
    Continuous f ↔ Continuous fun y => coord (f y) := continuous_induced_rng

theorem continuous_ofCoord : Continuous (ofCoord : (Fin 4 → F) → Q F a b) :=
  continuous_induced_rng.2 (continuous_id.congr fun c => funext fun i => (QuaternionKernel.Algebra.coord_ofCoord c i).symm)

section C
variable {Y : Type*} [TopologicalSpace Y] {f g : Y → Q F a b} {r : Y → F}

@[fun_prop] theorem c_re (hf : Continuous f) : Continuous fun y => (f y).re :=
  (continuous_apply 0).comp (continuous_coord.comp hf)
@[fun_prop] theorem c_imI (hf : Continuous f) : Continuous fun y => (f y).imI :=
  (continuous_apply 1).comp (continuous_coord.comp hf)
@[fun_prop] theorem c_imJ (hf : Continuous f) : Continuous fun y => (f y).imJ :=
  (continuous_apply 2).comp (continuous_coord.comp hf)
@[fun_prop] theorem c_imK (hf : Continuous f) : Continuous fun y => (f y).imK :=
  (continuous_apply 3).comp (continuous_coord.comp hf)

theorem c_mk {r i j l : Y → F} (hr : Continuous r) (hi : Continuous i) (hj : Continuous j)
    (hl : Continuous l) : Continuous fun y => (⟨r y, i y, j y, l y⟩ : Q F a b) :=
  continuous_q_iff.2 (continuous_pi fun n => by fin_cases n <;> assumption)

theorem c_ext (h1 : Continuous fun y => (f y).re) (h2 : Continuous fun y => (f y).imI)
    (h3 : Continuous fun y => (f y).imJ) (h4 : Continuous fun y => (f y).imK) : Continuous f :=
  c_mk h1 h2 h3 h4

instance : IsTopologicalRing (Q F a b) where
  continuous_add := c_ext (by dsimp; fun_prop) (by dsimp; fun_prop) (by dsimp; fun_prop)
    (by dsimp; fun_prop)
  continuous_mul := c_ext (by dsimp; fun_prop) (by dsimp; fun_prop) (by dsimp; fun_prop)
    (by dsimp; fun_prop)
  continuous_neg := c_ext (by dsimp; fun_prop) (by dsimp; fun_prop) (by dsimp; fun_prop)
    (by dsimp; fun_prop)

instance : ContinuousSMul F (Q F a b) :=
  ⟨c_ext (by dsimp; fun_prop) (by dsimp; fun_prop) (by dsimp; fun_prop) (by dsimp; fun_prop)⟩

instance : ContinuousStar (Q F a b) :=
  ⟨c_ext (by dsimp; fun_prop) (by dsimp; fun_prop) (by dsimp; fun_prop) (by dsimp; fun_prop)⟩

@[fun_prop] theorem c_nrd (hf : Continuous f) : Continuous fun y => nrd (f y) := by
  unfold nrd; fun_prop
@[fun_prop] theorem c_trd (hf : Continuous f) : Continuous fun y => trd (f y) := by
  unfold trd; fun_prop
@[fun_prop] theorem c_bil (hf : Continuous f) (hg : Continuous g) :
    Continuous fun y => bil (f y) (g y) := by unfold bil; fun_prop
@[fun_prop] theorem c_pure (hf : Continuous f) : Continuous fun y => pure (f y) :=
  c_mk continuous_const (c_imI hf) (c_imJ hf) (c_imK hf)
@[fun_prop] theorem c_sc (hr : Continuous r) : Continuous fun y => (sc (r y) : Q F a b) :=
  c_mk hr continuous_const continuous_const continuous_const

end C

theorem tendsto_q {Y : Type*} {l : Filter Y} {f : Y → Q F a b} {x : Q F a b} :
    Tendsto f l (𝓝 x) ↔ ∀ i, Tendsto (fun y => coord (f y) i) l (𝓝 (coord x i)) := by
  rw [show 𝓝 x = comap coord (𝓝 (coord x)) from nhds_induced _ _, tendsto_comap_iff,
    tendsto_pi_nhds]; rfl

theorem continuousAt_qinv {x : Q F a b} (h : nrd x ≠ 0) : ContinuousAt qinv x :=
  ((c_nrd continuous_id).continuousAt.inv₀ h).smul continuous_star.continuousAt

theorem continuousAt_sqn {x : Q F a b} (h : nrd x ≠ 0) : ContinuousAt sqn x :=
  ((c_nrd continuous_id).continuousAt.inv₀ h).smul (continuous_id.mul continuous_id).continuousAt

theorem eventually_nrd_ne {x : Q F a b} (h : nrd x ≠ 0) : ∀ᶠ y in 𝓝 x, nrd y ≠ 0 :=
  (c_nrd continuous_id).continuousAt.eventually_ne h

/-- Neighbourhoods contain coordinate balls. -/
theorem exists_ball {x : Q F a b} {P : Q F a b → Prop} (h : ∀ᶠ y in 𝓝 x, P y) :
    ∃ ε > 0, ∀ y, (∀ i, ‖coord y i - coord x i‖ < ε) → P y := by
  have h' : ∀ᶠ c in 𝓝 (coord x), P (ofCoord c) := continuous_ofCoord.continuousAt.eventually h
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 h'
  exact ⟨ε, hε, fun y hy => hb (y := coord y) ((dist_pi_lt_iff hε).2 fun i => by
    rw [dist_eq_norm]; exact hy i)⟩

end Topo

/-! ### Mixed weak approximation -/

variable {k : Type} [Field k] [NumberField k]

/-- Real places. -/
abbrev RP (k : Type) [Field k] [NumberField k] := {w : InfinitePlace k // w.IsReal}

/-- The embedding at a real place. -/
abbrev remb (w : RP k) : k →+* ℝ := InfinitePlace.embedding_of_isReal w.2

def abv : Place k ⊕ RP k → AbsoluteValue k ℝ
  | .inl v => (FinitePlace.mk v).1
  | .inr w => w.1.1

theorem abv_inl (v : Place k) (x : k) : abv (.inl v) x = ‖emb v x‖ := rfl
theorem abv_inr (w : RP k) (x : k) : abv (.inr w) x = ‖remb w x‖ :=
  (InfinitePlace.norm_embedding_of_isReal w.2 x).symm

theorem abv_nontriv (i : Place k ⊕ RP k) : (abv i).IsNontrivial := by
  rcases i with v | w
  · refine ⟨QuaternionKernel.Algebra.unif v, QuaternionKernel.Algebra.int_ne_zero fun h => QuaternionKernel.Algebra.pi_ne_zero v ?_,
      (QuaternionKernel.Algebra.norm_pi_lt v).ne⟩
    simp [QuaternionKernel.Algebra.pi, h]
  · exact w.1.isNontrivial

theorem abv_inequiv : Pairwise fun i j : Place k ⊕ RP k => ¬ (abv i).IsEquiv (abv j) := by
  classical
  have half : ∀ (v : Place k) (w : RP k), ¬ (abv (.inl v)).IsEquiv (abv (.inr w)) := by
    intro v w h
    have := (h.lt_one_iff (x := 1 / 2)).2 (by rw [abv_inr, map_div₀, map_one, map_ofNat]; norm_num)
    rw [abv_inl, one_div, map_inv₀, norm_inv, map_ofNat] at this
    have h2 : (0 : ℝ) < ‖(2 : Kv v)‖ := by simp
    exact absurd ((inv_lt_one₀ h2).1 this) (not_lt.2 QuaternionKernel.Algebra.norm_two_le)
  rintro (v | w) (v' | w') hne h
  · obtain ⟨y, hy⟩ := QuaternionKernel.Approx.weak_k {v, v'} (fun u => if u = v then 0 else 1)
      (ε := 1 / 2) (by norm_num)
    have hne' : v' ≠ v := fun e => hne (by rw [e])
    have h1 := hy v (by simp)
    have h2 := hy v' (by simp)
    simp only [hne', ite_true, ite_false, sub_zero] at h1 h2
    have := (h.lt_one_iff (x := y)).1 (by rw [abv_inl]; linarith)
    rw [abv_inl, QuaternionKernel.Algebra.norm_eq_of_sub_lt (h2.trans_lt (by norm_num)), norm_one] at this
    exact lt_irrefl _ this
  · exact half v w' h
  · exact half v' w h.symm
  · exact hne (by rw [Subtype.ext (InfinitePlace.eq_iff_isEquiv.2 h)])

/-- Weak approximation at finitely many finite places and all real places. -/
theorem mixed (V : Finset (Place k)) (x : ∀ v, Kv v) (x' : RP k → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : k, (∀ v ∈ V, ‖emb v y - x v‖ < ε) ∧ ∀ w, ‖remb w y - x' w‖ < ε := by
  have hε2 : 0 < ε / 2 := half_pos hε
  choose z hz using fun v => QuaternionKernel.Algebra.exists_near v (x v) hε2
  have hz' : ∀ w : RP k, ∃ y : k, ‖remb w y - x' w‖ < ε / 2 := fun w => by
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show x' w - ε / 2 < x' w + ε / 2 by linarith)
    exact ⟨q, by rw [map_ratCast, Real.norm_eq_abs, abs_sub_lt_iff]; constructor <;> linarith⟩
  choose z' hz' using hz'
  let A : V ⊕ RP k → AbsoluteValue k ℝ := fun i => abv (i.map Subtype.val id)
  let t : V ⊕ RP k → k := Sum.elim (fun v => z v) z'
  have hd := AbsoluteValue.denseRange_algebraMap_pi (v := A) (fun i => abv_nontriv _)
    (fun i j hij => abv_inequiv ((Sum.map_injective.2 ⟨Subtype.val_injective,
      Function.injective_id⟩).ne hij))
  have := Fintype.ofFinite (V ⊕ RP k)
  obtain ⟨y, hy⟩ := Metric.denseRange_iff.1 hd (fun i => WithAbs.toAbs (A i) (t i)) _ hε2
  have hy' : ∀ i, A i (y - t i) < ε / 2 := fun i => by
    have := (dist_le_pi_dist _ _ i).trans_lt hy
    rwa [dist_comm, dist_eq_norm] at this
  have tri : ∀ {F : Type} [NormedField F] (p q r : F), ‖p - q‖ < ε / 2 → ‖q - r‖ < ε / 2 →
      ‖p - r‖ < ε := fun p q r h1 h2 => by
    have := norm_add_le (p - q) (q - r); rw [sub_add_sub_cancel] at this; linarith
  refine ⟨y, fun v hv => tri _ _ _ ?_ (hz v), fun w => tri _ _ _ ?_ (hz' w)⟩
  · rw [← map_sub]; exact hy' (.inl ⟨v, hv⟩)
  · have := hy' (.inr w)
    change abv (.inr w) (y - z' w) < _ at this
    rwa [abv_inr, map_sub] at this

/-- A common radius for finitely many neighbourhood conditions. -/
theorem common_radius {ι : Type} [Finite ι] (P : ι → ℝ → Prop)
    (hmono : ∀ i ε δ, δ ≤ ε → P i ε → P i δ) (h : ∀ i, ∃ ε > 0, P i ε) : ∃ ε > 0, ∀ i, P i ε := by
  choose! e he hP using h
  have := Fintype.ofFinite ι
  obtain ⟨s, hs, hle⟩ := QuaternionKernel.Approx.exists_pos_le Finset.univ (fun i => e i) fun i _ => he i
  exact ⟨s, hs, fun i => hmono i _ _ (hle i (Finset.mem_univ i)) (hP i)⟩

/-- Mixed approximation for conditions holding near given points. -/
theorem mixed_ev (V : Finset (Place k)) (P : ∀ v, Kv v → Prop) (P' : RP k → ℝ → Prop)
    (h : ∀ v ∈ V, ∃ x, ∀ᶠ y in 𝓝 x, P v y) (h' : ∀ w, ∃ x, ∀ᶠ y in 𝓝 x, P' w y) :
    ∃ y : k, (∀ v ∈ V, P v (emb v y)) ∧ ∀ w, P' w (remb w y) := by
  choose x hx using h
  choose e he hx using fun v hv => Metric.eventually_nhds_iff.1 (hx v hv)
  choose x' hx' using h'
  choose e' he' hx' using fun w => Metric.eventually_nhds_iff.1 (hx' w)
  obtain ⟨ε, hε, hle⟩ := common_radius (ι := V ⊕ RP k)
    (fun i δ => δ ≤ Sum.elim (fun v : V => e v v.2) e' i) (fun _ _ _ h h' => h.trans h')
    (by rintro (v | w); exacts [⟨_, he v v.2, le_rfl⟩, ⟨_, he' w, le_rfl⟩])
  classical
  obtain ⟨y, hy, hy'⟩ := mixed V (fun v => if hv : v ∈ V then x v hv else 0) x' hε
  refine ⟨y, fun v hv => hx v hv ?_, fun w => hx' w ?_⟩
  · have := hy v hv; rw [dite_eq_left hv] at this
    rw [dist_eq_norm]; exact this.trans_le (hle (.inl ⟨v, hv⟩))
  · rw [dist_eq_norm]; exact (hy' w).trans_le (hle (.inr w))

end

end Semilocal
