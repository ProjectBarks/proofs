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

public import FunctionFieldKernel.Group.Lattice

/-!
# Completions of lattices and the local-global principle
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option linter.unusedSectionVars false

namespace KernelCore.Group

open NumberField IsDedekindDomain

noncomputable section

variable {Fc : Type} [Field Fc] [FFld Fc] {a b : Fc}

/-- The local algebra. -/
abbrev Qv (a b : Fc) (v : Place Fc) : Type :=
  Quat (algebraMap Fc (Kv v) a) (algebraMap Fc (Kv v) b)

/-- The completion of a lattice. -/
def cpl (M : Submodule (OInt Fc) (Quat a b)) (v : Place Fc) : Submodule (Ov v) (Qv a b v) :=
  Submodule.span (Ov v) (lv v '' (M : Set (Quat a b)))

variable {M : Submodule (OInt Fc) (Quat a b)} {v : Place Fc}

theorem ev_eq (v : Place Fc) (s : OInt Fc) : ev v s = algebraMap (OInt Fc) (Kv v) s :=
  (IsScalarTower.algebraMap_apply (OInt Fc) Fc (Kv v) s).symm

theorem lv_mem_cpl {x : Quat a b} (hx : x ∈ M) : lv v x ∈ cpl M v :=
  Submodule.subset_span ⟨x, hx, rfl⟩

theorem smul_mem_cpl {c : Kv v} (hc : ‖c‖ ≤ 1) {x : Qv a b v} (hx : x ∈ cpl M v) :
    c • x ∈ cpl M v := (cpl M v).smul_mem (ov c hc) hx

theorem norm_add_le' {x y : Kv v} {c : ℝ} (hx : ‖x‖ ≤ c) (hy : ‖y‖ ≤ c) : ‖x + y‖ ≤ c :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

/-- Induction principle for the completion of a lattice. -/
theorem cpl_ind {P : Qv a b v → Prop} (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hsm : ∀ c : Kv v, ‖c‖ ≤ 1 → ∀ x, P x → P (c • x)) (hM : ∀ x ∈ M, P (lv v x))
    {x : Qv a b v} (hx : x ∈ cpl M v) : P x := by
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨y, hy, rfl⟩ := hx; exact hM y hy
  | zero => exact h0
  | add x y _ _ hx hy => exact hadd x y hx hy
  | smul c x _ hx => exact hsm c (norm_ov c) x hx

theorem cpl_mono {N : Submodule (OInt Fc) (Quat a b)} (h : M ≤ N) : cpl M v ≤ cpl N v :=
  Submodule.span_mono (Set.image_mono h)

/-- A global inclusion up to a scalar passes to completions. -/
theorem cpl_smul_le {N : Submodule (OInt Fc) (Quat a b)} {d : OInt Fc} (h : ∀ x ∈ M, d • x ∈ N)
    {x : Qv a b v} (hx : x ∈ cpl M v) : ev v d • x ∈ cpl N v :=
  cpl_ind (P := fun x => ev v d • x ∈ cpl N v) (by simp) (fun x y hx hy => by
    rw [smul_add]; exact add_mem hx hy) (fun c hc x hx => by
    rw [smul_comm]; exact smul_mem_cpl hc hx) (fun x hx => by
    rw [← lv_osm]; exact lv_mem_cpl (h x hx)) hx

theorem co_le_of_mem_cpl_std {x : Qv a b v} (hx : x ∈ cpl std v) (i : Fin 4) : ‖co x i‖ ≤ 1 := by
  refine cpl_ind (P := fun x => ‖co x i‖ ≤ 1) (by simp [co_zero]) (fun x y hx hy => ?_)
    (fun c hc x hx => ?_) (fun x hx => ?_) hx
  · rw [co_add]; exact norm_add_le' hx hy
  · rw [co_smul', smul_eq_mul, norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans hx
  · obtain ⟨r, hr⟩ := of_mem_std hx i
    rw [co_qmap, ← hr]
    change ‖ev v r‖ ≤ 1
    rw [ev_eq]; exact norm_algebraMap_le_one v r

theorem lv_bv (i : Fin 4) : lv v (bv i : Quat a b) = bv i := by
  rw [← ofCo_co (lv v _), bv, bv]; congr 1; ext j
  rw [co_qmap, co_ofCo, Pi.single_apply, Pi.single_apply]; split_ifs <;> simp

theorem mem_cpl_of_bv (h : ∀ i, (bv i : Qv a b v) ∈ cpl M v) {x : Qv a b v}
    (hx : ∀ i, ‖co x i‖ ≤ 1) : x ∈ cpl M v := by
  rw [← sum_bv x]
  exact sum_mem fun i _ => smul_mem_cpl (hx i) (h i)

theorem mem_cpl_std {x : Qv a b v} (hx : ∀ i, ‖co x i‖ ≤ 1) : x ∈ cpl std v :=
  mem_cpl_of_bv (fun i => by rw [← lv_bv]; exact lv_mem_cpl (bv_mem_std i)) hx

/-- A full lattice. -/
structure IsLat (M : Submodule (OInt Fc) (Quat a b)) : Prop where
  fg : M.FG
  span : Submodule.span Fc (M : Set (Quat a b)) = ⊤

theorem isLat_of_isOrder (h : IsOrder M) : IsLat M := ⟨h.fg, h.span⟩

theorem IsLat.smul (hM : IsLat M) {I : Ideal (OInt Fc)} (hI : I ≠ ⊥) : IsLat (I • M) := by
  refine ⟨Submodule.FG.smul (IsNoetherian.noetherian I) hM.fg, eq_top_iff.2 ?_⟩
  obtain ⟨r, hr, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  rw [← hM.span, Submodule.span_le]
  intro x hx
  have : (r : Fc) • x ∈ Submodule.span Fc ((I • M : Submodule (OInt Fc) (Quat a b)) : Set (Quat a b)) :=
    Submodule.subset_span (by rw [← osm]; exact Submodule.smul_mem_smul hr hx)
  exact (Submodule.smul_mem_iff _ (coe_ne hr0)).1 this

theorem IsLat.bdd (hM : IsLat M) (v : Place Fc) : ∃ R : ℝ, ∀ x ∈ cpl M v, ‖co x‖ ≤ R := by
  obtain ⟨d, hd, h⟩ := exists_le_std hM.fg
  have hp : 0 < ‖ev v d‖ := norm_pos_iff.2 (ev_ne hd)
  refine ⟨‖ev v d‖⁻¹, fun x hx => (pi_norm_le_iff_of_nonneg (inv_nonneg.2 hp.le)).2 fun i => ?_⟩
  have := co_le_of_mem_cpl_std (cpl_smul_le h hx) i
  rw [co_smul', smul_eq_mul, norm_mul] at this
  rw [← one_div, le_div_iff₀' hp]; exact this

theorem IsLat.nbhd (hM : IsLat M) (v : Place Fc) :
    ∃ r : ℝ, 0 < r ∧ ∀ x : Qv a b v, ‖co x‖ ≤ r → x ∈ cpl M v := by
  obtain ⟨d, hd, h⟩ := exists_std_le hM.span
  have hp : 0 < ‖ev v d‖ := norm_pos_iff.2 (ev_ne hd)
  refine ⟨_, hp, fun x hx => ?_⟩
  have : (ev v d)⁻¹ • x ∈ cpl std v := mem_cpl_std fun i => by
    rw [co_smul', smul_eq_mul, norm_mul, norm_inv, inv_mul_le_iff₀ hp, mul_one]
    exact (norm_le_pi_norm _ i).trans hx
  have h2 := cpl_smul_le h this
  rwa [smul_inv_smul₀ (ev_ne (v := v) hd)] at h2

/-! ### Local-global -/

theorem norm_ev_le_pow {r : OInt Fc} {n : ℕ} :
    ‖ev v r‖ ≤ ‖ev v (unif v)‖ ^ n ↔ r ∈ v.asIdeal ^ n := by
  rw [ev_eq, ev_eq, ← norm_pow, Valued.toNormedField.norm_le_iff, valued_unif_pow, valued_algebraMap]
  exact v.intValuation_le_pow_iff_mem r _

theorem norm_unif_pos : 0 < ‖ev v (unif v)‖ := by rw [ev_eq]; exact norm_pos_iff.2 (unif_ne_zero v)

/-- Elements with a fixed denominator that are small at `v` lie in `M` up to a scalar
prime to `v`. -/
theorem exists_small (hM : IsLat M) (v : Place Fc) {d : OInt Fc} (hd : d ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y : Quat a b, d • y ∈ M → (∀ i, ‖co (lv v y) i‖ ≤ ε) →
      ∃ t : OInt Fc, t ∉ v.asIdeal ∧ t • y ∈ M := by
  obtain ⟨f, hf, hfM⟩ := exists_le_std hM.fg
  obtain ⟨e, he, heM⟩ := exists_std_le hM.span
  obtain ⟨n, t, ht, hdiv⟩ := exists_split v (mul_ne_zero (mul_ne_zero hd hf) he)
  have hp : 0 < ‖ev v f * ev v d‖ := norm_pos_iff.2 (mul_ne_zero (ev_ne hf) (ev_ne hd))
  refine ⟨‖ev v (unif v)‖ ^ n / ‖ev v f * ev v d‖, div_pos (pow_pos norm_unif_pos _) hp,
    fun y hy hs => ⟨t, ht, ?_⟩⟩
  have key : ∀ i, ∃ r : OInt Fc, ((d * f * e : OInt Fc) : Fc) * r = co (t • f • d • y) i := fun i => by
    obtain ⟨r, hr⟩ := of_mem_std (hfM _ hy) i
    have hrn : r ∈ v.asIdeal ^ n := by
      rw [← norm_ev_le_pow, show ev v r = ev v f * ev v d * co (lv v y) i by
        rw [ev, hr, ← co_qmap (algebraMap Fc (Kv v)), lv_osm, lv_osm, co_smul', co_smul',
          smul_eq_mul, smul_eq_mul, mul_assoc], norm_mul, ← le_div_iff₀' hp]
      exact hs i
    obtain ⟨q, hq⟩ := hdiv r hrn
    refine ⟨q, ?_⟩
    rw [osm t, co_smul', ← hr, smul_eq_mul]
    exact_mod_cast congrArg (fun s : OInt Fc => (s : Fc)) hq.symm
  choose r hr using key
  let z : Quat a b := ofCo fun i => (r i : Fc)
  have hz : z ∈ std := mem_std fun i => ⟨r i, by rw [co_ofCo]⟩
  have : (d * f * e) • z = t • f • d • y := by
    apply (QuaternionAlgebra.linearEquivTuple a 0 b).injective
    ext i
    change co ((d * f * e) • z) i = co (t • f • d • y) i
    rw [osm, co_smul', co_ofCo, ← hr]; rfl
  have h2 : (d * f) • e • z = (d * f) • t • y := by
    rw [← mul_smul, this, smul_smul, smul_smul, smul_smul]; congr 1; ring
  rw [← smul_cancel (mul_ne_zero hd hf) h2]
  exact heM z hz

/-- Every element of the completion is close to a global element. -/
theorem exists_approx {x : Qv a b v} (hx : x ∈ cpl M v) {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ M, ∀ i, ‖co (x - lv v y) i‖ ≤ ε := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨y, hy, fun i => by simpa [co_zero] using hε.le⟩
  | zero => exact ⟨0, zero_mem _, fun i => by simpa [co_zero] using hε.le⟩
  | add x x' _ _ hx hx' =>
    obtain ⟨y, hy, h⟩ := hx
    obtain ⟨y', hy', h'⟩ := hx'
    refine ⟨y + y', add_mem hy hy', fun i => ?_⟩
    rw [map_add, add_sub_add_comm, co_add]; exact norm_add_le' (h i) (h' i)
  | smul c x _ hx =>
    obtain ⟨y, hy, h⟩ := hx
    set B := ‖co (lv v y)‖ + 1
    have hB : 0 < B := by positivity
    obtain ⟨r, hr⟩ := exists_int_near v (norm_ov c) (div_pos hε hB)
    rw [← ev_eq] at hr
    refine ⟨r • y, M.smul_mem r hy, fun i => ?_⟩
    have e : c • x - lv v (r • y) = (c : Kv v) • (x - lv v y) + ((c : Kv v) - ev v r) • lv v y := by
      rw [vsm, lv_osm, smul_sub, sub_smul]; abel
    rw [e, co_add, co_smul', co_smul', smul_eq_mul, smul_eq_mul]
    refine norm_add_le' ?_ ?_
    · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (norm_ov c)).trans (h i)
    · rw [norm_mul, norm_sub_rev]
      calc _ ≤ ε / B * B := mul_le_mul hr.le ((norm_le_pi_norm _ i).trans (by simp [B]))
            (norm_nonneg _) (by positivity)
        _ = ε := div_mul_cancel₀ _ hB.ne'

/-- If `x` lies in the completion of `M` at `v`, some multiple of `x` prime to `v` lies in
`M`. -/
theorem exists_of_mem_cpl (hM : IsLat M) {x : Quat a b} (hx : lv v x ∈ cpl M v) :
    ∃ t : OInt Fc, t ∉ v.asIdeal ∧ t • x ∈ M := by
  obtain ⟨d, hd, hdx⟩ := exists_mem_of_span hM.span x
  obtain ⟨ε, hε, h⟩ := exists_small hM v hd
  obtain ⟨y, hy, hxy⟩ := exists_approx hx hε
  obtain ⟨t, ht, hty⟩ := h (x - y) (by rw [smul_sub]; exact sub_mem hdx (M.smul_mem _ hy))
    (by rwa [map_sub])
  refine ⟨t, ht, ?_⟩
  rw [smul_sub, sub_eq_add_neg] at hty
  simpa using add_mem hty (M.smul_mem t hy)

theorem mem_cpl_of_smul {t : OInt Fc} (ht : t ∉ v.asIdeal) {x : Quat a b} (hx : t • x ∈ M) :
    lv v x ∈ cpl M v := by
  have h1 : ‖ev v t‖ = 1 := by rw [ev_eq]; exact (norm_algebraMap_eq_one v t).2 ht
  have h0 : ev v t ≠ 0 := norm_ne_zero_iff.1 (by rw [h1]; exact one_ne_zero)
  have h2 : ev v t • lv v x ∈ cpl M v := lv_osm v t x ▸ lv_mem_cpl (v := v) hx
  have := smul_mem_cpl (c := (ev v t)⁻¹) (by rw [norm_inv, h1, inv_one]) h2
  rwa [inv_smul_smul₀ h0] at this

/-- **Local-global principle.** -/
theorem inOS_iff (hM : IsLat M) (W : Set (Place Fc)) (x : Quat a b) :
    InOS M W x ↔ ∀ v, v ∉ W → lv v x ∈ cpl M v := by
  constructor
  · rintro ⟨s, hs, hx⟩ v hv
    exact mem_cpl_of_smul (fun h => hv (hs.2 v h)) hx
  · intro h
    obtain ⟨d, hd, hdx⟩ := exists_mem_of_span hM.span x
    have hJ : cond M x ≠ ⊥ := fun e => hd (by
      have := mem_cond.2 hdx; rwa [e, Ideal.mem_bot] at this)
    obtain ⟨s, hs, hW⟩ := exists_supp (W := W) hJ fun v hv hle => by
      obtain ⟨t, ht, htx⟩ := exists_of_mem_cpl hM (h v hv)
      exact ht (hle htx)
    exact ⟨s, hW, hs⟩

theorem inIOS_iff (hM : IsLat M) (W : Set (Place Fc)) {I : Ideal (OInt Fc)} (hI : I ≠ ⊥)
    (x : Quat a b) : InIOS M W I x ↔ ∀ v, v ∉ W → lv v x ∈ cpl (I • M) v :=
  inOS_iff (hM.smul hI) W x

theorem finite_not_mem_cpl (hM : IsLat M) (x : Quat a b) :
    {v : Place Fc | lv v x ∉ cpl M v}.Finite := by
  obtain ⟨d, hd, hdx⟩ := exists_mem_of_span hM.span x
  exact (Ideal.finite_factors (span_ne_bot hd)).subset fun v hv =>
    Ideal.dvd_span_singleton.2 (by_contra fun h => hv (mem_cpl_of_smul h hdx))

/-! ### Ideal multiples -/

/-- The completion of `I • M` is `gen v I • cpl M v`. -/
theorem mem_cpl_smul {I : Ideal (OInt Fc)} (hI : I ≠ ⊥) {x : Qv a b v} :
    x ∈ cpl (I • M) v ↔ ∃ y ∈ cpl M v, x = gen v I • y := by
  have hg := norm_pos_iff.2 (gen_ne_zero v I)
  constructor
  · intro hx
    refine cpl_ind (P := fun x => ∃ y ∈ cpl M v, x = gen v I • y) ⟨0, zero_mem _, by simp⟩
      ?_ ?_ ?_ hx
    · rintro _ _ ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩; exact ⟨_, add_mem hy hz, (smul_add _ _ _).symm⟩
    · rintro c hc _ ⟨y, hy, rfl⟩; exact ⟨_, smul_mem_cpl hc hy, smul_comm _ _ _⟩
    · intro z hz
      induction hz using Submodule.smul_induction_on' with
      | smul r hr w hw =>
        refine ⟨(ev v r / gen v I) • lv v w, smul_mem_cpl ?_ (lv_mem_cpl hw), ?_⟩
        · rw [norm_div, div_le_one hg, ev_eq]; exact (norm_le_gen_iff v r I).2 (le_maxPow v I hr)
        · rw [lv_osm, smul_smul, mul_div_cancel₀ _ (gen_ne_zero v I)]
      | add z _ w _ hz hw =>
        obtain ⟨y, hy, e⟩ := hz; obtain ⟨y', hy', e'⟩ := hw
        exact ⟨_, add_mem hy hy', by rw [map_add, e, e', smul_add]⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨r, hr, e⟩ := exists_norm_eq_gen v hI
    rw [← ev_eq] at e
    have hr0 : ev v r ≠ 0 := norm_pos_iff.1 (e ▸ hg)
    have h1 : ev v r • y ∈ cpl (I • M) v := cpl_smul_le (fun _ => Submodule.smul_mem_smul hr) hy
    have := smul_mem_cpl (c := gen v I / ev v r) (by rw [norm_div, e, div_self hg.ne']) h1
    rwa [smul_smul, div_mul_cancel₀ _ hr0] at this

end

end KernelCore.Group
