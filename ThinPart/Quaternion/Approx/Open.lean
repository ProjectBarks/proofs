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

-- Copied from an earlier Lean development on quaternion groups from the same proof search.

public import ThinPart.Quaternion.Approx.Filt
public import ThinPart.Quaternion.Approx.Lat

@[expose] public section

set_option linter.all false

/-!
# Openness of the closure of `Γ_V`
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace GapTheory.QF.Approx

open NumberField IsDedekindDomain
open GapTheory.QF.Algebra (Q sc coord Bd bd_zero exists_bd emb pi norm_pi_pos qinv mul_qinv qinv_mul
  sc_mul mul_sc)

variable {k : Type} [Field k] [NumberField k]

namespace Ctx

variable {X : Ctx k} {V : Finset (Place k)}

variable (X) in
/-- The group of elements integral outside `W`. -/
def gam (W : Set (Place k)) : Subgroup X.G where
  carrier := {g | Gam W g}
  one_mem' v _ := at_one v
  mul_mem' ha hb v hv := (ha v hv).mul1 (hb v hv)
  inv_mem' ha v hv := (ha v hv).star

theorem mem_gam {W : Set (Place k)} {g : X.G} : g ∈ X.gam W ↔ ∀ v ∉ W, At v 1 g.val := Iff.rfl

/-! ### Conjugation -/

theorem nrd_cj {c : X.D} (hc : nrd c ≠ 0) (x : X.D) : nrd (cj c x) = nrd x := by
  rw [cj, nrd_mul, nrd_mul, GapTheory.QF.Algebra.nrd_qinv]; field_simp

/-- Conjugation by `c` on `G`. -/
def cjG (c : X.D) (hc : nrd c ≠ 0) : X.G →* X.G where
  toFun g := ⟨cj c g.val, by rw [nrd_cj hc, g.norm_eq]⟩
  map_one' := SL1.ext (by simp [cj, mul_qinv hc])
  map_mul' g h := SL1.ext (by
    change cj c (g.val * h.val) = cj c g.val * cj c h.val
    simp only [cj, mul_assoc]
    rw [← mul_assoc (qinv c), qinv_mul hc, one_mul])

@[simp] theorem val_cjG (c : X.D) (hc : nrd c ≠ 0) (g : X.G) : (cjG c hc g).val = cj c g.val :=
  rfl

theorem cj_mul {c d : X.D} (hc : nrd c ≠ 0) (hd : nrd d ≠ 0) (x : X.D) :
    cj (c * d) x = cj c (cj d x) := by
  have : qinv (c * d) = qinv d * qinv c := by
    have h1 := mul_qinv (x := c * d) (by rw [nrd_mul]; exact mul_ne_zero hc hd)
    have h2 : qinv d * qinv c * (c * d) = 1 := by
      rw [mul_assoc, ← mul_assoc (qinv c), qinv_mul hc, one_mul, qinv_mul hd]
    calc qinv (c * d) = qinv d * qinv c * (c * d) * qinv (c * d) := by rw [h2, one_mul]
      _ = _ := by rw [mul_assoc, h1, mul_one]
  simp only [cj, this, mul_assoc]

theorem cj_sub_one {c : X.D} (hc : nrd c ≠ 0) (x : X.D) : cj c x - 1 = cj c (x - 1) := by
  rw [cj, cj, mul_sub, sub_mul, mul_one, mul_qinv hc]

/-- A power of `γ` whose conjugates by the `c i` satisfy prescribed bounds. -/
theorem exists_pow_cj {ι : Type} [Fintype ι] (γ : X.G) (c : ι → X.D) (hc : ∀ i, nrd (c i) ≠ 0)
    (W : Finset (Place k)) (hγ : ∀ v ∈ W, At v 1 γ.val) (t : Place k → ℝ)
    (ht : ∀ v ∈ W, 0 < t v) :
    ∃ N, 0 < N ∧ ∀ i, ∀ v ∈ W, At v (t v) (cj (c i) (γ ^ N).val - 1) := by
  classical
  have : ∀ (i : ι) (v : W), ∃ s > 0, ∀ y : X.D, At v.1 s y → At v.1 (t v) (cj (c i) y) :=
    fun i v => by
      obtain ⟨s, hs, h⟩ := exists_conj_bd (X.loc v (c i)) (X.loc v (qinv (c i))) (ht v v.2)
      exact ⟨s, hs, fun y hy => by unfold At cj; rw [map_mul, map_mul]; exact h _ hy⟩
  choose s hs hsv using this
  obtain ⟨ε, hε, hεv⟩ := exists_pos_le Finset.univ (fun p : ι × W => s p.1 p.2)
    fun p _ => hs _ _
  obtain ⟨N, hN, h⟩ := exists_pow_deep (X := X) W hε
  exact ⟨N, hN, fun i v hv => by
    rw [cj_sub_one (hc i)]
    exact hsv i ⟨v, hv⟩ _ ((h γ hγ v hv).mono (hεv (i, ⟨v, hv⟩) (Finset.mem_univ _)))⟩

/-! ### Spanning families -/

variable (X) in
/-- `ℤ`-generators of the pure part of the standard order. -/
def pgen (p : Fin 4 × BI k) : X.D := pure (X.gen p)

variable (X) in
def pureLin : X.D →ₗ[ℤ] X.D :=
  AddMonoidHom.toIntLinearMap ⟨⟨pure, by ext <;> simp⟩, pure_add⟩

theorem mem_span_pgen {x : X.D} (hx : x.re = 0) (h : InO x) :
    x ∈ Submodule.span ℤ (Set.range X.pgen) := by
  have := Submodule.mem_map_of_mem (f := X.pureLin) (mem_span_gen h)
  rw [Submodule.map_span, ← Set.range_comp] at this
  change pure x ∈ _ at this
  rwa [pure_of_re hx] at this

/-- Finitely many conjugates of a nonzero pure quaternion span over `ℚ`. -/
theorem exists_conj_span {x : X.D} (hx : x.re = 0) (h0 : x ≠ 0) :
    ∃ (n : ℕ) (c : Fin n → X.D), (∀ i, nrd (c i) ≠ 0) ∧
      ∀ y : X.D, y.re = 0 → y ∈ Submodule.span ℚ (Set.range fun i => cj (c i) x) := by
  let S : Set X.D := {y | ∃ c, nrd c ≠ 0 ∧ y = cj c x}
  have hS : ∀ c y : X.D, c ≠ 0 → y ∈ Submodule.span ℚ S → cj c y ∈ Submodule.span ℚ S := by
    intro c y hc hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨d, hd, rfl⟩ := hy
      exact Submodule.subset_span ⟨c * d, by rw [nrd_mul]; exact mul_ne_zero (X.div c hc) hd,
        (cj_mul (X.div c hc) hd x).symm⟩
    | zero => simp [cj]
    | add y z _ _ hy hz => rw [cj_add]; exact add_mem hy hz
    | smul q y _ hy =>
      rw [← algebraMap_smul k q y, cj_smul, algebraMap_smul]; exact Submodule.smul_mem _ q hy
  have hxS : x ∈ Submodule.span ℚ S :=
    Submodule.subset_span ⟨1, by simp, by simp [cj, qinv]⟩
  have : Module.Finite ℚ X.D := Module.Finite.trans k X.D
  obtain ⟨f, hf, hfe, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ S
  choose c hc hcx using hf
  refine ⟨_, c, hc, fun y hy => ?_⟩
  simp only [← hcx, hfe]
  exact mem_of_stable X.div _ hS X.a_ne hx h0 hxS hy

/-- A `ℚ`-spanning family spans some level. -/
theorem exists_spans (μ : Mod V) {n : ℕ} (Z : Fin n → X.D) (hZ : ∀ i, Z i ∈ X.Lv μ 0)
    (h : ∀ p, X.pgen p ∈ Submodule.span ℚ (Set.range Z)) :
    ∃ δ, (X.filt μ).Spans Z δ := by
  obtain ⟨d, hd, hdp⟩ := exists_nsmul_mem_span_fin _ h
  have hd0 : (d : k) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  obtain ⟨δ, hδ⟩ := μ.exists_t_le (fun v => nv v d) fun v _ => nv_pos v hd0
  obtain ⟨ε, hε, hεv⟩ := μ.exists_le_t (δ + 1)
  refine ⟨δ, fun y hy => ?_⟩
  have hy : y ∈ X.Lv μ δ := hy
  let z : X.D := (d : k)⁻¹ • y
  have hz : (d : k) • z = y := smul_inv_smul₀ hd0 y
  have hzre : z.re = 0 := by simp [z, hy.1]
  have hz1 : ∀ v ∈ V, At v 1 z := fun v hv => by
    rw [← at_smul_iff hd0, hz, mul_one]; exact (hy.2 v hv).mono (hδ v hv)
  obtain ⟨z', hz'O, hz'⟩ := exists_inO_near V hz1 hε
  have hmem : d • pure z' ∈ Submodule.span ℤ (Set.range Z) := by
    refine (Submodule.span_le (p := (Submodule.span ℤ (Set.range Z)).comap
      (d • (LinearMap.id : X.D →ₗ[ℤ] X.D)))).2 ?_ (mem_span_pgen (pure_re z') fun v => (hz'O v).pure)
    rintro _ ⟨p, rfl⟩; exact hdp p
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hmem
  set m : ℕ := μ.M ^ (δ + 1)
  have hm : (m : ℤ) ≠ 0 := by exact_mod_cast (pow_pos μ.pos _).ne'
  refine ⟨fun i => (a i % m).toNat, ?_⟩
  change y - ∑ i, (a i % m).toNat • Z i ∈ X.Lv μ (δ + 1)
  have e1 : y - d • pure z' ∈ X.Lv μ (δ + 1) := by
    refine ⟨by rw [nsmul_eq]; simp [hy.1], fun v hv => ?_⟩
    have := (hz' v hv).pure
    rw [pure_sub, pure_of_re hzre] at this
    rw [nsmul_eq, ← hz, ← smul_sub]
    exact (this.smul_le (itg_nat d v)).mono (hεv v hv)
  have e2 : ∑ i, (a i / m) • m • Z i ∈ X.Lv μ (δ + 1) := sum_mem fun i _ =>
    zsmul_mem (show m • Z i ∈ X.Lv μ (δ + 1) by
      rw [nsmul_eq, Nat.cast_pow]
      simpa using (smul_mem_L_iff μ 0 (δ + 1) _).2 (hZ i)) _
  convert add_mem e1 e2 using 1
  rw [← ha, sub_add, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← natCast_zsmul, ← natCast_zsmul, Int.toNat_of_nonneg (Int.emod_nonneg _ hm), smul_smul,
    ← sub_smul, mul_comm (a i / m)]
  congr 1
  linarith [Int.emod_add_mul_ediv (a i) m]

/-- Scaling a spanning family by `M ^ j` times a unit. -/
theorem spans_scale (μ : Mod V) {n δ : ℕ} {Z : Fin n → X.D} (h : (X.filt μ).Spans Z δ) (j : ℕ)
    {u : k} (hu : Mod.IsU V u) (hu0 : u ≠ 0) :
    (X.filt μ).Spans (fun i => ((μ.M : k) ^ j * u) • Z i) (j + δ) := by
  intro y hy
  have hy : y ∈ X.Lv μ (δ + j) := by rw [add_comm]; exact hy
  set w := ((μ.M : k) ^ j * u)
  have hw : ∀ r y, w • y ∈ X.Lv μ (r + j) ↔ y ∈ X.Lv μ r := fun r y => by
    rw [mul_smul, smul_mem_L_iff, unit_smul_mem_L_iff μ r hu hu0]
  have hw0 : w ≠ 0 := mul_ne_zero (pow_ne_zero _ μ.M_ne) hu0
  obtain ⟨a, ha⟩ := h (w⁻¹ • y) ((hw δ _).1 (by rwa [smul_inv_smul₀ hw0]))
  refine ⟨a, ?_⟩
  have := (hw (δ + 1) _).2 ha
  rw [smul_sub, smul_inv_smul₀ hw0, Finset.smul_sum] at this
  simp only [smul_comm w (_ : ℕ)] at this
  change _ ∈ X.Lv μ (j + δ + 1)
  rwa [show j + δ + 1 = δ + 1 + j by omega]

/-! ### Openness -/

/-- **Openness.** If `γ` is integral outside `S` and no positive power of `γ` is scalar, the
closure of the elements integral outside `S ∪ V` is open on `V`. -/
theorem exists_open (S V : Finset (Place k)) (hV : Disjoint V S) {γ : X.G}
    (hγ : γ ∈ X.gam ↑S) (hinf : ∀ n, 0 < n → pure (γ ^ n).val ≠ 0) :
    ∃ A, ∀ g : X.G, (∀ v ∈ V, X.toLoc v g ∈ X.K v A) → ∀ e,
      ∃ x ∈ X.gam (↑S ∪ ↑V), ∀ v ∈ V, X.toLoc v (g⁻¹ * x) ∈ X.K v e := by
  classical
  rcases V.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, fun _ _ _ => ⟨1, one_mem _, by simp⟩⟩
  let μ := Mod.mk' V
  obtain ⟨s, hs, hsv⟩ := μ.exists_le_t 2
  have hγV : ∀ v ∈ V, At v 1 γ.val := fun v hv => hγ v (Finset.disjoint_left.1 hV hv)
  obtain ⟨n, c, hc, hspan⟩ := exists_conj_span (pure_re _) (hinf 1 one_pos)
  rw [pow_one] at hspan
  let W : Finset (Place k) := V ∪ (Finset.univ.biUnion fun i =>
    (finite_not_at (c i)).toFinset ∪ (finite_not_at (qinv (c i))).toFinset) \ S
  have hW : ∀ v ∈ W, v ∉ S := fun v hv => by
    rcases Finset.mem_union.1 hv with h | h
    · exact Finset.disjoint_left.1 hV h
    · exact (Finset.mem_sdiff.1 h).2
  obtain ⟨N, hN, hNv⟩ := exists_pow_cj γ (fun o : Option (Fin n) => o.elim 1 c)
    (fun o => by cases o <;> simp [hc]) W (fun v hv => hγ v (hW v hv))
    (fun _ => min s 1) fun _ _ => lt_min hs one_pos
  set γ₁ := γ ^ N
  have hγ₁F : γ₁ ∈ X.Fv μ 2 := mem_F.2 fun v hv => by
    have := hNv none v (Finset.mem_union_left _ hv)
    simp only [Option.elim, cj, qinv, nrd_one, inv_one, one_smul, star_one, one_mul,
      mul_one] at this
    exact this.mono ((min_le_left _ _).trans (hsv v hv))
  let h : Fin n → X.G := fun i => cjG (c i) (hc i) γ₁
  have hh : ∀ i, ∀ v ∈ W, At v (min s 1) ((h i).val - 1) := fun i => hNv (some i)
  have hH : ∀ i, h i ∈ X.gam (↑S ∪ ↑V) := fun i v hv => by
    simp only [Set.mem_union, Finset.mem_coe, not_or] at hv
    by_cases hvW : v ∈ W
    · simpa using ((hh i v hvW).mono (min_le_right _ _)).add (at_one v)
    · have h1 : At v 1 (c i) ∧ At v 1 (qinv (c i)) := by
        by_contra hn
        refine hvW (Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨Finset.mem_biUnion.2
          ⟨i, Finset.mem_univ _, ?_⟩, hv.1⟩))
        rw [not_and_or] at hn
        simpa using hn
      exact (h1.1.mul1 ((pow_mem hγ N) v hv.1)).mul1 h1.2
  have hF : ∀ i, h i ∈ X.Fv μ 2 := fun i => mem_F.2 fun v hv =>
    (hh i v (Finset.mem_union_left _ hv)).mono ((min_le_left _ _).trans (hsv v hv))
  have hvec : ∀ i, pure (h i).val = cj (c i) (pure γ₁.val) := fun i => pure_cj _ _ (hc i)
  -- The conjugates span some level.
  obtain ⟨δ, hδ⟩ := exists_spans μ (fun i => pure (h i).val)
    (fun i => (X.filt μ).L_anti (Nat.zero_le 2) ((X.filt μ).vec_mem 2 _ le_rfl (hF i)))
    fun p => by
      set l := (pw γ.val.re (bil (pure γ.val) (pure γ.val)) N).2
      have hl : pure γ₁.val = l • pure γ.val := by
        rw [show γ₁.val = γ.val ^ N from val_pow γ N, pure_pow]
      have hl0 : l ≠ 0 := fun e => hinf _ (hN) (by
        change pure γ₁.val = 0; rw [hl, e, zero_smul])
      have := hspan (l⁻¹ • X.pgen p) (by simp [pgen])
      have hle : Submodule.span ℚ (Set.range fun i => cj (c i) (pure γ.val)) ≤
          (Submodule.span ℚ (Set.range fun i => pure (h i).val)).comap
            ((l • (LinearMap.id : X.D →ₗ[k] X.D)).restrictScalars ℚ) := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨i, rfl⟩
        exact Submodule.subset_span ⟨i, by simp only [hvec, hl, cj_smul]; rfl⟩
      have := hle this
      simpa [hl0] using this
  -- Deepen.
  have hre : ∀ v ∈ V, nv v (γ₁.val.re - 1) ≤ μ.t 2 v := fun v hv =>
    re_sub_one γ₁ ▸ (mem_F.1 hγ₁F v hv).re
  have hbil : ∀ v ∈ V, nv v (bil (pure γ₁.val) (pure γ₁.val)) ≤ μ.t 2 v := fun v hv =>
    (at_bil (pure_sub_one γ₁ ▸ (mem_F.1 hγ₁F v hv).pure)).trans
      (mul_le_of_le_one_left (μ.t_pos 2 v).le (μ.t_le_one 2 v))
  obtain ⟨m, u, -, hu, hu0, hm⟩ := μ.exists_deepen hre hbil hne (δ + 2)
  have hm' := hm _ (pure_re γ₁.val) rfl
  rw [sc_add_pure] at hm'
  have hvec' : (fun i => pure (h i ^ m).val) =
      fun i => ((μ.M : k) ^ (δ + 2) * u) • pure (h i).val := funext fun i => by
    rw [hvec, ← cj_smul, ← hm', ← val_pow γ₁ m, ← pure_cj _ _ (hc i)]
    change pure (cjG (c i) (hc i) γ₁ ^ m).val = _
    rw [← map_pow]; rfl
  have hS := spans_scale μ hδ (δ + 2) hu hu0
  rw [← hvec'] at hS
  have hF' : ∀ i, h i ^ m ∈ X.Fv μ (δ + 2) := fun i =>
    (X.filt μ).mem_F _ _ (pow_mem (hF i) _) (by
      change (fun i => pure (h i ^ m).val) i ∈ X.Lv μ (δ + 2)
      rw [hvec']; dsimp only; rw [mul_smul]

      have := (smul_mem_L_iff μ 0 (δ + 2) _).2 ((unit_smul_mem_L_iff μ 0 hu hu0 _).2
        ((X.filt μ).L_anti (Nat.zero_le 2) ((X.filt μ).vec_mem 2 _ le_rfl (hF i))))
      rwa [zero_add] at this)
  obtain ⟨A, hA⟩ := exists_common V (fun v A => ‖pi v‖ ^ A ≤ μ.t (δ + 2 + δ) v)
    (fun v _ _ h h' => (pow_pi_anti v h).trans h') fun v _ => exists_pow_pi_le v (μ.t_pos _ v)
  refine ⟨A, fun g hg e => ?_⟩
  obtain ⟨e', he'⟩ := μ.exists_t_le (fun v => ‖pi v‖ ^ e) fun v _ => pow_pos (norm_pi_pos v) e
  obtain ⟨x, hx, hxg⟩ := Filt.fill (P := X.filt μ) (r := δ + 2) (δ := δ)
    (show 2 ≤ δ + 2 by omega) (show δ + 0 + 1 < δ + 2 by omega) _ (fun i => h i ^ m)
    (fun i => pow_mem (hH i) _) hF' hS
    (g := g) (mem_F.2 fun v hv => (toLoc_mem_K.1 (hg v hv)).2.mono (hA v hv)) e'
  refine ⟨x, hx, fun v hv => ?_⟩
  have : g⁻¹ * x ∈ X.Fv μ e' := by simpa using inv_mem (show x⁻¹ * g ∈ X.Fv μ e' from hxg)
  exact mem_cong_of_le (pow_pi_le_one v e) (by
    have := (mem_F.1 this v hv).mono (he' v hv)
    unfold At at this; rwa [map_sub, map_one] at this)

end Ctx

end GapTheory.QF.Approx

end
