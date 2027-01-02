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

public import ThinPart.Shared.Tm.Calib

@[expose] public section

set_option linter.all false

set_option autoImplicit false
set_option linter.all false

namespace Shared.Tm

open Module Finset Real OrbitGeom.Tor
open OrbitGeom.Tor (pure)
open scoped Classical

noncomputable section

open AddSubgroup MeasureTheory

section gen
variable {A B V Ω ι ν κ : Type} [AddCommGroup A] [Module.Free ℤ A] [Module.Finite ℤ A]
  [AddCommGroup B] [Module.Free ℤ B] [Module.Finite ℤ B] [AddCommGroup V] [Module ℝ V]
  [Fintype Ω] [Fintype ι] [Fintype ν] [Fintype κ]

/-- **Minkowski's theorem** as a lower bound for the covolume. -/
theorem le_adet {C : κ → κ → ℝ} (hC : adet C ≠ 0) {a : ℝ} (ha : 0 < a)
    (h : ∀ c : κ → ℤ, ‖rowE C c‖ < a → c = 0) : a ^ Fintype.card κ ≤ adet C := by
  by_contra hlt
  push Not at hlt
  let b : Basis κ ℝ (κ → ℝ) := basisOfLinearIndependentOfCardEqFinrank' C
    (Matrix.linearIndependent_rows_of_det_ne_zero (A := Matrix.of C) (abs_ne_zero.1 hC))
    (finrank_fintype_fun_eq_card ℝ).symm
  have hb : ⇑b = C := coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _
  have : Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup := by
    change Countable (Submodule.span ℤ (Set.range b)); infer_instance
  obtain ⟨⟨x, hx⟩, hx0, hxs⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    (s := Metric.ball 0 a) (ZSpan.isAddFundamentalDomain' b volume) (fun x hx => by simpa using hx)
    (convex_ball _ _) (by
      rw [ZSpan.volume_fundamentalDomain, hb, Real.volume_pi_ball _ ha, finrank_fintype_fun_eq_card,
        mul_pow, mul_comm (2 ^ _), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two,
        ENNReal.ofReal_ofNat]
      exact ENNReal.mul_lt_mul_left (by positivity) (by finiteness)
        ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hlt))
  rw [Submodule.mem_toAddSubgroup, hb, Submodule.mem_span_range_iff_exists_fun] at hx
  obtain ⟨c, rfl⟩ := hx
  exact hx0 (Subtype.ext (show rowE C c = 0 by rw [h c (mem_ball_zero_iff.1 hxs), map_zero]))

/-- The square matrix with the rows `u` followed by the rows `w`. -/
def mix (σ : ι ⊕ ν ≃ Ω) (u : ι → Ω → ℝ) (w : ν → Ω → ℝ) : ι ⊕ ν → ι ⊕ ν → ℝ :=
  fun i j => Sum.elim u w i (σ j)

theorem adet_blocks (D : ι ⊕ ν → ι ⊕ ν → ℝ) (C : ι → ι → ℝ)
    (h : Matrix.of D = Matrix.fromBlocks (Matrix.of C) 0 0 1) : adet D = adet C := by
  rw [adet, h]
  convert congrArg abs ((Matrix.det_fromBlocks_zero₂₁ (n := ν) (Matrix.of C) 0 1).trans
    (by rw [Matrix.det_one, mul_one]))
  rfl

theorem adet_mix (σ : ι ⊕ ν ≃ Ω) (u : ι → Ω → ℝ) (w : ν → Ω → ℝ) (C : ι → ι → ℝ) :
    adet (mix σ (fun i => cmb u (C i)) w) = adet C * adet (mix σ u w) := by
  let D : ι ⊕ ν → ι ⊕ ν → ℝ := Sum.elim (fun i => Sum.elim (C i) 0) fun i j =>
    Sum.elim 0 (fun j => if i = j then 1 else 0) j
  have hD : adet D = adet C := adet_blocks D C (by
    ext (i | i) (j | j) <;> simp [D, Matrix.one_apply])
  rw [← hD, ← adet_cmb]
  congr 1; ext (i | i) j
  · simp [mix, cmb, D, Fintype.sum_sum_type]
  · simp [mix, cmb, D, Fintype.sum_sum_type]

theorem mix_sum (σ : ι ⊕ ν ≃ Ω) (u : ι → Ω → ℝ) (w : ν → Ω → ℝ) (c : ι ⊕ ν → ℤ) (j : ι ⊕ ν) :
    rowE (mix σ u w) c j = ((∑ i, c (.inl i) • u i) + ∑ i, c (.inr i) • w i : Ω → ℝ) (σ j) := by
  simp [rowE, mix, Fintype.linearCombination_apply, Fintype.sum_sum_type]

theorem map_comb {W : Type} [AddCommGroup W] (e : A →+ W) {S : AddSubgroup A} (b : Basis ι ℤ S)
    (c : ι → ℤ) : e (b.equivFun.symm c) = ∑ i, c i • e (b i) := by
  rw [Basis.equivFun_symm_apply, AddSubgroup.val_finsetSum, map_sum]
  exact sum_congr rfl fun i _ => map_zsmul e _ _

/-- A lower bound for a relative covolume, obtained by completing with a complement. -/
theorem le_rv_mul {S S₁ S₂ : AddSubgroup A} {T : AddSubgroup B} {e : A →+ V} {e' : B →+ V}
    (HS : ISum S S₁ S₂) (H : Cmp e S₁ e' T) (q : V →ₗ[ℝ] (Ω → ℝ))
    (hS : vol (q.toAddMonoidHom.comp e) S ≠ 0) {a : ℝ} (ha : 0 < a)
    (h : ∀ t ∈ T, ∀ s ∈ S₂, ‖q (e' t + e s)‖ < a → t = 0 ∧ s = 0) :
    a ^ Fintype.card Ω ≤ rv e S₁ e' T * vol (q.toAddMonoidHom.comp e) S := by
  let b₁ := bas S₁
  let b₂ := bas S₂
  let bT := (bas T).reindex (finCongr H.rank)
  let σ : Fin (finrank ℤ S₁) ⊕ Fin (finrank ℤ S₂) ≃ Ω :=
    Fintype.equivOfCardEq ((finrank_eq_card_basis (HS.basis b₁ b₂)).symm.trans (card_of_vol hS).symm)
  let u := fun i => q (e (b₁ i))
  let w := fun i => q (e (b₂ i))
  let C := fam ((ch e S₁).toAddMonoidHom.comp e') bT
  have h1 : adet (mix σ u w) = vol (q.toAddMonoidHom.comp e) S := by
    rw [vol_eq _ ((HS.basis b₁ b₂).reindex σ), ← adet_equiv σ σ]
    congr 1; ext (i | i) j <;> simp [mix, fam, u, w, HS.basis_inl, HS.basis_inr]
  have h2 : (fun i => cmb u (C i)) = fun i => q (e' (bT i)) := funext fun i =>
    (map_cmb q (fam e b₁) (C i)).symm.trans (congrArg q (cmb_ch H.d (H.eq.le (mem_spn e' (bT i).2))))
  rw [rv, vol_eq _ bT, ← h1, ← adet_mix, h2, ← Fintype.card_congr σ]
  refine le_adet (by rw [← h2, adet_mix, h1]; exact mul_ne_zero (vol_eq _ bT ▸ H.pos.ne') hS) ha
    fun c hc => ?_
  obtain ⟨t0, s0⟩ := h _ (bT.equivFun.symm fun i => c (.inl i)).2 _
    (b₂.equivFun.symm fun i => c (.inr i)).2 ((pi_norm_lt_iff ha).2 fun o => by
      obtain ⟨j, rfl⟩ := σ.surjective o
      have := (pi_norm_lt_iff ha).1 hc j
      rw [mix_sum] at this
      rw [map_comb, map_comb]
      simpa only [map_add, map_sum, map_zsmul] using this)
  have t1 := (bT.equivFun.symm.map_eq_zero_iff).1 (Subtype.ext t0)
  have s1 := (b₂.equivFun.symm.map_eq_zero_iff).1 (Subtype.ext s0)
  ext (i | i)
  exacts [congrFun t1 i, congrFun s1 i]

end gen

section grp
variable {G M Ω : Type} [Group G] [Fintype G] [AddCommGroup M] [Module.Free ℤ M]
  [Module.Finite ℤ M] [MulAction G Ω] [Fintype Ω]

/-- The invariant function on `G` with value `m` at `1`. -/
def extG (a : Act G M) : M →+ (G → M) :=
  AddMonoidHom.mk' (fun m g => a g m) fun _ _ => funext fun _ => map_add _ _ _

theorem extG_mem (a : Act G M) (m : M) : extG a m ∈ tinv a (⊤ : AddSubgroup (G → ℤ)) :=
  ⟨fun _ => trivial, fun g _ => funext fun h => by
    change a g (a (g⁻¹ * h) m) = a h m
    rw [← a.mul_app, mul_inv_cancel_left]⟩

theorem inv_app1 {a : Act G M} {f : G → M} (hf : f ∈ (a.diag G).inv) (g : G) : f g = a g (f 1) := by
  have := congrFun (hf g trivial) g
  rw [Act.diag_app, smul_eq_mul, inv_mul_cancel] at this
  exact this.symm

theorem eq_zero_of_app1 {a : Act G M} {f : G → M} (hf : f ∈ (a.diag G).inv) (h : f 1 = 0) :
    f = 0 := funext fun g => by rw [inv_app1 hf, h, map_zero]; rfl

variable (G Ω) in
/-- Evaluation at `1`. -/
def ev1 : (G → Ω → ℝ) →ₗ[ℝ] (Ω → ℝ) := LinearMap.proj 1

theorem vol_ev1 : vol ((ev1 G Ω).toAddMonoidHom.comp (tmap (cst Ω)))
    (tinv (pact G Ω ℤ) ⊤) = 1 := by
  have : tinv (pact G Ω ℤ) ⊤ = (extG (pact G Ω ℤ)).range := by
    ext f
    exact ⟨fun hf => ⟨f 1, funext fun g => (inv_app1 hf.2 g).symm⟩, by
      rintro ⟨m, rfl⟩; exact extG_mem _ m⟩
  rw [this, vol_range (B := std _) (fun c => by
    rw [rowE_app, cmb_id]; exact congrArg (cst Ω) ((pact G Ω ℤ).one_app c))
    (by rw [adet_one]; exact one_ne_zero), adet_one]

variable {e : G → ℤ} {n : ℕ}

theorem lmap_fix (he : QI e n) {f : G → M} (hf : f ∈ ten (idl' e) M) : lmap (orb e) f = n • f :=
  ext_ctr fun l => by rw [ctr_lmap, map_nsmul, he.fix (hf l)]

theorem lmap_ker {f : G → M} (hf : f ∈ ten (orb (X := G) e).ker M) : lmap (orb e) f = 0 :=
  ext_ctr fun l => by rw [ctr_lmap, map_zero]; exact hf l

theorem lmap_orb_mem (a : Act G M) (e : G → ℤ) {f : G → M} (hf : f ∈ (a.diag G).inv) :
    lmap (orb e) f ∈ tinv a (idl' e) :=
  (lhom_orb e ⊤).tinv_mem (Z' := idl' e) (fun z _ => ⟨z, trivial, rfl⟩) a ⟨fun _ => trivial, hf⟩

theorem ker_orb_mem (he : QI e n) (a : Act G M) {f : G → M} (hf : f ∈ (a.diag G).inv) :
    n • f - lmap (orb e) f ∈ tinv a (orb (X := G) e).ker :=
  ⟨fun l => show orb e _ = 0 by
    rw [map_sub, map_sub, map_nsmul, map_nsmul, ctr_lmap, he.fix ⟨_, trivial, rfl⟩, sub_self],
    AddSubgroup.sub_mem _ (AddSubgroup.nsmul_mem _ hf n) (lmap_orb_mem a e hf).2⟩

/-- The `ℓ¹` norm of `e`. -/
def l1 (e : G → ℤ) : ℝ := ∑ g, |(e g : ℝ)|

theorem l1_nonneg (e : G → ℤ) : 0 ≤ l1 e := sum_nonneg fun _ _ => abs_nonneg _

theorem abs_rmap_le (e : G → ℤ) {v : G → Ω → ℝ} {a : ℝ} (hv : ∀ g w, |v g w| ≤ a) (w : Ω) :
    |rmap (orb e) v 1 w| ≤ l1 e * a := by
  have c : ∀ x, orb e (Pi.single x 1) 1 = e x⁻¹ := fun x => by
    rw [orb_app, sum_eq_single x (fun g _ hg => by simp [hg]) (by simp)]
    simp [pact_app]
  rw [rmap_app, l1, sum_mul, ← Equiv.sum_comp (Equiv.inv G) fun g => |(e g : ℝ)| * a,
    Finset.sum_apply]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, c]
  exact mul_le_mul_of_nonneg_left (hv x w) (abs_nonneg _)

/-- **Lower bound for the regulator of a quasi-idempotent.** -/
theorem le_reg_qi (R : Rz G Ω M) (he : QI e n) {M' : AddSubgroup M} {k : ℕ}
    (hk : IdxLe M' ⊤ k) (hM : ∀ m ∈ M', ‖R.e m‖ < 1 → m = 0) :
    (1 / (l1 e + 1)) ^ Fintype.card Ω ≤ k * reg R (idl' e) * (n : ℝ) ^ Fintype.card Ω := by
  set a0 := pact G Ω ℤ
  set S₁ := tinv a0 (idl' e)
  set S₂ := tinv a0 (X := G) (orb e).ker
  set T := tinv R.a (idl' e : AddSubgroup (G → ℤ))
  set T' := T ⊓ M'.comap (Pi.evalAddMonoidHom (fun _ : G => M) 1)
  have hn : (1 : ℝ) ≤ n := Nat.one_le_cast.2 he.1.bot_lt
  have hK := l1_nonneg e
  have HS : ISum (S₁ ⊔ S₂) S₁ S₂ := ⟨rfl, fun f h1 h2 => ext_ctr fun l => by
    rw [map_zero]
    exact eq_zero_of_nsmul' he.1 ((he.fix (h1.1 l)).symm.trans (h2.1 l))⟩
  have hidx : IdxLe (S₁ ⊔ S₂) (tinv a0 ⊤) (n ^ Fintype.card Ω) := by
    refine (idxLe_of_nsmul he.1 fun f hf => ?_).mono ?_
    · rw [← add_sub_cancel (lmap (orb e) f) (n • f)]
      exact add_mem_sup (lmap_orb_mem a0 e hf.2) (ker_orb_mem he a0 hf.2)
    · rw [card_of_vol (show vol _ (tinv a0 ⊤) ≠ 0 by rw [vol_ev1]; exact one_ne_zero)]
  have hv := vol_idx ((ev1 G Ω).toAddMonoidHom.comp (tmap (cst Ω)))
    (sup_le (tinv_mono a0 le_top) (tinv_mono a0 le_top)) hidx.1
  rw [vol_ev1, mul_one] at hv
  have hT : IdxLe T' T k := IdxLe.of_map (Pi.evalAddMonoidHom (fun _ : G => M) 1) hk
    (fun _ _ => trivial) fun f hf h => ⟨hf, h⟩
  have H : Cmp (tmap (cst Ω)) S₁ (tmap R.e) T' :=
    ⟨(R.cmp (stb_idl' e)).d, R.dsc _, (spn_idx _ inf_le_left hT.1).trans (R.cmp (stb_idl' e)).eq⟩
  set a : ℝ := 1 / (l1 e + 1) with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have hKa : l1 e * a < 1 := by rw [ha, mul_one_div, div_lt_one (by positivity)]; linarith
  have key := le_rv_mul HS H (ev1 G Ω) (by rw [hv]; exact Nat.cast_ne_zero.2 hidx.1) ha0
    fun t ht s hs hlt => by
      have hlt := (pi_norm_lt_iff ha0).1 hlt
      have t0 : t = 0 := eq_zero_of_app1 ht.1.2 (hM _ ht.2 ((pi_norm_lt_iff one_pos).2 fun w => by
        have b := abs_rmap_le e (v := tmap R.e t + tmap (cst Ω) s) (a := a) (fun g w => by
          rw [Pi.add_apply, tmap_app, tmap_app, inv_app1 ht.1.2 g, inv_app1 hs.2 g, R.hom]
          exact (hlt _).le) w
        rw [map_add, ← rmap_tmap, ← rmap_tmap, lmap_fix he ht.1.1, lmap_ker hs.1, map_zero,
          add_zero, map_nsmul, Pi.smul_apply, Pi.smul_apply, nsmul_eq_mul, abs_mul,
          Nat.abs_cast] at b
        exact (le_mul_of_one_le_left (abs_nonneg _) hn).trans_lt (b.trans_lt hKa)))
      refine ⟨t0, eq_zero_of_app1 hs.2 (funext fun w => ?_)⟩
      have := (hlt w).trans_le ha1
      rw [t0, map_zero, zero_add] at this
      change |((s 1 w : ℤ) : ℝ)| < 1 at this
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast this)
  rw [hv, rv_idx_right inf_le_left hT.1] at key
  have := R.reg_pos (stb_idl' e)
  refine key.trans ?_
  change (_ : ℝ) * reg R (idl' e) * _ ≤ _
  gcongr
  · exact hT.2
  · exact_mod_cast hidx.2

end grp

end

end Shared.Tm
