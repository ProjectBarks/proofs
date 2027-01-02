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

public import SuperApproximation.Adjoint.Group
public import SuperApproximation.Adjoint.Center
public import SuperApproximation.SumProduct.Val

@[expose] public section

set_option linter.all false

namespace SumProduct

open Finset
set_option linter.style.openClassical false
open scoped Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

open Calculus.Ad (Ds Dv PVec sn sn_mul sn_one sn_nonneg sn_pow sn_smul sn_zsmul sn_inv sn_pos
  sn_add_le ds_trace EvB dv_zpow_iff)
open Calculus (p_pos one_lt_p p_ne)
open Module (finrank)

/-! # The place attached to a finite extension of `ℚ_p` -/

section Gen
variable {L : Type} [Field L] (w : L → ℤ)

/-- A normalized valuation from an integer-valued one. -/
theorem exists_vf (hmul : ∀ x y, x ≠ 0 → y ≠ 0 → w (x * y) = w x + w y)
    (hadd : ∀ x y i, x ≠ 0 → y ≠ 0 → x + y ≠ 0 → i ≤ w x → i ≤ w y → i ≤ w (x + y))
    (hneg : ∀ x, w (-x) = w x) {x₀ : L} (hx₀ : x₀ ≠ 0) (hw₀ : 0 < w x₀) :
    ∃ (V : VF L) (g : ℤ), 0 < g ∧ ∀ i x, V.D i x ↔ (x = 0 ∨ g * i ≤ w x) := by
  have h1 : w 1 = 0 := by have := hmul 1 1 one_ne_zero one_ne_zero; rw [mul_one] at this; omega
  have hinv : ∀ x, x ≠ 0 → w x⁻¹ = - w x := fun x hx => by
    have := hmul x x⁻¹ hx (inv_ne_zero hx); rw [mul_inv_cancel₀ hx, h1] at this; omega
  have hzp : ∀ x, x ≠ 0 → ∀ i : ℤ, w (x ^ i) = i * w x := fun x hx i => by
    have hn : ∀ n : ℕ, w (x ^ n) = n * w x := fun n => by
      induction n with
      | zero => simpa using h1
      | succ n ih => rw [pow_succ, hmul _ _ (pow_ne_zero _ hx) hx, ih]; push_cast; ring
    obtain ⟨n, rfl | rfl⟩ := i.eq_nat_or_neg
    · simpa using hn n
    · rw [_root_.zpow_neg, zpow_natCast, hinv _ (pow_ne_zero _ hx), hn]; ring
  have hex : ∃ n : ℕ, 0 < n ∧ ∃ x, x ≠ 0 ∧ w x = n := ⟨(w x₀).toNat, by omega, x₀, hx₀, by omega⟩
  obtain ⟨hg, π, hπ, hgπ⟩ := Nat.find_spec hex
  set g : ℤ := (Nat.find hex : ℤ) with hgdef
  have hg' : 0 < g := by omega
  have hdvd : ∀ x, x ≠ 0 → g ∣ w x := fun x hx => by
    by_contra hc
    have h0 := Int.emod_nonneg (w x) hg'.ne'
    have h2 := Int.emod_lt_of_pos (w x) hg'
    have h3 : w x % g ≠ 0 := fun h => hc (Int.dvd_of_emod_eq_zero h)
    have hy : (π ^ (-(w x / g))) ≠ 0 := zpow_ne_zero _ hπ
    refine Nat.find_min hex (m := (w x % g).toNat) (by omega) ⟨by omega, x * π ^ (-(w x / g)),
      mul_ne_zero hx hy, ?_⟩
    rw [hmul _ _ hx hy, hzp _ hπ, hgπ, Int.toNat_of_nonneg h0, Int.emod_def]; ring
  have key : ∀ x, x ≠ 0 → ∀ i, ¬ g * (i + 1) ≤ w x → w x ≤ g * i := fun x hx i h => by
    obtain ⟨k, hk⟩ := hdvd x hx
    rw [hk] at h ⊢
    have : k < i + 1 := lt_of_not_ge fun h' => h (mul_le_mul_of_nonneg_left h' hg'.le)
    exact mul_le_mul_of_nonneg_left (by omega) hg'.le
  refine ⟨⟨fun i x => x = 0 ∨ g * i ≤ w x, π, hπ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, g, hg',
    fun _ _ => Iff.rfl⟩
  · rintro i j x (h | h) hij
    · exact Or.inl h
    · exact Or.inr ((mul_le_mul_of_nonneg_left hij hg'.le).trans h)
  · intro i x y hx hy
    by_cases h : x = 0
    · rwa [h, zero_add]
    by_cases h' : y = 0
    · rwa [h', add_zero]
    by_cases h'' : x + y = 0
    · exact Or.inl h''
    exact Or.inr (hadd _ _ _ h h' h'' (hx.resolve_left h) (hy.resolve_left h'))
  · rintro i x (h | h)
    · exact Or.inl (by rw [h, neg_zero])
    · exact Or.inr (by rwa [hneg])
  · intro i j x y hx hy
    by_cases h : x = 0
    · exact Or.inl (by rw [h, zero_mul])
    by_cases h' : y = 0
    · exact Or.inl (by rw [h', mul_zero])
    exact Or.inr (by rw [hmul _ _ h h', mul_add]; exact add_le_add (hx.resolve_left h) (hy.resolve_left h'))
  · exact Or.inr (by rw [h1, mul_zero])
  · intro i x h
    push Not at h
    exact Or.inr (by rw [hinv _ h.1, mul_neg]; exact neg_le_neg (key x h.1 i (not_le.2 h.2)))
  · intro i; exact Or.inr (by rw [hzp _ hπ, hgπ, mul_comm])
  · intro x h
    exact (h (max (w x) 0 + 1)).resolve_right (not_le.2 (by
      have := mul_le_mul_of_nonneg_right (show 1 ≤ g from hg') (show 0 ≤ max (w x) 0 + 1 by omega)
      omega))
  · intro x
    exact ⟨min (w x) 0, Or.inr (by
      have := mul_le_mul_of_nonpos_right (show 1 ≤ g from hg') (min_le_right (w x) 0)
      have := min_le_left (w x) 0; omega)⟩

end Gen

section Spec
variable (p : ℕ) [hp : Fact p.Prime] (L : Type) [Field L] [Algebra ℚ_[p] L]
  [FiniteDimensional ℚ_[p] L]

theorem sn_pow_deg {x : L} (hx : x ≠ 0) : ∃ (m : ℕ) (v : ℤ), 0 < m ∧ m ≤ finrank ℚ_[p] L ∧
    sn p x ^ m = (p : ℝ) ^ (-v) := by
  have hi : IsIntegral ℚ_[p] x := Algebra.IsIntegral.isIntegral x
  have h0 := minpoly.coeff_zero_ne_zero hi hx
  have hm := minpoly.natDegree_pos hi
  refine ⟨_, ((minpoly ℚ_[p] x).coeff 0).valuation, hm, minpoly.natDegree_le x, ?_⟩
  rw [sn, spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
    one_div_mul_cancel (by exact_mod_cast hm.ne'), Real.rpow_one, Padic.norm_eq_zpow_neg_valuation h0]

theorem exists_w {x : L} (hx : x ≠ 0) :
    ∃ w : ℤ, sn p x ^ (finrank ℚ_[p] L).factorial = (p : ℝ) ^ (-w) := by
  obtain ⟨m, v, hm, hmd, h⟩ := sn_pow_deg p L hx
  obtain ⟨k, hk⟩ := Nat.dvd_factorial hm hmd
  exact ⟨v * k, by rw [hk, pow_mul, h, ← zpow_natCast, ← _root_.zpow_mul, neg_mul]⟩

/-- The unnormalized valuation. -/
def wv (x : L) : ℤ := if hx : x = 0 then 0 else (exists_w p L hx).choose

variable {p L}

theorem wv_spec {x : L} (hx : x ≠ 0) :
    sn p x ^ (finrank ℚ_[p] L).factorial = (p : ℝ) ^ (-wv p L x) := by
  rw [wv, dite_eq_right hx]; exact (exists_w p L hx).choose_spec

theorem zp_inj {a b : ℤ} (h : (p : ℝ) ^ (-a) = (p : ℝ) ^ (-b)) : a = b :=
  neg_injective (zpow_right_injective₀ p_pos one_lt_p.ne' h)

theorem zp_le {a b : ℤ} : (p : ℝ) ^ (-a) ≤ (p : ℝ) ^ (-b) ↔ b ≤ a := by
  rw [zpow_le_zpow_iff_right₀ one_lt_p, neg_le_neg_iff]

theorem wv_le {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) : sn p x ≤ sn p y ↔ wv p L y ≤ wv p L x := by
  rw [← zp_le (p := p), ← wv_spec hx, ← wv_spec hy,
    pow_le_pow_iff_left₀ (sn_nonneg _) (sn_nonneg _) (Nat.factorial_ne_zero _)]

theorem zp_mul (a : ℤ) (n : ℕ) : (p : ℝ) ^ (-(a * n)) = ((p : ℝ) ^ (-a)) ^ n := by
  rw [← zpow_natCast, ← _root_.zpow_mul, _root_.neg_mul]

theorem wv_mul {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) : wv p L (x * y) = wv p L x + wv p L y :=
  zp_inj (p := p) (by rw [← wv_spec (mul_ne_zero hx hy), sn_mul, mul_pow, wv_spec hx, wv_spec hy,
    neg_add, zpow_add₀ p_pos.ne'])

theorem wv_p : wv p L (p : L) = (finrank ℚ_[p] L).factorial := by
  have h : sn p (p : L) = (p : ℝ) ^ (-1 : ℤ) := by
    simpa [Algebra.smul_def, sn_one] using sn_zsmul (p := p) 1 (1 : L)
  have h0 : (p : L) ≠ 0 := fun e => by
    rw [e, sn, spectralNorm_zero] at h; exact (zpow_pos p_pos _).ne h
  exact zp_inj (p := p) (by rw [← wv_spec h0, h, ← zpow_natCast, ← _root_.zpow_mul, neg_one_mul])

variable (p L) in
theorem exists_vf_sn : ∃ (V : VF L) (e : ℕ), 0 < e ∧ e ≤ finrank ℚ_[p] L ∧
    ∀ (n : ℤ) x, V.D (e * n) x ↔ sn p x ≤ (p : ℝ) ^ (-n) := by
  have hp0 : (p : L) ≠ 0 := fun e => by
    have := wv_p (p := p) (L := L); rw [e, wv, dite_eq_left rfl] at this
    exact Nat.factorial_ne_zero _ (by exact_mod_cast this.symm)
  obtain ⟨V, g, hg, hV⟩ := exists_vf (wv p L) (fun _ _ => wv_mul)
    (fun x y i hx hy hxy h1 h2 => by
      rcases le_total (sn p x) (sn p y) with h | h
      · exact h2.trans ((wv_le hxy hy).1 (sn_add_le h le_rfl))
      · exact h1.trans ((wv_le hxy hx).1 (sn_add_le le_rfl h)))
    (fun x => by
      by_cases hx : x = 0
      · rw [hx, neg_zero]
      · exact zp_inj (p := p) (by
          rw [← wv_spec (neg_ne_zero.2 hx), ← wv_spec hx, sn, sn,
            spectralNorm_neg (Algebra.IsAlgebraic.isAlgebraic x)]))
    hp0 (by rw [wv_p]; exact_mod_cast Nat.factorial_pos _)
  have hex : ∀ i x, V.Ex i x → wv p L x = g * i := fun i x h => by
    have h0 := V.ne_zero h.2
    have h1 := ((hV _ _).1 h.1).resolve_left h0
    have h2 : wv p L x < g * (i + 1) := not_le.1 fun h' => h.2 ((hV _ _).2 (Or.inr h'))
    have h3 := ((hV _ _).1 (V.inv h.2)).resolve_left (inv_ne_zero h0)
    have h4 := wv_mul (p := p) h0 (inv_ne_zero h0)
    have h5 := wv_mul (p := p) (one_ne_zero (α := L)) one_ne_zero
    rw [mul_inv_cancel₀ h0] at h4; rw [mul_one] at h5
    rw [mul_neg] at h3; omega
  obtain ⟨e, he⟩ := V.exists_ex hp0
  have hge := hex _ _ he
  rw [wv_p] at hge
  have hN : (0 : ℤ) < (finrank ℚ_[p] L).factorial := by exact_mod_cast Nat.factorial_pos _
  have hepos : 0 < e := by
    by_contra hc; nlinarith
  obtain ⟨e, rfl⟩ := Int.eq_ofNat_of_zero_le hepos.le
  refine ⟨V, e, by exact_mod_cast hepos, ?_, fun n x => ?_⟩
  · obtain ⟨m, v, hm, hmd, h⟩ := sn_pow_deg p L V.π_ne
    have hπ : wv p L V.π = g := by simpa using hex 1 _ (by simpa using V.ex_zpow 1)
    have : g * m = v * (g * e) := zp_inj (p := p) (by
      rw [← hge, ← hπ, zp_mul, zp_mul, ← wv_spec V.π_ne, ← h, ← pow_mul, ← pow_mul, mul_comm])
    have : (m : ℤ) = v * e := mul_left_cancel₀ hg.ne' (by rw [this]; ring)
    have : 1 ≤ v := by
      by_contra hc; nlinarith
    have : (e : ℤ) ≤ m := by nlinarith
    omega
  · rw [hV, ← mul_assoc, ← hge]
    by_cases hx : x = 0
    · subst hx; simp only [true_or, true_iff, sn, spectralNorm_zero]; exact (zpow_pos p_pos _).le
    · rw [or_iff_right hx, ← zp_le (p := p), ← wv_spec hx, mul_comm, zp_mul,
        pow_le_pow_iff_left₀ (sn_nonneg _) (zpow_pos p_pos _).le (Nat.factorial_ne_zero _)]

/-! ### An integral basis -/

theorem mle1 {a b : ℝ} (ha : a ≤ 1) (hb : b ≤ 1) (h0 : 0 ≤ b) : a * b ≤ 1 :=
  (mul_le_of_le_one_left h0 ha).trans hb

theorem evB_sn (x : L) : EvB fun c => sn p ((p : ℚ_[p]) ^ (c : ℤ) • x) ≤ 1 := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (sn p x) (one_lt_p (p := p))
  refine ⟨n, fun c hc => ?_⟩
  dsimp only
  rw [sn_zsmul, _root_.zpow_neg, inv_mul_le_iff₀ (zpow_pos p_pos _), mul_one, zpow_natCast]
  exact hn.le.trans (pow_le_pow_right₀ one_lt_p.le hc)

/-- Inclusion of integral vectors. -/
def ic (p d : ℕ) [Fact p.Prime] : (Fin d → ℤ_[p]) →ₗ[ℤ_[p]] PVec p d where
  toFun v j := v j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (p L) in
theorem exists_int_basis : ∃ co : L ≃ₗ[ℚ_[p]] PVec p (finrank ℚ_[p] L),
    ∀ x, sn p x ≤ 1 ↔ Dv 0 (co x) := by
  set d := finrank ℚ_[p] L
  let B := Module.finBasis ℚ_[p] L
  obtain ⟨c, hc⟩ := (EvB.all fun j => evB_sn (p := p) (B j)).get
  let co₀ : L ≃ₗ[ℚ_[p]] PVec p d :=
    B.traceDual.equivFun.trans (LinearEquiv.smulOfNeZero ℚ_[p] _ ((p : ℚ_[p]) ^ (c : ℤ))
      (zpow_ne_zero _ p_ne))
  have h0 : ∀ x, sn p x ≤ 1 → Dv 0 (co₀ x) := fun x hx j => by
    change Ds 0 ((p : ℚ_[p]) ^ (c : ℤ) * B.traceDual.repr x j)
    rw [Module.Basis.traceDual_repr_apply, Algebra.traceForm_apply, ← smul_eq_mul, ← map_smul,
      ← mul_smul_comm]
    exact ds_trace (by rw [sn_mul]; exact mle1 hx (hc j) (sn_nonneg _))
  let N : Submodule ℤ_[p] (Fin d → ℤ_[p]) :=
    { carrier := {v | sn p (co₀.symm (ic p d v)) ≤ 1}
      add_mem' := fun ha hb => by
        simp only [Set.mem_setOf_eq, map_add] at *; exact sn_add_le ha hb
      zero_mem' := by simp [sn, spectralNorm_zero]
      smul_mem' := fun r v hv => by
        simp only [Set.mem_setOf_eq, map_smul] at *
        rw [show r • ic p d v = (r : ℚ_[p]) • ic p d v from rfl, map_smul, sn_smul]
        exact mle1 (PadicInt.norm_le_one r) hv (sn_nonneg _) }
  obtain ⟨n, C⟩ := N.basisOfPid (Pi.basisFun ℤ_[p] (Fin d))
  let b : Fin n → L := fun k => co₀.symm (ic p d (C k))
  have hb : ∀ k, sn p (b k) ≤ 1 := fun k => (C k).2
  have hspan : ∀ x, sn p x ≤ 1 → ∃ r : Fin n → ℤ_[p], x = ∑ k, (r k : ℚ_[p]) • b k := fun x hx => by
    let v : Fin d → ℤ_[p] := fun j => ⟨co₀ x j, by simpa [Ds] using h0 x hx j⟩
    have hv : co₀.symm (ic p d v) = x := co₀.symm_apply_apply x
    have hvN : v ∈ N := show sn p (co₀.symm (ic p d v)) ≤ 1 by rwa [hv]
    refine ⟨fun k => C.repr ⟨v, hvN⟩ k, ?_⟩
    have := congrArg (fun v => co₀.symm (ic p d v)) (congrArg Subtype.val (C.sum_repr ⟨v, hvN⟩))
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul] at this
    refine hv.symm.trans (this.symm.trans (sum_congr rfl fun k _ => ?_))
    exact map_smul co₀.symm (C.repr ⟨v, hvN⟩ k : ℚ_[p]) _
  have hinj : Function.Injective (ic p d) := fun v w h => funext fun j =>
    PadicInt.coe_inj.1 (congrFun h j)
  have hli : LinearIndependent ℤ_[p] fun k => ic p d (C k) :=
    C.linearIndependent.map' (ic p d ∘ₗ N.subtype)
      (LinearMap.ker_eq_bot.2 (hinj.comp Subtype.val_injective))
  have hli' : LinearIndependent ℚ_[p] b :=
    ((LinearIndependent.iff_fractionRing ℤ_[p] ℚ_[p]).1 hli).map' co₀.symm.toLinearMap
      co₀.symm.ker
  have hsp : ⊤ ≤ Submodule.span ℚ_[p] (Set.range b) := fun x _ => by
    obtain ⟨c', hc'⟩ := (evB_sn (p := p) x).get
    obtain ⟨r, hr⟩ := hspan _ hc'
    have : (p : ℚ_[p]) ^ (c' : ℤ) • x ∈ Submodule.span ℚ_[p] (Set.range b) := by
      rw [hr]; exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    exact (Submodule.smul_mem_iff _ (zpow_ne_zero _ p_ne)).1 this
  let C' := Module.Basis.mk hli' hsp
  have hn : n = d := by simpa using (Module.finrank_eq_card_basis C').symm
  subst hn
  refine ⟨C'.equivFun, fun x => ⟨fun hx j => ?_, fun hx => ?_⟩⟩
  · obtain ⟨r, rfl⟩ := hspan x hx
    have : (∑ k, (r k : ℚ_[p]) • b k) = C'.equivFun.symm fun k => r k := by
      rw [Module.Basis.equivFun_symm_apply]; simp [C']
    rw [this, LinearEquiv.apply_symm_apply]; exact Ds.pint _
  · rw [← C'.sum_equivFun x]
    refine sum_induction _ (fun y => sn p y ≤ 1) (fun _ _ => sn_add_le)
      (by simp [sn, spectralNorm_zero]) fun k _ => ?_
    rw [sn_smul]
    exact mle1 (by simpa [Ds] using hx k) (by simpa [C'] using hb k) (sn_nonneg _)

variable (p L) in
/-- The place of `L`. -/
theorem exists_pl : ∃ (V : VF L) (e : ℕ) (he : 0 < e) (hed : e ≤ finrank ℚ_[p] L)
    (co : L ≃ₗ[ℚ_[p]] PVec p (finrank ℚ_[p] L)),
    (∀ (n : ℤ) x, V.D (e * n) x ↔ sn p x ≤ (p : ℝ) ^ (-n)) ∧
    (∀ (n : ℤ) x, V.D (e * n) x ↔ Dv n (co x)) ∧
    ∀ (n i : ℤ) (r : ℚ_[p]) (x : L), Ds n r → V.D i x → V.D (e * n + i) (r • x) := by
  obtain ⟨V, e, he, hed, hV⟩ := exists_vf_sn p L
  obtain ⟨co, hco⟩ := exists_int_basis p L
  refine ⟨V, e, he, hed, co, hV, fun n x => ?_, fun n i r x hr hx => ?_⟩
  · have h1 : sn p ((p : ℚ_[p]) ^ (-n) • x) ≤ (p : ℝ) ^ (-(0 : ℤ)) ↔ sn p x ≤ (p : ℝ) ^ (-n) := by
      rw [sn_zsmul, neg_neg, neg_zero, zpow_zero, _root_.zpow_neg, ← one_div,
        le_div_iff₀' (zpow_pos p_pos _)]
    rw [hV, ← h1, neg_zero, zpow_zero, hco, map_smul, ← dv_zpow_iff n, smul_smul,
      ← zpow_add₀ p_ne]
    simp
  · rw [Algebra.smul_def]
    refine V.mul ((hV n _).2 ?_) hx
    rw [Algebra.algebraMap_eq_smul_one, sn_smul, sn_one, mul_one]; exact hr

end Spec

end

end SumProduct
