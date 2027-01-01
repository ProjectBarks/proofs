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

public import CubicKernel.Base
public import CubicKernel.AbelianQuotients.Split

@[expose] public section

/-! # Commutators of elements close to `1` lie in the verbal subgroup -/

open TensorProduct CubicKernel.Defs Module WithZero Polynomial

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace CubicKernel.Core.AM

open CubicKernel.Arith

noncomputable section

variable {Z : Setup} {v : Place} {k e : ℕ}

/-- The underlying element. -/
abbrev uv (x : U Z k) : Z.D := ((x : Z.Dˣ) : Z.D)

theorem uv_mul (x y : U Z k) : uv (x * y) = uv x * uv y := rfl
theorem uv_pow (x : U Z k) (n : ℕ) : uv (x ^ n) = uv x ^ n := Units.val_pow_eq_pow_val _ _
theorem uv_inv (x : U Z k) : uv x⁻¹ = (uv x)⁻¹ := Units.val_inv_eq_inv_val _
theorem uv_ne (x : U Z k) : uv x ≠ 0 := (x : Z.Dˣ).ne_zero
theorem uv_inj : Function.Injective (uv (Z := Z) (k := k)) := fun _ _ h ↦ Subtype.ext (Units.ext h)
theorem nrd_uv_ne (x : U Z k) : nrdQ (uv x) ≠ 0 := nrdQ_eq_zero.not.2 (uv_ne x)

variable (Z k) in
/-- The reduced norm on `U(k)`. -/
def nU : U Z k →* ℚ := nrdQ.comp ((Units.coeHom Z.D).comp (U Z k).subtype)

variable (Z k) in
/-- `G(ℚ) ∩ U(k)`. -/
abbrev F1 : Subgroup (U Z k) := (nU Z k).ker

theorem mem_F1 {x : U Z k} : x ∈ F1 Z k ↔ nrdQ (uv x) = 1 := Iff.rfl

/-- `exists_mem_U` at level `j`. -/
def Into (Z : Setup) (k j : ℕ) : Prop :=
  ∀ x : Z.D, x ≠ 0 → Dm j (x - 1) → ∃ u : U Z k, uv u = x

theorem exists_into (k : ℕ) : ∃ j, Into Z k j :=
  (exists_mem_U k).imp fun _ h x hx hd ↦ let ⟨u, hu, e⟩ := h x hx hd; ⟨⟨u, hu⟩, e⟩

/-! ### Characteristic polynomials -/

def c3 (x : Z.D) : BN.C3 ℚ := ⟨trd x, mid x, nrdQ x⟩

theorem no_root {x : Z.D} (hx : NonRat x) (r : ℚ) : BN.cval (c3 x).a (c3 x).b (c3 x).c r ≠ 0 := by
  intro h
  refine (chi_irreducible hx).not_isRoot_of_natDegree_ne_one (by rw [chi_natDegree]; decide)
    (x := r) ?_
  rw [IsRoot, chi, eval_cubic]; exact h

theorem rootAt_iff (x : Z.D) : (c3 x).RootAt v ↔
    ∃ r : Kv v, r ^ 3 - trdB (Z.loc v x) * r ^ 2 + midB (Z.loc v x) * r - nrdB (Z.loc v x) = 0 := by
  simp [BN.C3.RootAt, BN.C3.HasRoot, BN.C3.ev, BN.cval, c3]

theorem nonRat_of_ne {x : Z.D} (h : ∀ r : Kv v, Z.loc v x ≠ algebraMap (Kv v) _ r) : NonRat x := by
  rintro ⟨q, rfl⟩
  exact h (algebraMap ℚ _ q) (by rw [AlgHom.commutes, IsScalarTower.algebraMap_apply ℚ (Kv v)])

theorem ne_scalar {x : Z.D} (hx : NonRat x) (r : Kv v) :
    Z.loc v x ≠ algebraMap (Kv v) _ r := by
  intro h
  have ht : ((trd x : ℚ) : Kv v) = 3 * r := by rw [← trdB_loc, h, trdB_algebraMap]
  have : Z.loc v (x - algebraMap ℚ Z.D (trd x / 3)) = Z.loc v 0 := by
    rw [map_sub, AlgHom.commutes, h, map_zero, IsScalarTower.algebraMap_apply ℚ (Kv v),
      sub_eq_zero]
    congr 1
    rw [eq_ratCast, Rat.cast_div, ht]; push_cast; ring
  exact hx ⟨_, (sub_eq_zero.1 ((Z.loc v).toRingHom.injective this)).symm⟩

theorem not_rootAt (hv : Z.Ram v) {x : Z.D} (hx : NonRat x) : ¬ (c3 x).RootAt v := by
  rw [rootAt_iff]
  rintro ⟨r, hr⟩
  obtain ⟨y, hy, hy'⟩ := exists_nonunit (ne_scalar hx r) hr
  exact hy' (ram_div' hv hy)

theorem nonRat_of_domB {x : Z.D} (h : DomB (Z.loc v x)) : NonRat x :=
  nonRat_of_ne (v := v) fun r e ↦ by
    rw [e, DomB, trdB_algebraMap, midB_algebraMap, nrdB_algebraMap] at h
    exact not_dom_scalar r h

theorem exists_split (Z : Setup) : ∃ v, ¬ Z.Ram v := by
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (md Z + 1)
  refine ⟨placeOf p hpp, fun h ↦ ?_⟩
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero md_ne) (dvd_md.2 h)
  rw [prime_placeOf] at this; omega

/-! ### Moving into a prescribed class -/

/-- Some `x z`, `z` in the verbal subgroup, is nonrational with a root at each `v ∈ T`. -/
theorem exists_move (he : e ≠ 0) {j : ℕ} (hj : Into Z k j) (x : U Z k) (T : Finset Place)
    (hT : ∀ v ∈ T, ¬ Z.Ram v) :
    ∃ z ∈ vsub (F1 Z k) e, NonRat (uv (x * z)) ∧ ∀ v ∈ T, (c3 (uv (x * z))).RootAt v := by
  classical
  obtain ⟨v₀, hv₀⟩ := exists_split Z
  have hA (v : Place) : Z.loc v (uv x) ≠ 0 := (map_ne_zero (Z.loc v)).2 (uv_ne x)
  have key (v : Place) : ∃ (g : Z.Gv v) (n : ℕ), (¬ Z.Ram v → ∀ y : Z.Gv v,
      g⁻¹ * y ∈ Ksub Z v n → DomB (Z.loc v (uv x) * Z.lval y ^ e)) ∧ (Z.Ram v → g = 1) := by
    by_cases hv : Z.Ram v
    · exact ⟨1, 0, fun h ↦ (h hv).elim, fun _ ↦ rfl⟩
    · obtain ⟨g, n, h⟩ := exists_dom he hv (hA v)
      exact ⟨g, n, fun _ ↦ h, fun h ↦ (hv h).elim⟩
  choose g n hg hg1 using key
  set V := insert v₀ T ∪ ramS Z
  obtain ⟨w, hw⟩ := weak (Z := Z) V g (max j (V.sup n))
  have hw' (v) (hv : v ∈ V) : (g v)⁻¹ * Z.toLoc v w ∈ Ksub Z v (max j (V.sup n)) := hw v hv
  obtain ⟨u, hu⟩ := hj (val w) (w : Z.Dˣ).ne_zero fun v hv ↦ by
    have := hw' v (Finset.mem_union_right _ (mem_ramS.2 hv))
    rw [hg1 v hv, inv_one, one_mul, mem_Ksub, lval_toLoc] at this
    rw [map_sub, map_one]
    exact this.mono (Int.ofNat_le.2 (le_max_left _ _))
  have hd (v) (hv : v ∈ insert v₀ T) (hr : ¬ Z.Ram v) : DomB (Z.loc v (uv (x * u ^ e))) := by
    have hV : v ∈ V := Finset.mem_union_left _ hv
    have := hg v hr _ (Ksub_anti ((Finset.le_sup (f := n) hV).trans (le_max_right _ _)) (hw' v hV))
    rwa [uv_mul, uv_pow, hu, map_mul, map_pow]
  exact ⟨u ^ e, pow_mem_vsub (mem_F1.2 (hu ▸ nrdQ_val w)),
    nonRat_of_domB (hd v₀ (Finset.mem_insert_self _ _) hv₀),
    fun v hv ↦ (rootAt_iff _).2 (Dom.root (hd v (Finset.mem_insert_of_mem hv) (hT v hv)))⟩

/-! ### Reading off the factors -/

theorem of_out {j : ℕ} (hj : Into Z k j) {x z : U Z k} (hz : z ∈ vsub (F1 Z k) e)
    (hx : NonRat (uv (x * z))) {q : ℚ[X]} {N : ℚ} (hN : N ≠ 0)
    (h : BN.Out (c3 (uv (x * z))) (md Z) j q N) :
    ∃ a : U Z k, CMod (F1 Z k) e x a ∧ nrdQ (uv a) = N := by
  obtain ⟨L, _, _, f, y, hL, hy⟩ := exists_emb hx
  have hroot : (c3 (uv (x * z))).ev (algebraMap ℚ L) y = 0 := by
    apply f.toRingHom.injective
    have := aeval_chi (uv (x * z))
    rw [chi, aeval_cubic] at this
    change f _ = f 0
    simp only [BN.C3.ev, BN.cval, c3, map_sub, map_add, map_mul, map_pow, AlgHom.commutes,
      map_zero, hy]
    simpa only [Algebra.smul_def] using this
  obtain ⟨h1, h2⟩ := h L y hL hroot
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  rw [← nrdQ_emb f hL] at h1 h2
  set a := f (aeval y q) with ha
  have ha0 : a ≠ 0 := fun e ↦ hN (by rw [← h1, e, nrdQ_zero])
  have hd : Dm j (a - 1) := fun v hv ↦ by
    have := dp_of_inR hv (x := Z.loc v _) (by
      rw [InR, nrdB_loc]; exact_mod_cast sm_md.1 h2 v hv)
    have e1 : a - 1 = (md Z : ℚ) ^ j • f ((aeval y q - 1) / (md Z : L) ^ j) := by
      have : (md Z : L) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 md_ne)
      rw [← map_smul f, Algebra.smul_def, map_pow, map_natCast, mul_div_cancel₀ _ this,
        map_sub, map_one]
    rw [e1, loc_smul, Rat.cast_pow, Rat.cast_natCast]
    have hv' : Valued.v ((md Z : Kv v) ^ j) = exp (-(j : ℤ)) := by
      rw [map_pow, valued_md hv, ← exp_nsmul]; simp
    simpa using Dp.smul (vdeep_of_valued hv') this
  obtain ⟨b, hb⟩ := hj a ha0 hd
  refine ⟨b, cmod_of_commute hz (uv_inj ?_), hb ▸ h1⟩
  change uv (x * z) * uv b = uv b * uv (x * z)
  rw [hb, ← hy, ha, ← map_mul, ← map_mul, mul_comm]

/-! ### The main step -/

/-- Some `a` commuting with `x` modulo the verbal subgroup has prescribed norm. -/
theorem exists_cmod (he : e ≠ 0) {j : ℕ} (hj : Into Z k j) :
    ∃ k', ∀ x : U Z k, ∀ c : ℚ, c ≠ 0 → BN.Nr (md Z) k' c →
      ∃ a : U Z k, CMod (F1 Z k) e x a ∧ nrdQ (uv a) = c := by
  obtain ⟨k', hk'⟩ := BN.exists_binorm ℚ (md_ne (Z := Z)) j
  refine ⟨k', fun x c hc hn ↦ ?_⟩
  obtain ⟨z₁, hz₁, hx₁, -⟩ := exists_move he hj x ∅ (by simp)
  obtain ⟨T, hT, h⟩ := hk' _ (no_root hx₁) (fun v hv ↦ not_rootAt (abv_md.1 hv) hx₁) c hc hn
  obtain ⟨z₂, hz₂, hx₂, hr⟩ := exists_move he hj x T fun v hv h ↦ hT v hv (abv_md.2 h)
  obtain ⟨q₁, q₂, N₁, N₂, rfl, o₁, o₂⟩ := h _ (no_root hx₂) hr
  obtain ⟨a₁, c₁, rfl⟩ := of_out hj hz₁ hx₁ (left_ne_zero_of_mul hc) o₁
  obtain ⟨a₂, c₂, rfl⟩ := of_out hj hz₂ hx₂ (right_ne_zero_of_mul hc) o₂
  exact ⟨a₁ * a₂, c₁.mul c₂, map_mul _ _ _⟩

/-- Commutators of elements of `Dˣ` close to `1` lie in the verbal subgroup of `F1`. -/
theorem exists_cm_mem (k : ℕ) (he : e ≠ 0) : ∃ j, ∀ x y : U Z k,
    (x : Z.Dˣ) ∈ U Z j → (y : Z.Dˣ) ∈ U Z j → cm x y ∈ vsub (F1 Z k) e := by
  obtain ⟨j, hj⟩ := exists_into (Z := Z) k
  obtain ⟨k', hk'⟩ := exists_cmod he hj
  obtain ⟨j', hj'⟩ := exists_nr (Z := Z) k'
  refine ⟨j', fun x y hx hy ↦ ?_⟩
  have inv (w : U Z k) (hw : (w : Z.Dˣ) ∈ U Z j') :
      BN.Nr (md Z) k' (nrdQ (uv w))⁻¹ := by
    rw [← nrdQ_inv (uv_ne w)]; exact hj' _ (mem_U.1 hw).2
  obtain ⟨a, ha, na⟩ := hk' x _ (inv_ne_zero (nrd_uv_ne y)) (inv y hy)
  have hya : y * a ∈ F1 Z k := by rw [mem_F1, uv_mul, map_mul, na, mul_inv_cancel₀ (nrd_uv_ne y)]
  obtain ⟨b, hb, nb⟩ := hk' (y * a) _ (inv_ne_zero (nrd_uv_ne x)) (inv x hx)
  exact cm_mem_of_cmod ha hb (by rw [mem_F1, uv_mul, map_mul, nb, mul_inv_cancel₀ (nrd_uv_ne x)])
    hya

end

end CubicKernel.Core.AM
