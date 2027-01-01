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

public import DegreeSixKernel.Imports
public import DegreeSixKernel.KernelCore.Ob.Fix
public import DegreeSixKernel.KernelCore.OR.Glob
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! Choice of the involution and placement of a reference cubic root. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false

namespace KernelCore.Ob

open NumberField DegreeSixKernel KernelCore KernelCore.Ord KernelCore.Ap KernelCore.AM CubicSupply.Ob CubicSupply.Sup

noncomputable section
variable {Z : Setup} {v : Place} {I : Invol Z}

/-! ## Conjugating one square root to another -/

/-- Two square roots of the same negative integer are conjugate. -/
theorem exists_conj_sq {r : ℤ} (hr : r < 0) {s t : Z.D} (hs : s * s = (r : Z.D))
    (ht : t * t = (r : Z.D)) : ∃ c : Z.D, c ≠ 0 ∧ s * c = c * t := by
  by_contra H
  push Not at H
  have key : ∀ x, s * x + x * t = 0 := fun x ↦ by_contra fun h ↦ H _ h (by
    rw [mul_add, add_mul, ← mul_assoc, hs, mul_assoc x, ht, (Int.commute_cast x r).eq, add_comm,
      mul_assoc])
  have hst : s = -t := eq_neg_of_add_eq_zero_left (by simpa using key 1)
  have hc : s ∈ Subalgebra.center ℚ Z.D := Subalgebra.mem_center_iff.2 fun b ↦ by
    have := key b
    rw [show t = -s by rw [hst, neg_neg], mul_neg, ← sub_eq_add_neg, sub_eq_zero] at this
    exact this.symm
  obtain ⟨a, ha⟩ := (Algebra.IsCentral.mem_center_iff ℚ).1 hc
  have : algebraMap ℚ Z.D (a * a) = algebraMap ℚ Z.D r := by
    rw [map_mul, ← ha, hs, map_intCast]
  have h := (algebraMap ℚ Z.D).injective this
  have : (r : ℚ) < 0 := Int.cast_lt_zero.2 hr
  nlinarith [mul_self_nonneg a]

theorem isIntegral_sq {r : ℤ} {s : Z.D} (hs : s * s = (r : Z.D)) : IsIntegral ℤ s := by
  refine IsIntegral.of_pow (n := 2) two_pos ?_
  rw [pow_two, hs]; exact isIntegral_intCast r

/-! ## Local conjugation inside the centralizer -/

/-- Places at which the local argument below applies. -/
def Good0 (Z : Setup) (v : Place) : Prop := ¬ v.prime ∣ 60 ∧ ∀ i, GD v 0 (dual Z i)

theorem finite_not_good0 (Z : Setup) : {v : Place | ¬ Good0 Z v}.Finite :=
  ((finite_dvd (n := 60) (by norm_num)).union
    (Set.finite_iUnion fun i ↦ finite_not_gd (dual Z i))).subset fun v hv ↦ by
      by_contra h
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, not_or, not_not,
        not_exists] at h
      exact hv h

theorem gd_of_nv1' (G : Good0 Z v) (hs : Uv v I.s) {z : Z.D} (hz : Commute z I.s)
    (h : ∀ u, Commute u I.s → GD v 0 u → ∀ t : ℕ, GQ v 0 (nv1 (z * u) t)) : GD v 0 z := by
  have h2 : ¬ v.prime ∣ 2 := fun h ↦ G.1 (h.trans (by norm_num))
  refine gd_iff.2 fun i ↦ ?_
  rw [← trd_dual, trd_comm]
  exact gq_of_mul_nat h2 (trd_evn hz _ ▸ gq_trd_of_nv1 G.1 (h _ (comm_evn _)
    ((G.2 i).add (gd_mul0 (gd_mul0 hs.2.1 (G.2 i)) hs.2.2))))

theorem cube_eq {g : Cub} {θ : Z.D} (h : ev g θ = 0) :
    θ ^ 3 = (g.a : ℚ) • θ ^ 2 - (g.b : ℚ) • θ + (g.c : ℚ) • (1 : Z.D) := by
  simp only [Int.cast_smul_eq_zsmul, zsmul_eq_mul, mul_one]
  rw [← sub_eq_zero, ← h, ev]; abel

/-- The right ideal of `y` with `y`, `θ y`, `θ² y` integral. -/
def cubId (v : Place) (θ : Z.D) : AddSubgroup Z.D where
  carrier := {y | ∀ i < 3, GD v 0 (θ ^ i * y)}
  zero_mem' i _ := by rw [mul_zero]; exact gd_zero 0
  add_mem' ha hb i hi := by rw [mul_add]; exact (ha i hi).add (hb i hi)
  neg_mem' ha i hi := by rw [mul_neg]; exact (ha i hi).neg

theorem mem_cubId {θ y : Z.D} : y ∈ cubId v θ ↔ ∀ i < 3, GD v 0 (θ ^ i * y) := Iff.rfl

theorem cubId_left {g : Cub} {θ y : Z.D} (h : ev g θ = 0) (hy : y ∈ cubId v θ) :
    θ * y ∈ cubId v θ := fun i hi ↦ by
  rw [← mul_assoc, ← pow_succ]
  rcases Nat.lt_or_ge (i + 1) 3 with h3 | h3
  · exact hy _ h3
  · have h0 := hy 0 (by norm_num)
    rw [pow_zero, one_mul] at h0
    have h1 := hy 1 (by norm_num)
    rw [pow_one] at h1
    rw [show i + 1 = 3 by omega, cube_eq h, add_mul, sub_mul, smul_mul_assoc, smul_mul_assoc,
      smul_mul_assoc, one_mul]
    exact (((hy 2 (by norm_num)).int _).sub (h1.int _)).add (h0.int _)

/-- Locally, a root of a cubic in `Cn` is conjugate into `O_v` inside `Cn`. -/
theorem exists_loc_cen (G : Good0 Z v) (hs : Uv v I.s) {g : Cub} {θ : Z.D}
    (hc : Commute θ I.s) (h : ev g θ = 0) : ∃ x, UnC I x ∧ At v (x⁻¹ * θ * x) := by
  obtain ⟨k, hk⟩ := exists_gd_all (v := v) fun i : Fin 3 ↦ θ ^ (i : ℕ)
  set x₀ : Z.D := (v.prime : ℚ) ^ k • 1
  have hx₀ : x₀ ∈ cubId v θ := fun i hi ↦ by
    rw [mul_smul_comm, mul_one]; exact gd_shift.2 (hk ⟨i, hi⟩)
  have hu₀ : UnC I x₀ := ⟨(Commute.one_left _).smul_left _,
    smul_ne_zero (pow_ne_zero _ (p_ne v)) one_ne_zero⟩
  obtain ⟨x, ⟨hx, hu⟩, hf, hmax⟩ := CubicSupply.Ob.exists_max_val (v := v)
    (fun x ↦ x ∈ cubId v θ ∧ UnC I x) (fun x ↦ ((nrdQ x : ℚ) : Kv v)) (6 * 0)
    (fun x hx ↦ gd_nrd_bd (k := 0) (by simpa using hx.1 0 (by norm_num))) ⟨hx₀, hu₀⟩
    (Rat.cast_ne_zero.2 (nrd_ne hu₀.2))
  refine ⟨x, hu, gd_of_nv1' G hs ((hu.1.inv_left₀.mul_left hc).mul_left hu.1)
    fun u hu' huo t ↦ ?_⟩
  have hm : x * (x⁻¹ * θ * x) ∈ cubId v θ := by
    rw [mul_assoc, mul_inv_cancel_left₀ hu.2]; exact cubId_left h hx
  let y := 1 + (t : ℚ) • (x⁻¹ * θ * x * u)
  have hy : x * y ∈ cubId v θ := fun i hi ↦ by
    simp only [y, mul_add, mul_one, mul_smul_comm]
    rw [← mul_assoc x, ← mul_assoc (θ ^ i)]
    exact (hx i hi).add ((gd_mul0 (hm i hi) huo).nat t)
  have hyc : Commute y I.s := (Commute.one_left _).add_left
    ((((hu.1.inv_left₀.mul_left hc).mul_left hu.1).mul_left hu').smul_left _)
  change GQ v 0 (nrdQ y)
  rcases eq_or_ne y 0 with h0 | h0
  · rw [h0, nrdQ_zero]; exact gq_zero 0
  have := vdeep_div hf (hmax _ ⟨hy, hu.1.mul_left hyc, mul_ne_zero hu.2 h0⟩)
  rwa [map_mul, Rat.cast_mul, mul_div_cancel_left₀ _ hf] at this

/-! ## Gluing -/

theorem exists_near_gd {x θ : Z.D} (h0 : x ≠ 0) (hx : At v (x⁻¹ * θ * x)) :
    ∃ n : ℕ, ∀ y : Z.D, GD v n (x - y) → y ≠ 0 ∧ At v (y⁻¹ * θ * y) := by
  obtain ⟨n, hn⟩ := OR.exists_near_all (v := v)
    (Units.map (Z.loc v).toMonoidHom (Units.mk0 x h0))
  refine ⟨n, fun y hy ↦ ?_⟩
  rw [GD, map_sub] at hy
  obtain ⟨h1, h2⟩ := hn y hy
  refine ⟨h1, h2 θ ?_⟩
  rw [At, map_mul, map_mul] at hx
  exact hx

theorem conj_smul {q : ℚ} (hq : q ≠ 0) (x θ : Z.D) : (q • x)⁻¹ * θ * (q • x) = x⁻¹ * θ * x := by
  have : (q • x)⁻¹ = q⁻¹ • x⁻¹ := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · exact inv_eq_of_mul_eq_one_right (by
        rw [smul_mul_smul_comm, mul_inv_cancel₀ hq, mul_inv_cancel₀ hx, one_smul])
  rw [this, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, inv_smul_smul₀ hq]

open Classical in
/-- Local conjugators in `Cn` glue to a global one. -/
theorem exists_glue_cen {T : Finset Place} (hT : T.Nonempty) {θ : Z.D} (X : Place → Z.D)
    (hX : ∀ v ∈ T, UnC I (X v) ∧ At v ((X v)⁻¹ * θ * X v)) :
    ∃ Y, UnC I Y ∧ ∀ v ∈ T, At v (Y⁻¹ * θ * Y) := by
  have near : ∀ v, ∃ n : ℕ, v ∈ T → ∀ y : Z.D, GD v n (X v - y) →
      y ≠ 0 ∧ At v (y⁻¹ * θ * y) := fun v ↦ by
    by_cases hv : v ∈ T
    · obtain ⟨n, hn⟩ := exists_near_gd (hX v hv).1.2 (hX v hv).2
      exact ⟨n, fun _ ↦ hn⟩
    · exact ⟨0, fun h ↦ absurd h hv⟩
  choose n hn using near
  choose k hk using fun v : Place ↦ exists_gd_all (v := v) fun w : T ↦ X w
  let N := T.sup n + T.sup k
  let t : Place → ℕ := fun v ↦ modV (T.erase v) ^ N
  have ht : ∀ v, ((t v : ℕ) : ℚ) ≠ 0 := fun v ↦ Nat.cast_ne_zero.2 (pow_ne_zero _ (modV_ne _))
  let Y : Z.D := ∑ w ∈ T, ((t w : ℕ) : ℚ) • X w
  have hY : ∀ v ∈ T, Y ≠ 0 ∧ At v (Y⁻¹ * θ * Y) := fun v hv ↦ by
    have h1 : GD v (n v) (((t v : ℕ) : ℚ) • X v - Y) := by
      simp only [Y]
      rw [← Finset.add_sum_erase T _ hv, sub_add_cancel_left]
      refine (gd_sum _ fun w hw ↦ ?_).neg
      have hw' : v ∈ T.erase w := Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase hw).symm, hv⟩
      have h2 : GQ v N ((t w : ℕ) : ℚ) :=
        (gq_nat_iff _ N).2 (pow_dvd_pow_of_dvd (dvd_modV.2 hw') N)
      have h3 := GD.smul h2 (hk v ⟨w, Finset.mem_of_mem_erase hw⟩)
      have := Finset.le_sup (f := n) hv
      have := Finset.le_sup (f := k) hv
      exact h3.mono (by simp only [N]; omega)
    have h4 := GD.smul (gq_inv_nat (v := v) (not_dvd_modV_pow (Finset.notMem_erase v T) N)) h1
    rw [smul_sub, inv_smul_smul₀ (ht v), zero_add] at h4
    obtain ⟨h5, h6⟩ := hn v hv _ h4
    rw [conj_smul (inv_ne_zero (ht v))] at h6
    exact ⟨right_ne_zero_of_smul h5, h6⟩
  obtain ⟨v₀, hv₀⟩ := hT
  exact ⟨Y, ⟨Commute.sum_left _ _ _ fun w hw ↦ (hX w hw).1.1.smul_left _, (hY v₀ hv₀).1⟩,
    fun v hv ↦ (hY v hv).2⟩

/-! ## Assembly -/

theorem ramR_neg (S : Md) : RamR S.m (-(S.m : ℤ)) := by
  classical
  intro p hp hd
  refine ⟨(Int.natCast_dvd_natCast.2 hd).neg_right, fun h ↦ ?_⟩
  have h' : p ^ 2 ∣ S.m := by exact_mod_cast (dvd_neg.1 h)
  obtain ⟨v, hv, rfl⟩ := (Nat.Prime.prime hp).exists_mem_finset_dvd hd |>.imp fun v h ↦
    And.intro h.1 ((Nat.prime_dvd_prime_iff_eq hp (prime_prime v)).1 h.2).symm
  have e : S.m = v.prime * modV (S.V.erase v) := (Finset.mul_prod_erase _ _ hv).symm
  rw [e, pow_two] at h'
  exact Finset.notMem_erase v S.V (dvd_modV.1 (Nat.dvd_of_mul_dvd_mul_left hp.pos h'))

theorem coprime_modV {A B : Finset Place} (h : ∀ v ∈ A, v ∉ B) : Nat.Coprime (modV A) (modV B) :=
  Nat.coprime_prod_left_iff.2 fun v hv ↦ (prime_prime v).coprime_iff_not_dvd.2
    fun hd ↦ h v hv (dvd_modV.1 hd)

theorem five_le {p : ℕ} (hp : p.Prime) (h : ¬ p ∣ 60) : 5 ≤ p := by
  by_contra h'
  interval_cases p <;> revert hp h <;> decide

/-- **Placement**, using `NearC` on the fixed places. -/
theorem placed_of (hN : NearC) : PlaceC := by
  classical
  intro hA hB Z hO
  obtain ⟨S₀, hram, h60, hR⟩ := exists_md hO (Δ := 60) (by norm_num) (finite_not_good0 Z).toFinset
  have G : ∀ v ∉ S₀.V, Good0 Z v := fun v hv ↦ by
    by_contra h; exact hv (hR ((Set.Finite.mem_toFinset _).2 h))
  let r : ℤ := -(S₀.m : ℤ)
  have hr : r < 0 := neg_neg_of_pos (Int.natCast_pos.2 (Nat.pos_of_ne_zero S₀.hm))
  have hRR : RamR S₀.m r := ramR_neg S₀
  have hout : ∀ v ∉ S₀.V, 5 ≤ v.prime ∧ ¬ (v.prime : ℤ) ∣ r := fun v hv ↦
    ⟨five_le (prime_prime v) (G v hv).1, fun h ↦
      hv (dvd_modV.1 (Int.natCast_dvd_natCast.1 (dvd_neg.1 h)))⟩
  obtain ⟨g₀, hg₀, -⟩ := hA.cub S₀.m 1 ⟨0, 0, 0⟩ S₀.hm one_ne_zero (Nat.coprime_one_right _)
  obtain ⟨L₀, _, _, u₀, hu₀⟩ := hA.fld S₀ g₀ hg₀
  have F₀ := LayerExclusion.Ar.cf_of (LayerExclusion.Ar.noRoot_of S₀ hg₀) hu₀
  obtain ⟨ψ₀, s₀, hs₀, hc₀⟩ := hA.emb Z S₀ r hr hram hRR g₀ L₀ u₀ hg₀ hu₀
  obtain ⟨c, hc, hθ, hs⟩ := hB Z hO S₀ hram (ψ₀ u₀) s₀
    (u₀.isIntegral_coe.map ψ₀.toRingHom.toIntAlgHom) (isIntegral_sq hs₀) hc₀
  have e : ∀ z, cjD (inv_ne_zero hc) z = c⁻¹ * z * c := fun z ↦ by rw [cjD_apply, inv_inv]
  rw [← e] at hθ hs
  let I : Invol Z := ⟨r, hr, cjD (inv_ne_zero hc) s₀, by rw [← map_mul, hs₀, map_intCast], hs⟩
  let ψ₁ := (cjD (inv_ne_zero hc)).comp ψ₀
  have cs₁ : ∀ y, Commute (ψ₁ y) I.s := (cf_cf F₀).comm ψ₁ (x := I.s) (hc₀.map (cjD (inv_ne_zero hc)))
  have hemb : ∀ (g : Cub) (L : Type) [Field L] [NumberField L] (u : 𝓞 L), Inert S₀.m g →
      IsField L g u → ∃ ψ : L →ₐ[ℚ] Z.D, ∀ y, Commute (ψ y) I.s := fun g L _ _ u hg hu ↦ by
    obtain ⟨ψ, s', hs', hc'⟩ := hA.emb Z S₀ r hr hram hRR g L u hg hu
    obtain ⟨d, hd, hdd⟩ := exists_conj_sq hr I.sq hs'
    have ed : cjD hd s' = I.s := by rw [cjD_apply, ← hdd, mul_inv_cancel_right₀ hd]
    have F := LayerExclusion.Ar.cf_of (LayerExclusion.Ar.noRoot_of S₀ hg) hu
    exact ⟨(cjD hd).comp ψ, (cf_cf F).comm _ (x := I.s) (ed ▸ hc'.map (cjD hd))⟩
  obtain ⟨-, j, hj0, hj, cj⟩ := eH_facts ψ₁ cs₁ F₀.deg
  obtain ⟨b, hb⟩ := hN hA Z hO I S₀ g₀ (ψ₁ u₀) j hg₀ (cs₁ _) (ev_map F₀ ψ₁)
    (fun _ _ ↦ gd_of_mem hθ) hj (cj _).symm hj0
  refine ⟨⟨I, S₀, hram, hRR, hout, hemb, fun S hS ↦ ?_⟩⟩
  obtain ⟨g, hg, hgc⟩ := hA.cub (modV (S.V \ S₀.V)) (S₀.m ^ (0 + b + 1)) g₀ (modV_ne _)
    (pow_ne_zero _ S₀.hm) ((coprime_modV fun v hv ↦ (Finset.mem_sdiff.1 hv).2).pow_right _)
  have hgi : Inert S₀.m g := inert_congr hg₀ (cong_le (dvd_pow_self _ (Nat.succ_ne_zero _)) hgc)
  have hgS : Inert S.m g := fun p hp hd ↦ by
    obtain ⟨v, hv, hd'⟩ := (Nat.Prime.prime hp).exists_mem_finset_dvd hd
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (prime_prime v)).1 hd'
    by_cases h0 : v ∈ S₀.V
    · exact hgi _ hp (dvd_modV.2 h0)
    · exact hg _ hp (dvd_modV.2 (Finset.mem_sdiff.2 ⟨hv, h0⟩))
  obtain ⟨L, _, _, u, hu⟩ := hA.fld S₀ g hgi
  have F := LayerExclusion.Ar.cf_of (LayerExclusion.Ar.noRoot_of S₀ hgi) hu
  obtain ⟨ψ, cs⟩ := hemb g L u hgi hu
  obtain ⟨X₀, -, hX₀, hX₀', -⟩ := hb 0 g (ψ u) hgc (cs _) (ev_map F ψ)
  have hX₀i : Dm S₀.V 0 (X₀⁻¹ * ψ u * X₀) := sm_of_sub (S₀.F Z) hX₀' fun _ _ ↦ gd_of_mem hθ
  have loc : ∀ v, ∃ x, v ∈ S.V → UnC I x ∧ At v (x⁻¹ * ψ u * x) := fun v ↦ by
    by_cases h0 : v ∈ S₀.V
    · exact ⟨X₀, fun _ ↦ ⟨hX₀, hX₀i v h0⟩⟩
    · obtain ⟨x, hx⟩ := exists_loc_cen (G v h0) (uv_s (I := I) (hout v h0).2) (cs _) (ev_map F ψ)
      exact ⟨x, fun _ ↦ hx⟩
  choose X hX using loc
  obtain ⟨Y, hY, hYi⟩ := exists_glue_cen S.ne X hX
  obtain ⟨ψ', hψ', cs'⟩ := exists_moved cs hY
  exact ⟨g, L, _, _, u, ψ', hgS, hu, cs', by rw [hψ']; exact hYi⟩

end

end KernelCore.Ob
end
