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

public import QuaternionKernel.Kummer.Local
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.ClassQuotient
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Congruence
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Integral

/-!
# Approximation of powers of a global element by elements supported on a set of primes of positive density
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

open NumberField IsDedekindDomain Filter Topology TauCeti.GlobalNumberFields

namespace Inputs.Tor

open QuaternionKernel QuaternionKernel.Detect

noncomputable section

open Classical

variable {L : Type} [Field L] [NumberField L]

/-- The modulus `∏_{v ∈ T} v^(m+1)`. -/
def md (T : Finset (QuaternionKernel.Place L)) (m : ℕ) : Modulus L where
  finitePart := ∏ v ∈ T, v.asIdeal ^ (m + 1)
  finitePart_ne_bot := by
    rw [← Ideal.zero_eq_bot, Finset.prod_ne_zero_iff]
    exact fun v _ ↦ pow_ne_zero _ (by simpa using v.ne_bot)
  infinitePart := ∅

variable {T : Finset (QuaternionKernel.Place L)} {m : ℕ}

theorem dvd_md {v : QuaternionKernel.Place L} : v.asIdeal ∣ (md T m).finitePart ↔ v ∈ T := by
  refine ⟨fun h => ?_, fun h => (dvd_pow_self _ m.succ_ne_zero).trans
    (Finset.dvd_prod_of_mem (fun v : QuaternionKernel.Place L => v.asIdeal ^ (m + 1)) h)⟩
  obtain ⟨w, hw, hd⟩ := (Prime.dvd_finsetProd_iff v.prime _).1 h
  exact (dvd_prodP (A := T)).1
    ((v.prime.dvd_of_dvd_pow hd).trans (Finset.dvd_prod_of_mem _ hw))

theorem mem_md {I : Ideal (𝓞 L)} : I ∈ integralIdealsPrimeTo (md T m) ↔ PrimeTo T I := by
  rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff, PrimeTo]
  simp only [Modulus.mem_support_iff, dvd_md]
  simp only [Ideal.dvd_iff_le]

/-- The ray class of an idele. -/
def rc (𝔪 : Modulus L) : IdeleGroup (𝓞 L) L →* RayClassGroup 𝔪 :=
  (rayClassQuotient 𝔪).comp (QuotientGroup.mk' _)

/-- Ideles supported on `W`. -/
def supp (W : Set (QuaternionKernel.Place L)) : Subgroup (IdeleGroup (𝓞 L) L) where
  carrier := {y | ∀ v, v ∉ W → v.ideleFiniteCoord y = 1}
  one_mem' v _ := map_one _
  mul_mem' hx hy v hv := by rw [map_mul, hx v hv, hy v hv, one_mul]
  inv_mem' hx v hv := by rw [map_inv, hx v hv, inv_one]

/-- The ray class of an integral ideal. -/
def ic (𝔪 : Modulus L) (I : Ideal (𝓞 L)) : RayClassGroup 𝔪 :=
  if h : I ∈ integralIdealsPrimeTo 𝔪 then idealClass 𝔪 ⟨I, h⟩ else 1

theorem ic_eq (𝔪 : Modulus L) (I : integralIdealsPrimeTo 𝔪) : ic 𝔪 I = idealClass 𝔪 I :=
  dite_eq_left I.2

/-- A quotient of the ray class group. -/
def quot (T : Finset (QuaternionKernel.Place L)) (m : ℕ) (H : Subgroup (RayClassGroup (md T m))) :
    RayQuot L where
  G := Additive (RayClassGroup (md T m) ⧸ H)
  fin := Fintype.ofFinite _
  T := T
  m := (md T m).finitePart
  m_supp := ⟨(md T m).finitePart_ne_bot, fun _ h => dvd_md.1 (Ideal.dvd_iff_le.2 h)⟩
  f I := .ofMul (QuotientGroup.mk (ic (md T m) I))
  mul I J hI hJ := by
    have := ic_eq (md T m) (⟨I, mem_md.2 hI⟩ * ⟨J, mem_md.2 hJ⟩)
    rw [Submonoid.coe_mul] at this
    rw [this, ic_eq _ ⟨I, mem_md.2 hI⟩, ic_eq _ ⟨J, mem_md.2 hJ⟩, map_mul]
    rfl
  surj x := by
    obtain ⟨c, hc⟩ := QuotientGroup.mk_surjective x.toMul
    obtain ⟨I, rfl⟩ := idealClass_surjective _ c
    exact ⟨I, mem_md.1 I.2, by rw [ic_eq, hc]; rfl⟩
  ray b hb hI _ := by
    have hb0 : b ≠ 0 := fun h => hI.1 (by simp [h])
    have h1 : idealClass (md T m) ⟨_, mem_md.2 hI⟩ = 1 :=
      (idealClass_eq_one_iff _).2 ⟨Units.mk0 (b : L) (by exact_mod_cast hb0),
        isCongrOne_of_sub_one_mem rfl hb fun w hw => absurd hw (Finset.notMem_empty w),
        FractionalIdeal.coeIdeal_span_singleton b⟩
    rw [ic_eq _ ⟨_, mem_md.2 hI⟩, h1]
    rfl

theorem ic_mem (W : Set (QuaternionKernel.Place L)) {v : QuaternionKernel.Place L} (hv : v ∈ W) (hT : v ∉ T) :
    ic (md T m) v.asIdeal ∈ (supp W).map (rc (md T m)) := by
  obtain ⟨π, hπ⟩ := TauCeti.exists_isUniformizer (v.adicCompletion L)
  have hI : v.asIdeal ∈ integralIdealsPrimeTo (md T m) := mem_md.2 ⟨v.ne_bot,
    fun w hw hle => hT (HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top hle) ▸ hw)⟩
  refine ⟨IdeleGroup.ofAdicCompletion (𝓞 L) L v π, fun w hw =>
    w.ideleFiniteCoord_ofAdicCompletion_of_ne (fun e => hw (e ▸ hv)) π, ?_⟩
  rw [ic_eq _ ⟨_, hI⟩, idealClass_apply]
  exact rayClassQuotient_ofAdicCompletion_of_isUniformizer hπ _
    (TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom _ _)

/-- `W` has Dirichlet density at least `1/B`. -/
def Dense' (B : ℕ) (W : Set (QuaternionKernel.Place L)) : Prop :=
  ∃ M : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ), ∃ P : Finset (QuaternionKernel.Place L), (∀ v ∈ P, v ∈ W) ∧
    lam s / B - M ≤ ∑ v ∈ P, wt s v.asIdeal

theorem index_le (hR : RayBound) {B : ℕ} (hB : 0 < B) {W : Set (QuaternionKernel.Place L)}
    (hW : Dense' B W) (hWT : ∀ v ∈ W, v ∉ T) :
    ((supp W).map (rc (md T m))).index ≤ B := by
  by_contra hlt
  set H := (supp W).map (rc (md T m))
  obtain ⟨M, hM⟩ := hR L (quot T m H)
  obtain ⟨M', hM'⟩ := hW
  have hc : Fintype.card (quot T m H).G = H.index := by
    rw [Subgroup.index, ← Nat.card_eq_fintype_card]; rfl
  rw [hc] at hM
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hlt' : (B : ℝ) < H.index := by exact_mod_cast not_le.1 hlt
  have hpos : 0 < 1 / (B : ℝ) - 1 / H.index :=
    sub_pos.2 (one_div_lt_one_div_of_lt hB' hlt')
  obtain ⟨s, h1, ⟨P, hP, h2⟩, h3⟩ := (hM.and (hM'.and (tendsto_lam.eventually_gt_atTop
    ((M + M') / (1 / (B : ℝ) - 1 / H.index))))).exists
  have h4 := h1 P fun v hv => ⟨hWT v (hP v hv),
    congrArg Additive.ofMul ((QuotientGroup.eq_one_iff _).2 (ic_mem W (hP v hv) (hWT v (hP v hv))))⟩
  rw [div_lt_iff₀ hpos] at h3
  have : lam s * (1 / (B : ℝ) - 1 / H.index) = lam s / B - lam s / H.index := by ring
  linarith

/-- A power of `α` is approximated on `T` by an element that is a unit outside `T ∪ W`. -/
theorem exists_approx {N : ℕ} {W : Set (QuaternionKernel.Place L)} (hWT : ∀ v ∈ W, v ∉ T)
    (hN : ∀ i, 0 < i → i ≤ ((supp W).map (rc (md T m))).index → i ∣ N) (α : Lˣ) :
    ∃ β : Lˣ, (∀ v ∈ T, v.valuation L ((β : L) / (α : L) ^ N - 1) ≤ WithZero.exp (-(m : ℤ))) ∧
      ∀ v, v ∉ T → v ∉ W → v.valuation L β = 1 := by
  set x : IdeleGroup (𝓞 L) L := ∏ v ∈ T, IdeleGroup.ofAdicCompletion (𝓞 L) L v (Kum.loc v α)
  have hx : ∀ v : QuaternionKernel.Place L, v.ideleFiniteCoord x = if v ∈ T then Kum.loc v α else 1 :=
    fun v => v.ideleFiniteCoord_prod_ofAdicCompletion T _
  obtain ⟨y, hy, hyx⟩ := Subgroup.pow_mem_of_index_ne_zero_of_dvd
    Subgroup.index_ne_zero_of_finite (rc (md T m) x) hN
  have h0 : ((x ^ N * y⁻¹ : IdeleGroup (𝓞 L) L) : IdeleClassGroup (𝓞 L) L) ∈
      raySubgroup (md T m) := by
    rw [← ker_rayClassQuotient, MonoidHom.mem_ker]
    change rc (md T m) _ = 1
    rw [map_mul, map_inv, map_pow, hyx, mul_inv_cancel]
  obtain ⟨z, hz, _, ⟨β, rfl⟩, e⟩ := Subgroup.mem_sup.1 (mk_mem_raySubgroup_iff.1 h0)
  have hz' : IdeleGroup.unitEmbedding (𝓞 L) L β * (x ^ N)⁻¹ * y ∈
      ideleCongruenceSubgroup (md T m) := by
    have : IdeleGroup.unitEmbedding (𝓞 L) L β * (x ^ N)⁻¹ * y = z⁻¹ := by
      rw [eq_inv_iff_mul_eq_one, mul_right_comm, mul_comm _ z, ← mul_assoc z, e,
      mul_right_comm, inv_mul_cancel_right, mul_inv_cancel]
    rw [this]; exact inv_mem hz
  obtain ⟨h1, h2, -⟩ := mem_ideleCongruenceSubgroup_iff.1 hz'
  have hc : ∀ v : QuaternionKernel.Place L, ((v.ideleFiniteCoord
      (IdeleGroup.unitEmbedding (𝓞 L) L β * (x ^ N)⁻¹ * y) : (Kv v)ˣ) : Kv v) =
      algebraMap L (Kv v) β / ((v.ideleFiniteCoord x : (Kv v)ˣ) : Kv v) ^ N *
        ((v.ideleFiniteCoord y : (Kv v)ˣ) : Kv v) := fun v => by
    rw [map_mul, map_mul, map_inv, map_pow, HeightOneSpectrum.ideleFiniteCoord_unitEmbedding,
      div_eq_mul_inv]
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
    rfl
  refine ⟨β, fun v hv => ?_, fun v hv hw => ?_⟩
  · have hpow : v.asIdeal ^ (m + 1) ∣ (md T m).finitePart := Finset.dvd_prod_of_mem _ hv
    have hexp := (Modulus.pow_dvd_finitePart_iff_le_exponent (md T m) v).1 hpow
    have h := (h2 v (dvd_md.2 hv)).trans (WithZero.exp_le_exp.2 (show -(↑((md T m).exponent v) : ℤ)
      ≤ -(m : ℤ) by omega))
    rw [hc, hx, ite_eq_left hv, hy v fun h => hWT v h hv, Kum.coe_loc, Units.val_one, mul_one,
      ← map_pow, ← map_div₀, ← map_one (algebraMap L (Kv v)), ← map_sub, Kum.valued_alg] at h
    exact h
  · have h := h1 v (mt dvd_md.1 hv)
    rwa [hc, hx, ite_eq_right hv, hy v hw, Units.val_one, one_pow, div_one, mul_one,
      Kum.valued_alg] at h

end

end Inputs.Tor
