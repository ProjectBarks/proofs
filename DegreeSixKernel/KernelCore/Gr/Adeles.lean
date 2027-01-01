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
public import DegreeSixKernel.KernelCore.Pre
public import DegreeSixKernel.KernelCore.Gr.Place
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-!
# The ring of adeles outside `S`
-/

set_option autoImplicit false

namespace KernelCore.Gr

open DegreeSixKernel NumberField IsDedekindDomain Filter Topology Set Metric
open scoped RestrictedProduct

noncomputable section

/-! ## Places -/

/-- The ring of integers of `ℚ_v`. -/
abbrev Ov (v : Place) : ValuationSubring (Kv v) := v.adicCompletionIntegers ℚ

theorem prime_dvd_iff (v : Place) (n : ℕ) : v.prime ∣ n ↔ (n : 𝓞 ℚ) ∈ v.asIdeal := by
  rw [Rat.HeightOneSpectrum.natGenerator_dvd_iff,
    ← map_natCast (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)), Ideal.apply_mem_of_equiv_iff]

theorem rat_mem_Ov_iff (v : Place) (q : ℚ) :
    algebraMap ℚ (Kv v) q ∈ Ov v ↔ ¬ v.prime ∣ q.den := by
  rw [HeightOneSpectrum.mem_adicCompletionIntegers, prime_dvd_iff,
    ← Rat.valuation_le_one_iff_den]
  exact Iff.of_eq (congrArg (· ≤ 1) (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v q))

theorem natCast_mem_Ov (v : Place) (n : ℕ) : (n : Kv v) ∈ Ov v := natCast_mem _ n

theorem norm_natCast_eq_one {v : Place} {n : ℕ} (h : ¬ v.prime ∣ n) : ‖(n : Kv v)‖ = 1 := by
  simpa using (norm_algebraMap_eq_one v (n : 𝓞 ℚ)).2 (mt (prime_dvd_iff v n).2 h)

theorem norm_prime_lt_one (v : Place) : ‖(v.prime : Kv v)‖ < 1 := by
  simpa using (norm_algebraMap_lt_one v (v.prime : 𝓞 ℚ)).2 ((prime_dvd_iff v _).1 dvd_rfl)

theorem inv_natCast_mem_Ov {v : Place} {n : ℕ} (h : ¬ v.prime ∣ n) : (n : Kv v)⁻¹ ∈ Ov v := by
  rw [← norm_le_one_iff_mem, norm_inv, norm_natCast_eq_one h, inv_one]

theorem isOpen_Ov (v : Place) : IsOpen (Ov v : Set (Kv v)) := Valued.isOpen_valuationSubring _

theorem isCompact_Ov (v : Place) : IsCompact (Ov v : Set (Kv v)) := by
  convert isCompact_unitBall v using 1
  ext x; rw [mem_closedBall_zero_iff, norm_le_one_iff_mem]; rfl

theorem exists_pow_mem_nhds (v : Place) {U : Set (Kv v)} (hU : U ∈ 𝓝 (0 : Kv v)) :
    ∃ k : ℕ, ∀ x ∈ Ov v, (v.prime : Kv v) ^ k * x ∈ U := by
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (norm_prime_lt_one v)
  refine ⟨k, fun x hx => h ?_⟩
  rw [mem_ball_zero_iff, norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (by positivity) ((norm_le_one_iff_mem v x).2 hx)).trans_lt hk

theorem exists_pow_mul_mem_Ov (v : Place) (x : Kv v) :
    ∃ k : ℕ, (v.prime : Kv v) ^ k * x ∈ Ov v := by
  have ht : Tendsto (fun k : ℕ => (v.prime : Kv v) ^ k * x) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (norm_prime_lt_one v)).mul_const x
  exact (ht.eventually ((isOpen_Ov v).mem_nhds (zero_mem _))).exists

theorem suppIn_one (S : Finset Place) : SuppIn S 1 :=
  ⟨one_ne_zero, fun v hv =>
    absurd (Nat.dvd_one.1 hv) (Rat.HeightOneSpectrum.prime_natGenerator v).ne_one⟩

theorem suppIn_mul {S : Finset Place} {m n : ℕ} (hm : SuppIn S m) (hn : SuppIn S n) :
    SuppIn S (m * n) :=
  ⟨mul_ne_zero hm.1 hn.1, fun v hv =>
    ((Rat.HeightOneSpectrum.prime_natGenerator v).dvd_mul.1 hv).elim (hm.2 v) (hn.2 v)⟩

theorem suppIn_of_dvd {S : Finset Place} {m n : ℕ} (hn : SuppIn S n) (h : m ∣ n) : SuppIn S m :=
  ⟨ne_zero_of_dvd_ne_zero hn.1 h, fun v hv => hn.2 v (hv.trans h)⟩

theorem suppIn_prod {S : Finset Place} {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (h : ∀ i ∈ s, SuppIn S (f i)) : SuppIn S (∏ i ∈ s, f i) :=
  Finset.prod_induction f (SuppIn S) (fun _ _ => suppIn_mul) (suppIn_one S) h

theorem suppIn_den_iff (S : Finset Place) (q : ℚ) :
    SuppIn S q.den ↔ ∀ v : Out S, algebraMap ℚ (Kv v.1) q ∈ Ov v.1 :=
  ⟨fun h v => (rat_mem_Ov_iff _ _).2 fun hd => v.2 (h.2 _ hd),
    fun h => ⟨q.den_nz, fun v hv => by_contra fun hvS => (rat_mem_Ov_iff _ _).1 (h ⟨v, hvS⟩) hv⟩⟩

theorem suppIn_empty_iff {m : ℕ} : SuppIn ∅ m ↔ m = 1 := by
  refine ⟨fun h => by_contra fun h1 => ?_, fun h => h ▸ suppIn_one _⟩
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h1
  have := h.2 (Rat.HeightOneSpectrum.primesEquiv.symm ⟨p, hp⟩)
  rw [show Place.prime (Rat.HeightOneSpectrum.primesEquiv.symm ⟨p, hp⟩ : Place) = p from
    congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply _)] at this
  simp [hd] at this

/-! ## Adeles -/

/-- The underlying restricted product. -/
abbrev RP (S : Finset Place) : Type := Πʳ v : Out S, [Kv v.1, v.1.adicCompletionIntegers ℚ]

variable {S : Finset Place}

/-- Evaluation at a place. -/
def ev (v : Out S) : Adeles S →+* Kv v.1 :=
  RestrictedProduct.evalRingHom (fun v : Out S => Kv v.1) v

theorem ev_ext {a b : Adeles S} (h : ∀ v, ev v a = ev v b) : a = b :=
  RestrictedProduct.ext _ _ h

@[simp] theorem ev_algebraMap (v : Out S) (q : ℚ) :
    ev v (algebraMap ℚ (Adeles S) q) = algebraMap ℚ (Kv v.1) q := rfl

theorem eventually_ev_mem (a : Adeles S) : ∀ᶠ v in cofinite, ev v a ∈ Ov v.1 :=
  (show RP S from a).2

theorem continuous_ev (v : Out S) : Continuous (ev v) :=
  RestrictedProduct.continuous_eval (R := fun v : Out S => Kv v.1) v

instance : T2Space (Adeles S) := inferInstanceAs (T2Space (RP S))

/-- Build an adele. -/
def mkAd (f : ∀ v : Out S, Kv v.1) (h : ∀ᶠ v in cofinite, f v ∈ Ov v.1) : Adeles S :=
  (⟨f, h⟩ : RP S)

@[simp] theorem ev_mkAd (f : ∀ v : Out S, Kv v.1) (h) (v : Out S) : ev v (mkAd f h) = f v := rfl

variable (S) in
/-- The integral adeles. -/
def Zhat : Subring (Adeles S) where
  carrier := {a | ∀ v, ev v a ∈ Ov v.1}
  mul_mem' ha hb v := by rw [map_mul]; exact mul_mem (ha v) (hb v)
  one_mem' v := by rw [map_one]; exact one_mem _
  add_mem' ha hb v := by rw [map_add]; exact add_mem (ha v) (hb v)
  zero_mem' v := by rw [map_zero]; exact zero_mem _
  neg_mem' ha v := by rw [map_neg]; exact neg_mem (ha v)

theorem mem_Zhat {a : Adeles S} : a ∈ Zhat S ↔ ∀ v, ev v a ∈ Ov v.1 := Iff.rfl

theorem algebraMap_mem_Zhat {q : ℚ} : algebraMap ℚ (Adeles S) q ∈ Zhat S ↔ SuppIn S q.den :=
  (suppIn_den_iff S q).symm

theorem isOpen_Zhat : IsOpen (Zhat S : Set (Adeles S)) :=
  RestrictedProduct.isOpen_forall_mem (R := fun v : Out S => Kv v.1) fun v => isOpen_Ov v.1

theorem range_structureMap_eq :
    range (RestrictedProduct.structureMap (fun v : Out S => Kv v.1)
      (fun v => (v.1.adicCompletionIntegers ℚ : Set (Kv v.1))) cofinite) =
      (Zhat S : Set (Adeles S)) :=
  RestrictedProduct.range_structureMap _ _

theorem isCompact_Zhat : IsCompact (Zhat S : Set (Adeles S)) := by
  have : ∀ v : Out S, CompactSpace (v.1.adicCompletionIntegers ℚ : Set (Kv v.1)) :=
    fun v => isCompact_iff_compactSpace.1 (isCompact_Ov v.1)
  rw [← range_structureMap_eq]
  exact isCompact_range (RestrictedProduct.isEmbedding_structureMap
    (R := fun v : Out S => Kv v.1)).continuous

/-- `n Ẑ`. -/
def nZhat (S : Finset Place) (n : ℕ) : Set (Adeles S) := (fun a => (n : Adeles S) * a) '' Zhat S

theorem mem_nZhat {n : ℕ} {a : Adeles S} :
    a ∈ nZhat S n ↔ ∃ b ∈ Zhat S, (n : Adeles S) * b = a := Iff.rfl

theorem isUnit_natCast {n : ℕ} (hn : n ≠ 0) : IsUnit (n : Adeles S) := by
  simpa using (IsUnit.mk0 (n : ℚ) (Nat.cast_ne_zero.2 hn)).map (algebraMap ℚ (Adeles S))

theorem nZhat_eq_preimage {n : ℕ} (hn : n ≠ 0) :
    nZhat S n = (fun a => algebraMap ℚ (Adeles S) (n : ℚ)⁻¹ * a) ⁻¹' Zhat S := by
  have h : algebraMap ℚ (Adeles S) (n : ℚ)⁻¹ * n = 1 := by
    rw [← map_natCast (algebraMap ℚ (Adeles S)), ← map_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn), map_one]
  ext a
  refine ⟨?_, fun ha => ⟨_, ha, ?_⟩⟩
  · rintro ⟨b, hb, rfl⟩
    change _ * (_ * b) ∈ Zhat S
    rwa [← mul_assoc, h, one_mul]
  · change (n : Adeles S) * (_ * a) = a
    rw [← mul_assoc, mul_comm (n : Adeles S), h, one_mul]

theorem isOpen_nZhat {n : ℕ} (hn : n ≠ 0) : IsOpen (nZhat S n) := by
  rw [nZhat_eq_preimage hn]
  exact isOpen_Zhat.preimage (continuous_const.mul continuous_id)

theorem zero_mem_nZhat (n : ℕ) : (0 : Adeles S) ∈ nZhat S n := ⟨0, zero_mem _, mul_zero _⟩

theorem nZhat_subset (n : ℕ) : nZhat S n ⊆ Zhat S := by
  rintro _ ⟨b, hb, rfl⟩; exact mul_mem (natCast_mem _ n) hb

theorem nZhat_mul_subset (m n : ℕ) : nZhat S (m * n) ⊆ nZhat S m := by
  rintro _ ⟨b, hb, rfl⟩
  exact ⟨n * b, mul_mem (natCast_mem _ n) hb, by push_cast; ring⟩

theorem nZhat_subset_of_dvd {m n : ℕ} (h : m ∣ n) : nZhat S n ⊆ nZhat S m := by
  obtain ⟨k, rfl⟩ := h; exact nZhat_mul_subset m k

theorem algebraMap_mem_nZhat {n : ℕ} (hn : n ≠ 0) {q : ℚ} :
    algebraMap ℚ (Adeles S) q ∈ nZhat S n ↔ SuppIn S (q / n).den := by
  rw [nZhat_eq_preimage hn, ← algebraMap_mem_Zhat, div_eq_inv_mul, map_mul]; rfl

/-- The sets `n Ẑ` form a basis of neighbourhoods of `0`. -/
theorem exists_nZhat_subset {U : Set (Adeles S)} (hU : U ∈ 𝓝 (0 : Adeles S)) :
    ∃ n : ℕ, n ≠ 0 ∧ nZhat S n ⊆ U := by
  classical
  let sm := RestrictedProduct.structureMap (fun v : Out S => Kv v.1)
    (fun v => (v.1.adicCompletionIntegers ℚ : Set (Kv v.1))) cofinite
  let z : ∀ v : Out S, (v.1.adicCompletionIntegers ℚ : Set (Kv v.1)) :=
    fun v => ⟨0, zero_mem (Ov v.1)⟩
  have hU' : sm ⁻¹' U ∈ 𝓝 z := by
    have := RestrictedProduct.nhds_eq_map_structureMap (R := fun v : Out S => Kv v.1)
      (fun v => isOpen_Ov v.1) z
    exact (congrArg (U ∈ ·) this).mp hU
  rw [nhds_pi, Filter.mem_pi'] at hU'
  obtain ⟨T, t, ht, hsub⟩ := hU'
  have : ∀ v : Out S, ∃ k : ℕ, ∀ x : (v.1.adicCompletionIntegers ℚ : Set (Kv v.1)),
      (∃ y ∈ Ov v.1, (v.1.prime : Kv v.1) ^ k * y = x) → x ∈ t v := fun v => by
    obtain ⟨W, hW, hWt⟩ := mem_nhds_subtype _ _ _ |>.1 (ht v)
    obtain ⟨k, hk⟩ := exists_pow_mem_nhds v.1 hW
    exact ⟨k, fun x ⟨y, hy, e⟩ => hWt (show (x : Kv v.1) ∈ W from e ▸ hk y hy)⟩
  choose k hk using this
  refine ⟨∏ v ∈ T, v.1.prime ^ k v, Finset.prod_ne_zero_iff.2 fun v _ =>
    pow_ne_zero _ (Rat.HeightOneSpectrum.prime_natGenerator v.1).ne_zero, ?_⟩
  rintro _ ⟨b, hb, rfl⟩
  have hb' : ((∏ v ∈ T, v.1.prime ^ k v : ℕ) : Adeles S) * b ∈ Zhat S :=
    mul_mem (natCast_mem _ _) hb
  refine @hsub (fun v => ⟨_, hb' v⟩) fun v hv => hk v _ ?_
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun v : Out S => v.1.prime ^ k v) hv
  refine ⟨c * ev v b, mul_mem (natCast_mem _ c) (hb v), ?_⟩
  change _ = ev v (_ * b)
  rw [map_mul, map_natCast, hc]; push_cast; ring

/-- Every adele has a multiple in `Ẑ`. -/
theorem exists_natCast_mul_mem_Zhat (a : Adeles S) :
    ∃ n : ℕ, n ≠ 0 ∧ (n : Adeles S) * a ∈ Zhat S := by
  classical
  have hfin : {v : Out S | ev v a ∉ Ov v.1}.Finite := eventually_ev_mem a
  choose k hk using fun v : Out S => exists_pow_mul_mem_Ov v.1 (ev v a)
  refine ⟨∏ v ∈ hfin.toFinset, v.1.prime ^ k v, Finset.prod_ne_zero_iff.2 fun v _ =>
    pow_ne_zero _ (Rat.HeightOneSpectrum.prime_natGenerator v.1).ne_zero, fun v => ?_⟩
  rw [map_mul, map_natCast]
  by_cases hv : ev v a ∈ Ov v.1
  · exact mul_mem (natCast_mem _ _) hv
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun v : Out S => v.1.prime ^ k v)
    (hfin.mem_toFinset.2 hv)
  rw [hc]; push_cast
  convert mul_mem (hk v) (natCast_mem (Ov v.1) c) using 1
  ring

end

end KernelCore.Gr
end
