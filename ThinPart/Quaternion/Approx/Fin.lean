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

public import ThinPart.Quaternion.Approx.Index

@[expose] public section

set_option linter.all false

/-!
# Finitely many double cosets `Γ_V \ G_V / K_V`
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace GapTheory.QF.Approx

open NumberField IsDedekindDomain
open GapTheory.QF.Algebra (Q sc coord coord_sub emb pi qinv mul_qinv qinv_mul sc_mul mul_sc exists_bd
  nrd_smul nrd_sc nrd_qinv)
open GapTheory.QF.Lattice (Idx exists_nrd_le finite_integral_le)

/-- Split off the part of `d` prime to `m`. -/
theorem exists_split_coprime (m : ℕ) (d : ℕ) (hd : 0 < d) :
    ∃ s t, d = s * t ∧ Nat.Coprime s m ∧ t ∣ m ^ d := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    by_cases h : Nat.Coprime d m
    · exact ⟨d, 1, by simp, h, one_dvd _⟩
    obtain ⟨p, hp, hpd, hpm⟩ := Nat.Prime.not_coprime_iff_dvd.1 h
    obtain ⟨e, rfl⟩ := hpd
    have he : 0 < e := Nat.pos_of_mul_pos_left hd
    have hlt : e < p * e := lt_mul_left he hp.one_lt
    obtain ⟨s, t, rfl, hs, ht⟩ := ih e hlt he
    refine ⟨s, p * t, by ring, hs, (mul_dvd_mul hpm ht).trans ?_⟩
    rw [← pow_succ']
    exact pow_dvd_pow m hlt

/-- A finite colouring from a map to a finite type. -/
theorem exists_col {α β : Type} [Finite β] (f : α → β) :
    ∃ (N : ℕ) (col : α → Fin N), ∀ x y, col x = col y → f x = f y := by
  have := Fintype.ofFinite β
  exact ⟨_, fun x => Fintype.equivFin β (f x), fun _ _ h => (Fintype.equivFin β).injective h⟩

variable {k : Type} [Field k] [NumberField k]

/-- `v` lies above `m`. -/
def Above (m : ℕ) (v : Place k) : Prop := ‖(m : Kv v)‖ < 1

theorem finite_above {m : ℕ} (hm : 0 < m) : {v : Place k | Above m v}.Finite :=
  (finite_nat hm.ne').subset fun v hv => (nv_nat_lt_iff v m).1 hv

theorem nv_of_not_above {m : ℕ} {v : Place k} (h : ¬ Above m v) : nv v m = 1 :=
  (nv_natCast v m).trans (le_antisymm (nv_nat_le v m) (not_lt.1 h))

theorem above_of_dvd {m n : ℕ} {v : Place k} (h : m ∣ n) (hv : Above m v) : Above n v :=
  (norm_nat_le_of_dvd v h).trans_lt hv

theorem above_of_pow {m j : ℕ} {v : Place k} (h : Above (m ^ j) v) : Above m v :=
  (nv_nat_lt_iff v m).2 (v.isPrime.mem_of_pow_mem j (by
    rw [← Nat.cast_pow]; exact (nv_nat_lt_iff v _).1 h))

theorem nv_nat_pow (v : Place k) (m j : ℕ) : nv v ((m : k) ^ j) = ‖(m : Kv v)‖ ^ j := by
  simp [nv]

/-- A common natural multiple of finitely many nonzero integers. -/
theorem exists_common_mult (N : Finset k) (hN : ∀ ν ∈ N, Itg ν ∧ ν ≠ 0) :
    ∃ M : ℕ, 0 < M ∧ ∀ ν ∈ N, ∀ v : Place k, nv v M ≤ nv v ν := by
  have : ∀ ν : N, ∃ M : ℕ, 0 < M ∧ ∀ v : Place k, nv v M ≤ nv v ν := fun ν => by
    obtain ⟨hi, h0⟩ := hN ν ν.2
    obtain ⟨o, ho⟩ := hi.exists
    obtain ⟨M, hM, y, hy⟩ := exists_nat_mult (x := o)
      (by rintro rfl; exact h0 (by simpa using ho.symm))
    refine ⟨M, hM, fun v => ?_⟩
    have : (M : k) = ν * y := by
      rw [← ho]; simpa using (congrArg (algebraMap (𝓞 k) k) hy).symm
    rw [this, nv_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (itg_coe y v)
  choose M hM hle using this
  refine ⟨∏ ν, M ν, Finset.prod_pos fun ν _ => hM ν, fun ν hν v => ?_⟩
  refine le_trans ?_ (hle ⟨ν, hν⟩ v)
  rw [nv_natCast, nv_natCast]
  exact norm_nat_le_of_dvd v (Finset.dvd_prod_of_mem M (Finset.mem_univ _))

namespace Ctx

variable {X : Ctx k}

theorem at_nat_smul_iff {v : Place k} {n : ℕ} (hn : 0 < n) {t : ℝ} {x : X.D} :
    At v (nv v n * t) ((n : k) • x) ↔ At v t x := at_smul_iff (Nat.cast_ne_zero.2 hn.ne')

theorem At.nat {v : Place k} {t : ℝ} {x : X.D} (hx : At v t x) (n : ℕ) : At v t ((n : k) • x) :=
  hx.smul_le (itg_nat n v)

/-- A power of `m` clears denominators above `m`. -/
theorem exists_pow_clear {m : ℕ} (hm : 0 < m) (x : X.D) :
    ∃ j, ∀ v, Above m v → At v 1 (((m : k) ^ j) • x) := by
  obtain ⟨j, hj⟩ := exists_common (finite_above (k := k) hm).toFinset
    (fun v j => At v 1 (((m : k) ^ j) • x)) (fun v j j' h h' => by
      obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [pow_add, mul_comm, mul_smul, ← Nat.cast_pow]
      exact At.nat h' _) fun v hv => by
    obtain ⟨C, hC, hx⟩ := exists_bd (X.loc v x)
    obtain ⟨j, hj⟩ : ∃ j : ℕ, ‖(m : Kv v)‖ ^ j < 1 / (C + 1) :=
      exists_pow_lt_of_lt_one (by positivity) ((Set.Finite.mem_toFinset _).1 hv)
    refine ⟨j, (At.smul hx _).mono ?_⟩
    rw [nv_nat_pow]
    rw [lt_div_iff₀ (by positivity)] at hj
    have := pow_nonneg (norm_nonneg (m : Kv v)) j
    linarith
  exact ⟨j, fun v hv => hj v ((Set.Finite.mem_toFinset _).2 hv)⟩

/-- A denominator prime to `m`. -/
theorem exists_coprime_clear (m : ℕ) {x : X.D} (hx : ∀ v, Above m v → At v 1 x) :
    ∃ s, 0 < s ∧ Nat.Coprime s m ∧ InO ((s : k) • x) := by
  obtain ⟨d, hd, h⟩ := exists_den_D x
  obtain ⟨s, t, rfl, hs, ht⟩ := exists_split_coprime m d hd
  refine ⟨s, Nat.pos_of_mul_pos_right hd, hs, fun v => ?_⟩
  by_cases hv : Above m v
  · exact (hx v hv).nat s
  have htv : ¬ Above t v := fun htv => hv (above_of_pow (above_of_dvd ht htv))
  have := h v
  rw [Nat.cast_mul, mul_comm, mul_smul] at this
  rw [← at_nat_smul_iff (Nat.pos_of_mul_pos_left hd), nv_of_not_above htv, mul_one]
  exact this

/-- Finitely many classes modulo `M` of the elements integral on `T`. -/
theorem exists_classes_on (T : Set (Place k)) {M : ℕ} (hM : 0 < M) :
    ∃ (β : Type) (_ : Finite β) (f : X.D → β), ∀ x y : X.D, (∀ v ∈ T, At v 1 x) →
      (∀ v ∈ T, At v 1 y) → f x = f y → ∀ v ∈ T, At v (nv v M) (x - y) := by
  classical
  let W := (finite_above (k := k) hM).toFinset
  choose n hn using fun v : W => exists_pow_pi_le v.1 (nv_pos v.1 (Nat.cast_ne_zero.2 hM.ne'))
  choose β hβ f hf using fun v : W => exists_classes v.1 (n v)
  refine ⟨∀ v : W, Fin 4 → β v, inferInstance, fun x v i => f v (emb v.1 (coord x i)),
    fun x y hx hy e v hv => ?_⟩
  by_cases hvW : Above M v
  · let w : W := ⟨v, (Set.Finite.mem_toFinset _).2 hvW⟩
    exact at_iff.2 fun i => by
      rw [coord_sub, nv, map_sub]
      exact (hf w _ _ (at_iff.1 (hx v hv) i) (at_iff.1 (hy v hv) i)
        (congrFun (congrFun e w) i)).trans (hn w)
  · rw [nv_of_not_above hvW]; exact (hx v hv).sub (hy v hv)

/-- Two congruent elements of the same norm differ by an integral unit. -/
theorem at_mul_qinv {v : Place k} {x y : X.D} (hy : At v 1 y) (h0 : nrd y ≠ 0)
    (h : At v (nv v (nrd y)) (x - y)) : At v 1 (x * qinv y) := by
  have e : x * qinv y = 1 + (nrd y)⁻¹ • ((x - y) * star y) := by
    rw [← mul_smul_comm, ← qinv, sub_mul, mul_qinv h0, add_sub_cancel]
  rw [e]
  refine (at_one v).add (((h.mul hy.star).smul _).mono (le_of_eq ?_))
  rw [mul_one, nv, map_inv₀, norm_inv, inv_mul_cancel₀ (nv_pos v h0).ne']

/-- Finitely many classes, modulo left multiplication by units integral on `T`, of the
elements integral on `T` with norm in a finite set. -/
theorem exists_quot_col (T : Set (Place k)) (N : Finset k) (hN : ∀ ν ∈ N, Itg ν ∧ ν ≠ 0) :
    ∃ (β : Type) (_ : Finite β) (f : X.D → β), ∀ x y : X.D, (∀ v ∈ T, At v 1 x) →
      (∀ v ∈ T, At v 1 y) → nrd y ∈ N → f x = f y →
      nrd x = nrd y ∧ ∀ v ∈ T, At v 1 (x * qinv y) := by
  classical
  obtain ⟨M, hM, hle⟩ := exists_common_mult N hN
  obtain ⟨β, _, f, hf⟩ := exists_classes_on (X := X) T hM
  let g : X.D → Option N := fun x => if h : nrd x ∈ N then some ⟨nrd x, h⟩ else none
  refine ⟨Option N × β, inferInstance, fun x => (g x, f x), fun x y hx hy hyN e => ?_⟩
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  refine ⟨?_, fun v hv => at_mul_qinv (hy v hv) (hN _ hyN).2
    ((hf x y hx hy e2 v hv).mono (hle _ hyN v))⟩
  simp only [g, dite_eq_left hyN] at e1
  split_ifs at e1 with h
  exact congrArg Subtype.val (Option.some.inj e1)

variable (X) in
/-- The possible norms of short elements of integral norm. -/
theorem exists_norms (C : ℝ) : ∃ N : Finset k, (∀ ν ∈ N, Itg ν ∧ ν ≠ 0) ∧
    ∀ y : X.D, y ≠ 0 → Itg (nrd y) → GapTheory.QF.Lattice.sz (X.inf y) ≤ C → nrd y ∈ N := by
  classical
  obtain ⟨C', hC'⟩ := exists_nrd_le (a := X.a) (b := X.b) C
  refine ⟨(finite_integral_le (a := X.a) (b := X.b) C').toFinset.erase 0, fun ν hν => ?_,
    fun y hy hi hC => ?_⟩
  · obtain ⟨h0, hν⟩ := Finset.mem_erase.1 hν
    exact ⟨itg_of_isIntegral ((Set.Finite.mem_toFinset _).1 hν).1, h0⟩
  · refine Finset.mem_erase.2 ⟨X.div y hy, (Set.Finite.mem_toFinset _).2 ⟨hi.isIntegral, ?_⟩⟩
    have := hC' _ hC
    rwa [GapTheory.QF.nrd_qmap] at this

theorem nv_nrd_le {v : Place k} {x : X.D} (hx : At v 1 x) : nv v (nrd x) ≤ 1 := by
  simpa using hx.nrd

theorem nrd_star_mul (x : X.G) (y : X.D) : nrd (star x.val * y) = nrd y := by
  rw [nrd_mul, nrd_star, x.norm_eq, one_mul]

theorem star_mul_val (x : X.G) (y : X.D) : star x.val * (x.val * y) = y := by
  rw [← mul_assoc, star_mul_self, x.norm_eq, map_one, one_mul]

theorem val_mul_star (x : X.G) (y : X.D) : x.val * (star x.val * y) = y := by
  rw [← mul_assoc, GapTheory.QF.Algebra.mul_star_self, x.norm_eq, GapTheory.QF.Algebra.sc_one, one_mul]

theorem vl_inv {ν : k} (h : ν ≠ 0) : vl ν * vl ν⁻¹ = 1 := by
  rw [← vl_mul, mul_inv_cancel₀ h]; simp [vl, GapTheory.QF.Lattice.vol]

/-- The lattice of `w` with `x⁻¹ w ∈ n O` above `m`. -/
def moved (m n : ℕ) (x : X.G) : AddSubgroup (Idx k → ℤ) where
  carrier := {w | ∀ v, Above m v → At v (nv v (n : k)) (star x.val * X.lat w)}
  zero_mem' v _ := by rw [map_zero, mul_zero]; exact at_zero (norm_nonneg _)
  add_mem' ha hb v hv := by rw [map_add, mul_add]; exact (ha v hv).add (hb v hv)
  neg_mem' ha v hv := by rw [map_neg, mul_neg]; exact (ha v hv).neg

theorem moved_index {m n s : ℕ} (hn : 0 < n) (hs : 0 < s) (hsn : Nat.Coprime s n) (x : X.G)
    (hj : ∀ v, Above m v → At v 1 ((n : k) • x.val))
    (hz : InO ((s : k) • (n : k) • x.val)) :
    (moved m n x).index ≠ 0 ∧ ((moved m n x).index : ℝ) ≤ vl ((n ^ 2 : ℕ) : k) := by
  refine index_le hz (pow_pos hs 2) (pow_pos hn 2) (hsn.pow 2 2)
    (by rw [nrd_smul, nrd_smul, x.norm_eq]; push_cast; ring) _ (fun w u hw v _ => ?_)
    (fun w u hw v hv => ?_)
  · rw [hw, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm, star_mul_val]
    have := ((inO_lat (X := X) u v).smul (n : k)).nat s
    rwa [mul_one] at this
  · rw [hw, sc_mul, Nat.cast_pow, pow_two, mul_smul, mul_smul_comm, mul_smul_comm,
      ← smul_mul_assoc, ← GapTheory.QF.Algebra.star_smul']
    have := ((hj v hv).star.mul1 (inO_lat u v)).smul (n : k)
    rwa [mul_one] at this

variable (X) in
/-- Uniformly short nonzero vectors in the lattice that is `x O` above `m` and `O`
elsewhere. -/
theorem exists_moved_short {m : ℕ} (hm : 0 < m) : ∃ C : ℝ, ∀ x : X.G, ∃ y : X.D, y ≠ 0 ∧
    (∀ v, ¬ Above m v → At v 1 y) ∧ (∀ v, Above m v → At v 1 (star x.val * y)) ∧
    GapTheory.QF.Lattice.sz (X.inf y) ≤ C := by
  obtain ⟨C, hC⟩ := X.exists_short
  refine ⟨C, fun x => ?_⟩
  obtain ⟨j, hj⟩ := exists_pow_clear hm x.val
  rw [← Nat.cast_pow] at hj
  obtain ⟨s, hs, hsm, hz⟩ := exists_coprime_clear m hj
  have hn : 0 < m ^ j := pow_pos hm j
  have hn0 : ((m ^ j : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  obtain ⟨hI, hle⟩ := moved_index hn hs (hsm.pow_right j) x hj hz
  set n := m ^ j
  have h2 : (((n ^ 2 : ℕ)) : k) ≠ 0 := Nat.cast_ne_zero.2 (pow_pos hn 2).ne'
  have he : nrd (sc (n : k)⁻¹ : X.D) = ((n ^ 2 : ℕ) : k)⁻¹ := by rw [nrd_sc]; push_cast; ring
  obtain ⟨w, hw, hw0, hwC⟩ := hC _ _ (he ▸ inv_ne_zero h2) hI (by
    rw [he, ← vl_inv h2]
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _))
  rw [sc_mul] at hwC
  refine ⟨(n : k)⁻¹ • X.lat w, smul_ne_zero (inv_ne_zero hn0) fun h =>
    hw0 (GapTheory.QF.Lattice.β_injective (h.trans (map_zero _).symm)), fun v hv => ?_,
    fun v hv => ?_, hwC⟩
  · have hnv : ¬ Above n v := fun h => hv (above_of_pow h)
    rw [← at_nat_smul_iff hn, smul_inv_smul₀ hn0, nv_of_not_above hnv, mul_one]
    exact inO_lat w v
  · rw [← at_nat_smul_iff hn, mul_one, ← mul_smul_comm, smul_inv_smul₀ hn0]
    exact hw v hv

theorem itg_nrd_of {m : ℕ} {x : X.G} {y : X.D} (ho : ∀ v, ¬ Above m v → At v 1 y)
    (hi : ∀ v, Above m v → At v 1 (star x.val * y)) : Itg (nrd y) := fun v => by
  by_cases hv : Above m v
  · rw [← nrd_star_mul x]; exact nv_nrd_le (hi v hv)
  · exact nv_nrd_le (ho v hv)

/-- The quotient of two elements of the same nonzero norm. -/
def quo (x y : X.D) (h : nrd x = nrd y) (h0 : nrd y ≠ 0) : X.G :=
  ⟨x * qinv y, by rw [nrd_mul, nrd_qinv, h, mul_inv_cancel₀ h0]⟩

/-- **Finiteness.** Global elements fall into finitely many classes modulo left
multiplication by elements integral away from `m` and right multiplication by elements
integral above `m`. -/
theorem exists_fin {m : ℕ} (hm : 0 < m) :
    ∃ (N : ℕ) (col : X.G → Fin N), ∀ x x' : X.G, col x = col x' →
      ∃ r ∈ X.gam {v | Above m v}, ∀ v, Above m v → At v 1 ((r * x)⁻¹ * x').val := by
  obtain ⟨C, hC⟩ := X.exists_moved_short hm
  obtain ⟨N, hN, hmem⟩ := X.exists_norms C
  obtain ⟨β, _, f, hf⟩ := exists_quot_col (X := X) {v | ¬ Above m v} N hN
  obtain ⟨β', _, f', hf'⟩ := exists_quot_col (X := X) {v | Above m v} N hN
  choose y hy0 hyo hyi hyC using hC
  have hyN : ∀ x, nrd (y x) ∈ N := fun x =>
    hmem _ (hy0 x) (itg_nrd_of (hyo x) (hyi x)) (hyC x)
  obtain ⟨M, col, hcol⟩ := exists_col fun x => (f (y x), f' (star x.val * y x))
  refine ⟨M, col, fun x x' e => ?_⟩
  obtain ⟨e1, e2⟩ := Prod.mk.inj (hcol x x' e)
  obtain ⟨hn, hr⟩ := hf _ _ (hyo x') (hyo x) (hyN x) e1.symm
  have h0 := X.div _ (hy0 x)


  obtain ⟨-, hu⟩ := hf' _ _ (hyi x) (hyi x') (by rw [nrd_star_mul]; exact hyN x') e2
  refine ⟨quo _ _ hn h0, hr, fun v hv => ?_⟩
  convert hu v hv using 1
  have hq : qinv (star x'.val * y x') = qinv (y x') * x'.val := by
    rw [qinv, qinv, nrd_star_mul, star_mul, star_star, smul_mul_assoc]
  have hs : star (y x' * qinv (y x)) = y x * qinv (y x') := by
    rw [star_mul, qinv, qinv, GapTheory.QF.Algebra.star_smul', star_star, hn, smul_mul_assoc,
      mul_smul_comm]
  rw [hq, SL1.val_mul, SL1.val_inv, SL1.val_mul, star_mul]
  change star x.val * star (y x' * qinv (y x)) * x'.val = _
  rw [hs]; simp only [mul_assoc]

end Ctx

end GapTheory.QF.Approx

end
