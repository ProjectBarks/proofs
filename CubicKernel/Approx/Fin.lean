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

-- These proofs unfold definitions of the Tau Ceti library that are not exposed.
import all TauCeti.Algebra.Algebra.Opposite
import all TauCeti.Algebra.CentralSimple.Bimodule
import all TauCeti.Algebra.CentralSimple.Degree
import all TauCeti.Algebra.CentralSimple.Subfield
public import CubicKernel.Base
public import CubicKernel.Approx.Weak

@[expose] public section

/-! # Finitely many double cosets `Γ_V \ G_V / K_V` -/

open TensorProduct CubicKernel.Defs Module WithZero

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace CubicKernel.Arith

open CubicKernel.Core

noncomputable section

variable {Z : Setup} {v : Place}

/-! ## The determinant of multiplication -/

section Gen

variable {D : Type} [DivisionRing D] [Algebra ℚ D] [IsCubic D]

theorem det_mulLeft (z : D) : LinearMap.det (LinearMap.mulLeft ℚ z) = nrdQ z ^ 3 := by
  obtain ⟨x, hx⟩ := exists_nonRat (D := D)
  obtain ⟨L, _, _, f, -, hL, -⟩ := exists_emb hx
  have : FiniteDimensional ℚ L := Module.finite_of_finrank_pos (by omega)
  let u := TauCeti.BaseChangeModule.toEndL f (1 ⊗ₜ z)
  let e := (TauCeti.BaseChangeModule.of f).symm
  have hu : (e : _ →ₗ[ℚ] D) ∘ₗ u.restrictScalars ℚ ∘ₗ (e.symm : D →ₗ[ℚ] _) =
      LinearMap.mulLeft ℚ z := by
    ext w; simp [u, e]
  have hd : LinearMap.det u = algebraMap ℚ L (nrdQ z) := by
    have := det_rep' (restrictHom (splitOfEmb f hL)) z
    rw [← this]
    exact (LinearMap.det_toMatrix (finBasisOfFinrankEq L _ (finrank_bcm f hL)) u).symm
  rw [← hu, LinearMap.det_conj, LinearMap.det_restrictScalars, hd, Algebra.norm_algebraMap, hL]

end Gen

/-! ## Integer coordinates -/

variable (Z) in
/-- The element of the order with given coordinates. -/
def lat : (Fin 9 → ℤ) →+ Z.D :=
  AddMonoidHom.mk' (fun w ↦ ∑ i, (w i : ℚ) • ob Z i) fun u w ↦ by
    simp [add_smul, Finset.sum_add_distrib]

theorem repr_lat (w : Fin 9 → ℤ) (i : Fin 9) : (ob Z).repr (lat Z w) i = w i :=
  congrFun ((ob Z).repr_sum_self fun i ↦ (w i : ℚ)) i

theorem lat_mem (w : Fin 9 → ℤ) : lat Z w ∈ Z.O := mem_O_iff.2 fun i ↦ ⟨w i, (repr_lat w i).symm⟩

theorem lat_inj : Function.Injective (lat Z) := fun u w h ↦ funext fun i ↦ by
  have := congrArg (fun x ↦ (ob Z).repr x i) h
  simpa [repr_lat] using this

theorem exists_lat {x : Z.D} (hx : x ∈ Z.O) : ∃ w, lat Z w = x := by
  choose w hw using mem_O_iff.1 hx
  exact ⟨w, (ob Z).ext_elem fun i ↦ by rw [repr_lat, hw]⟩

theorem index_range_eq (f : (Fin 9 → ℤ) →ₗ[ℤ] (Fin 9 → ℤ))
    (hf : Function.Injective f) : f.range.toAddSubgroup.index = (LinearMap.det f).natAbs := by
  have := Submodule.natAbs_det_equiv (LinearMap.range f) (LinearEquiv.ofInjective f hf)
  have e : (LinearMap.range f).subtype ∘ₗ
      AddMonoidHom.toIntLinearMap ((LinearEquiv.ofInjective f hf : _ ≃ₗ[ℤ] _) : _ →+ _) = f :=
    LinearMap.ext fun _ ↦ rfl
  rw [e] at this
  rw [this]; rfl

theorem lat_single (j : Fin 9) : lat Z (Pi.single j 1) = ob Z j :=
  (ob Z).ext_elem fun l ↦ by
    rw [repr_lat, Basis.repr_self, Finsupp.single_apply]
    by_cases hl : l = j
    · subst hl; simp
    · simp [hl, Ne.symm hl]

/-- `[O : O z] = |nrd z|^3`. -/
theorem exists_ideal_index {z : Z.D} (hz : z ∈ Z.O) {N : ℕ} (hN : N ≠ 0)
    (hnz : nrdQ z ^ 3 = N) :
    ∃ I : AddSubgroup (Fin 9 → ℤ), I.index = N ∧ ∀ w ∈ I, ∃ u, lat Z w = z * lat Z u := by
  have h0 : z ≠ 0 := by
    rintro rfl
    exact hN (by exact_mod_cast (show (N : ℚ) = 0 by rw [← hnz]; simp))
  choose f hf using fun w ↦ exists_lat ((ord Z).mul_mem _ hz _ (lat_mem w))
  let F : (Fin 9 → ℤ) →ₗ[ℤ] (Fin 9 → ℤ) := (AddMonoidHom.mk' f fun u w ↦ lat_inj (Z := Z) (by
    rw [map_add, hf, hf, hf, map_add, mul_add])).toIntLinearMap
  have hF : ∀ w, lat Z (F w) = z * lat Z w := hf
  have hinj : Function.Injective F := fun u w h ↦ lat_inj (Z := Z)
    (mul_left_cancel₀ h0 (by rw [← hF, ← hF, h]))
  refine ⟨F.range.toAddSubgroup, ?_, ?_⟩
  · have hdet : ((LinearMap.det F : ℤ) : ℚ) = N := by
      rw [← hnz, ← det_mulLeft, ← LinearMap.det_toMatrix', ← LinearMap.det_toMatrix (ob Z),
        Int.cast_det]
      congr 1
      ext i j
      rw [Matrix.map_apply, LinearMap.toMatrix'_apply, LinearMap.toMatrix_apply,
        LinearMap.mulLeft_apply, ← lat_single j, ← hF, repr_lat]
    have : LinearMap.det F = N := by exact_mod_cast hdet
    rw [index_range_eq F hinj, this, Int.natAbs_natCast]
  · rintro _ ⟨u, rfl⟩; exact ⟨u, hF u⟩

/-- A sublattice containing `O z` and `n² O`, with `nrd z = (s n)³` and `s` prime to `n`, has
index at most `n⁹`. -/
theorem index_le_of {n s : ℕ} (hn : n ≠ 0) (hs : s ≠ 0) (hsn : Nat.Coprime s n) {z : Z.D}
    (hz : z ∈ Z.O) (hnz : nrdQ z = ((s * n : ℕ) : ℚ) ^ 3) (I : AddSubgroup (Fin 9 → ℤ))
    (h1 : ∀ u w, lat Z w = z * lat Z u → w ∈ I)
    (h2 : ∀ u w, lat Z w = (((n ^ 2 : ℕ) : ℚ) • 1) * lat Z u → w ∈ I) :
    I.index ≠ 0 ∧ I.index ≤ n ^ 9 := by
  have hN1 : (s * n) ^ 9 ≠ 0 := pow_ne_zero _ (mul_ne_zero hs hn)
  have hN2 : (n ^ 2) ^ 9 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hn)
  obtain ⟨I₁, e₁, m₁⟩ := exists_ideal_index hz hN1 (by rw [hnz]; push_cast; ring)
  obtain ⟨I₂, e₂, m₂⟩ := exists_ideal_index (z := ((n ^ 2 : ℕ) : ℚ) • (1 : Z.D))
    (int_smul_mem (z := (n ^ 2 : ℕ)) (by simp) (ord Z).one_mem) hN2
    (by rw [nrdQ_smul, map_one]; push_cast; ring)
  have d₁ := AddSubgroup.index_dvd_of_le (H := I₁) (K := I) fun w hw ↦
    let ⟨u, hu⟩ := m₁ w hw; h1 u w hu
  have d₂ := AddSubgroup.index_dvd_of_le (H := I₂) (K := I) fun w hw ↦
    let ⟨u, hu⟩ := m₂ w hw; h2 u w hu
  rw [e₁, mul_pow] at d₁; rw [e₂] at d₂
  have hc : Nat.Coprime I.index (s ^ 9) :=
    Nat.Coprime.coprime_dvd_left d₂ ((hsn.symm.pow_left 2).pow _ _)
  have d₃ := hc.dvd_of_dvd_mul_left d₁
  have hpos : 0 < n ^ 9 := Nat.pos_of_ne_zero (pow_ne_zero _ hn)
  exact ⟨(Nat.pos_of_dvd_of_pos d₃ hpos).ne', Nat.le_of_dvd hpos d₃⟩

/-- Pigeonhole: a sublattice of index at most `n⁹` has a nonzero vector in `[-n, n]⁹`. -/
theorem exists_short_of_index {n : ℕ} (I : AddSubgroup (Fin 9 → ℤ)) (hI : I.index ≠ 0)
    (hle : I.index ≤ n ^ 9) : ∃ w ∈ I, w ≠ 0 ∧ ∀ i, |w i| ≤ n := by
  let _ := I.fintypeOfIndexNeZero hI
  let f : (Fin 9 → Fin (n + 1)) → (Fin 9 → ℤ) := fun a i ↦ (a i : ℕ)
  obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun a ↦ (QuotientAddGroup.mk (f a) : (Fin 9 → ℤ) ⧸ I)) (by
      rw [← Nat.card_eq_fintype_card, ← AddSubgroup.index_eq_card]
      simpa using hle.trans_lt (Nat.pow_lt_pow_left (Nat.lt_succ_self n) (by norm_num)))
  refine ⟨f a - f b, ?_, fun h ↦ hab (funext fun i ↦ Fin.ext ?_), fun i ↦ ?_⟩
  · have := QuotientAddGroup.eq.1 he.symm
    rwa [neg_add_eq_sub] at this
  · have := congrFun h i
    simpa [f, sub_eq_zero] using this
  · have := (a i).2; have := (b i).2
    simp only [f, Pi.sub_apply, abs_le]; omega

/-! ## Integrality at a place -/

/-- `x` is integral at `v`. -/
def At (v : Place) (x : Z.D) : Prop := Dp v 0 (Z.loc v x)

/-- `x ∈ n O_v`. -/
def AtN (v : Place) (n : ℕ) (x : Z.D) : Prop := Dp v (n.factorization v.prime) (Z.loc v x)

theorem At.add {x y : Z.D} (hx : At v x) (hy : At v y) : At v (x + y) := by
  unfold At; rw [map_add]; exact Dp.add hx hy
theorem At.sub {x y : Z.D} (hx : At v x) (hy : At v y) : At v (x - y) := by
  unfold At; rw [map_sub]; exact Dp.sub hx hy
theorem At.mul {x y : Z.D} (hx : At v x) (hy : At v y) : At v (x * y) := by
  unfold At; rw [map_mul]; exact Dp.mul' hx hy
theorem at_one : At v (1 : Z.D) := by unfold At; rw [map_one]; exact dp_one
theorem at_of_mem {x : Z.D} (hx : x ∈ Z.O) : At v x := dp_loc hx

theorem atN_smul_iff {n : ℕ} (hn : n ≠ 0) {x : Z.D} :
    AtN v n ((n : ℚ) • x) ↔ At v x := by
  unfold AtN At
  rw [loc_smul, Rat.cast_natCast]
  refine forall_congr' fun i ↦ ?_
  have := vdeep_mul_of_eq (n := 0) (x := co v (Z.loc v x) i) (valued_natCast (v := v) hn)
  rw [add_zero] at this
  simpa using this

theorem At.nat_smul {x : Z.D} (hx : At v x) (n : ℕ) : At v ((n : ℚ) • x) := by
  unfold At; rw [loc_smul, Rat.cast_natCast]; exact Dp.smul0 (vdeep_natCast n) hx

theorem atN_iff {n : ℕ} (hn : n ≠ 0) {x : Z.D} : AtN v n x ↔ At v ((n : ℚ)⁻¹ • x) := by
  rw [← atN_smul_iff hn, smul_inv_smul₀ (Nat.cast_ne_zero.2 hn)]

theorem AtN.of_not_dvd {n : ℕ} (hn : ¬ v.prime ∣ n) {x : Z.D} (hx : At v x) : AtN v n x := by
  unfold AtN; rwa [Nat.factorization_eq_zero_of_not_dvd hn]

theorem At.inv_smul {n : ℕ} (hn : ¬ v.prime ∣ n) {x : Z.D} (hx : At v x) :
    At v ((n : ℚ)⁻¹ • x) :=
  (atN_iff (n := n) (by rintro rfl; exact hn (dvd_zero _))).1 (AtN.of_not_dvd hn hx)

theorem AtN.of_dvd {m n : ℕ} (hn : n ≠ 0) (hmn : m ∣ n) {x : Z.D} (hx : AtN v n x) :
    AtN v m x :=
  Dp.mono hx (Int.ofNat_le.2 ((Nat.factorization_le_iff_dvd
    (ne_zero_of_dvd_ne_zero hn hmn) hn).2 hmn _))

theorem adjB_loc (x : Z.D) : adjB (Z.loc v x) = Z.loc v (adj x) := by
  rw [adjB, adj, map_add, map_sub, loc_smul, loc_smul, map_pow, map_one, trdB_loc, midB_loc]

theorem At.adj {x : Z.D} (hx : At v x) : At v (adj x) := by
  unfold At; rw [← adjB_loc]; exact Dp.adj hx

theorem At.nrd {x : Z.D} (hx : At v x) : VDeep v 0 (nrdQ x : Kv v) := by
  simpa using (Dp.coeffs hx).2

theorem val_ne (g : Z.G) : val g ≠ 0 := (g : Z.Dˣ).ne_zero

theorem At.inv {g : Z.G} (h : At v (val g)) : At v (val g)⁻¹ := by
  rw [inv_eq_adj (val_ne g), nrdQ_val, inv_one, one_smul]; exact h.adj

/-- The product of the primes in `V`. -/
def modV (V : Finset Place) : ℕ := ∏ v ∈ V, v.prime

theorem modV_ne (V : Finset Place) : modV V ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun v _ ↦ (prime_prime v).ne_zero

theorem dvd_modV {V : Finset Place} : v.prime ∣ modV V ↔ v ∈ V := by
  refine ⟨fun h ↦ ?_, fun h ↦ Finset.dvd_prod_of_mem _ h⟩
  obtain ⟨w, hw, hd⟩ := (Nat.Prime.prime (prime_prime v)).exists_mem_finset_dvd h
  rwa [prime_injective ((Nat.prime_dvd_prime_iff_eq (prime_prime v) (prime_prime w)).1 hd)]

theorem not_dvd_modV_pow {V : Finset Place} (hv : v ∉ V) (j : ℕ) : ¬ v.prime ∣ modV V ^ j :=
  fun h ↦ hv (dvd_modV.1 ((prime_prime v).dvd_of_dvd_pow h))

theorem exists_clear (V : Finset Place) (x : Z.D) :
    ∃ j : ℕ, ∀ v ∈ V, At v (((modV V ^ j : ℕ) : ℚ) • x) := by
  obtain ⟨j, hj⟩ := exists_common V (fun v (j : ℕ) ↦ Dp v (-j) (Z.loc v x))
    (fun v a b h h' ↦ Dp.mono h' (by omega)) fun v _ ↦ exists_dp _
  refine ⟨j, fun v hv ↦ ?_⟩
  have h1 : VDeep v j (((modV V ^ j : ℕ)) : Kv v) :=
    (vdeep_natCast_iff _ _).2 (pow_dvd_pow_of_dvd (dvd_modV.2 hv) j)
  unfold At
  rw [loc_smul, Rat.cast_natCast]
  simpa using Dp.smul h1 (hj v hv)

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

theorem exists_coprime_clear (V : Finset Place) {x : Z.D} (hx : ∀ v ∈ V, At v x) :
    ∃ s : ℕ, s ≠ 0 ∧ Nat.Coprime s (modV V) ∧ (s : ℚ) • x ∈ Z.O := by
  obtain ⟨d, hd, h⟩ := exists_nsmul_mem x
  rw [← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast] at h
  obtain ⟨s, t, rfl, hs, ht⟩ := exists_split_coprime (modV V) d (Nat.pos_of_ne_zero hd)
  have hs0 : s ≠ 0 := left_ne_zero_of_mul hd
  have ht0 : t ≠ 0 := right_ne_zero_of_mul hd
  refine ⟨s, hs0, hs, mem_O_iff_dp.2 fun v ↦ ?_⟩
  change At v _
  by_cases hv : v ∈ V
  · exact (hx v hv).nat_smul s
  rw [← atN_smul_iff ht0, smul_smul, mul_comm, ← Nat.cast_mul]
  exact AtN.of_not_dvd (fun h ↦ not_dvd_modV_pow hv _ (h.trans ht)) (at_of_mem h)

/-! ## Short vectors in moved lattices -/

variable (V : Finset Place) (n : ℕ) in
/-- The lattice of `w ∈ O` with `x⁻¹ w ∈ n O_v` for `v ∈ V`. -/
def moved (x : Z.G) : AddSubgroup (Fin 9 → ℤ) where
  carrier := {w | ∀ v ∈ V, AtN v n ((val x)⁻¹ * lat Z w)}
  zero_mem' v _ := by rw [map_zero, mul_zero, AtN, map_zero]; exact dp_zero _
  add_mem' ha hb v hv := by
    rw [map_add, mul_add, AtN, map_add]; exact Dp.add (ha v hv) (hb v hv)
  neg_mem' ha v hv := by rw [map_neg, mul_neg, AtN, map_neg]; exact Dp.neg (ha v hv)

/-- The reduced norm is bounded on the unit cube. -/
theorem exists_nrd_bound : ∃ C : ℕ, ∀ c : Fin 9 → ℚ, (∀ i, |c i| ≤ 1) →
    |nrdQ (∑ i, c i • ob Z i)| ≤ C := by
  obtain ⟨C, hC⟩ := exists_nat_ge
    (∑ i, ∑ j, ∑ k, |tri (ob Z i) (ob Z j) (ob Z k)|)
  refine ⟨C, fun c hc ↦ ?_⟩
  have h1 : ∀ (a : ℚ) i, |a * c i| ≤ |a| := fun a i ↦ by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg a) (hc i)
  have hs : ∀ (f g : Fin 9 → ℚ), (∀ i, |f i| ≤ g i) → |∑ i, f i| ≤ ∑ i, g i := fun f g h ↦
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ h i)
  have h2 : |6 * nrdQ (∑ i, c i • ob Z i)| ≤ C := by
    rw [six_nrdQ_sum]
    exact (hs _ _ fun i ↦ hs _ _ fun j ↦ hs _ _ fun k ↦
      (h1 _ k).trans ((h1 _ j).trans (h1 _ i))).trans hC
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℚ) < 6)] at h2
  linarith [abs_nonneg (nrdQ (∑ i, c i • ob Z i))]

/-- Uniformly short nonzero vectors in the lattice that is `x O` on `V` and `O`
elsewhere. -/
theorem exists_moved_short (V : Finset Place) (x : Z.G) : ∃ y : Z.D, y ≠ 0 ∧
    (∃ c : Fin 9 → ℚ, (∀ i, |c i| ≤ 1) ∧ y = ∑ i, c i • ob Z i) ∧
    (∀ v ∉ V, At v y) ∧ ∀ v ∈ V, At v ((val x)⁻¹ * y) := by
  obtain ⟨j, hj⟩ := exists_clear V (val x)
  obtain ⟨j', hj'⟩ := exists_clear V (val x)⁻¹
  have up : ∀ {a : ℕ} {y : Z.D}, a ≤ j + j' → (∀ v ∈ V, At v (((modV V ^ a : ℕ) : ℚ) • y)) →
      ∀ v ∈ V, At v (((modV V ^ (j + j') : ℕ) : ℚ) • y) := fun {a y} ha h v hv ↦ by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ha
    rw [hd, pow_add, mul_comm, Nat.cast_mul, mul_smul]
    exact (h v hv).nat_smul _
  replace hj := up (Nat.le_add_right j j') hj
  replace hj' := up (Nat.le_add_left j' j) hj'
  obtain ⟨s, hs, hsm, hz⟩ := exists_coprime_clear V hj
  have hn : modV V ^ (j + j') ≠ 0 := pow_ne_zero _ (modV_ne V)
  have hn0 : ((modV V ^ (j + j') : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hx0 := val_ne x
  obtain ⟨hI, hle⟩ := index_le_of hn hs (hsm.pow_right _) hz
    (by rw [nrdQ_smul, nrdQ_smul, nrdQ_val]; push_cast; ring) (moved V _ x)
    (fun u w hw v _ ↦ by
      rw [hw, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
        inv_mul_cancel_left₀ hx0, smul_comm]
      exact (atN_smul_iff hn).2 ((at_of_mem (lat_mem u)).nat_smul s))
    (fun u w hw v hv ↦ by
      rw [hw, smul_mul_assoc, one_mul, mul_smul_comm, Nat.cast_pow, sq, mul_smul,
        ← smul_mul_assoc]
      exact (atN_smul_iff hn).2 ((hj' v hv).mul (at_of_mem (lat_mem u))))
  obtain ⟨w, hw, hw0, hwc⟩ := exists_short_of_index _ hI hle
  refine ⟨((modV V ^ (j + j') : ℕ) : ℚ)⁻¹ • lat Z w,
    smul_ne_zero (inv_ne_zero hn0) fun h ↦ hw0 (lat_inj (h.trans (map_zero _).symm)),
    ⟨fun i ↦ (w i : ℚ) / (modV V ^ (j + j') : ℕ), fun i ↦ ?_, ?_⟩,
    fun v hv ↦ At.inv_smul (not_dvd_modV_pow hv _) (at_of_mem (lat_mem w)), fun v hv ↦ ?_⟩
  · rw [abs_div, Nat.abs_cast, div_le_one (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn))]
    exact_mod_cast hwc i
  · change _ • ∑ i, (w i : ℚ) • ob Z i = _
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [smul_smul, div_eq_inv_mul]
  · rw [mul_smul_comm]; exact (atN_iff hn).1 (hw v hv)

/-! ## Classes -/

/-- Finitely many classes modulo `M` of the elements integral on `T`. -/
theorem exists_classes_on (T : Place → Prop) {M : ℕ} (hM : M ≠ 0) :
    ∃ (β : Type) (_ : Finite β) (f : Z.D → β), ∀ x y : Z.D, (∀ v, T v → At v x) →
      (∀ v, T v → At v y) → f x = f y → ∀ v, T v → AtN v M (x - y) := by
  classical
  obtain ⟨R, hR⟩ := exists_reps (Z := Z) hM
  let W := (finite_dvd hM).toFinset.filter T
  have key : ∀ x : Z.D, (∀ v, T v → At v x) →
      ∃ t : R, ∀ v ∈ W, AtN v M (x - t.1) := fun x hx ↦ by
    obtain ⟨y, hy, hxy⟩ := exists_approx W (fun v ↦ Z.loc v x)
      (fun v hv ↦ hx v (Finset.mem_filter.1 hv).2) fun v ↦ M.factorization v.prime
    obtain ⟨t, ht, hyt⟩ := hR y hy
    refine ⟨⟨t, ht⟩, fun v hv ↦ ?_⟩
    have := (hxy v hv).add ((inNO_iff' hM _).1 hyt v)
    rw [map_sub, sub_add_sub_cancel, ← map_sub] at this
    exact this
  refine ⟨R ⊕ Unit, inferInstance, fun x ↦ if h : ∀ v, T v → At v x then
    .inl (key x h).choose else .inr (), fun x y hx hy e v hv ↦ ?_⟩
  by_cases hd : v.prime ∣ M
  · have hvW : v ∈ W := Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 hd, hv⟩
    simp only [dite_eq_left hx, dite_eq_left hy, Sum.inl.injEq] at e
    have h1 := (key x hx).choose_spec v hvW
    have h2 := (key y hy).choose_spec v hvW
    rw [e] at h1
    have := Dp.sub h1 h2
    rwa [← map_sub, sub_sub_sub_cancel_right] at this
  · exact AtN.of_not_dvd hd ((hx v hv).sub (hy v hv))

/-- Two congruent elements of the same norm differ by an integral unit. -/
theorem at_mul_inv {x y : Z.D} {m : ℕ} (hm : m ≠ 0) (hy : At v y) (hn : |nrdQ y| = m)
    (h : AtN v m (x - y)) : At v (x * y⁻¹) := by
  have hy0 : y ≠ 0 := by
    rintro rfl; exact hm (by exact_mod_cast (show (m : ℚ) = 0 by rw [← hn]; simp))
  have h1 := (atN_iff hm).1 h
  have h2 : At v ((nrdQ y)⁻¹ • (x - y)) := by
    rcases abs_choice (nrdQ y) with e | e <;> rw [e] at hn
    · rwa [hn]
    · rw [← neg_neg (nrdQ y), hn, inv_neg, neg_smul, At, map_neg]; exact Dp.neg h1
  have e : x * y⁻¹ = 1 + ((nrdQ y)⁻¹ • (x - y)) * adj y := by
    rw [smul_mul_assoc, ← mul_smul_comm, ← inv_eq_adj hy0, sub_mul, mul_inv_cancel₀ hy0,
      add_sub_cancel]
  rw [e]
  exact at_one.add (h2.mul hy.adj)

/-- A finite colouring from a map to a finite type. -/
theorem exists_col {α β : Type} [Finite β] (f : α → β) :
    ∃ (N : ℕ) (col : α → Fin N), ∀ x y, col x = col y → f x = f y := by
  have := Fintype.ofFinite β
  exact ⟨_, fun x ↦ Fintype.equivFin β (f x), fun _ _ h ↦ (Fintype.equivFin β).injective h⟩

theorem mem_Ksub0_toLoc {g : Z.G} : Z.toLoc v g ∈ Ksub Z v 0 ↔ At v (val g) := mem_Ksub0

/-- **Finiteness** of the double cosets `Γ_V \ G_V / K_V`. -/
theorem finG (V : Finset Place) : (sys Z).FinG (fun _ ↦ True) V := by
  classical
  obtain ⟨C, hC⟩ := exists_nrd_bound (Z := Z)
  have hM : C.factorial ≠ 0 := Nat.factorial_ne_zero C
  obtain ⟨β, _, f, hf⟩ := exists_classes_on (Z := Z) (· ∉ V) hM
  obtain ⟨β', _, f', hf'⟩ := exists_classes_on (Z := Z) (· ∈ V) hM
  choose y hy0 hyC hyo hyi using exists_moved_short (Z := Z) V
  have hni : ∀ x : Z.G, nrdQ ((val x)⁻¹ * y x) = nrdQ (y x) := fun x ↦ by
    rw [map_mul, nrdQ_inv (val_ne x), nrdQ_val, inv_one, one_mul]
  have hint : ∀ x, ∃ z : ℤ, (z : ℚ) = nrdQ (y x) ∧ z ≠ 0 ∧ z.natAbs ≤ C := fun x ↦ by
    obtain ⟨z, hz⟩ := exists_int_of_vdeep (q := nrdQ (y x)) fun v ↦ by
      by_cases hv : v ∈ V
      · rw [← hni]; exact (hyi x v hv).nrd
      · exact (hyo x v hv).nrd
    obtain ⟨c, hc, e⟩ := hyC x
    have := hC c hc
    rw [← e, ← hz, ← Int.cast_abs, Int.abs_eq_natAbs] at this
    refine ⟨z, hz, ?_, by exact_mod_cast this⟩
    rintro rfl
    exact hy0 x (nrdQ_eq_zero.1 (by simpa using hz.symm))
  choose z hz hz0 hzC using hint
  let g : Z.G → Finset.Icc (-(C : ℤ)) C := fun x ↦ ⟨z x, by
    have := hzC x; rw [Finset.mem_Icc]; omega⟩
  obtain ⟨N, col, hcol⟩ := exists_col fun x ↦ (g x, f (y x), f' ((val x)⁻¹ * y x))
  refine ⟨N, col, fun x x' _ _ e ↦ ?_⟩
  obtain ⟨e0, e1, e2⟩ : g x = g x' ∧ f (y x) = f (y x') ∧
      f' ((val x)⁻¹ * y x) = f' ((val x')⁻¹ * y x') := by simpa using hcol x x' e
  have hzz : z x' = z x := (congrArg Subtype.val e0).symm
  have hn : nrdQ (y x') = nrdQ (y x) := by rw [← hz, ← hz, hzz]
  have hm : (z x).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (hz0 x)
  have hd : (z x).natAbs ∣ C.factorial := Nat.dvd_factorial (Nat.pos_of_ne_zero hm) (hzC x)
  have habs : |nrdQ (y x)| = (z x).natAbs := by
    rw [← hz, ← Int.cast_abs, Int.abs_eq_natAbs]; simp
  have h0 := nrdQ_eq_zero.not.2 (hy0 x)
  refine ⟨mkG (y x' * (y x)⁻¹) (by rw [map_mul, nrdQ_inv (hy0 x), hn, mul_inv_cancel₀ h0]),
    fun v hv ↦ mem_Ksub0_toLoc.2 ?_, fun v hv ↦ mem_Ksub0_toLoc.2 ?_⟩
  · exact at_mul_inv hm (hyo x v hv) habs
      ((hf _ _ (hyo x') (hyo x) e1.symm v hv).of_dvd hM hd)
  · have := at_mul_inv hm (hyi x' v hv) (by rw [hni, hn, habs])
      ((hf' _ _ (hyi x) (hyi x') e2 v hv).of_dvd hM hd)
    convert this using 1
    simp [mul_inv_rev, mul_assoc]

end

end CubicKernel.Arith
