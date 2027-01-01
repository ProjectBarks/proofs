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

-- The construction of the algebra inside matrices and the proofs of `cyc_center`,
-- `cyc_finrank` and `exists_division` are adapted from
-- github.com/constantterm/gln (commit 9924a353, Apache-2.0),
-- file GaussianModel/SteinbergRankThree/ArithmeticGroup/DivisionAlgebra/CyclicAlgebra.lean.
-- Changes: degree five, coordinates indexed by `Fin 5`, and a different proof that there are
-- no zero divisors.

public import OddDegreeKernel.Prelude

/-!
# Cyclic algebras of degree five

The cyclic algebra of an endomorphism `s` of order five and a parameter `a`, realized inside
`5 × 5` matrices. The second part shows that it has no zero divisors when `a = 2` and `2` is
prime in a suitable order.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

noncomputable section

namespace LayerPart.Ex.Cyclic

open Module

section Generic

variable {R : Type*} [CommRing R] (s : R →+* R) (a : R)

/-- The carry factor. -/
def cf (i j : Fin 5) : R := if i ≤ j then 1 else a

/-- The matrix of the element `∑ x r u ^ r`. -/
def tw (x : Fin 5 → R) : Matrix (Fin 5) (Fin 5) R :=
  Matrix.of fun i j => cf a i j * s^[i] (x (j - i))

/-- The product in coordinates. -/
def cm (x y : Fin 5 → R) (t : Fin 5) : R :=
  ∑ r : Fin 5, cf a r t * x r * s^[r] (y (t - r))

theorem tw_zero (x : Fin 5 → R) (j : Fin 5) : tw s a x 0 j = x j := by
  simp [tw, cf]

theorem cf_mul (i r j : Fin 5) : cf a i (i + r) * cf a (i + r) j = cf a i j * cf a r (j - i) := by
  have h : ∀ i r j : Fin 5, ((if i ≤ i + r then 0 else 1) + (if i + r ≤ j then 0 else 1) : ℕ) =
      (if i ≤ j then 0 else 1) + (if r ≤ j - i then 0 else 1) := by decide
  have e : ∀ i j : Fin 5, cf a i j = a ^ (if i ≤ j then 0 else 1) := fun i j => by
    unfold cf; split_ifs <;> simp
  simp only [e, ← pow_add, h]

theorem it_map {S : Type*} [CommRing S] (t : S →+* S) (f : R →+* S) (h : ∀ x, f (s x) = t (f x))
    (n : ℕ) (x : R) : f (s^[n] x) = t^[n] (f x) :=
  Function.Semiconj.iterate_right h n x

theorem it_mul (n : ℕ) (x y : R) : s^[n] (x * y) = s^[n] x * s^[n] y := by
  induction n <;> simp [*]

theorem it_sum (n : ℕ) (g : Fin 5 → R) : s^[n] (∑ r, g r) = ∑ r, s^[n] (g r) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_sum]

theorem it_cf (ha : s a = a) (n : ℕ) (i j : Fin 5) : s^[n] (cf a i j) = cf a i j := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; unfold cf; split_ifs <;> simp [ha]

theorem it_val (o : ∀ x, s^[5] x = x) (i r : Fin 5) (x : R) :
    s^[(i + r : Fin 5)] x = s^[i] (s^[r] x) := by
  rw [← Function.iterate_add_apply, Fin.val_add]
  have hp : Function.IsPeriodicPt s 5 x := o x
  exact hp.iterate_mod_apply _

theorem tw_mul (ha : s a = a) (o : ∀ x, s^[5] x = x) (x y : Fin 5 → R) :
    tw s a x * tw s a y = tw s a (cm s a x y) := by
  ext i j
  rw [Matrix.mul_apply, ← Equiv.sum_comp (Equiv.addLeft i)]
  simp only [tw, cm, Matrix.of_apply, it_sum, Finset.mul_sum, Equiv.coe_addLeft]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [it_mul, it_mul, it_cf s a ha, it_val s o, add_sub_cancel_left,
    show j - (i + r) = j - i - r by abel]
  linear_combination (s^[i] (x r) * s^[i] (s^[r] (y (j - i - r)))) * cf_mul a i r j

theorem cm_single_left (k : Fin 5) (c : R) (y : Fin 5 → R) (t : Fin 5) :
    cm s a (Pi.single k c) y t = cf a k t * c * s^[k] (y (t - k)) := by
  simp [cm, Pi.single_apply]

theorem cm_single_right (k : Fin 5) (c : R) (x : Fin 5 → R) (t : Fin 5) :
    cm s a x (Pi.single k c) t = cf a (t - k) t * x (t - k) * s^[(t - k : Fin 5)] c := by
  unfold cm
  rw [Finset.sum_eq_single (t - k)]
  · simp
  · intro r _ hr
    have : t - r ≠ k := fun h => hr (by rw [← h]; abel)
    have h0 : s^[r] (0 : R) = 0 := Function.iterate_fixed (map_zero s) _
    simp [Pi.single_eq_of_ne this, h0]
  · simp

theorem map_cm {S : Type*} [CommRing S] (t : S →+* S) (f : R →+* S) (h : ∀ x, f (s x) = t (f x))
    (x y : Fin 5 → R) (j : Fin 5) :
    f (cm s a x y j) = cm t (f a) (fun r => f (x r)) (fun r => f (y r)) j := by
  simp only [cm, map_sum, map_mul, it_map s t f h, cf, apply_ite f, map_one]

end Generic

section Domain

variable {W F : Type*} [CommRing W] [CommRing F] [IsDomain F] (s : W →+* W) (red : W →+* F)

theorem exists_first {p : Fin 5 → Prop} (h : ∃ r, p r) : ∃ m, p m ∧ ∀ r < m, ¬ p r := by
  classical
  have hne : (Finset.univ.filter p).Nonempty := by simpa [Finset.Nonempty] using h
  refine ⟨_, (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2, fun r hr hp => ?_⟩
  exact absurd (Finset.min'_le _ r (by simp [hp])) (not_le.2 hr)

omit [IsDomain F] in
theorem red_cm (two : red 2 = 0) (x y : Fin 5 → W) (t : Fin 5) :
    red (cm s 2 x y t) =
      ∑ r : Fin 5, if r ≤ t then red (x r) * red (s^[r] (y (t - r))) else 0 := by
  simp only [cm, map_sum, map_mul, cf]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> simp [two]

/-- If the constant term of `x` is a unit modulo `2`, then `x * y ≠ 0` for `y` nonzero
modulo `2`. -/
theorem cm_ne_zero_of_zero (ker : ∀ w, red w = 0 → ∃ v, w = 2 * v) (two : red 2 = 0)
    {x y : Fin 5 → W} (hx : red (x 0) ≠ 0)
    (hy : ∃ r, red (y r) ≠ 0) : cm s 2 x y ≠ 0 := by
  obtain ⟨n, hn, hn'⟩ := exists_first hy
  intro h0
  have h := red_cm s red two x y n
  rw [h0, Finset.sum_eq_single 0] at h
  · simp at h; tauto
  · intro r _ hr
    split_ifs with hle
    · have : ∀ n r : Fin 5, r ≠ 0 → r ≤ n → n - r < n := by decide
      obtain ⟨v, hv⟩ := ker _ (not_not.1 (hn' _ (this n r hr hle)))
      rw [hv, it_mul, Function.iterate_fixed (map_ofNat s 2)]; simp [two]
    · rfl
  · simp

omit [IsDomain F] in
theorem red_it (ker : ∀ w, red w = 0 → ∃ v, w = 2 * v) (two : red 2 = 0)
    (o : ∀ x, s^[5] x = x) (n : ℕ) (w : W) : red (s^[n] w) = 0 ↔ red w = 0 := by
  have back : ∀ (n : ℕ) w, red w = 0 → red (s^[n] w) = 0 := fun n w h => by
    obtain ⟨v, rfl⟩ := ker w h
    rw [it_mul, Function.iterate_fixed (map_ofNat s 2), map_mul, two, zero_mul]
  refine ⟨fun h => ?_, back n w⟩
  have := back (4 * n) _ h
  have hp : Function.IsPeriodicPt s 5 w := o w
  rwa [← Function.iterate_add_apply, show 4 * n + n = 5 * n by ring, hp.mul_const n |>.eq] at this

omit [IsDomain F] in
/-- Up to a factor `c ∈ {1, 2}`, some left multiple `u ^ k * x` has constant term a unit
modulo `2`. -/
theorem exists_shift (ker : ∀ w, red w = 0 → ∃ v, w = 2 * v) (two : red 2 = 0)
    (o : ∀ x, s^[5] x = x) {x : Fin 5 → W} (hx : ∃ r, red (x r) ≠ 0) :
    ∃ (k : Fin 5) (c : ℕ) (z : Fin 5 → W), c ≠ 0 ∧ red (z 0) ≠ 0 ∧
      ∀ t, cm s 2 (Pi.single k 1) x t = c * z t := by
  obtain ⟨m, hm, hm'⟩ := exists_first hx
  by_cases hm0 : m = 0
  · subst hm0
    exact ⟨0, 1, x, one_ne_zero, hm, fun t => by simp [cm_single_left, cf]⟩
  have key : ∀ t : Fin 5, ∃ v, cm s 2 (Pi.single (-m) 1) x t = 2 * v ∧
      (t = 0 → red v ≠ 0) := by
    intro t
    rw [cm_single_left, mul_one, sub_neg_eq_add]
    by_cases hle : -m ≤ t
    · have hlt : t + m < m ∧ t ≠ 0 := by
        have : ∀ m t : Fin 5, m ≠ 0 → -m ≤ t → t + m < m ∧ t ≠ 0 := by decide
        exact this m t hm0 hle
      obtain ⟨v, hv⟩ := ker _ ((red_it s red ker two o (-m : Fin 5) _).2 (not_not.1 (hm' _ hlt.1)))
      exact ⟨v, by simp [cf, hle, hv], fun ht => absurd ht hlt.2⟩
    · refine ⟨_, by rw [cf, ite_eq_right hle], fun ht => ?_⟩
      subst ht; rwa [zero_add, Ne, red_it s red ker two o]
  choose z hz hz' using key
  exact ⟨-m, 2, z, two_ne_zero, hz' 0 rfl, by simpa using hz⟩

/-- A product of two elements that are nonzero modulo `2` is nonzero. -/
theorem cm_ne_zero (ker : ∀ w, red w = 0 → ∃ v, w = 2 * v) (two : red 2 = 0)
    (o : ∀ x, s^[5] x = x) (tf : ∀ (c : ℕ) w, c ≠ 0 → (c : W) * w = 0 → w = 0)
    {x y : Fin 5 → W} (hx : ∃ r, red (x r) ≠ 0) (hy : ∃ r, red (y r) ≠ 0) :
    cm s 2 x y ≠ 0 := by
  obtain ⟨k, c, z, hc, hz, hzk⟩ := exists_shift s red ker two o hx
  intro h0
  refine cm_ne_zero_of_zero s red ker two hz hy (funext fun t => tf c _ hc ?_)
  have assoc : cm s 2 (Pi.single k 1) (cm s 2 x y) t = cm s 2 (cm s 2 (Pi.single k 1) x) y t := by
    have := congrFun (congrFun (mul_assoc (tw s 2 (Pi.single k 1)) (tw s 2 x) (tw s 2 y)) 0) t
    simpa only [tw_mul s 2 (map_ofNat s 2) o, tw_zero] using this.symm
  have zero : cm s 2 (Pi.single k 1) 0 t = 0 := by
    simp [cm_single_left, Function.iterate_fixed (map_zero s)]
  rw [h0, zero] at assoc
  rw [assoc, funext hzk]
  simp only [cm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => by ring

end Domain

section Field

variable {L : Type} [Field L] [Algebra ℚ L] (σ : L →ₐ[ℚ] L)

/-- The embedding of coordinates into matrices. -/
def twL : (Fin 5 → L) →ₗ[ℚ] Matrix (Fin 5) (Fin 5) L where
  toFun := tw σ.toRingHom 2
  map_add' x y := by
    ext i j
    have : ∀ (n : ℕ) (u v : L), σ^[n] (u + v) = σ^[n] u + σ^[n] v := fun n u v => by
      induction n <;> simp [*]
    simp [tw, this, mul_add]
  map_smul' c x := by
    ext i j
    have : ∀ (n : ℕ) (u : L), σ^[n] (c • u) = c • σ^[n] u := fun n u => by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', ih, map_smul, ← Function.iterate_succ_apply' σ]
    simp [tw, this]

theorem twL_apply (x : Fin 5 → L) : twL σ x = tw σ.toRingHom 2 x := rfl

theorem twL_inj : Function.Injective (twL σ) := fun x y h =>
  funext fun j => by simpa [twL_apply, tw_zero] using congrFun (congrFun h 0) j

theorem tw_one : tw σ.toRingHom 2 (Pi.single 0 1) = 1 := by
  ext i j
  rw [tw, Matrix.of_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp [cf, Function.iterate_fixed (map_one _)]
  · simp [h, Pi.single_eq_of_ne (sub_ne_zero.2 (Ne.symm h)), Function.iterate_fixed (map_zero _)]

variable (o : ∀ x, σ^[5] x = x)
include o

theorem twL_mul (x y : Fin 5 → L) : twL σ x * twL σ y = twL σ (cm σ.toRingHom 2 x y) :=
  tw_mul _ _ (map_ofNat _ 2) o x y

/-- The cyclic algebra. -/
def cyc : Subalgebra ℚ (Matrix (Fin 5) (Fin 5) L) :=
  (LinearMap.range (twL σ)).toSubalgebra ⟨_, tw_one σ⟩ <| by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨_, (twL_mul σ o x y).symm⟩

theorem it_ne {θ : L} (m : σ θ ≠ θ) (r : Fin 5) (hr : r ≠ 0) : σ^[r] θ ≠ θ := by
  intro h
  apply m
  have hp : Function.IsPeriodicPt σ 5 θ := o θ
  have hq : Function.IsPeriodicPt σ r θ := h
  have : ∀ r : Fin 5, r ≠ 0 → ∃ k : Fin 5, (r * k : ℕ) % 5 = 1 := by decide
  obtain ⟨k, hk⟩ := this r hr
  have := (hq.mul_const k).eq
  rwa [← hp.iterate_mod_apply, hk] at this

theorem cyc_center (d : finrank ℚ L = 5) {θ : L} (m : σ θ ≠ θ) :
    Algebra.IsCentral ℚ (cyc σ o) := ⟨by
  rintro ⟨_, x, rfl⟩ h
  have c : ∀ u, cm σ.toRingHom 2 u x = cm σ.toRingHom 2 x u := fun u =>
    twL_inj σ (by rw [← twL_mul σ o, ← twL_mul σ o]; exact congr($(Subalgebra.mem_center_iff.1 h ⟨_, u, rfl⟩).1))
  have hx : ∀ r : Fin 5, r ≠ 0 → x r = 0 := fun r hr => by
    have := congrFun (c (Pi.single 0 θ)) r
    simp only [cm_single_left, cm_single_right, sub_zero, cf, Fin.zero_le, le_refl, ite_true,
      one_mul, Fin.val_zero, Function.iterate_zero, id, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, mul_comm θ] at this
    exact (mul_eq_mul_left_iff.1 this).elim (fun e => absurd e.symm (it_ne σ o m r hr)) id
  have f : x 0 ∈ σ.equalizer (.id ℚ L) := by
    have := congrFun (c (Pi.single 1 1)) 1
    simp [cm_single_left, cm_single_right, cf] at this
    exact this
  have : FiniteDimensional ℚ L := .of_finrank_pos (by omega)
  rw [((Subalgebra.isSimpleOrder_of_finrank_prime ℚ L (d ▸ Nat.prime_five)).eq_bot_or_eq_top
    (σ.equalizer (.id ℚ L))).resolve_right fun e => m (Algebra.eq_top_iff.1 e θ)] at f
  obtain ⟨q, hq⟩ : ∃ q, algebraMap ℚ L q = x 0 := f
  refine ⟨q, Subtype.ext ?_⟩
  show algebraMap ℚ _ q = twL σ x
  ext i j
  rw [twL_apply, tw, Matrix.of_apply, Matrix.algebraMap_matrix_apply]
  by_cases hij : i = j
  · subst hij
    rw [sub_self, ← hq, Function.iterate_fixed (f := σ.toRingHom) (σ.commutes q)]
    simp [cf]
  · simp [hij, hx _ (sub_ne_zero.2 (Ne.symm hij)), Function.iterate_fixed (map_zero σ)]⟩

theorem cyc_finrank (d : finrank ℚ L = 5) : finrank ℚ (cyc σ o) = 25 := by
  have : FiniteDimensional ℚ L := .of_finrank_pos (by omega)
  refine (LinearMap.finrank_range_of_inj (twL_inj σ)).trans ?_
  simp [Module.finrank_pi_fintype, d]

variable {W F : Type*} [CommRing W] [CommRing F] [IsDomain F] (s : W →+* W) (red : W →+* F)
  (ι : W →+* L)

omit o in
/-- The cyclic algebra has no zero divisors. -/
theorem eq_zero_of_cm (ker : ∀ w, red w = 0 → ∃ v, w = 2 * v) (two : red 2 = 0)
    (oW : ∀ x, s^[5] x = x) (hι : ∀ w, ι (s w) = σ (ι w)) (inj : Function.Injective ι)
    (prim : ∀ x : Fin 5 → L, x ≠ 0 → ∃ (c : ℚ) (w : Fin 5 → W),
      (∀ r, ι (w r) = c * x r) ∧ ∃ r, red (w r) ≠ 0)
    {x y : Fin 5 → L} (h : cm σ.toRingHom 2 x y = 0) : x = 0 ∨ y = 0 := by
  by_contra hne
  rw [not_or] at hne
  obtain ⟨c, u, hu, hu'⟩ := prim x hne.1
  obtain ⟨e, v, hv, hv'⟩ := prim y hne.2
  refine cm_ne_zero s red ker two oW (fun b w hb hw => inj ?_) hu' hv' (funext fun t => inj ?_)
  · have : CharZero L := algebraRat.charZero L
    simpa [hb] using congrArg ι hw
  rw [map_cm s 2 σ.toRingHom ι hι, map_ofNat]
  have fix : ∀ n : ℕ, (σ.toRingHom)^[n] (e : L) = e := fun n =>
    Function.iterate_fixed (map_ratCast σ e) n
  have : cm σ.toRingHom 2 (fun r => ι (u r)) (fun r => ι (v r)) t =
      c * e * cm σ.toRingHom 2 x y t := by
    simp only [cm, hu, hv, Finset.mul_sum, it_mul, fix]
    exact Finset.sum_congr rfl fun r _ => by ring
  rw [this, h]; simp

/-- Existence of the cyclic division algebra of degree five. -/
theorem exists_division (d : finrank ℚ L = 5) {θ : L} (m : σ θ ≠ θ)
    (ker : ∀ w, red w = 0 → ∃ v, w = 2 * v) (two : red 2 = 0)
    (oW : ∀ x, s^[5] x = x) (hι : ∀ w, ι (s w) = σ (ι w)) (inj : Function.Injective ι)
    (prim : ∀ x : Fin 5 → L, x ≠ 0 → ∃ (c : ℚ) (w : Fin 5 → W),
      (∀ r, ι (w r) = c * x r) ∧ ∃ r, red (w r) ≠ 0) :
    ∃ (D : Type) (_ : DivisionRing D) (_ : Algebra ℚ D),
      Algebra.IsCentral ℚ D ∧ finrank ℚ D = 25 := by
  have hfr := cyc_finrank σ o d
  have : FiniteDimensional ℚ (cyc σ o) := .of_finrank_pos (by omega)
  have : NoZeroDivisors (cyc σ o) := ⟨by
    rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩ h
    have h' : cm σ.toRingHom 2 x y = 0 := twL_inj σ (by
      rw [← twL_mul σ o, map_zero]; exact congrArg Subtype.val h)
    rcases eq_zero_of_cm σ s red ι ker two oW hι inj prim h' with rfl | rfl
    · exact Or.inl (Subtype.ext (map_zero _))
    · exact Or.inr (Subtype.ext (map_zero _))⟩
  have := NoZeroDivisors.to_isDomain (cyc σ o)
  exact ⟨cyc σ o, divisionRingOfFiniteDimensional ℚ _, (cyc σ o).algebra, cyc_center σ o d m, hfr⟩

end Field

end LayerPart.Ex.Cyclic
end
