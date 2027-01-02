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

public import SuperApproximation.Affine.Fill

/-!
# Lattices of `p`-adic vectors and their sizes
-/

@[expose] public section

set_option linter.all false

namespace Shared

open Finset Matrix SuperApproximation
open Calculus (Dp)
open Calculus.Ad (PVec tp vp vec_eq_sum Ds Dv ds_smul_dp adq dp_adq ds_pow dv_pow_iff
  dp_pow_smul gP dp_gP exists_nat_dv evAt)
open AffModel
open scoped commutatorElement

set_option linter.unusedSectionVars false

noncomputable section


variable {p D : ℕ} [hp : Fact p.Prime]

variable (p) in
/-- Integer vectors in `ℚ_p^D`. -/
def zv : (Fin D → ℤ) →+ PVec p D where
  toFun x i := x i
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

@[simp] theorem zv_apply (x : Fin D → ℤ) (i : Fin D) : zv p x i = x i := rfl

theorem dv_zv (x : Fin D → ℤ) : Dv 0 (zv p x) := fun _ => Ds.int _

theorem zv_single (i : Fin D) : zv p (Pi.single i 1) = Pi.single i 1 := by
  ext j; by_cases h : j = i <;> simp [h]

theorem zv_dot (a x : Fin D → ℤ) : zv p a ⬝ᵥ zv p x = ((a ⬝ᵥ x : ℤ) : ℚ_[p]) := by
  simp [dotProduct]


theorem ds_dot {i j k : ℤ} {a x : PVec p D} (ha : Dv i a) (hx : Dv j x) (hk : k ≤ i + j) :
    Ds k (a ⬝ᵥ x) := (Ds.sum fun b _ => (ha b).mul (hx b)).mono hk

theorem exists_zv {x : PVec p D} (hx : Dv 0 x) (T : ℕ) : ∃ z, Dv T (x - zv p z) := by
  obtain ⟨n, hn⟩ := exists_nat_dv hx T
  exact ⟨fun i => n i, by simpa [zv] using hn⟩

theorem ds_zv_iff (T : ℕ) (z : ℤ) : Ds T (z : ℚ_[p]) ↔ ((p ^ T : ℕ) : ℤ) ∣ z := by
  rw [Ds.int_iff]; push_cast; rfl

/-- A lattice containing `p ^ T W` and the vectors `p ^ s e_i` contains `p ^ s W`. -/
theorem lat_le_single {N : AddSubgroup (PVec p D)} {T : ℤ} (hT : lat T ≤ N) {s : ℕ}
    (h : ∀ i, pw p s • (Pi.single i 1 : PVec p D) ∈ N) : lat s ≤ N := fun x hx => by
  rw [vec_eq_sum x]
  refine sum_mem fun i _ => ?_
  have := smul_mem_of_lat hT (dv_unpw0 (mem_lat.1 hx) i) (h i)
  have e : x i = unpw s x i * pw p s := by
    rw [mul_comm]; exact (congrFun (pw_unpw s x) i).symm
  rwa [e, mul_smul]

/-- The character `z ↦ z / n` of `ℤ`. -/
def circ (n : ℕ) : ℤ →+ AddCircle (1 : ℚ) where
  toFun z := ((z / n : ℚ) : AddCircle (1 : ℚ))
  map_zero' := by simp
  map_add' x y := by simp [add_div]

theorem circ_eq_zero {n : ℕ} (hn : 0 < n) (z : ℤ) : circ n z = 0 ↔ (n : ℤ) ∣ z := by
  change ((z / n : ℚ) : AddCircle (1 : ℚ)) = 0 ↔ _
  rw [AddCircle.coe_eq_zero_iff]
  have hn' : (n : ℚ) ≠ 0 := by positivity
  refine exists_congr fun m => ?_
  rw [zsmul_one, eq_div_iff hn', eq_comm, mul_comm]
  norm_cast

/-- A primitive form vanishing on `N` modulo `p ^ (T + 1)`. -/
theorem exists_sepForm {N : AddSubgroup (PVec p D)} {T : ℕ} (hT : lat (T + 1 : ℕ) ≤ N)
    (hN : ¬ lat T ≤ N) :
    ∃ a : Fin D → ℤ, (∃ i, ¬ (p : ℤ) ∣ a i) ∧ ∀ x ∈ N, Dv 0 x → Ds (T + 1 : ℕ) (zv p a ⬝ᵥ x) := by
  obtain ⟨i, hi⟩ : ∃ i, pw p T • (Pi.single i 1 : PVec p D) ∉ N := by
    by_contra h; push Not at h; exact hN (lat_le_single hT h)
  set n := p ^ (T + 1) with hn
  have hn0 : 0 < n := pow_pos hp.out.pos _
  let π := (QuotientAddGroup.mk' (N.comap (zv p))).comp (AddMonoidHom.id _)
  have hπ : ∀ z, π z = 0 ↔ zv p z ∈ N := fun z => QuotientAddGroup.eq_zero_iff z
  have hsm : ∀ (k : ℕ) (z : Fin D → ℤ), zv p ((p ^ k) • z) = pw p k • zv p z := fun k z => by
    rw [map_nsmul, pw, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  have hne : π ((p ^ T) • (Pi.single i 1 : Fin D → ℤ)) ≠ 0 := by rwa [Ne, hπ, hsm, zv_single]
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hne
  let χ : (Fin D → ℤ) →+ AddCircle (1 : ℚ) := (c : _ →+ AddCircle (1 : ℚ)).comp π
  have hχ : ∀ z, zv p z ∈ N → χ z = 0 := fun z hz => by
    change (c : _ →+ AddCircle (1 : ℚ)) (π z) = 0; rw [(hπ z).2 hz, map_zero]
  have hval : ∀ j, ∃ m : ℕ, circ n m = χ (Pi.single j 1) := fun j => by
    obtain ⟨m, -, hm⟩ := (AddCircle.nsmul_eq_zero_iff hn0).1 (show n • χ (Pi.single j 1) = 0 by
      rw [← map_nsmul]; exact hχ _ (hT (by rw [hn, hsm]; exact dvb' _ (dv_zv _))))
    exact ⟨m, by change (( _ : ℚ) : AddCircle (1 : ℚ)) = _; simpa using hm⟩
  choose a ha using hval
  let a' : Fin D → ℤ := fun j => a j
  have key : ∀ z, χ z = circ n (a' ⬝ᵥ z) := fun z => by
    conv_lhs => rw [vec_eq_sum z]
    rw [map_sum, dotProduct, map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_zsmul, ← ha, ← map_zsmul, smul_eq_mul, mul_comm]
  have key' : ∀ z, χ z = 0 ↔ (n : ℤ) ∣ a' ⬝ᵥ z := fun z => by rw [key, circ_eq_zero hn0]
  refine ⟨a', ⟨i, fun ⟨b, hb⟩ => hc ?_⟩, fun x hx hx0 => ?_⟩
  · refine (key' _).2 ⟨b, ?_⟩
    rw [dotProduct_smul, dotProduct_single, mul_one, hb, hn]; push_cast; ring
  · obtain ⟨z, hz⟩ := exists_zv hx0 (T + 1)
    have hzN : zv p z ∈ N := by simpa using sub_mem hx (hT hz)
    have h1 : Ds (T + 1 : ℕ) (zv p a' ⬝ᵥ zv p z) := by
      rw [zv_dot, ds_zv_iff]; exact (key' z).1 (hχ z hzN)
    simpa [dotProduct_sub] using (ds_dot (dv_zv a') hz (k := (T + 1 : ℕ)) (by omega)).add h1

/-! ### Sizes -/

theorem dv_zv_iff (T : ℕ) (z : Fin D → ℤ) :
    Dv T (zv p z) ↔ (fun i => (z i : ZMod (p ^ T))) = 0 := by
  simp only [Dv, zv_apply, ds_zv_iff, ← ZMod.intCast_zmod_eq_zero_iff_dvd, funext_iff,
    Pi.zero_apply]

theorem res_eq_iff (T : ℕ) (x y : Fin D → ℤ) :
    (QuotientAddGroup.mk (zv p x) : PVec p D ⧸ (lat T : AddSubgroup (PVec p D))) =
      QuotientAddGroup.mk (zv p y) ↔
      (fun i => (x i : ZMod (p ^ T))) = fun i => (y i : ZMod (p ^ T)) := by
  rw [QuotientAddGroup.eq, ← map_neg, ← map_add, mem_lat, dv_zv_iff, ]
  simp only [funext_iff, Pi.add_apply, Pi.neg_apply, Pi.zero_apply, Int.cast_add, Int.cast_neg,
    neg_add_eq_zero]

variable (p) in
/-- Residues modulo `p ^ T`. -/
def res (T : ℕ) : (Fin D → ZMod (p ^ T)) →+ PVec p D ⧸ (lat T : AddSubgroup (PVec p D)) :=
  have : NeZero (p ^ T) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  AddMonoidHom.mk' (fun x => QuotientAddGroup.mk (zv p fun i => ((x i).val : ℤ))) fun x y => by
    rw [← QuotientAddGroup.mk_add, ← map_add, res_eq_iff]
    ext i; simp

theorem res_apply (T : ℕ) (x : Fin D → ZMod (p ^ T)) :
    res p T x = QuotientAddGroup.mk (zv p fun i => ((x i).val : ℤ)) := rfl

theorem res_inj (T : ℕ) : Function.Injective (res p (D := D) T) := fun x y h => by
  have : NeZero (p ^ T) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  rw [res_apply, res_apply, res_eq_iff] at h
  simpa using h

theorem res_zv (T : ℕ) (z : Fin D → ℤ) :
    res p T (fun i => (z i : ZMod (p ^ T))) = QuotientAddGroup.mk (zv p z) := by
  have : NeZero (p ^ T) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  rw [res_apply, res_eq_iff]
  ext i; simp

theorem exists_res (T : ℕ) {x : PVec p D} (hx : Dv 0 x) :
    ∃ r, res p T r = QuotientAddGroup.mk x := by
  obtain ⟨z, hz⟩ := exists_zv hx T
  exact ⟨_, (res_zv T z).trans (QuotientAddGroup.eq.2 (by rwa [neg_add_eq_sub]))⟩

/-- The image of `N` modulo `p ^ T`. -/
def img (N : AddSubgroup (PVec p D)) (T : ℕ) : AddSubgroup (Fin D → ZMod (p ^ T)) :=
  (N.map (QuotientAddGroup.mk' _)).comap (res p T)

theorem mem_img {N : AddSubgroup (PVec p D)} {T : ℕ} (hT : lat T ≤ N) {r} {x : PVec p D}
    (h : res p T r = QuotientAddGroup.mk x) : r ∈ img N T ↔ x ∈ N := by
  rw [img, AddSubgroup.mem_comap, h, AddSubgroup.mem_map]
  refine ⟨?_, fun hx => ⟨x, hx, rfl⟩⟩
  rintro ⟨y, hy, e⟩
  simpa using add_mem hy (hT (QuotientAddGroup.eq.1 e))

/-- The logarithm of the size of `N` modulo `p ^ T`. -/
def lsize (N : AddSubgroup (PVec p D)) (T : ℕ) : ℝ := Real.log (Nat.card (img N T))

theorem lsize_nonneg (N : AddSubgroup (PVec p D)) (T : ℕ) : 0 ≤ lsize N T :=
  Real.log_natCast_nonneg _

theorem card_img_pos (N : AddSubgroup (PVec p D)) (T : ℕ) : 0 < Nat.card (img N T) :=
  have : NeZero (p ^ T) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  Nat.card_pos

theorem card_res (T : ℕ) : Nat.card (Fin D → ZMod (p ^ T)) = (p ^ T) ^ D := by
  rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]

theorem lsize_le (N : AddSubgroup (PVec p D)) (T : ℕ) : lsize N T ≤ D * T * Real.log p := by
  have hd : Nat.card (img N T) ∣ (p ^ T) ^ D := card_res (p := p) (D := D) T ▸ AddSubgroup.card_addSubgroup_dvd_card _
  have := Real.log_le_log (Nat.cast_pos.2 (card_img_pos N T))
    (Nat.cast_le.2 (Nat.le_of_dvd (pow_pos (pow_pos hp.out.pos _) _) hd))
  rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow, ← mul_assoc] at this
  exact this

theorem card_img_mul {N N' : AddSubgroup (PVec p D)} (h : N ≤ N') (T : ℕ) :
    (img N T).relIndex (img N' T) * Nat.card (img N T) = Nat.card (img N' T) := by
  have := AddSubgroup.relIndex_mul_card (img N T) (img N' T)
  rwa [inf_eq_left.2 (show img N T ≤ img N' T from AddSubgroup.comap_mono (AddSubgroup.map_mono h))] at this

theorem lsize_mono {N N' : AddSubgroup (PVec p D)} (h : N ≤ N') (T : ℕ) :
    lsize N T ≤ lsize N' T :=
  Real.log_le_log (Nat.cast_pos.2 (card_img_pos N T))
    (Nat.cast_le.2 (Nat.le_of_dvd (card_img_pos N' T) ⟨_, (card_img_mul h T).symm.trans
      (mul_comm _ _)⟩))

theorem lsize_gain {N N' : AddSubgroup (PVec p D)} (h : N ≤ N') {T k : ℕ} (hT : lat T ≤ N)
    {x : PVec p D} (hx0 : Dv 0 x) (hx : x ∈ N') (hk : pw p k • x ∉ N) :
    lsize N T + k * Real.log p ≤ lsize N' T := by
  obtain ⟨r, hr⟩ := exists_res T hx0
  have hr' := (mem_img (hT.trans h) hr).2 hx
  have h1 := AddSubgroup.nsmul_relIndex_mem (img N T) hr'
  set I := (img N T).relIndex (img N' T)
  have hI : 0 < I := Nat.pos_of_ne_zero fun e => by
    have := card_img_mul h T
    rw [show (img N T).relIndex (img N' T) = 0 from e, zero_mul] at this
    exact (card_img_pos N' T).ne this
  have h2 : I • x ∈ N := (mem_img hT (r := I • r) (by rw [map_nsmul, hr]; rfl)).1 h1
  have hd : I ∣ p ^ (T * D) := by
    rw [pow_mul, ← card_res (p := p) (D := D)]
    exact (Dvd.intro _ (card_img_mul h T)).trans (AddSubgroup.card_addSubgroup_dvd_card _)
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp.out).1 hd
  rw [hj] at h2
  have hkj : k ≤ j := by
    by_contra hlt
    refine hk (pw_mem_mono (k := j) (by omega) ?_)
    rwa [pw, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  unfold lsize
  rw [← card_img_mul h T, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 hI.ne')
    (Nat.cast_ne_zero.2 (card_img_pos N T).ne'), add_comm]
  refine add_le_add_left ?_ _
  change _ ≤ Real.log I
  rw [hj, Nat.cast_pow, Real.log_pow]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hkj) (Real.log_natCast_nonneg _)

end

end Shared
