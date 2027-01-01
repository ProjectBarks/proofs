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

public import FunctionFieldKernel.Defs.Two
public import FunctionFieldKernel.Group.Level

/-!
# Lattices in `D` and their completions

The local-global principle for membership in a lattice after inverting a set of places.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option linter.unusedSectionVars false

namespace KernelCore.Group

open NumberField IsDedekindDomain

noncomputable section

/-! ### Coordinates -/

section Coord

variable {R : Type} [CommRing R] {a b : R}

/-- Coordinates of a quaternion. -/
abbrev co (x : Quat a b) : Fin 4 → R := QuaternionAlgebra.linearEquivTuple a 0 b x

/-- The quaternion with given coordinates. -/
abbrev ofCo (c : Fin 4 → R) : Quat a b := (QuaternionAlgebra.linearEquivTuple a 0 b).symm c

theorem co_ofCo (c : Fin 4 → R) : co (ofCo c : Quat a b) = c :=
  (QuaternionAlgebra.linearEquivTuple a 0 b).apply_symm_apply c

theorem ofCo_co (x : Quat a b) : ofCo (co x) = x :=
  (QuaternionAlgebra.linearEquivTuple a 0 b).symm_apply_apply x

theorem co_qmap {R' : Type} [CommRing R'] (f : R →+* R') (x : Quat a b) (i : Fin 4) :
    co (qmap f x) i = f (co x i) := by fin_cases i <;> rfl

theorem co_smul' {S : Type} [SMul S R] (s : S) (x : Quat a b) (i : Fin 4) :
    co (s • x) i = s • co x i := by fin_cases i <;> rfl

theorem co_add (x y : Quat a b) (i : Fin 4) : co (x + y) i = co x i + co y i := by
  fin_cases i <;> rfl

theorem co_sub (x y : Quat a b) (i : Fin 4) : co (x - y) i = co x i - co y i := by
  fin_cases i <;> rfl

theorem co_zero (i : Fin 4) : co (0 : Quat a b) i = 0 := by fin_cases i <;> rfl

theorem co_neg (x : Quat a b) (i : Fin 4) : co (-x) i = -co x i := by fin_cases i <;> rfl

/-- The `i`-th basis vector. -/
def bv (i : Fin 4) : Quat a b := ofCo (Pi.single i 1)

theorem sum_bv (x : Quat a b) : ∑ i, co x i • (bv i : Quat a b) = x := by
  have : ∑ i, co x i • (Pi.single i 1 : Fin 4 → R) = co x := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  apply (QuaternionAlgebra.linearEquivTuple a 0 b).injective
  simp only [map_sum, map_smul, bv, LinearEquiv.apply_symm_apply]
  exact this

end Coord

variable {Fc : Type} [Field Fc] [FFld Fc] {a b : Fc}

/-! ### Scalars -/

theorem osm (s : OInt Fc) (x : Quat a b) : s • x = (s : Fc) • x :=
  (algebraMap_smul Fc s x).symm

theorem coe_ne {s : OInt Fc} (hs : s ≠ 0) : (s : Fc) ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective (OInt Fc) Fc)).2 hs

theorem smul_cancel {s : OInt Fc} (hs : s ≠ 0) {x y : Quat a b} (h : s • x = s • y) : x = y := by
  rw [osm, osm] at h; exact smul_right_injective _ (coe_ne hs) h

/-- The image of a global integer in `k_v`. -/
abbrev ev (v : Place Fc) (s : OInt Fc) : Kv v := algebraMap Fc (Kv v) (s : Fc)

theorem ev_ne {v : Place Fc} {s : OInt Fc} (hs : s ≠ 0) : ev v s ≠ 0 :=
  (map_ne_zero (algebraMap Fc (Kv v))).2 (coe_ne hs)

/-- The embedding of the algebra into its completion. -/
abbrev lv (v : Place Fc) : Quat a b →+* Quat (algebraMap Fc (Kv v) a) (algebraMap Fc (Kv v) b) :=
  qmap (algebraMap Fc (Kv v))

theorem lv_smul (v : Place Fc) (c : Fc) (x : Quat a b) :
    lv v (c • x) = algebraMap Fc (Kv v) c • lv v x := by
  ext <;> exact map_mul _ _ _

theorem lv_osm (v : Place Fc) (s : OInt Fc) (x : Quat a b) : lv v (s • x) = ev v s • lv v x := by
  rw [osm, lv_smul]

theorem vsm {v : Place Fc} {a b : Kv v} (c : Ov v) (x : Quat a b) : c • x = (c : Kv v) • x := rfl

theorem norm_ov {v : Place Fc} (c : Ov v) : ‖(c : Kv v)‖ ≤ 1 := (norm_le_one_iff_mem v _).2 c.2

/-- A local integer. -/
def ov {v : Place Fc} (c : Kv v) (h : ‖c‖ ≤ 1) : Ov v := ⟨c, (norm_le_one_iff_mem v _).1 h⟩

/-! ### Denominators -/

/-- The conductor `{s | s • x ∈ M}`. -/
def cond (M : Submodule (OInt Fc) (Quat a b)) (x : Quat a b) : Ideal (OInt Fc) where
  carrier := {s | s • x ∈ M}
  add_mem' {s t} hs ht := by
    change (s + t) • x ∈ M; rw [add_smul]; exact add_mem hs ht
  zero_mem' := by change (0 : OInt Fc) • x ∈ M; rw [zero_smul]; exact zero_mem _
  smul_mem' c s hs := by
    change (c * s) • x ∈ M; rw [mul_smul]; exact M.smul_mem c hs

theorem mem_cond {M : Submodule (OInt Fc) (Quat a b)} {x : Quat a b} {s : OInt Fc} :
    s ∈ cond M x ↔ s • x ∈ M := Iff.rfl

theorem exists_den {ι : Type} [Finite ι] (f : ι → Fc) :
    ∃ d : OInt Fc, d ≠ 0 ∧ ∀ i, ∃ r : OInt Fc, (r : Fc) = d * f i := by
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (OInt Fc)) f
  refine ⟨d, nonZeroDivisors.coe_ne_zero d, fun i => ?_⟩
  obtain ⟨r, hr⟩ := hd i
  exact ⟨r, by rw [← _root_.Algebra.smul_def]; exact hr⟩

theorem exists_mem_of_span {M : Submodule (OInt Fc) (Quat a b)}
    (hM : Submodule.span Fc (M : Set (Quat a b)) = ⊤) (x : Quat a b) :
    ∃ d : OInt Fc, d ≠ 0 ∧ d • x ∈ M := by
  have hx : x ∈ Submodule.span Fc (M : Set (Quat a b)) := hM ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx => exact ⟨1, one_ne_zero, by rwa [one_smul]⟩
  | zero => exact ⟨1, one_ne_zero, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨d, hd, hx⟩ := hx
    obtain ⟨e, he, hy⟩ := hy
    refine ⟨d * e, mul_ne_zero hd he, ?_⟩
    rw [smul_add]
    exact add_mem (by rw [mul_comm, mul_smul]; exact M.smul_mem _ hx)
      (by rw [mul_smul]; exact M.smul_mem _ hy)
  | smul c x _ hx =>
    obtain ⟨d, hd, hx⟩ := hx
    obtain ⟨e, he, h⟩ := exists_den fun _ : Unit => c
    obtain ⟨r, hr⟩ := h ()
    refine ⟨e * d, mul_ne_zero he hd, ?_⟩
    have : (e * d) • c • x = r • d • x := by
      simp only [osm, smul_smul, hr]; congr 1; push_cast; ring
    rw [this]; exact M.smul_mem _ hx

/-- A common denominator for finitely many elements. -/
theorem exists_common {ι : Type} (M : Submodule (OInt Fc) (Quat a b)) (T : Finset ι)
    (f : ι → Quat a b) (h : ∀ i ∈ T, ∃ d : OInt Fc, d ≠ 0 ∧ d • f i ∈ M) :
    ∃ d : OInt Fc, d ≠ 0 ∧ ∀ i ∈ T, d • f i ∈ M := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | insert i T _ ih =>
    obtain ⟨d, hd, h1⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    obtain ⟨e, he, h2⟩ := h i (Finset.mem_insert_self _ _)
    refine ⟨d * e, mul_ne_zero hd he, fun j hj => ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact (cond M _).mul_mem_left d h2
    · exact (cond M _).mul_mem_right e (h1 j hj)

/-- The standard lattice `O_k⁴`. -/
def std : Submodule (OInt Fc) (Quat a b) := Submodule.span (OInt Fc) (Set.range bv)

theorem bv_mem_std (i : Fin 4) : (bv i : Quat a b) ∈ std := Submodule.subset_span ⟨i, rfl⟩

theorem mem_std {x : Quat a b} (h : ∀ i, ∃ r : OInt Fc, (r : Fc) = co x i) : x ∈ std := by
  rw [← sum_bv x]
  refine sum_mem fun i _ => ?_
  obtain ⟨r, hr⟩ := h i
  rw [← hr, ← osm]; exact Submodule.smul_mem _ _ (bv_mem_std i)

theorem of_mem_std {x : Quat a b} (hx : x ∈ std) (i : Fin 4) : ∃ r : OInt Fc, (r : Fc) = co x i := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    rw [bv, co_ofCo, Pi.single_apply]
    split_ifs
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  | zero => exact ⟨0, by simp [co_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨r, hr⟩ := hx; obtain ⟨s, hs⟩ := hy
    exact ⟨r + s, by rw [co_add, ← hr, ← hs]; simp⟩
  | smul c x _ hx =>
    obtain ⟨r, hr⟩ := hx
    exact ⟨c * r, by rw [osm, co_smul', ← hr]; simp⟩

theorem exists_mem_std (x : Quat a b) : ∃ d : OInt Fc, d ≠ 0 ∧ d • x ∈ std := by
  obtain ⟨d, hd, h⟩ := exists_den (co x)
  exact ⟨d, hd, mem_std fun i => by rw [osm, co_smul']; exact h i⟩

/-- Every finitely generated module lies in a multiple of the standard lattice. -/
theorem exists_le_std {M : Submodule (OInt Fc) (Quat a b)} (hM : M.FG) :
    ∃ d : OInt Fc, d ≠ 0 ∧ ∀ x ∈ M, d • x ∈ std := by
  obtain ⟨T, rfl⟩ := hM
  obtain ⟨d, hd, h⟩ := exists_common std T id fun x _ => exists_mem_std x
  refine ⟨d, hd, fun x hx => ?_⟩
  have : Submodule.span (OInt Fc) (T : Set (Quat a b)) ≤ std.comap (LinearMap.lsmul (OInt Fc) _ d) :=
    Submodule.span_le.2 h
  exact this hx

/-- Every spanning module contains a multiple of the standard lattice. -/
theorem exists_std_le {M : Submodule (OInt Fc) (Quat a b)}
    (hM : Submodule.span Fc (M : Set (Quat a b)) = ⊤) :
    ∃ d : OInt Fc, d ≠ 0 ∧ ∀ x ∈ (std : Submodule (OInt Fc) (Quat a b)), d • x ∈ M := by
  obtain ⟨d, hd, h⟩ := exists_common M Finset.univ bv fun i _ => exists_mem_of_span hM _
  refine ⟨d, hd, fun x hx => ?_⟩
  have : std ≤ M.comap (LinearMap.lsmul (OInt Fc) _ d) :=
    Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact h i (Finset.mem_univ _))
  exact this hx

/-! ### Ideals -/

theorem span_ne_bot {s : OInt Fc} (hs : s ≠ 0) : Ideal.span {s} ≠ ⊥ :=
  mt Ideal.span_singleton_eq_bot.1 hs

theorem ordI_eq (v : Place Fc) {I : Ideal (OInt Fc)} (hI : I ≠ ⊥) : ordI v I = KernelCore.expo v I := by
  classical
  exact Ideal.count_associates_factors_eq hI v.isPrime v.ne_bot

/-- Split off the `v`-part of a principal ideal. -/
theorem exists_split (v : Place Fc) {d : OInt Fc} (hd : d ≠ 0) :
    ∃ (n : ℕ) (t : OInt Fc), t ∉ v.asIdeal ∧ ∀ r ∈ v.asIdeal ^ n, d ∣ t * r := by
  obtain ⟨J, hJ⟩ := (pow_dvd_iff_le_ordI v (span_ne_bot hd) _).2 le_rfl
  have hJ0 : J ≠ ⊥ := fun e => span_ne_bot hd (by rw [hJ, e, Ideal.mul_bot])
  have hnd : ¬ J ≤ v.asIdeal := fun h => by
    have := ordI_mul v (pow_ne_zero (ordI v (Ideal.span {d})) v.ne_bot) hJ0
    rw [← hJ, ordI_pow v v.ne_bot, ordI_self] at this
    exact (ordI_ne_zero v hJ0).2 (Ideal.dvd_iff_le.2 h) (by omega)
  obtain ⟨t, ht, htv⟩ := IsConcreteLE.not_le_iff_exists.1 hnd
  refine ⟨ordI v (Ideal.span {d}), t, htv, fun r hr => Ideal.mem_span_singleton.1 ?_⟩
  rw [hJ, mul_comm t r]; exact Ideal.mul_mem_mul hr ht

/-- An ideal supported on `W` contains an element supported on `W`. -/
theorem exists_supp {W : Set (Place Fc)} {J : Ideal (OInt Fc)} (hJ : J ≠ ⊥)
    (h : ∀ v : Place Fc, v ∉ W → ¬ J ≤ v.asIdeal) : ∃ s ∈ J, Supp W s := by
  have hn : Fintype.card (ClassGroup (OInt Fc)) ≠ 0 := Fintype.card_ne_zero
  have hp : (J ^ Fintype.card (ClassGroup (OInt Fc))).IsPrincipal := by
    have hm : J ∈ nonZeroDivisors (Ideal (OInt Fc)) := mem_nonZeroDivisors_of_ne_zero hJ
    let I : nonZeroDivisors (Ideal (OInt Fc)) := ⟨J, hm⟩ ^ Fintype.card (ClassGroup (OInt Fc))
    have h1 : ClassGroup.mk0 I = 1 := by rw [map_pow]; exact pow_card_eq_one
    exact (ClassGroup.mk0_eq_one_iff I.2).1 h1
  obtain ⟨s, hs⟩ := hp
  have hs' : J ^ Fintype.card (ClassGroup (OInt Fc)) = Ideal.span {s} := hs
  refine ⟨s, Ideal.pow_le_self hn (hs' ▸ Ideal.mem_span_singleton_self s), ?_, fun v hv => ?_⟩
  · rintro rfl
    exact pow_ne_zero _ hJ (hs'.trans (Ideal.span_singleton_eq_bot.2 rfl))
  · by_contra hvW
    refine h v hvW ?_
    have : v.asIdeal ∣ J ^ Fintype.card (ClassGroup (OInt Fc)) := by
      rw [hs']; exact Ideal.dvd_span_singleton.2 hv
    exact Ideal.le_of_dvd (v.prime.dvd_of_dvd_pow this)

end

end KernelCore.Group
