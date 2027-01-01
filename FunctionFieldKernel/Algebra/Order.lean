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

public import FunctionFieldKernel.Algebra.Basic

/-!
# Lattices and orders in a quaternion algebra over the fraction field of a domain
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option linter.unusedSectionVars false

noncomputable section

namespace KernelCore.Algebra

open Submodule

variable {R F : Type} [CommRing R] [Field F] [Algebra R F] {a b : F}

variable (R) in
/-- `c` lies in the image of `R`. -/
def InR (c : F) : Prop := ∃ r : R, algebraMap R F r = c

theorem inR_map (r : R) : InR R (algebraMap R F r) := ⟨r, rfl⟩
theorem inR_zero : InR R (0 : F) := ⟨0, map_zero _⟩
theorem inR_one : InR R (1 : F) := ⟨1, map_one _⟩
theorem InR.add {c d : F} : InR R c → InR R d → InR R (c + d) :=
  fun ⟨r, hr⟩ ⟨s, hs⟩ => ⟨r + s, by rw [map_add, hr, hs]⟩
theorem InR.sub {c d : F} : InR R c → InR R d → InR R (c - d) :=
  fun ⟨r, hr⟩ ⟨s, hs⟩ => ⟨r - s, by rw [map_sub, hr, hs]⟩
theorem InR.mul {c d : F} : InR R c → InR R d → InR R (c * d) :=
  fun ⟨r, hr⟩ ⟨s, hs⟩ => ⟨r * s, by rw [map_mul, hr, hs]⟩
theorem InR.neg {c : F} : InR R c → InR R (-c) := fun ⟨r, hr⟩ => ⟨-r, by rw [map_neg, hr]⟩
theorem InR.pow {c : F} (h : InR R c) (n : ℕ) : InR R (c ^ n) :=
  let ⟨r, hr⟩ := h; ⟨r ^ n, by rw [map_pow, hr]⟩

theorem rsmul (r : R) (x : Q F a b) : r • x = algebraMap R F r • x := (algebraMap_smul F r x).symm

theorem smul_mem_of_inR {L : Submodule R (Q F a b)} {c : F} (hc : InR R c) {x : Q F a b}
    (hx : x ∈ L) : c • x ∈ L := by
  obtain ⟨r, rfl⟩ := hc; rw [← rsmul]; exact L.smul_mem r hx

variable (R a b) in
/-- The elements with coordinates in `R`. -/
def std : Submodule R (Q F a b) where
  carrier := {x | ∀ i, InR R (coord x i)}
  add_mem' hx hy i := by rw [coord_add]; exact (hx i).add (hy i)
  zero_mem' i := by rw [coord_zero]; exact inR_zero
  smul_mem' r x hx i := by rw [rsmul, coord_smul]; exact (inR_map r).mul (hx i)

theorem mem_std {x : Q F a b} : x ∈ std R a b ↔ ∀ i, InR R (coord x i) := Iff.rfl

theorem bas_mem_std (i : Fin 4) : (bas i : Q F a b) ∈ std R a b := fun j => by
  simp only [bas, coord_ofCoord, Pi.single_apply]
  split_ifs
  exacts [inR_one, inR_zero]

theorem one_mem_std : (1 : Q F a b) ∈ std R a b :=
  forall_coord.2 ⟨inR_one, inR_zero, inR_zero, inR_zero⟩

/-- A submodule containing `c • bas i` for all `i` contains `c • std`. -/
theorem smul_mem_of_std {L : Submodule R (Q F a b)} {c : F} (h : ∀ i, c • bas i ∈ L)
    {x : Q F a b} (hx : x ∈ std R a b) : c • x ∈ L := by
  rw [← sum_bas x, Finset.smul_sum]
  refine L.sum_mem fun i _ => ?_
  obtain ⟨r, hr⟩ := hx i
  rw [smul_comm, ← hr, ← rsmul]
  exact L.smul_mem r (h i)

theorem std_eq_span : std R a b = span R (Set.range (bas : Fin 4 → Q F a b)) := by
  refine le_antisymm (fun x hx => ?_) (span_le.2 (Set.range_subset_iff.2 bas_mem_std))
  have := smul_mem_of_std (L := span R (Set.range (bas : Fin 4 → Q F a b))) (c := 1)
    (fun i => by rw [one_smul]; exact subset_span ⟨i, rfl⟩) hx
  rwa [one_smul] at this

theorem fg_std : (std R a b).FG := by
  rw [std_eq_span]; exact fg_span (Set.finite_range _)

/-- Multiplication by a scalar, as an `R`-linear map. -/
def smulLin (c : F) : Q F a b →ₗ[R] Q F a b := (c • (LinearMap.id : Q F a b →ₗ[F] Q F a b)).restrictScalars R

@[simp] theorem smulLin_apply (c : F) (x : Q F a b) : smulLin (R := R) c x = c • x := rfl

/-- `c • L`. -/
def scale (c : F) (L : Submodule R (Q F a b)) : Submodule R (Q F a b) := L.map (smulLin c)

theorem mem_scale {c : F} {L : Submodule R (Q F a b)} {x : Q F a b} :
    x ∈ scale c L ↔ ∃ y ∈ L, c • y = x := Iff.rfl

theorem smul_mem_scale (c : F) {L : Submodule R (Q F a b)} {x : Q F a b} (hx : x ∈ L) :
    c • x ∈ scale c L := ⟨x, hx, rfl⟩

theorem mem_scale_iff {c : F} (hc : c ≠ 0) {L : Submodule R (Q F a b)} {x : Q F a b} :
    x ∈ scale c L ↔ c⁻¹ • x ∈ L :=
  ⟨fun ⟨y, hy, e⟩ => by rw [← e, smulLin_apply, inv_smul_smul₀ hc]; exact hy,
    fun h => ⟨_, h, smul_inv_smul₀ hc x⟩⟩

theorem scale_le {c : F} {L M : Submodule R (Q F a b)} (h : ∀ x ∈ L, c • x ∈ M) : scale c L ≤ M :=
  fun _ ⟨x, hx, e⟩ => e ▸ h x hx

theorem scale_mono (c : F) {L M : Submodule R (Q F a b)} (h : L ≤ M) : scale c L ≤ scale c M :=
  map_mono h

theorem scale_scale (c d : F) (L : Submodule R (Q F a b)) : scale c (scale d L) = scale (c * d) L := by
  ext x
  simp only [mem_scale, mul_smul]
  exact ⟨fun ⟨_, ⟨y, hy, e⟩, e'⟩ => ⟨y, hy, e' ▸ e ▸ rfl⟩, fun ⟨y, hy, e⟩ => ⟨_, ⟨y, hy, rfl⟩, e⟩⟩

theorem scale_one (L : Submodule R (Q F a b)) : scale 1 L = L := by
  ext x; simp [mem_scale]

theorem scale_le_self (r : R) (L : Submodule R (Q F a b)) : scale (algebraMap R F r) L ≤ L :=
  scale_le fun x hx => rsmul r x ▸ L.smul_mem r hx

/-- A full `R`-lattice in `(a, b)_F`. -/
structure IsLat (L : Submodule R (Q F a b)) : Prop where
  fg : L.FG
  full : ∀ x : Q F a b, ∃ r : R, algebraMap R F r ≠ 0 ∧ algebraMap R F r • x ∈ L

/-- An `R`-order in `(a, b)_F`. -/
structure IsOrder (O : Submodule R (Q F a b)) : Prop extends IsLat O where
  one_mem : (1 : Q F a b) ∈ O
  mul_mem : ∀ ⦃x y⦄, x ∈ O → y ∈ O → x * y ∈ O

/-- A maximal order. -/
abbrev IsMaxOrder (O : Submodule R (Q F a b)) : Prop := Maximal IsOrder O

theorem IsOrder.sc_mem {O : Submodule R (Q F a b)} (hO : IsOrder O) {c : F} (hc : InR R c) :
    sc c ∈ O := by
  obtain ⟨r, rfl⟩ := hc
  have := O.smul_mem r hO.one_mem
  rwa [rsmul, ← sc_one, sc_smul, mul_one] at this

theorem IsOrder.pow_mem {O : Submodule R (Q F a b)} (hO : IsOrder O) {x : Q F a b} (hx : x ∈ O)
    (n : ℕ) : x ^ n ∈ O := by
  induction n with
  | zero => simpa using hO.one_mem
  | succ n ih => rw [pow_succ]; exact hO.mul_mem ih hx

theorem IsOrder.star_mem {O : Submodule R (Q F a b)} (hO : IsOrder O) {x : Q F a b} (hx : x ∈ O)
    (ht : InR R (trd x)) : star x ∈ O := by
  rw [star_eq_sub]; exact O.sub_mem (hO.sc_mem ht) hx

/-- Common denominators for finitely many conditions that survive further scaling. -/
theorem exists_common {ι : Type} (s : Finset ι) (P : ι → F → Prop)
    (hmono : ∀ i c (r : R), P i c → P i (algebraMap R F r * c))
    (h : ∀ i ∈ s, ∃ r : R, algebraMap R F r ≠ 0 ∧ P i (algebraMap R F r)) :
    ∃ r : R, algebraMap R F r ≠ 0 ∧ ∀ i ∈ s, P i (algebraMap R F r) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp, by simp⟩
  | insert i s hi ih =>
    obtain ⟨r, hr, hP⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    obtain ⟨t, ht, hQ⟩ := h i (Finset.mem_insert_self _ _)
    refine ⟨r * t, by rw [map_mul]; exact mul_ne_zero hr ht, fun j hj => ?_⟩
    rw [map_mul]
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact hmono _ _ r hQ
    · rw [mul_comm]; exact hmono _ _ t (hP j hj)

/-- A lattice contains a multiple of the standard lattice. -/
theorem IsLat.exists_scale_le {L : Submodule R (Q F a b)} (hL : IsLat L) :
    ∃ r : R, algebraMap R F r ≠ 0 ∧ scale (algebraMap R F r) (std R a b) ≤ L := by
  obtain ⟨r, hr, h⟩ := exists_common (R := R) (F := F) Finset.univ (fun i c => c • bas i ∈ L)
    (fun i c r h => by rw [mul_smul]; exact smul_mem_of_inR (inR_map r) h)
    (fun i _ => hL.full (bas i))
  exact ⟨r, hr, scale_le fun x hx => smul_mem_of_std (fun i => h i (Finset.mem_univ _)) hx⟩

/-- A lattice contains a multiple of any finitely generated submodule. -/
theorem IsLat.exists_smul_le {L M : Submodule R (Q F a b)} (hL : IsLat L) (hM : M.FG) :
    ∃ r : R, algebraMap R F r ≠ 0 ∧ scale (algebraMap R F r) M ≤ L := by
  obtain ⟨s, rfl⟩ := hM
  obtain ⟨r, hr, h⟩ := exists_common (R := R) (F := F) s (fun x c => c • x ∈ L)
    (fun i c r h => by rw [mul_smul]; exact smul_mem_of_inR (inR_map r) h)
    (fun i _ => hL.full i)
  exact ⟨r, hr, map_le_iff_le_comap.2 (span_le.2 h)⟩

theorem IsLat.span_eq_top {L : Submodule R (Q F a b)} (hL : IsLat L) :
    span F (L : Set (Q F a b)) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨r, hr, h⟩ := hL.full x
  exact (smul_mem_iff _ hr).1 (subset_span h)

theorem IsLat.of_between [IsNoetherianRing R] {L M N : Submodule R (Q F a b)}
    (hfull : ∀ x : Q F a b, ∃ r : R, algebraMap R F r ≠ 0 ∧ algebraMap R F r • x ∈ L) (hN : N.FG) (hle : M ≤ N)
    (hLM : L ≤ M) : IsLat M :=
  ⟨hN.of_le hle, fun x => let ⟨r, hr, h⟩ := hfull x; ⟨r, hr, hLM h⟩⟩

theorem IsLat.of_le [IsNoetherianRing R] {L M N : Submodule R (Q F a b)} (hL : IsLat L)
    (hN : N.FG) (hle : M ≤ N) (hLM : L ≤ M) : IsLat M := IsLat.of_between hL.full hN hle hLM

section Frac

variable [IsDomain R] [IsFractionRing R F]

variable (R) in
theorem exists_den (c : F) : ∃ r : R, algebraMap R F r ≠ 0 ∧ InR R (algebraMap R F r * c) := by
  obtain ⟨r, hr⟩ := IsLocalization.exists_integer_multiple (nonZeroDivisors R) c
  refine ⟨r, IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors r.2, ?_⟩
  rwa [_root_.Algebra.smul_def] at hr

variable (R) in
theorem exists_den_fin {ι : Type} [Fintype ι] (f : ι → F) :
    ∃ r : R, algebraMap R F r ≠ 0 ∧ ∀ i, InR R (algebraMap R F r * f i) := by
  obtain ⟨r, hr, h⟩ := exists_common (R := R) (F := F) Finset.univ (fun i c => InR R (c * f i))
    (fun i c r h => by rw [mul_assoc]; exact (inR_map r).mul h) fun i _ => exists_den R (f i)
  exact ⟨r, hr, fun i => h i (Finset.mem_univ _)⟩

theorem isLat_std : IsLat (std R a b) :=
  ⟨fg_std, fun x => let ⟨r, hr, h⟩ := exists_den_fin R (coord x)
    ⟨r, hr, fun i => by rw [coord_smul]; exact h i⟩⟩

theorem IsLat.scaled {L : Submodule R (Q F a b)} (hL : IsLat L) {c : F} (hc : c ≠ 0) :
    IsLat (scale c L) := by
  refine ⟨hL.fg.map _, fun x => ?_⟩
  obtain ⟨r, hr, h⟩ := hL.full (c⁻¹ • x)
  refine ⟨r, hr, (mem_scale_iff hc).2 ?_⟩
  rwa [smul_comm]

theorem IsLat.inf [IsNoetherianRing R] {L M : Submodule R (Q F a b)} (hL : IsLat L)
    (hM : IsLat M) : IsLat (L ⊓ M) := by
  refine ⟨hL.fg.of_le inf_le_left, fun x => ?_⟩
  obtain ⟨r, hr, h⟩ := hL.full x
  obtain ⟨s, hs, h'⟩ := hM.full (algebraMap R F r • x)
  exact ⟨s * r, by rw [map_mul]; exact mul_ne_zero hs hr, by
    rw [map_mul, mul_smul]; exact ⟨smul_mem_of_inR (inR_map s) h, h'⟩⟩

theorem full_of_span {L : Submodule R (Q F a b)} (h : span F (L : Set (Q F a b)) = ⊤)
    (x : Q F a b) : ∃ r : R, algebraMap R F r ≠ 0 ∧ algebraMap R F r • x ∈ L := by
  have hx : x ∈ span F (L : Set (Q F a b)) := h ▸ mem_top
  induction hx using span_induction with
  | mem x hx => exact ⟨1, by simp, by rwa [map_one, one_smul]⟩
  | zero => exact ⟨1, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨r, hr, h⟩ := hx
    obtain ⟨s, hs, h'⟩ := hy
    refine ⟨r * s, by rw [map_mul]; exact mul_ne_zero hr hs, ?_⟩
    rw [smul_add, map_mul]
    exact L.add_mem (by rw [mul_comm, mul_smul]; exact smul_mem_of_inR (inR_map s) h)
      (by rw [mul_smul]; exact smul_mem_of_inR (inR_map r) h')
  | smul c x _ hx =>
    obtain ⟨r, hr, h⟩ := hx
    obtain ⟨s, hs, t, ht⟩ := exists_den R c
    refine ⟨s * r, by rw [map_mul]; exact mul_ne_zero hs hr, ?_⟩
    have : algebraMap R F (s * r) • c • x = t • algebraMap R F r • x := by
      rw [rsmul t, smul_smul, smul_smul, map_mul, ht]; congr 1; ring
    rw [this]; exact L.smul_mem t h

theorem IsLat.isFullLattice {L : Submodule R (Q F a b)} (hL : IsLat L) : IsFullLattice F L :=
  { IsLattice.of_fg F hL.fg with span_eq_top := hL.span_eq_top }

theorem IsLat.of_isFullLattice {L : Submodule R (Q F a b)} [IsFullLattice F L] : IsLat L :=
  ⟨IsLattice.fg F L, full_of_span (IsFullLattice.span_eq_top (A := F))⟩

/-- Every lattice lies between two multiples of the standard lattice. -/
theorem IsLat.sandwich {L : Submodule R (Q F a b)} (hL : IsLat L) :
    ∃ r : R, algebraMap R F r ≠ 0 ∧ scale (algebraMap R F r) (std R a b) ≤ L ∧
      scale (algebraMap R F r) L ≤ std R a b := by
  obtain ⟨r, hr, h⟩ := hL.exists_scale_le
  obtain ⟨s, hs, h'⟩ := isLat_std.exists_smul_le hL.fg
  refine ⟨r * s, by rw [map_mul]; exact mul_ne_zero hr hs, ?_, ?_⟩
  · rw [map_mul, mul_comm, ← scale_scale]; exact (scale_mono _ h).trans (scale_le_self s L)
  · rw [map_mul, ← scale_scale]; exact (scale_mono _ h').trans (scale_le_self r _)

theorem le_scale_inv {c : F} (hc : c ≠ 0) {L M : Submodule R (Q F a b)} (h : scale c L ≤ M) :
    L ≤ scale c⁻¹ M := fun x hx => ⟨c • x, h ⟨x, hx, rfl⟩, inv_smul_smul₀ hc x⟩

/-- A submodule between two multiples of the standard lattice is a lattice. -/
theorem IsLat.of_sandwich [IsNoetherianRing R] {L : Submodule R (Q F a b)} {c : F} (hc : c ≠ 0)
    (h1 : scale c (std R a b) ≤ L) (h2 : scale c L ≤ std R a b) : IsLat L :=
  (isLat_std.scaled hc).of_le (fg_std.map _) (le_scale_inv hc h2) h1

/-! ### Existence of orders -/

/-- The left order of a lattice. -/
def leftOrd (L : Submodule R (Q F a b)) : Submodule R (Q F a b) where
  carrier := {x | ∀ y ∈ L, x * y ∈ L}
  add_mem' hx hy z hz := by rw [add_mul]; exact L.add_mem (hx z hz) (hy z hz)
  zero_mem' z _ := by rw [zero_mul]; exact L.zero_mem
  smul_mem' r x hx z hz := by rw [rsmul, smul_mul_assoc, ← rsmul]; exact L.smul_mem r (hx z hz)

/-- Left multiplication, as an `R`-linear map. -/
def mulLin (x : Q F a b) : Q F a b →ₗ[R] Q F a b := (LinearMap.mulLeft F x).restrictScalars R

/-- Right multiplication, as an `R`-linear map. -/
def mulLinR (x : Q F a b) : Q F a b →ₗ[R] Q F a b := (LinearMap.mulRight F x).restrictScalars R

theorem isOrder_leftOrd [IsNoetherianRing R] {L : Submodule R (Q F a b)} (hL : IsLat L) :
    IsOrder (leftOrd L) := by
  obtain ⟨r, hr, h1⟩ := hL.full 1
  refine ⟨⟨(hL.scaled (inv_ne_zero hr)).fg.of_le fun x hx => ?_, fun x => ?_⟩,
    fun y hy => by rwa [one_mul], fun x y hx hy z hz => by rw [mul_assoc]; exact hx _ (hy z hz)⟩
  · have := hx _ h1
    rw [mul_smul_comm, mul_one] at this
    exact le_scale_inv hr (L := span R {x}) (by
      rw [scale, Submodule.map_span, Set.image_singleton, span_singleton_le_iff_mem]; exact this)
      (mem_span_singleton_self x)
  · obtain ⟨s, hs, h⟩ := hL.exists_smul_le (hL.fg.map (mulLin x))
    refine ⟨s, hs, fun y hy => ?_⟩
    rw [smul_mul_assoc]
    exact h ⟨x * y, ⟨y, hy, rfl⟩, rfl⟩

theorem exists_order [IsNoetherianRing R] : ∃ O : Submodule R (Q F a b), IsOrder O :=
  ⟨_, isOrder_leftOrd isLat_std⟩

/-! ### Maximal orders -/

/-- Orders containing a fixed lattice lie in a fixed finitely generated module, provided
traces of their elements are integral. -/
theorem exists_bound_orders [NeZero (2 : F)] (ha : a ≠ 0) (hb : b ≠ 0)
    {O : Submodule R (Q F a b)} (hO : IsLat O) :
    ∃ N : Submodule R (Q F a b), N.FG ∧ ∀ M : Submodule R (Q F a b), IsOrder M → O ≤ M →
      (∀ x ∈ M, InR R (trd x)) → M ≤ N := by
  obtain ⟨r, hr, h⟩ := hO.exists_scale_le
  set c := algebraMap R F r
  refine ⟨span R (Set.range fun i => (c * gram a b i)⁻¹ • (bas i : Q F a b)),
    fg_span (Set.finite_range _), fun M hM hOM ht x hx => ?_⟩
  rw [← sum_bas x]
  refine sum_mem fun i _ => ?_
  obtain ⟨t, ht'⟩ := ht _ (hM.mul_mem hx (hOM (h (smul_mem_scale c (bas_mem_std i)))))
  rw [mul_smul_comm, trd_smul, trd_mul_bas, ← mul_assoc] at ht'
  have hne : c * gram a b i ≠ 0 := mul_ne_zero hr (gram_ne_zero ha hb i)
  have : coord x i • (bas i : Q F a b) = t • (c * gram a b i)⁻¹ • bas i := by
    rw [rsmul t, ht', smul_smul, mul_right_comm, mul_inv_cancel₀ hne, one_mul]
  rw [this]
  exact smul_mem _ t (subset_span ⟨i, rfl⟩)

/-- Every order is contained in a maximal order, provided traces on orders are integral. -/
theorem exists_maxOrder_ge [NeZero (2 : F)] [IsNoetherianRing R] (ha : a ≠ 0) (hb : b ≠ 0)
    (hint : ∀ M : Submodule R (Q F a b), IsOrder M → ∀ x ∈ M, InR R (trd x))
    {O : Submodule R (Q F a b)} (hO : IsOrder O) :
    ∃ M, O ≤ M ∧ IsMaxOrder M := by
  obtain ⟨N, hN, hle⟩ := exists_bound_orders ha hb hO.toIsLat
  have : IsNoetherian R N := isNoetherian_of_fg_of_noetherian N hN
  obtain ⟨P, ⟨hP, hOP⟩, hmax⟩ := set_has_maximal_iff_noetherian.2 this
    {P : Submodule R N | IsOrder (P.map N.subtype) ∧ O ≤ P.map N.subtype}
    ⟨O.comap N.subtype, by
      simp only [Set.mem_ofPred_eq, map_comap_subtype,
        inf_eq_right.2 (hle O hO le_rfl (hint O hO))]
      exact ⟨hO, le_rfl⟩⟩
  refine ⟨P.map N.subtype, hOP, hP, fun M hM hPM => ?_⟩
  have hMN := hle M hM (hOP.trans hPM) (hint M hM)
  have e : (M.comap N.subtype).map N.subtype = M := by
    rw [map_comap_subtype, inf_eq_right.2 hMN]
  have hle' : P ≤ M.comap N.subtype := map_le_iff_le_comap.1 hPM
  by_contra hn
  exact hmax (M.comap N.subtype) (by
    show IsOrder _ ∧ O ≤ _
    rw [e]; exact ⟨hM, hOP.trans hPM⟩)
    (lt_of_le_of_ne hle' fun h => hn (by rw [h, e]))

end Frac

end KernelCore.Algebra

end
