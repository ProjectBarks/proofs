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

public import ThinPart.GapTheory.FiltLoc

@[expose] public section

set_option linter.all false

/-!
# Comparisons between the matrices of a cover and its adjoint action at one prime
-/

set_option autoImplicit false
set_option linter.all false

namespace GapTheory.Flt

open Matrix Finset Real NumberField ThinPart
open Shared.Tor Shared.Torus
open Shared.Exp (und ram ram_pos ord_alg dp_alg_iff dp_alg_zero dp_alg mem_und ord_alg_unit
  rc_und exists_over)
open GapTheory.Lift (cj cj_smul LB Loc osm' BD bk ix bk_sub bk_one bk_single blk_ix loss)
open LieArith (intMat mem_intMat Den exists_den_fintype exists_nat_common)
open GapTheory.Lat (lieLat isLattice_lieLat stab_lieLat)
open LevelTheory.Sh (cgL dl mem_cg cg_anti)
open scoped Classical

noncomputable section

/-! ### Models from global comparisons -/

section Glob
variable {k : Type} [Field k] [NumberField k] {L : Type} [Field L] [NumberField L] [Algebra k L]
  {D n R : ℕ}

theorem dm_of_int {Z : Mat n L} (h : Z ∈ intMat L n) (w : Pm L) : Dm w 0 Z :=
  fun p q => dp_int w (mem_intMat.1 h p q)

theorem exists_den_loc {w : Pm L} {Z : Mat n L} (h : Dm w 0 Z) :
    ∃ d : 𝓞 L, d ∉ w.asIdeal ∧ (d : L) • Z ∈ intMat L n := by
  choose r d hd e using fun p : Fin n × Fin n => GapTheory.Lift.exists_frac (dp_zero_iff.1 (h p.1 p.2))
  refine ⟨∏ p ∈ univ, d p, ?_, mem_intMat.2 fun p q => ?_⟩
  · exact (prod_mem fun p _ => (hd p : d p ∈ w.asIdeal.primeCompl) :
      ∏ p ∈ univ, d p ∈ w.asIdeal.primeCompl)
  · obtain ⟨t, ht⟩ := dvd_prod_of_mem d (mem_univ (p, q))
    rw [ht, Matrix.smul_apply, smul_eq_mul, RingOfIntegers.coe_eq_algebraMap, map_mul,
      ← RingOfIntegers.coe_eq_algebraMap, ← RingOfIntegers.coe_eq_algebraMap, mul_right_comm, e]
    exact (r (p, q)).isIntegral_coe.mul t.isIntegral_coe

theorem adjoin_le_adjoin {M : Submodule (𝓞 k) (Vec D k)} {τ : Vec D L →ₗ[L] Mat n L} {Z : Mat n L}
    (h : Z ∈ Algebra.adjoin (𝓞 L) (gens L M τ)) : Z ∈ Algebra.adjoin L (Set.range τ) := by
  induction h using Algebra.adjoin_induction with
  | mem Z hZ => obtain ⟨y, -, rfl⟩ := hZ; exact Algebra.subset_adjoin ⟨_, rfl⟩
  | algebraMap r =>
    rw [GapTheory.Lift.am_eq]; exact Subalgebra.smul_mem _ (one_mem _) _
  | add _ _ _ _ h h' => exact add_mem h h'
  | mul _ _ _ _ h h' => exact mul_mem h h'

/-- A model from global comparisons up to the factor `b`. -/
theorem Model.of_glob {M : Submodule (𝓞 k) (Vec D k)} {blk : Fin n → Fin R}
    {τ : Vec D L →ₗ[L] Mat n L} {b : 𝓞 k} (hb : b ≠ 0)
    (int : ∀ y ∈ M, algebraMap k L b • τ (upv L y) ∈ intMat L n)
    (back : ∀ z, τ z ∈ intMat L n → algebraMap k L b • z ∈ extL L M)
    (gen : ∀ p q, blk p = blk q →
      algebraMap k L b • Matrix.single p q (1 : L) ∈ Algebra.adjoin (𝓞 L) (gens L M τ)) :
    Model M blk τ b := by
  have hb0 : algebraMap k L b ≠ 0 := (map_ne_zero _).2 (by simpa using hb)
  refine ⟨fun p q hpq => ?_, fun w hw y hy => ?_, fun w hw z hz => ?_, fun w hw p q hpq => ?_⟩
  · have := Subalgebra.smul_mem _ (adjoin_le_adjoin (gen p q hpq)) (algebraMap k L b)⁻¹
    rwa [smul_smul, inv_mul_cancel₀ hb0, one_smul] at this
  · have := dm_of_int (int y hy) w
    rwa [dm_smul_iff hb0, ord_alg_unit hw, sub_zero] at this
  · obtain ⟨d, hd, h⟩ := exists_den_loc hz
    rw [← map_smul] at h
    refine ⟨algebraMap (𝓞 k) (𝓞 L) b * d, w.asIdeal.primeCompl.mul_mem hw hd, ?_⟩
    rw [mul_smul, osm', osm' d]; exact back _ h
  · exact ⟨algebraMap (𝓞 k) (𝓞 L) b, hw, gen p q hpq⟩

end Glob

/-! ### One prime -/

variable {A : Shared.Amb} {P : Shared.Arith A} {r : Shared.Rat P} {L : Type} [Field L]
  [NumberField L] [Algebra P.k L] {n R : ℕ}

/-- A local basis of the Lie lattice. -/
def bas (r : Shared.Rat P) (v : Pm P.k) : LB (lieLat r) v :=
  (GapTheory.Lift.nonempty_LB (isLattice_lieLat r) v).some

namespace Cov
variable (C : Cov r L n R)

/-- The modulus in `L`. -/
abbrev bL : L := algebraMap P.k L C.b

/-- The order of the modulus at `w`. -/
def β (w : Pm L) : ℕ := (ord w C.bL).toNat

/-- The image of a vector over `k`. -/
abbrev τk (y : Vec P.D P.k) : Mat n L := C.τ (upv L y)

/-- `x` moves the images of the Lie lattice by depth `i`. -/
def Mv (w : Pm L) (x : C.X) (i : ℤ) : Prop :=
  ∀ y ∈ lieLat r, Dm w i (cj (C.u x) (C.τk y) - C.τk y)

variable {C} {w : Pm L} {x : C.X}

theorem bL_ne : C.bL ≠ 0 := (map_ne_zero _).2 (by simpa using C.b_ne)

theorem ord_bL (w : Pm L) : ord w C.bL = C.β w := by
  have : 0 ≤ ord w C.bL := (dp_iff bL_ne).1 (dp_coe w (algebraMap (𝓞 P.k) (𝓞 L) C.b))
  rw [β]; omega

theorem β_eq_zero (hw : Off C.b w) : C.β w = 0 := by rw [β, bL, ord_alg_unit hw]; rfl

theorem dm_u (w : Pm L) (x : C.X) : Dm w (-C.β w) (C.u x : Mat n L) := by
  have := dm_of_int (C.int_u x) w
  rwa [dm_smul_iff bL_ne, ord_bL, zero_sub] at this

theorem dm_ui (w : Pm L) (x : C.X) : Dm w (-C.β w) (((C.u x)⁻¹ : (Mat n L)ˣ) : Mat n L) := by
  rw [← map_inv]; exact dm_u w _

theorem cj_τk (x : C.X) (y : Vec P.D P.k) :
    cj (C.u x) (C.τk y) = C.τk ((C.rep x : Mat P.D P.k) *ᵥ y) := by
  rw [cj, τk, C.act, mul_assoc, Units.mul_inv, mul_one, τk, upv_mulVec]

theorem cj_τk_sub (x : C.X) (y : Vec P.D P.k) :
    cj (C.u x) (C.τk y) - C.τk y = C.τk (((C.rep x : Mat P.D P.k) - 1) *ᵥ y) := by
  rw [cj_τk, sub_mulVec, one_mulVec, τk, τk, τk, map_sub, map_sub]

theorem mem_C {v : Pm P.k} {j : ℕ} : x ∈ cgL r C.rep C.mem v j ↔
    ∀ y ∈ lieLat r, Dv v j ((bas r v).C *ᵥ (((C.rep x : Mat P.D P.k) - 1) *ᵥ y)) := by
  rw [mem_cg]; exact forall₂_congr fun y _ => inPow_iff _

/-- Depth of the adjoint action gives depth of the conjugation action. -/
theorem exists_mv (w : Pm L) : ∃ c : ℕ, (Off C.b w → c = 0) ∧
    ∀ (x : C.X) (j : ℕ), x ∈ cgL r C.rep C.mem (und P.k w) j → C.Mv w x (j - c) := by
  obtain ⟨c, hc0, hc⟩ : ∃ c : ℕ, (Off C.b w → c = 0) ∧
      ∀ l, Dm w (-c) (C.τk ((bas r (und P.k w)).B *ᵥ Pi.single l 1)) := by
    by_cases hw : Off C.b w
    · exact ⟨0, fun _ => rfl, fun l => by simpa using C.model.int w hw _ ((bas r _).col l)⟩
    · obtain ⟨c, hc⟩ := exists_common (P := fun l (c : ℕ) =>
        Dm w (-c) (C.τk ((bas r (und P.k w)).B *ᵥ Pi.single l 1)))
        (fun l c c' h h' => h'.mono (by omega)) fun l =>
          let ⟨i, hi⟩ := exists_dm w _; ⟨(-i).toNat, hi.mono (by omega)⟩
      exact ⟨c, fun h => absurd h hw, hc⟩
  refine ⟨c, hc0, fun x j hx y hy => ?_⟩
  rw [cj_τk_sub]
  exact (dm_map (bas r (und P.k w)) C.τ hc (i := j) (by
    rw [co_upv]; exact fun l => dp_alg (mem_C.1 hx y hy l))).mono (by omega)

/-- Off `b`, congruence to `1` modulo `w` gives triviality on the Lie lattice modulo `v`. -/
theorem mem_C_of_cg (hw : Off C.b w) (h : Cg w 1 (C.u x)) :
    x ∈ cgL r C.rep C.mem (und P.k w) 1 := mem_C.2 fun y hy l => by
  set z := ((C.rep x : Mat P.D P.k) - 1) *ᵥ y
  have h1 : Dm w 1 (C.τk z) := by
    have e : cj (C.u x) (C.τk y) - C.τk y = ((C.u x : Mat n L) - 1) * C.τk y *
        (((C.u x)⁻¹ : (Mat n L)ˣ) : Mat n L) + C.τk y * ((((C.u x)⁻¹ : (Mat n L)ˣ) : Mat n L) - 1) := by
      rw [cj]; noncomm_ring
    have h2 := C.model.int w hw y hy
    rw [← cj_τk_sub, e]
    exact ((Dm.mul' h h2 (l := 1) (by omega)).mul' (dm_inv_of_cg h) (by omega)).add
      (h2.mul' (h.inv le_rfl) (by omega))
  obtain ⟨t, ht⟩ := exists_unif w
  have ht' : ord w (t : L) = 1 := ht
  have h3 : Dm w 0 (C.τ ((t : L)⁻¹ • upv L z)) := by
    rw [map_smul, dm_smul_iff (inv_ne_zero t.ne_zero), ord_inv t.ne_zero, ht']; exact h1
  have h4 := dv_co (bas r (und P.k w)) (C.model.back w hw _ h3)
  rw [co_smul, dv_smul_iff (inv_ne_zero t.ne_zero), ord_inv t.ne_zero, ht', co_upv] at h4
  exact dp_one_of_alg (w := w) (h4 l)

/-- The commutators on each block. -/
theorem comm_of_cj {i : ℤ} (h : ∀ p q, C.blk p = C.blk q →
    Dm w i (cj (C.u x) (Matrix.single p q (1 : L)) - Matrix.single p q 1)) (l : Fin R)
    (c d : Fin (GapTheory.Lift.sz C.blk l)) : Dm w (i - C.β w) (bk C.blk l (C.u x) * Matrix.single c d (1 : L) -
      Matrix.single c d (1 : L) * bk C.blk l (C.u x)) := by
  have hcd : C.blk (ix C.blk l c) = C.blk (ix C.blk l d) := (blk_ix l c).trans (blk_ix l d).symm
  have h1 : Dm w i (bk C.blk l (cj (C.u x) (Matrix.single (ix C.blk l c) (ix C.blk l d) (1 : L)) -
      Matrix.single (ix C.blk l c) (ix C.blk l d) 1)) := fun _ _ => h _ _ hcd _ _
  rw [bk_sub, (C.bd x).bk_cj (BD.single hcd 1), bk_single] at h1
  have h2 : Dm w (-C.β w) (bk C.blk l (C.u x : Mat n L)) := fun _ _ => dm_u w x _ _
  have := h1.mul' h2 (l := i - C.β w) (by omega)
  rwa [sub_mul, mul_assoc, mul_eq_one_comm.1 ((C.bd x).bk_mul_inv l), mul_one] at this

/-- At every prime, deep adjoint action gives deep commutators. -/
theorem exists_comm (w : Pm L) : ∃ c : ℕ, ∀ (x : C.X) (j : ℕ),
    x ∈ cgL r C.rep C.mem (und P.k w) j → ∀ l (c' d : Fin (GapTheory.Lift.sz C.blk l)),
    Dm w (j - c) (bk C.blk l (C.u x) * Matrix.single c' d (1 : L) -
      Matrix.single c' d (1 : L) * bk C.blk l (C.u x)) := by
  obtain ⟨c, -, hc⟩ := exists_mv (C := C) w
  have hq : ∀ z, Qc C.u w (C.Mv w) (C.τ z) := fun z => by
    rw [eq_sum_co (bas r (und P.k w)) z, map_sum]
    refine Qc.sum _ fun l _ => ?_
    rw [map_smul]
    exact (Qc.of (dm_u w) ⟨0, fun x i hi => by
      simpa using hi _ ((bas r (und P.k w)).col l)⟩).smul _
  obtain ⟨c', hc'⟩ := exists_common (P := fun (pq : Fin n × Fin n) (c : ℕ) =>
    C.blk pq.1 = C.blk pq.2 → ∀ x i, C.Mv w x i →
      Dm w (i - c) (cj (C.u x) (Matrix.single pq.1 pq.2 (1 : L)) - Matrix.single pq.1 pq.2 1))
    (fun _ _ _ h h' e x i hi => (h' e x i hi).mono (by omega)) fun pq => by
      by_cases e : C.blk pq.1 = C.blk pq.2
      · obtain ⟨c, -, -, h⟩ := Qc.adjoin (by rintro _ ⟨z, rfl⟩; exact hq z) (C.model.genL _ _ e)
        exact ⟨c, fun _ => h⟩
      · exact ⟨0, fun e' => absurd e' e⟩
  exact ⟨c + c' + C.β w, fun x j hx l c'' d =>
    (comm_of_cj (fun p q e => hc' (p, q) e x _ (hc x j hx)) l c'' d).mono (by omega)⟩

/-- Deep elements with deeper adjoint action are deeper. -/
theorem exists_deep {N : ℕ} (hN : n ≤ N) (w : Pm L) (t : ℕ) : ∃ j : ℕ, ∀ x,
    Cg w (loss w N + 1 : ℕ) (C.u x) → x ∈ cgL r C.rep C.mem (und P.k w) j → Cg w t (C.u x) := by
  obtain ⟨c, hc⟩ := exists_comm (C := C) w
  refine ⟨t + loss w N + c, fun x hx hx' => (C.bd x).sub_one.dm fun l => ?_⟩
  rw [bk_sub, bk_one]
  rcases Nat.eq_zero_or_pos (GapTheory.Lift.sz C.blk l) with e | e
  · exact fun p => absurd p.2 (by omega)
  have h1 : Dm w (loss w N + 1 : ℕ) (bk C.blk l (C.u x : Mat n L) - 1) := by
    rw [← bk_one, ← bk_sub]; exact fun _ _ => hx _ _
  exact GapTheory.Lift.dm_sub_one_of_comm e (C.det1 x l)
    (GapTheory.Lift.ordv_le_loss e ((GapTheory.Lift.sz_le l).trans hN)) (by push_cast; omega) h1
    fun c' d => (hc x _ hx' l c' d).mono (by push_cast; omega)

/-- Powers of elements with deep adjoint action are deep. -/
theorem exists_pow {f : ℕ} (hf : ∀ l, 0 < GapTheory.Lift.sz C.blk l → GapTheory.Lift.sz C.blk l ∣ f) (w : Pm L) (t : ℕ) :
    ∃ j : ℕ, ∀ x, x ∈ cgL r C.rep C.mem (und P.k w) j → Cg w t (C.u (x ^ f)) := by
  obtain ⟨c, hc⟩ := exists_comm (C := C) w
  refine ⟨t + f * C.β w + c, fun x hx => ?_⟩
  refine (C.bd (x ^ f)).sub_one.dm fun l => ?_
  rw [bk_sub, bk_one]
  rcases Nat.eq_zero_or_pos (GapTheory.Lift.sz C.blk l) with e | e
  · exact fun p => absurd p.2 (by omega)
  have e1 : bk C.blk l (C.u (x ^ f) : Mat n L) = bk C.blk l (C.u x : Mat n L) ^ f := by
    rw [← GapTheory.Lift.coe_bkHom C.u C.bd, map_pow, Units.val_pow_eq_pow_val]; rfl
  have h1 : Dm w 0 (C.bL • bk C.blk l (C.u x : Mat n L)) := fun p q =>
    dm_of_int (C.int_u x) w _ _
  have := dm_pow_sub_one e (C.det1 x l) bL_ne
    (dp_coe w (algebraMap (𝓞 P.k) (𝓞 L) C.b)) h1 (hf l e) (hc x _ hx l)
  rw [e1]; exact this.mono (by rw [ord_bL]; push_cast; omega)

/-- Off `b`, elements acting trivially modulo `v` act trivially by conjugation modulo `w`. -/
theorem triv1 (hw : Off C.b w) (hx : x ∈ cgL r C.rep C.mem (und P.k w) 1) :
    GapTheory.Lift.Triv1 C.blk w (C.u x) := by
  obtain ⟨c, hc0, hc⟩ := exists_mv (C := C) w
  have h := hc x 1 hx
  rw [hc0 hw, Nat.cast_zero, sub_zero, Nat.cast_one] at h
  have h0 := dm_u w x
  rw [β_eq_zero hw, Nat.cast_zero, neg_zero] at h0
  refine ⟨h0, fun Z hZ hI => ?_⟩
  have := GapTheory.Lift.CgCj.of_adjoin (blk := C.blk) (v := w) (k := 1) (u := C.u x) (b := 1)
    (s := gens L (lieLat r) C.τ) (by
      rintro _ ⟨y, hy, rfl⟩
      refine ⟨C.model.int w hw y hy, ?_, h y hy⟩
      rw [cj_τk]; exact C.model.int w hw _ (stab_lieLat (C.mem x).1 hy))
    (fun p q e => by simpa using C.model.gen w hw p q e) Z hZ hI
  rwa [one_smul] at this

end Cov

end

end GapTheory.Flt
