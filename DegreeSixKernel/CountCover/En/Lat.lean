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
public import DegreeSixKernel.CountCover.En.Fld
public import DegreeSixKernel.CountCover.Cl.Class
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-!
# The unimodular lattice attached to a unit

The form `-Tr(ε z z'/f'(w))` on `d O_L` is integral and unimodular of determinant one. If it
takes a negative real value, it is isometric to `J`, and multiplication by `w` gives the data
`Dat`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace CountCover.En

open Matrix hiding J
open Polynomial NumberField Module
open KernelCore (Cub IsField idx SelfDual)
open CountCover.Sg (pb pb_pb pb_apply pb_one J mat SL3)

noncomputable section
theorem mmapQ_inj : Function.Injective (mmap (zc ℚ)) := fun A B h => by
  ext i j; exact Int.cast_injective (congrFun (congrFun h i) j)

theorem exists_intM {A : Mat3 ℚ} (h : ∀ i j, ∃ m : ℤ, A i j = m) :
    ∃ B : Mat3 ℤ, mmap (zc ℚ) B = A := by
  choose B hB using h
  exact ⟨of B, by ext i j; exact (hB i j).symm⟩

theorem bil_gram {R : Type*} [CommRing R] (g : Cb R) (s u v : Vec3 R) :
    u ⬝ᵥ g.gram s *ᵥ v = -(g.mul s (g.mul u v)) 2 := by
  simp [Cb.gram, Cb.lamM, Cb.mul, Cb.mulM, mul_apply, mulVec, dotProduct, Fin.sum_univ_three]
  ring

theorem pb_entry {R : Type*} [CommRing R] (E A : Mat3 R) (i j : Fin 3) :
    pb E A i j = (fun k => E k i) ⬝ᵥ A *ᵥ fun k => E k j := by
  simp [pb_apply, mulVec, dotProduct, Fin.sum_univ_three]; ring

theorem bil_pb {R : Type*} [CommRing R] (E A : Mat3 R) (u v : Vec3 R) :
    u ⬝ᵥ pb E A *ᵥ v = (E *ᵥ u) ⬝ᵥ A *ᵥ (E *ᵥ v) := by
  rw [pb, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- Clearing denominators. -/
def Dat.mk' {g : Cb ℤ} (n : ℕ) (hn : n ≠ 0) (S : Vec3 ℤ) (N M : Mat3 ℤ) {s : Vec3 ℚ}
    {Y : Mat3 ℚ} (h : Pr (g.map (zc ℚ)) s Y (mmap (zc ℚ) M))
    (hS : vmap (zc ℚ) S = (n : ℚ) • s) (hN : mmap (zc ℚ) N = (n : ℚ) • Y) : Dat g where
  n := n
  n0 := hn
  S := S
  N := N
  M := M
  nrm := by
    apply Int.cast_injective (α := ℚ)
    change zc ℚ _ = zc ℚ _
    rw [← Cb.nrm_map, hS, Cb.nrm_smul, h.nrm]; simp
  det := by
    apply Int.cast_injective (α := ℚ)
    change zc ℚ _ = zc ℚ _
    rw [← det_mmap, hN, det_smul, h.det]; simp
  form := by
    apply mmapQ_inj
    rw [mmap_pb, ← Cb.gram_map, hS, hN, Cb.gram_smul, pb_smul_left, pb_smul_right, h.form,
      mmap_smul, mmap_J, smul_smul]
    simp; ring_nf
  op := by
    apply mmapQ_inj
    rw [mmap_pb, ← Cb.gram_map, ← Cb.mul_map, Cb.gen_map, hS, hN, Cb.mul_smul_right,
      Cb.gram_smul, pb_smul_left, pb_smul_right, h.op, mmap_smul, smul_smul]
    simp; ring_nf

theorem qf_expand {R : Type*} [CommRing R] (A : Mat3 R) (v : Vec3 R) :
    qf A v = v 0 * (A 0 0 * v 0 + A 0 1 * v 1 + A 0 2 * v 2) +
      v 1 * (A 1 0 * v 0 + A 1 1 * v 1 + A 1 2 * v 2) +
      v 2 * (A 2 0 * v 0 + A 2 1 * v 1 + A 2 2 * v 2) := Cnt.bf_eq A v v

theorem exists_int_neg {G : Mat3 ℤ} {v : Vec3 ℝ} (hv : qf (mmap (zc ℝ) G) v < 0) :
    ∃ w : Vec3 ℤ, qf G w ≤ 0 ∧ w ≠ 0 := by
  have hc : Continuous fun v : Vec3 ℝ => qf (mmap (zc ℝ) G) v := by
    simp only [qf_expand]; fun_prop
  have hd : DenseRange (Pi.map fun (_ : Fin 3) (q : ℚ) => (q : ℝ)) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  obtain ⟨q, hq⟩ := hd.exists_mem_open (isOpen_lt hc continuous_const) ⟨v, hv⟩
  have hq' : qf (mmap (zc ℚ) G) q < 0 := by
    have h1 : qf (mmap (zc ℝ) G) (fun i => (q i : ℝ)) < 0 := hq
    have : ((qf (mmap (zc ℚ) G) q : ℚ) : ℝ) < 0 := by
      rw [qf_expand] at h1 ⊢; push_cast; simpa using h1
    exact_mod_cast this
  obtain ⟨c, hc'⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) q
  have hc'' : ∀ i, ∃ y : ℤ, (y : ℚ) = ((c : ℤ) : ℚ) * q i := fun i => by
    obtain ⟨y, hy⟩ := hc' i
    exact ⟨y, by simpa [Algebra.smul_def] using hy⟩
  choose z hz using hc''
  have hc0 : ((c : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.coe_ne_zero c)
  have e : vmap (zc ℚ) z = ((c : ℤ) : ℚ) • q := funext hz
  have hneg : ((qf G z : ℤ) : ℚ) < 0 := by
    change zc ℚ _ < 0
    rw [← qf_mmap, e, qf_smul_v]
    exact mul_neg_of_pos_of_neg (by positivity) hq'
  have hneg' : qf G z < 0 := by exact_mod_cast hneg
  exact ⟨z, hneg'.le, by rintro rfl; simp [qf] at hneg'⟩

/-- From a rational pair to one over `ℝ`. -/
theorem mmap_qR (A : Mat3 ℤ) : mmap (Rat.castHom ℝ) (mmap (zc ℚ) A) = mmap (zc ℝ) A := by
  ext i j; simp

theorem cb_qR (g : Cb ℤ) : (g.map (zc ℚ)).map (Rat.castHom ℝ) = g.map (zc ℝ) := by
  simp [Cb.map]

namespace Fld
variable {f : Cub} {L : Type} [Field L] [NumberField L] (F : Fld f L)

/-- An integral basis. -/
def ob : Basis (Fin 3) ℤ (𝓞 L) :=
  (RingOfIntegers.basis L).reindex (Fintype.equivFinOfCardEq (by
    rw [← finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank, F.fld.1]))

def obQ : Basis (Fin 3) ℚ L := F.ob.localizationLocalization ℚ (nonZeroDivisors ℤ) L

theorem obQ_apply (i : Fin 3) : F.obQ i = (F.ob i : L) := by
  simp only [obQ, Basis.localizationLocalization_apply]

/-- The integral basis in power coordinates. -/
def xm : Mat3 ℚ := of fun i j => F.coQ (F.ob j) i

def elt (y : Vec3 ℚ) : L := F.evQ (F.xm *ᵥ y)

theorem elt_eq (y : Vec3 ℚ) : F.elt y = ∑ j, y j • F.obQ j := by
  have : F.xm *ᵥ y = ∑ j, y j • F.coQ (F.ob j) := by
    ext i; simp [xm, mulVec, dotProduct, mul_comm]
  rw [elt, this, evQ_eq]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.smul_sum, ← evQ_eq, evQ_coQ, obQ_apply]

theorem elt_int (z : Vec3 ℤ) : F.elt (vmap (zc ℚ) z) = ((∑ j, z j • F.ob j : 𝓞 L) : L) := by
  rw [elt_eq]; simp [obQ_apply, Rat.smul_def]

theorem elt_repr (y : 𝓞 L) : F.elt (vmap (zc ℚ) (F.ob.repr y)) = y := by
  rw [elt_int, F.ob.sum_repr]

theorem repr_elt (y : Vec3 ℚ) : ⇑(F.obQ.repr (F.elt y)) = y := by
  rw [elt_eq]; exact F.obQ.repr_sum_self y

theorem exists_of_elt {y : Vec3 ℚ} (h : IsIntegral ℤ (F.elt y)) :
    ∃ z : Vec3 ℤ, vmap (zc ℚ) z = y := by
  let o : 𝓞 L := ⟨_, h⟩
  refine ⟨F.ob.repr o, ?_⟩
  have e : F.elt (vmap (zc ℚ) (F.ob.repr o)) = F.elt y := F.elt_repr o
  rw [← F.repr_elt y, ← e, repr_elt]

theorem det_xm : IsUnit F.xm.det := by
  rw [isUnit_iff_ne_zero]
  intro h
  obtain ⟨y, hy, e⟩ := exists_mulVec_eq_zero_iff.2 h
  have e2 : F.elt y = 0 := by rw [elt, e, evQ_zero]
  have := F.repr_elt y
  rw [e2] at this
  exact hy (by rw [← this]; simp)

/-- The form in the integral basis. -/
def fm (d : ℕ) (s : Vec3 ℚ) : Mat3 ℚ := ((d : ℚ) ^ 2) • pb F.xm ((gQ f).gram s)

theorem bil_fm (d : ℕ) (s u v : Vec3 ℚ) :
    u ⬝ᵥ F.fm d s *ᵥ v = -Algebra.trace ℚ L ((d : L) ^ 2 * (F.evQ s * F.elt v) * F.elt u /
      aeval F.x (derivative (minpoly ℚ F.x))) := by
  rw [fm, smul_mulVec, dotProduct_smul, bil_pb, bil_gram, smul_eq_mul, mul_neg,
    ← F.euler ((gQ f).mul s ((gQ f).mul (F.xm *ᵥ u) (F.xm *ᵥ v)))]
  congr 1
  rw [evQ_mul, evQ_mul, elt, elt]
  have : ∀ (c : ℚ) (a : L), c * Algebra.trace ℚ L (a / aeval F.x (derivative (minpoly ℚ F.x))) =
      Algebra.trace ℚ L (c * a / aeval F.x (derivative (minpoly ℚ F.x))) := fun c a => by
    rw [mul_div_assoc, ← Rat.smul_def, map_smul, smul_eq_mul]
  rw [this]; congr 2; push_cast; ring

theorem fm_int {d : ℕ} (hd : SelfDual d F.w) {s : Vec3 ℚ} {t : 𝓞 L} (ht : F.evQ s = t)
    (z z' : Vec3 ℤ) : ∃ m : ℤ, vmap (zc ℚ) z ⬝ᵥ F.fm d s *ᵥ vmap (zc ℚ) z' = m := by
  obtain ⟨m, hm⟩ := (hd _).2 (t * ∑ j, z' j • F.ob j).isIntegral_coe (∑ j, z j • F.ob j)
  refine ⟨-m, ?_⟩
  rw [bil_fm, ht, elt_int, elt_int]
  push_cast at hm ⊢; rw [hm]

theorem fm_dual {d : ℕ} (hd : SelfDual d F.w) {s : Vec3 ℚ} {t : (𝓞 L)ˣ} (ht : F.evQ s = t)
    {y : Vec3 ℚ} (h : ∀ i, ∃ m : ℤ, (F.fm d s *ᵥ y) i = m) : ∃ z : Vec3 ℤ, vmap (zc ℚ) z = y := by
  choose m hm using h
  have hi : IsIntegral ℤ (F.evQ s * F.elt y) := (hd _).1 fun z' => by
    refine ⟨-(∑ i, F.ob.repr z' i * m i), ?_⟩
    have := F.bil_fm d s (vmap (zc ℚ) (F.ob.repr z')) y
    rw [elt_repr] at this
    rw [← neg_neg (Algebra.trace ℚ L _), ← this]
    simp [dotProduct, hm]
  apply F.exists_of_elt
  have e : F.elt y = (((t⁻¹ : (𝓞 L)ˣ) : 𝓞 L) : L) * (F.evQ s * F.elt y) := by
    rw [ht, ← mul_assoc]; simp
  rw [e]; exact (RingOfIntegers.isIntegral_coe _).mul hi

theorem exists_fm {d : ℕ} (hd : SelfDual d F.w) {s : Vec3 ℚ} {t : 𝓞 L} (ht : F.evQ s = t) :
    ∃ G : Mat3 ℤ, mmap (zc ℚ) G = F.fm d s := by
  refine exists_intM fun i j => ?_
  have e : ∀ k : Fin 3, vmap (zc ℚ) (Pi.single k 1) = Pi.single k 1 := fun k => by
    ext l; by_cases h : l = k <;> simp [h]
  have := F.fm_int hd ht (Pi.single i 1) (Pi.single j 1)
  rwa [e, e, mulVec_single_one, single_one_dotProduct] at this

theorem det_fm {d : ℕ} (hd0 : d ≠ 0) (hd : SelfDual d F.w) {s : Vec3 ℚ} {t : (𝓞 L)ˣ}
    (ht : F.evQ s = t) (hs : (gQ f).nrm s = 1) {G : Mat3 ℤ} (hG : mmap (zc ℚ) G = F.fm d s) :
    G.det = 1 := by
  have hdet : (F.fm d s).det = ((d : ℚ) ^ 3 * F.xm.det) ^ 2 := by
    rw [fm, det_smul, det_pb', Cb.det_gram, hs]; simp; ring
  have hpos : 0 < (F.fm d s).det := by
    rw [hdet]; have := F.det_xm.ne_zero; positivity
  obtain ⟨H, hH⟩ : ∃ H : Mat3 ℤ, mmap (zc ℚ) H = (F.fm d s)⁻¹ := by
    refine exists_intM fun i j => ?_
    obtain ⟨z, hz⟩ := F.fm_dual hd ht (y := (F.fm d s)⁻¹ *ᵥ Pi.single j 1) fun k => by
      rw [mulVec_mulVec, mul_nonsing_inv _ hpos.ne'.isUnit, one_mulVec]
      exact ⟨(Pi.single j 1 : Vec3 ℤ) k, by by_cases h : k = j <;> simp [h]⟩
    refine ⟨z i, ?_⟩
    have := congrFun hz i
    rw [mulVec_single_one] at this
    exact this.symm
  have h1 : G * H = 1 := mmapQ_inj (by
    rw [mmap_mul, hG, hH, mul_nonsing_inv _ hpos.ne'.isUnit, mmap_one])
  have hu : IsUnit G.det := isUnit_det_of_right_inverse h1
  have hp : (0 : ℚ) < G.det := by rw [← hG, det_mmap] at hpos; exact hpos
  have hp' : 0 < G.det := by exact_mod_cast hp
  rcases Int.isUnit_iff.1 hu with h | h
  · exact h
  · omega

/-- The data attached to a norm-one unit whose form takes a negative real value. -/
theorem exists_dat {d : ℕ} (hd0 : d ≠ 0) (hd : SelfDual d F.w) (ε : (𝓞 L)ˣ)
    (hε : Algebra.norm ℚ ((ε : 𝓞 L) : L) = 1)
    (hneg : ∃ x : Vec3 ℝ, qf (((cbZ f).map (zc ℝ)).gram (vmap (Rat.castHom ℝ) (F.coQ ε))) x < 0) :
    ∃ D : Dat (cbZ f), D.n = idx F.w ∧ aeval F.w (pol D.S) = (idx F.w : 𝓞 L) * ε ∧
      D.sK ℚ = F.coQ ε := by
  set s := F.coQ ε with hsd
  have ht : F.evQ s = ε := F.evQ_coQ _
  have hs : (gQ f).nrm s = 1 := by rw [← F.norm_evQ, ht, hε]
  obtain ⟨G, hG⟩ := F.exists_fm hd ht
  obtain ⟨M, hM⟩ := F.exists_fm hd (s := (gQ f).mul Cb.gen s) (t := F.w * ε)
    (by rw [evQ_mul, evQ_gen, ht]; simp)
  have hG1 := F.det_fm hd0 hd ht hs hG
  have hGs : Gᵀ = G := mmapQ_inj (by
    rw [mmap_transpose, hG, fm, transpose_smul, Sg.pb_tr (Cb.gram_transpose _ _)])
  -- normalized coordinates
  obtain ⟨Y, hY, hYf⟩ : ∃ Y : Mat3 ℚ, Y.det = 1 ∧
      (Y = (d : ℚ) • F.xm ∨ Y = (-(d : ℚ)) • F.xm) := by
    have hdet : ((d : ℚ) ^ 3 * F.xm.det) ^ 2 = 1 := by
      have := congrArg det hG
      rw [det_mmap, hG1, map_one, fm, det_smul, det_pb', Cb.det_gram, hs] at this
      simp at this; linear_combination -this
    rcases sq_eq_one_iff.1 hdet with h | h
    · exact ⟨_, by rw [det_smul]; simpa using h, Or.inl rfl⟩
    · exact ⟨_, by rw [det_smul]; simp; linear_combination -h, Or.inr rfl⟩
  have hYpb : ∀ s', pb Y ((gQ f).gram s') = F.fm d s' := fun s' => by
    rcases hYf with rfl | rfl <;> rw [pb_smul_left, fm] <;> simp
  -- a nonpositive vector
  obtain ⟨x, hx⟩ := hneg
  have hnegG : ∃ w : Vec3 ℤ, qf G w ≤ 0 ∧ w ≠ 0 := by
    refine exists_int_neg (v := mmap (Rat.castHom ℝ) Y.adjugate *ᵥ x) ?_
    rw [← mmap_qR, hG, ← hYpb, mmap_pb, ← qf_pb', pb_pb, ← mmap_mul, mul_adj' hY, mmap_one, pb_one, ← Cb.gram_map,
      cb_qR]
    exact hx
  obtain ⟨h, hh⟩ := Cl.exists_pb_eq_std (A := G) ⟨hGs, hG1⟩ hnegG
  have hh' : pb (mat h) G = J := hh
  have hpr : Pr (gQ f) s (Y * mmap (zc ℚ) (mat h)) (mmap (zc ℚ) (pb (mat h) M)) := by
    refine ⟨hs, by rw [det_mul, hY, det_mmap, Sg.det_mat, map_one, one_mul], ?_, ?_⟩
    · rw [← pb_pb, hYpb, ← hG, ← mmap_pb, hh', mmap_J]
    · rw [← pb_pb, hYpb, ← hM, ← mmap_pb]
  -- integral numerators
  obtain ⟨S, hS⟩ := F.exists_int ε
  choose C hC using fun j => F.exists_int (F.ob j)
  let C' : Mat3 ℤ := of fun i j => C j i
  have hC' : mmap (zc ℚ) C' = (idx F.w : ℚ) • F.xm := by
    ext i j; exact congrFun (F.coQ_of_int (hC j)) i
  obtain ⟨N, hN⟩ : ∃ N : Mat3 ℤ, mmap (zc ℚ) N = (idx F.w : ℚ) • Y := by
    rcases hYf with rfl | rfl
    · exact ⟨(d : ℤ) • C', by rw [mmap_smul, hC', smul_comm]; simp⟩
    · exact ⟨(-(d : ℤ)) • C', by rw [mmap_smul, hC', smul_comm]; simp⟩
  refine ⟨Dat.mk' (idx F.w) F.idx_ne_zero S (N * mat h) _ hpr (F.coQ_of_int hS)
    (by rw [mmap_mul, hN, Matrix.smul_mul]), rfl, hS, ?_⟩
  change (idx F.w : ℚ)⁻¹ • vmap (zc ℚ) S = s
  rw [F.coQ_of_int hS, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 F.idx_ne_zero), one_smul]

end Fld

end

end CountCover.En
end
