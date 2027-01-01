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

public import FunctionFieldKernel.Trees.Order

/-!
# Consequences of weak approximation

`S.Dense` collects what is needed to reach every point of `Tr` from `o` by an element
of `D`: simultaneous approximation by elements of `O_S`, scalars of prescribed
valuations, and invertibility of elements of nonzero norm.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace KernelCore.Trees

noncomputable section

set_option linter.unusedSectionVars false

section One
variable {K : Type} [Field K] [DVal K]

theorem near_of_close {n : ℤ} {x : Vert K} {A B : M2 K} (hB : Near n x B)
    (h : MBd (n - dst (root K) x) (A - B)) : Near n x A := by
  have := Near.of_root h x
  rw [sub_add_cancel] at this
  simpa using this.add hB

theorem inLat_of_close {x : Vert K} {A B : M2 K} (hB : InLat x B)
    (h : MBd (-(dst (root K) x + 1 : ℤ)) (A - B)) : InLat x A := by
  simpa using (inLat_of_mbd h).add hB

/-- If every element of `endo x` is approximated by an element of `endo y`, then `x = y`. -/
theorem eq_of_approx {x y : Vert K}
    (H : ∀ A, Pres x A → ∃ B, Pres y B ∧ MBd (-(dst (root K) y : ℤ)) (B - A)) : x = y :=
  eq_of_pres_le fun A hA => by
    obtain ⟨B, hB, hc⟩ := H A hA
    refine near_of_close hB ?_
    rw [zero_sub, ← neg_sub]; exact hc.neg

end One

variable {k D ι : Type} {F : ι → Type} [Field k] [Ring D] [_root_.Algebra k D]
  [∀ i, Field (F i)] [∀ i, DVal (F i)] [∀ i, _root_.Algebra k (F i)]

namespace Sys

/-- Weak approximation data for `S`. -/
structure Dense (S : Sys k D F) : Prop where
  /-- Elements of `O_S` approximate any family of matrices. -/
  approx : ∀ (A : ∀ i, M2 (F i)) (n : ι → ℤ), ∃ y ∈ S.OS, ∀ i, MBd (n i) (S.ρ i y - A i)
  /-- Scalars in `O_S` with prescribed nonnegative valuations. -/
  scalar : ∀ m : ι → ℕ, ∃ c : k, c ≠ 0 ∧ algebraMap k D c ∈ S.OS ∧ ∀ i, ordF F i c = m i
  /-- Elements of nonzero norm are units. -/
  unit : ∀ y : D, S.nrd y ≠ 0 → IsUnit y

variable {S : Sys k D F} (hS : S.Dense)
include hS

/-- Approximate a family of invertible matrices. -/
theorem Dense.exists_close (g : ∀ i, G2 (F i)) : ∃ u : Dˣ, (u : D) ∈ S.OS ∧
    ∀ i, vert (S.act u i) = vert (g i) ∧ dex (S.act u i) = dex (g i) := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact ⟨1, one_mem _, isEmptyElim⟩
  choose n hn using fun i => exists_nbhd' (g i)
  obtain ⟨y, hy, hc⟩ := hS.approx (fun i => mat (g i)) n
  choose h hh using fun i => hn i _ (hc i)
  have h0 : S.nrd y ≠ 0 := by
    intro e
    apply det_ne (h i₀)
    rw [(hh i₀).1, S.det_ρ, e, map_zero]
  obtain ⟨u, rfl⟩ := hS.unit y h0
  refine ⟨u, hy, fun i => ?_⟩
  have : S.act u i = h i := Units.ext (hh i).1.symm
  rw [this]; exact (hh i).2

/-- Every point is `g o` for some `g ∈ O_o` with `ord_i (nrd g) = d(o_i, ξ_i)`. -/
theorem Dense.exists_mv_o (x : Tr F) : ∃ g : Dˣ, (g : D) ∈ S.ord (o F) ∧ S.mv g (o F) = x ∧
    ∀ i, ordF F i (S.nrd g) = dst (root (F i)) (x i) := by
  choose a ha hax using fun i => exists_prim (x i)
  obtain ⟨u, hu, hc⟩ := hS.exists_close a
  have hd : ∀ i, ordF F i (S.nrd u) = dst (root (F i)) (x i) := fun i => by
    have h1 := (ha i).len_eq
    have h2 := (hc i).2
    rw [dex_act] at h2
    rw [← hax i, dst_root]; omega
  have hm : S.mv u (o F) = x := funext fun i => by
    rw [mv_apply, o, smul_root, (hc i).1, hax]
  refine ⟨u, mem_ord_o.2 ⟨hu, fun i => ?_⟩, hm, hd⟩
  have h1 := len_eq (S.act u i)
  have h2 := hd i
  rw [← hm, mv_apply, o, smul_root, dst_root] at h2
  rw [dex_act] at h1
  exact (mbd_iff (det_ne (S.act u i))).2 (by omega)

/-- A chosen element of `O_o` moving `o` to `ξ`. -/
def Dense.repU (x : Tr F) : Dˣ := (hS.exists_mv_o x).choose

theorem Dense.repU_mem (x : Tr F) : (hS.repU x : D) ∈ S.ord (o F) :=
  (hS.exists_mv_o x).choose_spec.1

@[simp] theorem Dense.mv_repU (x : Tr F) : S.mv (hS.repU x) (o F) = x :=
  (hS.exists_mv_o x).choose_spec.2.1

theorem Dense.ordF_repU (x : Tr F) (i : ι) :
    ordF F i (S.nrd (hS.repU x)) = dst (root (F i)) (x i) :=
  (hS.exists_mv_o x).choose_spec.2.2 i

/-- Approximate one matrix at one place by an element of `O_ξ`. -/
theorem Dense.exists_mem_ord {x : Tr F} (i : ι) {A : M2 (F i)} (hA : Pres (x i) A) (n : ℤ) :
    ∃ y ∈ S.ord x, MBd n (S.ρ i y - A) := by
  classical
  let B : ∀ j, M2 (F j) := Function.update (fun _ => 0) i A
  have hB : B i = A := Function.update_self ..
  obtain ⟨y, hy, hc⟩ := hS.approx B fun j => min n (-(dst (root (F j)) (x j) : ℤ))
  refine ⟨y, ⟨hy, fun j => near_of_close (B := B j) ?_ ?_⟩, ?_⟩
  · by_cases hj : j = i
    · subst hj; rwa [hB]
    · simp only [B, Function.update_of_ne hj]; exact near_zero _ _
  · rw [zero_sub]; exact (hc j).mono (min_le_right _ _)
  · rw [← hB]; exact (hc i).mono (min_le_left _ _)

/-- Distinct points have incomparable orders. -/
theorem Dense.eq_of_ord_le {x y : Tr F} (h : S.ord x ≤ S.ord y) : x = y :=
  funext fun i => eq_of_approx fun _ hA => by
    obtain ⟨z, hz, hc⟩ := hS.exists_mem_ord i hA _
    exact ⟨_, (h hz).2 i, hc⟩

theorem Dense.ord_injective : Function.Injective S.ord := fun _ _ h => hS.eq_of_ord_le h.le

/-- A scalar carrying `O_ξ` into `O_ξ'`. -/
theorem Dense.exists_smul_le (x y : Tr F) :
    ∃ c : k, c ≠ 0 ∧ ∀ z ∈ S.ord x, c • z ∈ S.ord y := by
  obtain ⟨c, hc, hcS, hcv⟩ := hS.scalar fun i => dst (x i) (y i)
  exact ⟨c, hc, fun z hz => smul_mem_ord_of_mem hcS (fun i _ => (hcv i).ge) hz⟩

theorem Dense.exists_mem_lat' (x : Tr F) : ∃ g : Dˣ, (g : D) ∈ S.lat x ∧
    ∀ i, vert (S.act g i) = x i ∧ dex (S.act g i) = dex (nrep (x i)) := by
  obtain ⟨u, hu, hc⟩ := hS.exists_close fun i => nrep (x i)
  refine ⟨u, ⟨hu, fun i => ?_⟩, fun i => ⟨(hc i).1.trans (vert_nrep _), (hc i).2⟩⟩
  change MBd 0 (mat ((nrep (x i))⁻¹ * S.act u i))
  exact mbd_of_len_zero (vert_eq.1 (hc i).1.symm) (by rw [dex_mul, dex_inv, (hc i).2]; ring)

/-- `L_ξ` contains an element of norm valuation at most `1` at every place. -/
theorem Dense.exists_mem_lat (x : Tr F) : ∃ g : Dˣ, (g : D) ∈ S.lat x ∧
    S.mv g (o F) = x ∧ ∀ i, ordF F i (S.nrd g) ≤ 1 := by
  obtain ⟨u, hu, hc⟩ := hS.exists_mem_lat' x
  refine ⟨u, hu, funext fun i => ?_, fun i => ?_⟩
  · rw [mv_apply, o, smul_root, (hc i).1]
  · have := (hc i).2
    have := dex_nrep (x i)
    rw [dex_act] at *; omega

/-- `O_ξ` is the left order of `L_ξ` inside `O_S`. -/
theorem Dense.mem_ord_iff_lat {x : Tr F} {z : D} :
    z ∈ S.ord x ↔ z ∈ S.OS ∧ ∀ y ∈ S.lat x, z * y ∈ S.lat x := by
  refine ⟨fun hz => ⟨hz.1, fun y hy => mul_mem_lat_left hz hy⟩, fun ⟨hz, h⟩ => ⟨hz, fun i => ?_⟩⟩
  obtain ⟨g, hg, hgx⟩ := hS.exists_mem_lat' x
  have h1 := (h _ hg).2 i
  rw [← (hgx i).1, inLat_iff (by rw [(hgx i).2]; exact dex_nrep _), map_mul,
    ← mul_assoc] at h1
  rw [← (hgx i).1, Pres, near_vert]
  exact h1

/-- Maximality of `O_ξ`: a subring of `O_S` containing `O_ξ` and carried into `O_o` by
some nonzero scalar equals `O_ξ`. -/
theorem Dense.eq_ord_of_le {x : Tr F} {P : Subring D} (hle : S.ord x ≤ P) (hP : P ≤ S.OS)
    {c : k} (hc : c ≠ 0) (hcP : ∀ z ∈ P, c • z ∈ S.ord (o F)) : P = S.ord x := by
  refine le_antisymm (fun z hz => ⟨hP hz, fun i => ?_⟩) hle
  -- `Q` is the closure of the image of `P`
  let Q : Set (M2 (F i)) := {A | ∀ n : ℤ, ∃ w ∈ P, MBd n (A - S.ρ i w)}
  have hbd : ∀ w ∈ P, MBd (ordF F i c) (S.ρ i w) := fun w hw => by
    have := (mem_ord_o.1 (hcP w hw)).2 i
    rw [ρ_smul, show (0 : ℤ) = ex (algebraMap k (F i) c) + ordF F i c by rw [ex_alg]; ring,
      mbd_smul (alg_ne i hc)] at this
    exact this
  have hN : ∀ A ∈ Q, MBd (ordF F i c) A := fun A hA => by
    obtain ⟨w, hw, h⟩ := hA (ordF F i c)
    simpa using h.add (hbd w hw)
  refine pres_of_bounded (P := Q) hN (fun B hB n => ?_) (fun A hA B hB n => ?_)
    (A := S.ρ i z) fun n => ⟨z, hz, by rw [sub_self]; exact mbd_zero _⟩
  · obtain ⟨w, hw, hcl⟩ := hS.exists_mem_ord i hB n
    exact ⟨w, hle hw, by rw [← neg_sub]; exact hcl.neg⟩
  · obtain ⟨w, hw, h1⟩ := hA (n - ordF F i c)
    obtain ⟨w', hw', h2⟩ := hB (n - ordF F i c)
    refine ⟨w * w', mul_mem hw hw', ?_⟩
    have e : A * B - S.ρ i (w * w') = (A - S.ρ i w) * B + S.ρ i w * (B - S.ρ i w') := by
      rw [map_mul, sub_mul, mul_sub]; abel
    rw [e]
    exact ((h1.mul (hN B hB)).mono (by omega)).add (((hbd w hw).mul h2).mono (by omega))

end Sys

end

end KernelCore.Trees
