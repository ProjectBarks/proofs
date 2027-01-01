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

public import GapLabelling.Arith.CobLaws

@[expose] public section

section
/-!
# A frame of `Λ` adapted to `u0`

The frame consists of the vectors `stab 0 e_r` (lower half, `false`) and `stab 8 e_r`
(upper half, `true`). The form `u0` pairs `e_r` in one half with `e_{mate r}` in the other.
`src g r = stab (g+1) e_r` are the vectors from which the relations are built.
-/

noncomputable section

namespace GapLabelling.Arith.CobAlg

open GapLabelling.Shared Finset

/-- Index of a frame vector: half and position. -/
abbrev Ix : Type := Bool × Fin 6

/-- The basis vector `e_r` of `𝒪`. -/
def bas (r : Fin 6) : Ord := fun s => if s = r then 1 else 0

/-- The frame. -/
def fr (k : Ix) : Lam := if k.1 then (0, bas k.2) else (bas k.2, omul (bas k.2) (slope 0))

/-- Coordinates in the frame. -/
def crd (g : Lam) (k : Ix) : ℤ := if k.1 then (g.2 - omul g.1 (slope 0)) k.2 else g.1 k.2

@[simp] lemma crd_false (g : Lam) (r : Fin 6) : crd g (false, r) = g.1 r := rfl
@[simp] lemma crd_true (g : Lam) (r : Fin 6) :
    crd g (true, r) = (g.2 - omul g.1 (slope 0)) r := rfl
@[simp] lemma fr_false (r : Fin 6) : fr (false, r) = (bas r, omul (bas r) (slope 0)) := rfl
@[simp] lemma fr_true (r : Fin 6) : fr (true, r) = (0, bas r) := rfl

/-- A coordinate as a homomorphism. -/
def crdHom (k : Ix) : Lam →+ ℤ := AddMonoidHom.mk' (fun g => crd g k) fun g h => by
  obtain ⟨_ | _, r⟩ := k
  · rfl
  · simp only [crd_true, Prod.snd_add, Prod.fst_add, add_omul, Pi.add_apply, Pi.sub_apply]
    ring

lemma crd_add (g h : Lam) (k : Ix) : crd (g + h) k = crd g k + crd h k := map_add (crdHom k) g h
lemma crd_zm (n : ℤ) (g : Lam) (k : Ix) : crd (zm n g) k = n * crd g k := map_zm (crdHom k) n g

lemma crd_fr (k l : Ix) : crd (fr k) l = if l = k then 1 else 0 := by
  obtain ⟨_ | _, r⟩ := k <;> obtain ⟨_ | _, s⟩ := l <;> simp [bas]

lemma crd_sum {ι : Type*} (s : Finset ι) (F : ι → Lam) (k : Ix) :
    crd (∑ i ∈ s, F i) k = ∑ i ∈ s, crd (F i) k := map_sum (crdHom k) F s

lemma sum_ix {Q : Type*} [AddCommMonoid Q] (F : Ix → Q) :
    ∑ k, F k = ∑ r, F (false, r) + ∑ r, F (true, r) := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm]

lemma crd_injective {g h : Lam} (e : ∀ k, crd g k = crd h k) : g = h := by
  have h1 : g.1 = h.1 := funext fun r => e (false, r)
  have h2 : g.2 - omul g.1 (slope 0) = h.2 - omul h.1 (slope 0) := funext fun r => e (true, r)
  rw [h1] at h2
  exact Prod.ext h1 (sub_left_injective h2)

lemma eq_sum_fr (g : Lam) : g = ∑ k, zm (crd g k) (fr k) :=
  crd_injective fun l => by simp [crd_sum, crd_zm, crd_fr]

/-! ### The form `u0` on the frame -/

/-- `u0` pairs position `r` with position `mate r` of the other half. -/
def mate : Fin 6 → Fin 6 := ![3, 5, 4, 0, 2, 1]

/-- The frame index paired with `k`. -/
def partner (k : Ix) : Ix := (!k.1, mate k.2)

set_option maxRecDepth 100000 in
lemma u0_fr : ∀ k l : Ix, (u0 (fr k) (fr l) : ZMod 2) = if l = partner k then 1 else 0 := by
  decide +kernel

/-- `u0 g` as a homomorphism. -/
def u0Hom (g : Lam) : Lam →+ ℤ := AddMonoidHom.mk' (u0 g) fun h k => by
  simp only [u0, odet, Prod.fst_add, Prod.snd_add, omul_add, lam_sub, lam_add]; ring

lemma u0_swap (g h : Lam) : u0 g h = -u0 h g := by
  simp only [u0, odet, lam_sub, omul_comm g.1, omul_comm g.2]; ring

lemma u0_eq_sum (g h : Lam) : u0 g h = ∑ l, crd h l * u0 g (fr l) := by
  conv_lhs => rw [eq_sum_fr h]
  change u0Hom g _ = _
  rw [map_sum]
  exact sum_congr rfl fun l _ => map_zm (u0Hom g) _ _

/-- Modulo 2, `u0 (fr k) h` is the coordinate of `h` at the partner of `k`. -/
lemma chg_u0_fr (C : Cob) (k : Ix) (h : Lam) (n : ℤ) :
    chg C (n * u0 (fr k) h) = chg C (n * crd h (partner k)) := by
  apply chg_congr
  rw [u0_eq_sum]
  push_cast
  simp [u0_fr]

/-! ### Independence criteria -/

lemma not_dep_of_crd {x c v : Lam} (j : Ix) (hv : crd v j ≠ 0) (hx : crd x j = 0)
    (hc : crd c j = 0) : ¬ Dep x c v := by
  rintro ⟨n, a, b, hn, e⟩
  have := congrArg (crd · j) e
  change crd (zm n v) j = crd (zm a x + zm b c) j at this
  simp [crd_zm, crd_add, hx, hc, hn, hv] at this

lemma not_dep_fr {k l m : Ix} (hkm : k ≠ m) (hlm : l ≠ m) :
    ¬ Dep (fr k) (fr l) (fr m) :=
  not_dep_of_crd m (by simp [crd_fr]) (by simp [crd_fr, Ne.symm hkm])
    (by simp [crd_fr, Ne.symm hlm])

lemma indep_of_crd {x y : Lam} (i j : Ix) (h1 : crd x i ≠ 0) (h2 : crd y i = 0)
    (h3 : crd x j = 0) (h4 : crd y j ≠ 0) : Indep x y := by
  refine indep_iff.2 fun m n e => ?_
  have e1 := congrArg (crd · i) e
  have e2 := congrArg (crd · j) e
  have z : ∀ k, crd 0 k = 0 := fun k => map_zero (crdHom k)
  simp only [crd_zm, crd_add, z, h2, h3, mul_zero, add_zero, zero_add, mul_eq_zero, h1, h4,
    or_false] at e1 e2
  exact ⟨e1, e2⟩

lemma indep_fr {k l : Ix} (h : k ≠ l) : Indep (fr k) (fr l) :=
  indep_of_crd k l (by simp [crd_fr]) (by simp [crd_fr, h]) (by simp [crd_fr, Ne.symm h])
    (by simp [crd_fr])

/-! ### Families -/

/-- The family on which `fr k` lies. -/
def half (k : Ix) : Fin 9 := if k.1 then 8 else 0

lemma ell_fr (k : Ix) : ell (half k) (fr k) = 0 := by
  have : ∀ k : Ix, ell (half k) (fr k) = 0 := by decide +kernel
  exact this k

lemma ell_fr_same {k l : Ix} (h : k.1 = l.1) : ell (half k) (fr l) = 0 := by
  have := ell_fr l; rwa [show half l = half k by simp [half, h]] at this

lemma ell_fr_opp {k l : Ix} (h : k.1 ≠ l.1) : ell (half k) (fr l) ≠ 0 := by
  have : ∀ k l : Ix, k.1 ≠ l.1 → ell (half k) (fr l) ≠ 0 := by decide +kernel
  exact this k l h

lemma fr_ne_zero (k : Ix) : fr k ≠ 0 := fun h => by
  have := crd_fr k k
  rw [h, ite_eq_left rfl] at this
  exact zero_ne_one ((map_zero (crdHom k)).symm.trans this)

lemma isBase_fr {k l : Ix} (h : k.1 ≠ l.1) : IsBase (fr k) (fr l) :=
  isBase_of_ell (ell_fr k) (fr_ne_zero k) (ell_fr_opp h)

/-! ### Source vectors -/

/-- Family `g + 1`. -/
def fam (g : Fin 7) : Fin 9 := g.succ.castSucc

/-- The `r`-th generator of the stabilizer of family `g + 1`. -/
def src (g : Fin 7) (r : Fin 6) : Lam := (bas r, omul (bas r) (slope g.succ))

/-- Upper coordinates of `src g r`. -/
def hi : Fin 7 → Fin 6 → Fin 6 → ℤ :=
![  ![![1, 0, 0, 0, -1, 0],
    ![0, 1, 0, 0, 0, -1],
    ![0, 0, 1, -1, -1, 0],
    ![0, -2, 0, 1, 0, 0],
    ![0, 0, -2, 0, 1, 0],
    ![-2, -2, 0, 0, 0, 1]],
  ![![0, 1, 0, 0, 0, 1],
    ![0, 0, 1, 1, 1, 0],
    ![1, 1, 0, 0, 1, 1],
    ![0, 0, 2, 0, 1, 0],
    ![2, 2, 0, 0, 0, 1],
    ![0, 2, 2, 1, 1, 0]],
  ![![1, 1, 0, -1, -1, 0],
    ![0, 1, 1, 0, -1, -1],
    ![1, 1, 1, -1, -1, -1],
    ![-2, -2, 0, 1, 1, 0],
    ![0, -2, -2, 0, 1, 1],
    ![-2, -2, -2, 1, 1, 1]],
  ![![0, 0, 1, -1, 0, 1],
    ![1, 1, 0, 1, 0, 0],
    ![0, 1, 1, 0, 1, 0],
    ![-2, 0, 2, 0, 0, 1],
    ![2, 0, 0, 1, 1, 0],
    ![0, 2, 0, 0, 1, 1]],
  ![![1, 0, 1, -1, 0, 1],
    ![1, 2, 0, 1, 0, 0],
    ![0, 1, 2, 0, 1, 0],
    ![-2, 0, 2, 1, 0, 1],
    ![2, 0, 0, 1, 2, 0],
    ![0, 2, 0, 0, 1, 2]],
  ![![0, 1, 1, -1, -1, 0],
    ![1, 1, 1, 0, -1, -1],
    ![1, 2, 1, -1, -1, -1],
    ![-2, -2, 0, 0, 1, 1],
    ![0, -2, -2, 1, 1, 1],
    ![-2, -2, -2, 1, 2, 1]],
  ![![1, 1, 1, 0, 0, 1],
    ![1, 2, 1, 1, 1, 0],
    ![1, 2, 2, 0, 1, 1],
    ![0, 0, 2, 1, 1, 1],
    ![2, 2, 0, 1, 2, 1],
    ![0, 2, 2, 1, 2, 2]]]

/-- Coordinates of `src g r`. -/
def co (g : Fin 7) (r : Fin 6) (k : Ix) : ℤ := if k.1 then hi g r k.2 else if k.2 = r then 1 else 0

@[simp] lemma co_false (g : Fin 7) (r s : Fin 6) : co g r (false, s) = if s = r then 1 else 0 :=
  rfl
@[simp] lemma co_true (g : Fin 7) (r s : Fin 6) : co g r (true, s) = hi g r s := rfl

set_option maxRecDepth 100000 in
lemma crd_src : ∀ (g : Fin 7) (r : Fin 6) (k : Ix), crd (src g r) k = co g r k := by
  decide +kernel

lemma ell_src (g : Fin 7) (r : Fin 6) : ell (fam g) (src g r) = 0 := by
  have := ell_stab (fam g) (bas r)
  rwa [stab, fam, dir_castSucc, omul_one] at this

lemma ell_fr_src : ∀ (g : Fin 7) (r : Fin 6) (k : Ix), ell (half k) (src g r) ≠ 0 := by
  decide +kernel

lemma src_ne_zero (g : Fin 7) (r : Fin 6) : src g r ≠ 0 := fun h => by
  have := congrArg (fun v : Lam => v.1 r) h
  simp [src, bas] at this

lemma isBase_fr_src (g : Fin 7) (r : Fin 6) (k : Ix) : IsBase (fr k) (src g r) :=
  isBase_of_ell (ell_fr k) (fr_ne_zero k) (ell_fr_src g r k)

lemma isBase_src_fr (g : Fin 7) (r : Fin 6) (k : Ix) : IsBase (src g r) (fr k) :=
  isBase_swap (isBase_fr_src g r k) (ell_src g r)

lemma indep_src (g : Fin 7) {r s : Fin 6} (h : r ≠ s) : Indep (src g r) (src g s) :=
  indep_of_crd (false, r) (false, s) (by simp [src, bas]) (by simp [src, bas, h])
    (by simp [src, bas, Ne.symm h]) (by simp [src, bas])

lemma exists_co_ne : ∀ (g : Fin 7) (r : Fin 6) (k l : Ix),
    ∃ j : Ix, j ≠ k ∧ j ≠ l ∧ co g r j ≠ 0 := by decide +kernel

lemma not_dep_src (g : Fin 7) (r : Fin 6) {k l : Ix} (hkl : k ≠ l) :
    ¬ Dep (fr k) (src g r) (fr l) := by
  obtain ⟨j, hjk, hjl, hj⟩ := exists_co_ne g r k l
  rintro ⟨n, a, b, hn, e⟩
  change zm n (fr l) = zm a (fr k) + zm b (src g r) at e
  have e1 := congrArg (crd · j) e
  have e2 := congrArg (crd · l) e
  simp only [crd_zm, crd_add, crd_fr, crd_src, hjk, hjl, Ne.symm hkl, ite_false, ite_true,
    mul_zero, mul_one, zero_add, eq_comm (a := (0 : ℤ)), mul_eq_zero, hj, or_false] at e1 e2
  simp [e1, hn] at e2

end GapLabelling.Arith.CobAlg
end
end
