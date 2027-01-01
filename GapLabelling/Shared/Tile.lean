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

public import GapLabelling.Shared.Loc

@[expose] public section

section
/-!
# Bases, tiles and oriented path systems
-/

noncomputable section

namespace GapLabelling.Shared

open MeasureTheory Set GapLabelling.Arith

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.deprecated false


/-! ### Plane determinants -/

/-- Determinant on the plane. -/
def pdet (p q : Pl) : ℝ := p.1 * q.2 - p.2 * q.1

/-- `det(π g, π h)`. -/
def dt (g h : Lam) : ℝ := pdet (proj g) (proj h)

lemma dt_eq (g h : Lam) : dt g h = emb (odet g h) := by simp [dt, pdet, proj]

lemma dt_eq_zero {g h : Lam} : dt g h = 0 ↔ odet g h = 0 := by rw [dt_eq, emb_eq_zero_iff]

lemma dt_swap (g h : Lam) : dt h g = -dt g h := by simp only [dt, pdet]; ring

@[simp] lemma dt_add_right (g h k : Lam) : dt g (h + k) = dt g h + dt g k := by
  simp only [dt, pdet, proj_add, Prod.fst_add, Prod.snd_add]; ring
@[simp] lemma dt_add_left (g h k : Lam) : dt (g + h) k = dt g k + dt h k := by
  simp only [dt, pdet, proj_add, Prod.fst_add, Prod.snd_add]; ring
@[simp] lemma dt_neg_right (g h : Lam) : dt g (-h) = -dt g h := by
  simp only [dt, pdet, proj_neg, Prod.fst_neg, Prod.snd_neg]; ring
@[simp] lemma dt_neg_left (g h : Lam) : dt (-g) h = -dt g h := by
  simp only [dt, pdet, proj_neg, Prod.fst_neg, Prod.snd_neg]; ring
@[simp] lemma dt_sub_right (g h k : Lam) : dt g (h - k) = dt g h - dt g k := by
  simp only [dt, pdet, proj_sub, Prod.fst_sub, Prod.snd_sub]; ring
@[simp] lemma dt_self (g : Lam) : dt g g = 0 := by simp only [dt, pdet]; ring

lemma proj_zs (n : ℤ) (g : Lam) : proj (zs n g) = (n : ℝ) • proj g := by
  ext <;> simp [proj, zs, ← emb_smul]

@[simp] lemma dt_zs_right (n : ℤ) (g h : Lam) : dt g (zs n h) = n * dt g h := by
  simp only [dt, pdet, proj_zs, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
@[simp] lemma dt_zs_left (n : ℤ) (g h : Lam) : dt (zs n g) h = n * dt g h := by
  simp only [dt, pdet, proj_zs, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

lemma ellR_eq (i : Fin 9) (p : Pl) : ellR i p = emb (nrm i).1 * p.1 + emb (nrm i).2 * p.2 := rfl

lemma eta_eq (i : Fin 9) (g : Lam) : eta i g = ellR i (proj g) := (ellR_proj i g).symm

/-- `det(ℓ_i, ℓ_j) det(p, q) = ℓ_i(p) ℓ_j(q) - ℓ_j(p) ℓ_i(q)`. -/
lemma ndet_mul_pdet (i j : Fin 9) (p q : Pl) :
    ndet i j * pdet p q = ellR i p * ellR j q - ellR j p * ellR i q := by
  simp only [ndet, pdet, ellR]; ring

lemma ndet_mul_dt (i j : Fin 9) (g h : Lam) :
    ndet i j * dt g h = eta i g * eta j h - eta j g * eta i h := by
  simp only [eta_eq, dt, ndet_mul_pdet]

lemma eq_zero_of_eta {i j : Fin 9} (hij : i ≠ j) {g : Lam} (hi : eta i g = 0)
    (hj : eta j g = 0) : g = 0 := by
  have hD := ndet_ne_zero hij
  rw [eta_eq, ellR_eq] at hi hj
  apply proj_injective
  rw [proj_zero]
  have h1 : ndet i j * (proj g).1 = 0 := by
    simp only [ndet]; linear_combination emb (nrm j).2 * hi - emb (nrm i).2 * hj
  have h2 : ndet i j * (proj g).2 = 0 := by
    simp only [ndet]; linear_combination emb (nrm i).1 * hj - emb (nrm j).1 * hi
  exact Prod.ext ((mul_eq_zero.1 h1).resolve_left hD) ((mul_eq_zero.1 h2).resolve_left hD)

lemma fam_unique {i j : Fin 9} {g : Lam} (hg : g ≠ 0) (hi : ell i g = 0) (hj : ell j g = 0) :
    i = j := by
  by_contra h
  exact hg (eq_zero_of_eta h (eta_of_eq_zero hi) (eta_of_eq_zero hj))

/-- The coordinate of `x` along the lines of family `i`. -/
def along (i : Fin 9) (x : Lam) : ℝ := if i = 8 then -(proj x).2 else (proj x).1

/-- For `x` on a line of family `i`, `det(x, v)` is proportional to `η_i v`. -/
lemma dt_eq_along {i : Fin 9} {x : Lam} (hx : ell i x = 0) (v : Lam) :
    dt x v = along i x * eta i v := by
  have h := eta_of_eq_zero hx
  rw [eta_eq] at h ⊢
  rcases fin9_cases i with ⟨a, rfl⟩ | rfl
  · rw [ellR_castSucc] at h ⊢
    simp only [along, castSucc_ne_eight, if_false, dt, pdet]
    linear_combination (-(proj v).1) * h
  · rw [ellR_last] at h ⊢
    simp only [along, if_true, dt, pdet]
    linear_combination (proj v).2 * h

lemma along_ne_zero {i : Fin 9} {x : Lam} (hx : ell i x = 0) (h0 : x ≠ 0) : along i x ≠ 0 := by
  intro h
  apply h0
  have h1 : dt x (oone, 0) = 0 := by rw [dt_eq_along hx, h, zero_mul]
  have h2 : dt x (0, oone) = 0 := by rw [dt_eq_along hx, h, zero_mul]
  apply proj_injective
  rw [proj_zero]
  simp [dt, pdet, proj] at h1 h2
  ext <;> simp [proj, h1, h2]

/-! ### Dependence -/

lemma Dep.refl_left (x c : Lam) : Dep x c x := ⟨1, 1, 0, one_ne_zero, by simp⟩
lemma Dep.refl_right (x c : Lam) : Dep x c c := ⟨1, 0, 1, one_ne_zero, by simp⟩

lemma dep_iff {x c y : Lam} : Dep x c y ↔ ∃ n a b : ℤ, n ≠ 0 ∧ zs n y = zs a x + zs b c :=
  Iff.rfl

lemma not_dep_add {x c y : Lam} (h : ¬ Dep x c y) (m n : ℤ) : ¬ Dep x c (y + zs m x + zs n c) := by
  rw [dep_iff] at h ⊢
  rintro ⟨k, a, b, hk, e⟩
  refine h ⟨k, a - k * m, b - k * n, hk, ?_⟩
  rw [zs_add_right, zs_add_right, ← zs_mul, ← zs_mul] at e
  rw [zs_sub, zs_sub, ← sub_eq_zero, ← sub_eq_zero.2 e]; abel

lemma not_dep_neg {x c y : Lam} (h : ¬ Dep x c y) : ¬ Dep x c (-y) := by
  rw [dep_iff] at h ⊢
  rintro ⟨k, a, b, hk, e⟩
  exact h ⟨k, -a, -b, hk, by rw [zs_neg, zs_neg, ← neg_add, ← e, zs_neg_right, neg_neg]⟩

lemma dep_comm {x c y : Lam} : Dep x c y ↔ Dep c x y :=
  ⟨fun ⟨k, a, b, hk, e⟩ => ⟨k, b, a, hk, by rw [e, add_comm]⟩,
   fun ⟨k, a, b, hk, e⟩ => ⟨k, b, a, hk, by rw [e, add_comm]⟩⟩

/-! ### Bases -/

/-- A base lattice `⟨x, c⟩` with `x` on a line of family `i`, and a second family `j`. -/
structure Base where
  i : Fin 9
  j : Fin 9
  x : Lam
  c : Lam
  ne : i ≠ j
  hx : ell i x = 0
  hx0 : x ≠ 0
  hc : ell i c ≠ 0

namespace Base

variable (B : Base)

lemma eta_x : eta B.i B.x = 0 := eta_of_eq_zero B.hx
lemma eta_c : eta B.i B.c ≠ 0 := fun h => B.hc (eta_eq_zero.1 h)
lemma eta_xj : eta B.j B.x ≠ 0 := fun h => B.hx0 (eq_zero_of_eta B.ne B.eta_x h)

lemma dt_xc : dt B.x B.c = along B.i B.x * eta B.i B.c := dt_eq_along B.hx _

lemma dt_ne : dt B.x B.c ≠ 0 := by
  rw [dt_xc]; exact mul_ne_zero (along_ne_zero B.hx B.hx0) B.eta_c

/-- `g` is present at `p`. -/
def Pres (p : Pl) (g : Lam) : Prop := InSlab B.i B.c p g ∧ InSlab B.j B.x p g

/-- The present point of the coset `g + ⟨x, c⟩`. -/
def rp (p : Pl) (g : Lam) : Lam := slabRep B.j B.x p (slabRep B.i B.c p g)

variable {B}

lemma inSlab_i_add_x {p : Pl} {g : Lam} (n : ℤ) :
    InSlab B.i B.c p (g + zs n B.x) ↔ InSlab B.i B.c p g := by
  simp [InSlab, B.eta_x]

lemma pres_rp (p : Pl) (g : Lam) : B.Pres p (B.rp p g) :=
  ⟨(inSlab_i_add_x _).2 (inSlab_slabRep B.eta_c p g), inSlab_slabRep B.eta_xj p _⟩

lemma exists_rp (p : Pl) (g : Lam) : ∃ m n : ℤ, B.rp p g = g + zs m B.x + zs n B.c :=
  ⟨_, _, by simp only [rp, slabRep]; abel⟩

lemma Pres.unique {p : Pl} {g : Lam} {m n : ℤ} (h : B.Pres p g)
    (h' : B.Pres p (g + zs m B.x + zs n B.c)) : m = 0 ∧ n = 0 := by
  have e : g + zs m B.x + zs n B.c = g + zs n B.c + zs m B.x := by abel
  have hn : n = 0 := slab_unique B.eta_c h.1 ((inSlab_i_add_x m).1 (e ▸ h'.1))
  subst hn
  simp only [zs_zero, add_zero] at h'
  exact ⟨slab_unique B.eta_xj h.2 h'.2, rfl⟩

lemma rp_eq {p : Pl} {g : Lam} {m n : ℤ} (h : B.Pres p (g + zs m B.x + zs n B.c)) :
    B.rp p g = g + zs m B.x + zs n B.c := by
  obtain ⟨m', n', e⟩ := exists_rp (B := B) p g
  have h2 := pres_rp (B := B) p g
  rw [e] at h2 ⊢
  have e2 : g + zs m' B.x + zs n' B.c =
      g + zs m B.x + zs n B.c + (zs (m' - m) B.x) + (zs (n' - n) B.c) := by
    simp only [zs_sub]; abel
  obtain ⟨h3, h4⟩ := h.unique (e2 ▸ h2)
  rw [sub_eq_zero.1 h3, sub_eq_zero.1 h4]

lemma rp_self {p : Pl} {g : Lam} (h : B.Pres p g) : B.rp p g = g := by
  simpa using rp_eq (g := g) (m := 0) (n := 0) (by simpa using h)

lemma rp_shift (p : Pl) (g : Lam) (m n : ℤ) : B.rp p (g + zs m B.x + zs n B.c) = B.rp p g := by
  obtain ⟨m', n', e⟩ := exists_rp (B := B) p g
  have e2 : g + zs m B.x + zs n B.c + (zs (m' - m) B.x) + (zs (n' - n) B.c) = B.rp p g := by
    rw [e]; simp only [zs_sub]; abel
  rw [rp_eq (m := m' - m) (n := n' - n) (by rw [e2]; exact pres_rp p g), e2]

/-- Shifting the argument of `rp` before adding a further vector. -/
lemma rp_rp_add (p : Pl) (g v : Lam) : B.rp p (B.rp p g + v) = B.rp p (g + v) := by
  obtain ⟨m, n, e⟩ := exists_rp (B := B) p g
  have : g + zs m B.x + zs n B.c + v = g + v + zs m B.x + zs n B.c := by abel
  rw [e, this, rp_shift]

lemma rp_rp_sub (p : Pl) (g v : Lam) : B.rp p (B.rp p g - v) = B.rp p (g - v) := by
  rw [sub_eq_add_neg, rp_rp_add, ← sub_eq_add_neg]

lemma rp_rp (p : Pl) (g : Lam) : B.rp p (B.rp p g) = B.rp p g := rp_self (pres_rp p g)

lemma pres_add (h : Lam) (p : Pl) (g : Lam) : B.Pres (p + proj h) (g + h) ↔ B.Pres p g := by
  simp [Pres, inSlab_add]

lemma rp_add (h : Lam) (p : Pl) (g : Lam) : B.rp (p + proj h) (g + h) = B.rp p g + h := by
  simp only [rp, slabRep_add B.eta_c, slabRep_add B.eta_xj]

lemma loc_pres (g : Lam) : Loc fun p => B.Pres p g :=
  (loc_inSlab _ _ g).map₂ (loc_inSlab _ _ g) And

end Base

/-! ### Bounds -/

/-- Points whose heights in two families are bounded lie in a bounded region. -/
lemma bdd_of_ht {i j : Fin 9} (hij : i ≠ j) (R : ℝ) :
    Bdd fun p => |ht i p| ≤ R ∧ |ht j p| ≤ R := by
  have hD := ndet_ne_zero hij
  set a := emb (nrm i).1; set b := emb (nrm i).2; set c := emb (nrm j).1; set d := emb (nrm j).2
  set S := R + |off i| + |off j|
  refine ⟨(|a| + |b| + |c| + |d|) * S / |ndet i j|, fun p ⟨h1, h2⟩ => ?_⟩
  have hDp : 0 < |ndet i j| := abs_pos.2 hD
  have u1 : |ellR i p| ≤ S := by
    have := abs_add_le (ht i p) (off i)
    simp only [ht, sub_add_cancel] at this h1
    simp only [S]; linarith [abs_nonneg (off j)]
  have u2 : |ellR j p| ≤ S := by
    have := abs_add_le (ht j p) (off j)
    simp only [ht, sub_add_cancel] at this h2
    simp only [S]; linarith [abs_nonneg (off i)]
  have hS : 0 ≤ S := (abs_nonneg _).trans u1
  have e1 : ndet i j * p.1 = d * ellR i p - b * ellR j p := by
    simp only [ndet, ellR, a, b, c, d]; ring
  have e2 : ndet i j * p.2 = a * ellR j p - c * ellR i p := by
    simp only [ndet, ellR, a, b, c, d]; ring
  have key : ∀ (u v s t : ℝ), |s| ≤ S → |t| ≤ S → |u| + |v| ≤ |a| + |b| + |c| + |d| →
      |u * s - v * t| ≤ (|a| + |b| + |c| + |d|) * S := by
    intro u v s t hs ht' huv
    calc |u * s - v * t| ≤ |u * s| + |v * t| := abs_sub _ _
      _ = |u| * |s| + |v| * |t| := by rw [abs_mul, abs_mul]
      _ ≤ |u| * S + |v| * S := by gcongr
      _ = (|u| + |v|) * S := by ring
      _ ≤ _ := by gcongr
  constructor
  · rw [le_div_iff₀ hDp, mul_comm, ← abs_mul, e1]
    exact key _ _ _ _ u1 u2 (by linarith [abs_nonneg a, abs_nonneg c])
  · rw [le_div_iff₀ hDp, mul_comm, ← abs_mul, e2]
    exact key _ _ _ _ u2 u1 (by linarith [abs_nonneg b, abs_nonneg d])

lemma exists_ht_bound (i : Fin 9) {P : Pl → Prop} (h : Bdd P) :
    ∃ R : ℝ, ∀ p, P p → |ht i p| ≤ R := by
  obtain ⟨R, hR⟩ := h
  refine ⟨(|emb (nrm i).1| + |emb (nrm i).2|) * R + |off i|, fun p hp => ?_⟩
  obtain ⟨h1, h2⟩ := hR p hp
  calc |ht i p| ≤ |ellR i p| + |off i| := abs_sub _ _
    _ ≤ |emb (nrm i).1 * p.1| + |emb (nrm i).2 * p.2| + |off i| := by
      gcongr; exact abs_add_le _ _
    _ ≤ _ := by rw [abs_mul, abs_mul, add_mul]; gcongr

lemma InSlab.bound {i : Fin 9} {w : Lam} {p : Pl} {g : Lam} (h : InSlab i w p g) :
    |ht i p| ≤ |eta i g| + |eta i w| := by
  obtain ⟨h1, h2⟩ := h
  rw [abs_le]
  constructor <;> linarith [neg_abs_le (eta i g), le_abs_self (eta i g), abs_nonneg (eta i w)]

lemma Base.bdd_pres (B : Base) (g : Lam) : Bdd fun p => B.Pres p g :=
  (bdd_of_ht B.ne (max (|eta B.i g| + |eta B.i B.c|) (|eta B.j g| + |eta B.j B.x|))).mono
    fun p h => ⟨h.1.bound.trans (le_max_left _ _), h.2.bound.trans (le_max_right _ _)⟩

/-- On a bounded locally constant region, `rp` is locally constant. -/
lemma Base.loc_rp (B : Base) {P : Pl → Prop} (hP : Loc P) (hb : Bdd P) (g : Lam) :
    Loc fun p => open Classical in if P p then B.rp p g else 0 := by
  classical
  obtain ⟨R1, hR1⟩ := exists_ht_bound B.i hb
  obtain ⟨R2, hR2⟩ := exists_ht_bound B.j hb
  have h1 := loc_slabRep B.eta_c hP g (R1 + |eta B.i g|) fun p hp =>
    (abs_sub _ _).trans (by gcongr; exact hR1 p hp)
  refine (h1.bind (F := fun k p => if P p then slabRep B.j B.x p k else 0)
    fun k _ => loc_slabRep B.eta_xj hP k (R2 + |eta B.j k|) fun p hp =>
      (abs_sub _ _).trans (by gcongr; exact hR2 p hp)).congr fun p => ?_
  by_cases hp : P p <;> simp [hp, Base.rp]

end GapLabelling.Shared
end
end
