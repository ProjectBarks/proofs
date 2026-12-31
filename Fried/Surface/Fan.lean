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

public import Fried.Surface.Polar

/-! The fan of quarter cells around a vertex. -/

@[expose] public section


namespace Fried.Surface

open Set Filter Topology Function

noncomputable section

/-! ### Square polar coordinates in one quadrant -/

def sqA (ρ θ : ℝ) : ℝ := ρ * min 1 (2 - 2 * θ)
def sqB (ρ θ : ℝ) : ℝ := ρ * min 1 (2 * θ)

@[fun_prop] lemma continuous_sqA : Continuous fun p : ℝ × ℝ => sqA p.1 p.2 := by unfold sqA; fun_prop
@[fun_prop] lemma continuous_sqB : Continuous fun p : ℝ × ℝ => sqB p.1 p.2 := by unfold sqB; fun_prop

lemma sq_cases (ρ : ℝ) (θ : ℝ) :
    (θ ≤ 1 / 2 ∧ sqA ρ θ = ρ ∧ sqB ρ θ = ρ * (2 * θ)) ∨
    (1 / 2 < θ ∧ sqA ρ θ = ρ * (2 - 2 * θ) ∧ sqB ρ θ = ρ) := by
  rcases le_or_gt θ (1 / 2) with h | h
  · left; exact ⟨h, by rw [sqA, min_eq_left (by linarith), mul_one], by
      rw [sqB, min_eq_right (by linarith)]⟩
  · right; exact ⟨h, by rw [sqA, min_eq_right (by linarith)], by
      rw [sqB, min_eq_left (by linarith), mul_one]⟩

lemma sq_spec {ρ θ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) (hθ : θ ∈ Icc (0 : ℝ) 1) :
    0 ≤ sqA ρ θ ∧ 0 ≤ sqB ρ θ ∧ sqA ρ θ ≤ ρ ∧ sqB ρ θ ≤ ρ ∧ max (sqA ρ θ) (sqB ρ θ) = ρ := by
  obtain ⟨r0, r1⟩ := hρ; obtain ⟨t0, t1⟩ := hθ
  rcases sq_cases ρ θ with ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ <;> rw [e1, e2]
  · have : ρ * (2 * θ) ≤ ρ := mul_le_of_le_one_right r0 (by linarith)
    exact ⟨r0, by positivity, le_rfl, this, max_eq_left this⟩
  · have : ρ * (2 - 2 * θ) ≤ ρ := mul_le_of_le_one_right r0 (by linarith)
    exact ⟨mul_nonneg r0 (by linarith), r0, this, le_rfl, max_eq_right this⟩

lemma sqA_pos {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : θ < 1) : 0 < sqA ρ θ :=
  mul_pos hρ (lt_min one_pos (by linarith))

lemma sq_inj {ρ θ ρ' θ' : ℝ} (hρ : 0 < ρ) (h1 : sqA ρ θ = sqA ρ' θ') (h2 : sqB ρ θ = sqB ρ' θ')
    (hρ' : 0 ≤ ρ') : ρ = ρ' ∧ θ = θ' := by
  rcases sq_cases ρ θ with ⟨h, e1, e2⟩ | ⟨h, e1, e2⟩ <;>
  rcases sq_cases ρ' θ' with ⟨h', f1, f2⟩ | ⟨h', f1, f2⟩ <;> rw [e1, f1] at h1 <;> rw [e2, f2] at h2
  · subst h1; exact ⟨rfl, by have := mul_left_cancel₀ hρ.ne' h2; linarith⟩
  · exfalso
    have : ρ' * (2 - 2 * θ') ≤ ρ' := mul_le_of_le_one_right hρ' (by linarith)
    have p : 0 < ρ' := by linarith
    have := mul_lt_mul_of_pos_left (show 2 - 2 * θ' < 1 by linarith) p
    have := mul_le_of_le_one_right hρ.le (show 2 * θ ≤ 1 by linarith)
    linarith
  · exfalso
    have := mul_lt_mul_of_pos_left (show 2 - 2 * θ < 1 by linarith) hρ
    have := mul_le_of_le_one_right hρ' (show 2 * θ' ≤ 1 by linarith)
    linarith
  · subst h2; exact ⟨rfl, by have := mul_left_cancel₀ hρ.ne' h1; linarith⟩

lemma sq_surj {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ θ ∈ Icc (0 : ℝ) 1, sqA (max a b) θ = a ∧ sqB (max a b) θ = b := by
  rcases le_or_gt b a with h | h
  · rw [max_eq_left h]
    rcases ha.eq_or_lt with rfl | ha
    · obtain rfl : b = 0 := le_antisymm h hb
      exact ⟨0, zero_mem01, by simp [sqA], by simp [sqB]⟩
    have : b / (2 * a) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
    refine ⟨b / (2 * a), ⟨by positivity, by linarith⟩, ?_, ?_⟩
    · rw [sqA, min_eq_left (by linarith), mul_one]
    · rw [sqB, min_eq_right (by linarith)]; field_simp
  · rw [max_eq_right h.le]
    have hb : 0 < b := by linarith
    have h1 : a / (2 * b) < 1 / 2 := by rw [div_lt_iff₀ (by positivity)]; linarith
    have h2 : 0 ≤ a / (2 * b) := by positivity
    refine ⟨1 - a / (2 * b), ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · rw [sqA, min_eq_right (by linarith)]; field_simp; ring
    · rw [sqB, min_eq_left (by linarith), mul_one]

/-! ### Corners -/

/-- Cell coordinates of the point `(a, b)` of the quarter cell at corner `i`. -/
def loc : Fin 4 → ℝ → ℝ → Plane
  | 0, a, b => (a / 2, b / 2)
  | 1, a, b => (1 - b / 2, a / 2)
  | 2, a, b => (1 - a / 2, 1 - b / 2)
  | 3, a, b => (b / 2, 1 - a / 2)

lemma fin4 (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp

@[simp] lemma loc0 (a b : ℝ) : loc 0 a b = (a / 2, b / 2) := rfl
@[simp] lemma loc1 (a b : ℝ) : loc 1 a b = (1 - b / 2, a / 2) := rfl
@[simp] lemma loc2 (a b : ℝ) : loc 2 a b = (1 - a / 2, 1 - b / 2) := rfl
@[simp] lemma loc3 (a b : ℝ) : loc 3 a b = (b / 2, 1 - a / 2) := rfl

lemma loc_mem (i : Fin 4) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    loc i a b ∈ unitSq := by
  obtain ⟨_, _⟩ := ha; obtain ⟨_, _⟩ := hb
  rcases fin4 i with rfl | rfl | rfl | rfl <;> simp only [loc0, loc1, loc2, loc3, mem_unitSq] <;>
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

lemma continuous_loc (i : Fin 4) : Continuous fun p : ℝ × ℝ => loc i p.1 p.2 := by
  rcases fin4 i with rfl | rfl | rfl | rfl <;> simp only [loc0, loc1, loc2, loc3] <;> fun_prop

/-- Twice the distance to the nearer side. -/
def rad1 (x : ℝ) : ℝ := 1 - |2 * x - 1|
def rad (p : Plane) : ℝ := max (rad1 p.1) (rad1 p.2)

@[fun_prop] lemma continuous_rad : Continuous rad := by unfold rad rad1; fun_prop
@[simp] lemma rad1_zero : rad1 0 = 0 := by norm_num [rad1]
@[simp] lemma rad1_one : rad1 1 = 0 := by norm_num [rad1]

lemma rad1_lo {a : ℝ} (h : a ≤ 1) : rad1 (a / 2) = a := by
  rw [rad1, abs_of_nonpos (by linarith)]; ring
lemma rad1_hi {a : ℝ} (h : a ≤ 1) : rad1 (1 - a / 2) = a := by
  rw [rad1, abs_of_nonneg (by linarith)]; ring

lemma rad_loc (i : Fin 4) {a b : ℝ} (ha : a ≤ 1) (hb : b ≤ 1) : rad (loc i a b) = max a b := by
  rcases fin4 i with rfl | rfl | rfl | rfl <;>
    simp only [rad, loc0, loc1, loc2, loc3, rad1_lo ha, rad1_lo hb, rad1_hi ha, rad1_hi hb] <;>
    exact max_comm _ _

variable {A B Q : Type} (G : Fried.Gluing A B Q)

/-- The next corner counterclockwise around the same vertex. -/
def nxt : Q × Fin 4 → Q × Fin 4
  | (q, 0) => (G.right.symm q, 1)
  | (q, 1) => (G.up.symm q, 2)
  | (q, 2) => (G.right q, 3)
  | (q, 3) => (G.up q, 0)

/-- The previous corner. -/
def prv : Q × Fin 4 → Q × Fin 4
  | (q, 1) => (G.right q, 0)
  | (q, 2) => (G.up q, 1)
  | (q, 3) => (G.right.symm q, 2)
  | (q, 0) => (G.up.symm q, 3)

@[simp] lemma nxt0 (q : Q) : nxt G (q, 0) = (G.right.symm q, 1) := rfl
@[simp] lemma nxt1 (q : Q) : nxt G (q, 1) = (G.up.symm q, 2) := rfl
@[simp] lemma nxt2 (q : Q) : nxt G (q, 2) = (G.right q, 3) := rfl
@[simp] lemma nxt3 (q : Q) : nxt G (q, 3) = (G.up q, 0) := rfl

lemma prv_nxt (c : Q × Fin 4) : prv G (nxt G c) = c := by
  obtain ⟨q, i⟩ := c
  rcases fin4 i with rfl | rfl | rfl | rfl <;> simp [prv]

lemma nxt_prv (c : Q × Fin 4) : nxt G (prv G c) = c := by
  obtain ⟨q, i⟩ := c
  rcases fin4 i with rfl | rfl | rfl | rfl <;> simp [prv]

/-- The number of corners around the vertex. -/
def nsec (q : Q) : ℕ := minimalPeriod (nxt G) (q, 0)

lemma nsec_pos (q : Q) : 0 < nsec G q := by
  have := G.finite
  exact minimalPeriod_pos_of_mem_periodicPts
    (Injective.mem_periodicPts (LeftInverse.injective (prv_nxt G)) _)

lemma nxt_iter_add (q : Q) (k : ℕ) : (nxt G)^[k + nsec G q] (q, 0) = (nxt G)^[k] (q, 0) := by
  rw [iterate_add_apply, nsec, isPeriodicPt_minimalPeriod]

/-- A cell whose lower-left corner is the vertex of `c`. -/
def base : Q × Fin 4 → Q
  | (q, 0) => q
  | (q, 1) => G.up (G.right (G.up.symm q))
  | (q, 2) => G.up (G.right q)
  | (q, 3) => G.up q

@[simp] lemma base0 (q : Q) : base G (q, 0) = q := rfl
@[simp] lemma base1 (q : Q) : base G (q, 1) = G.up (G.right (G.up.symm q)) := rfl
@[simp] lemma base2 (q : Q) : base G (q, 2) = G.up (G.right q) := rfl
@[simp] lemma base3 (q : Q) : base G (q, 3) = G.up q := rfl

lemma reach_base (c : Q × Fin 4) : ∃ j, (nxt G)^[j] c = (base G c, 0) := by
  obtain ⟨q, i⟩ := c
  rcases fin4 i with rfl | rfl | rfl | rfl
  exacts [⟨0, rfl⟩, ⟨3, rfl⟩, ⟨2, rfl⟩, ⟨1, rfl⟩]

lemma reach_rot (q : Q) (n : ℕ) : ∃ j, (nxt G)^[j] (q, 0) = ((⇑(comb G).rot.symm)^[n] q, 0) := by
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    obtain ⟨j, hj⟩ := ih
    refine ⟨4 + j, ?_⟩
    rw [iterate_succ_apply' (⇑(comb G).rot.symm), iterate_add_apply, hj]
    rfl

lemma reach {q : Q} {c : Q × Fin 4} (h : (comb G).vert q = (comb G).vert (base G c)) :
    ∃ k < nsec G q, (nxt G)^[k] (q, 0) = c := by
  have := G.finite
  obtain ⟨n, hn'⟩ := (Equiv.Perm.sameCycle_inv.2 ((comb G).vert_eq.1 h)).exists_nat_pow_eq
  rw [Equiv.Perm.coe_pow, Equiv.Perm.coe_inv] at hn'
  obtain ⟨j, hj⟩ := reach_rot G q n
  obtain ⟨i, hi⟩ := reach_base G c
  have hp : IsPeriodicPt (nxt G) (nsec G q) (q, 0) := isPeriodicPt_minimalPeriod _ _
  have hle : i ≤ j + nsec G q * i := by nlinarith [nsec_pos G q]
  have hm : (nxt G)^[j + nsec G q * i] (q, 0) = (nxt G)^[i] c := by
    rw [hi, ← hn', ← hj, iterate_add_apply, (hp.mul_const i).eq]
  have hm' : (nxt G)^[j + nsec G q * i - i] (q, 0) = c := by
    apply (LeftInverse.injective (prv_nxt G)).iterate i
    rw [← iterate_add_apply, Nat.add_sub_cancel' hle, hm]
  refine ⟨(j + nsec G q * i - i) % nsec G q, Nat.mod_lt _ (nsec_pos G q), ?_⟩
  exact iterate_mod_minimalPeriod_eq.trans hm'

lemma half_mem {a : ℝ} (h : a ∈ Icc (0 : ℝ) 1) : a / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [h.1], by linarith [h.2]⟩
lemma half_mem' {a : ℝ} (h : a ∈ Icc (0 : ℝ) 1) : 1 - a / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [h.2], by linarith [h.1]⟩

/-- Decode a normal form near a vertex. -/
def dec (r : Q) (u v : ℝ) : (Q × Fin 4) × ℝ × ℝ :=
  if 2 * u < 1 then
    if 2 * v < 1 then
      if u = 0 then ((G.right.symm r, 1), 2 * v, 0) else ((r, 0), 2 * u, 2 * v)
    else ((r, 3), 2 - 2 * v, 2 * u)
  else
    if 2 * v < 1 then
      if v = 0 then ((G.up.symm r, 2), 2 - 2 * u, 0) else ((r, 1), 2 * v, 2 - 2 * u)
    else ((r, 2), 2 - 2 * u, 2 - 2 * v)

lemma dec_nf (q : Q) (i : Fin 4) {a b : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb : 0 ≤ b) (hb1 : b < 1) :
    dec G (nf G q (loc i a b)).1 (nf G q (loc i a b)).2.1 (nf G q (loc i a b)).2.2 = ((q, i), a, b) := by
  have ia : Space.Inner (a / 2) := ⟨by linarith, by linarith⟩
  have ia' : Space.Inner (1 - a / 2) := ⟨by linarith, by linarith⟩
  have la : 2 * (a / 2) < 1 := by linarith
  have lb : 2 * (b / 2) < 1 := by linarith
  have ha' : ¬ 2 * (1 - a / 2) < 1 := by linarith
  have hb' : ¬ 2 * (1 - b / 2) < 1 := by linarith
  have na : a / 2 ≠ 0 := ia.1.ne'
  have nb1 : b / 2 ≠ 1 := by intro h; linarith
  rcases fin4 i with rfl | rfl | rfl | rfl
  · rw [loc0, nf_of_lt G q ia.2.ne nb1 (fun h => na h.1)]
    simp only [dec, la, lb, na, ite_true, ite_false]
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp only <;> ring
  · rw [loc1, Space.nf_of_inner_snd q (p := (1 - b / 2, a / 2)) ia]
    rcases hb.eq_or_lt with rfl | hb
    · simp only [zero_div, sub_zero, nfX_one]
      simp only [dec, show 2 * (0:ℝ) < 1 by norm_num, la, ite_true, Equiv.symm_apply_apply]
      refine Prod.ext rfl (Prod.ext ?_ rfl); simp only; ring
    · have : 1 - b / 2 ≠ 1 := by intro h; linarith
      simp only [nfX_of_ne G q this, dec, la, hb', na, ite_true, ite_false]
      refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp only <;> ring
  · rw [loc2, Space.nf_of_inner_fst q (p := (1 - a / 2, 1 - b / 2)) ia']
    rcases hb.eq_or_lt with rfl | hb
    · simp only [zero_div, sub_zero, nfY_one]
      simp only [dec, show 2 * (0:ℝ) < 1 by norm_num, ha', ite_true, ite_false, Equiv.symm_apply_apply]
      refine Prod.ext rfl (Prod.ext ?_ rfl); simp only; ring
    · have : 1 - b / 2 ≠ 1 := by intro h; linarith
      simp only [nfY_of_ne G q this, dec, ha', hb', ite_false]
      refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp only <;> ring
  · rw [loc3, nf_of_lt G q nb1 ia'.2.ne (fun h => ia'.1.ne' h.2)]
    simp only [dec, lb, ha', ite_true, ite_false]
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp only <;> ring

/-- The corner nearest to `p`. -/
def nearI (p : Plane) : Fin 4 :=
  if 2 * p.1 < 1 then (if 2 * p.2 < 1 then 0 else 3) else (if 2 * p.2 < 1 then 1 else 2)

/-- Inverse of `loc`. -/
def unloc : Fin 4 → Plane → ℝ × ℝ
  | 0, p => (2 * p.1, 2 * p.2)
  | 1, p => (2 * p.2, 2 - 2 * p.1)
  | 2, p => (2 - 2 * p.1, 2 - 2 * p.2)
  | 3, p => (2 - 2 * p.2, 2 * p.1)

lemma loc_unloc (i : Fin 4) (p : Plane) : loc i (unloc i p).1 (unloc i p).2 = p := by
  rcases fin4 i with rfl | rfl | rfl | rfl <;> simp only [unloc, loc0, loc1, loc2, loc3] <;>
    ext <;> simp only <;> ring

lemma nearI_loc (i : Fin 4) {a b : ℝ} (ha : a < 1) (hb : b < 1) : nearI (loc i a b) = i := by
  have la : 2 * (a / 2) < 1 := by linarith
  have lb : 2 * (b / 2) < 1 := by linarith
  have ha' : ¬ 2 * (1 - a / 2) < 1 := by linarith
  have hb' : ¬ 2 * (1 - b / 2) < 1 := by linarith
  rcases fin4 i with rfl | rfl | rfl | rfl <;>
    simp only [nearI, loc0, loc1, loc2, loc3, la, lb, ha', hb', ite_true, ite_false]

lemma unloc_nonneg {p : Plane} (hp : p ∈ unitSq) : 0 ≤ (unloc (nearI p) p).1 ∧ 0 ≤ (unloc (nearI p) p).2 := by
  obtain ⟨⟨_, _⟩, _, _⟩ := mem_unitSq.1 hp
  unfold nearI; split_ifs <;> simp only [unloc] <;> constructor <;> linarith

lemma rad1_nonneg {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ rad1 x := by
  have : |2 * x - 1| ≤ 1 := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  unfold rad1; linarith

lemma rad_lt_iff (p : Plane) : rad p < 1 ↔ p.1 ≠ 1 / 2 ∧ p.2 ≠ 1 / 2 := by
  have : ∀ x : ℝ, rad1 x < 1 ↔ x ≠ 1 / 2 := fun x => by
    rw [rad1, sub_lt_self_iff, abs_pos, sub_ne_zero]; constructor <;> intro h e <;> apply h <;> linarith
  rw [rad, max_lt_iff, this, this]

namespace Space
variable {G}

/-- The point `(a, b)` at corner `c`. -/
def cpt (G : Fried.Gluing A B Q) (c : Q × Fin 4) (a b : ℝ) : Space G := pt G c.1 (loc c.2 a b)

lemma cpt_nxt (c : Q × Fin 4) {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    cpt G c 0 ρ = cpt G (nxt G c) ρ 0 := by
  obtain ⟨q, i⟩ := c
  rcases fin4 i with rfl | rfl | rfl | rfl <;>
    simp only [cpt, nxt0, nxt1, nxt2, nxt3, loc0, loc1, loc2, loc3, zero_div, sub_zero]
  · rw [pt_right _ (half_mem hρ), Equiv.apply_symm_apply]
  · rw [pt_up _ (half_mem' hρ), Equiv.apply_symm_apply]
  · rw [pt_right _ (half_mem' hρ)]
  · rw [pt_up _ (half_mem hρ)]

lemma zero_mem_sq : ((0 : ℝ), (0 : ℝ)) ∈ unitSq := ⟨zero_mem01, zero_mem01⟩

lemma cpt_zero (c : Q × Fin 4) : cpt G c 0 0 = pt G (base G c) (0, 0) := by
  obtain ⟨j, hj⟩ := reach_base G c
  have : ∀ j, cpt G ((nxt G)^[j] c) 0 0 = cpt G c 0 0 := fun j => by
    induction j with
    | zero => rfl
    | succ j ih => rw [iterate_succ_apply', ← cpt_nxt _ zero_mem01, ih]
  rw [← this j, hj]; simp [cpt]

lemma vert_eq_of_pt {q r : Q} (h : pt G q (0, 0) = pt G r (0, 0)) : (comb G).vert q = (comb G).vert r := by
  rw [pt_eq_iff zero_mem_sq zero_mem_sq, nf_zero, nf_zero] at h
  have := congrArg (fun z : Q × Plane => (comb G).vert z.1) h
  simpa using this

lemma cpt_iter_zero (q : Q) (k : ℕ) : cpt G ((nxt G)^[k] (q, 0)) 0 0 = pt G q (0, 0) := by
  induction k with
  | zero => simp [cpt]
  | succ k ih => rw [iterate_succ_apply', ← cpt_nxt _ zero_mem01, ih]

/-- Distance from the nearest vertex. -/
def radS : Space G → ℝ := lift (fun _ => rad) ⟨fun _ _ _ => by simp [rad], fun _ _ _ => by simp [rad]⟩

lemma radS_pt (q : Q) {p : Plane} (hp : p ∈ unitSq) : radS (pt G q p) = rad p := lift_pt _ q hp

lemma continuous_radS : Continuous (radS (G := G)) := continuous_lift _ fun _ => continuous_rad.continuousOn

/-- The nearest vertex. -/
def nearV (G : Fried.Gluing A B Q) (q : Q) (p : Plane) : Space G := cpt G (q, nearI p) 0 0

lemma compat_nearV : Compat G (nearV G) := by
  constructor
  · intro q y _
    unfold nearV
    by_cases h : 2 * y < 1
    · simp only [nearI, show ¬ 2 * (1:ℝ) < 1 by norm_num, show 2 * (0:ℝ) < 1 by norm_num, h,
        ite_true, ite_false]
      rw [cpt_nxt (G.right q, 0) zero_mem01]; simp
    · simp only [nearI, show ¬ 2 * (1:ℝ) < 1 by norm_num, show 2 * (0:ℝ) < 1 by norm_num, h,
        ite_true, ite_false]
      rw [cpt_nxt _ zero_mem01]; simp
  · intro q x _
    unfold nearV
    by_cases h : 2 * x < 1
    · simp only [nearI, show ¬ 2 * (1:ℝ) < 1 by norm_num, show 2 * (0:ℝ) < 1 by norm_num, h,
        ite_true, ite_false]
      rw [cpt_nxt _ zero_mem01]; simp
    · simp only [nearI, show ¬ 2 * (1:ℝ) < 1 by norm_num, show 2 * (0:ℝ) < 1 by norm_num, h,
        ite_true, ite_false]
      rw [cpt_nxt (G.up q, 1) zero_mem01]; simp

def nearS : Space G → Space G := lift (nearV G) compat_nearV

lemma nearS_pt (q : Q) {p : Plane} (hp : p ∈ unitSq) : nearS (pt G q p) = nearV G q p := lift_pt _ q hp

/-- The open star of the vertex at `q`. -/
def star (G : Fried.Gluing A B Q) (q : Q) : Set (Space G) := {x | radS x < 1 ∧ nearS x = pt G q (0, 0)}

lemma radS_cpt (c : Q × Fin 4) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    radS (cpt G c a b) = max a b := by
  rw [cpt, radS_pt _ (loc_mem _ ha hb), rad_loc _ ha.2 hb.2]

lemma nearS_cpt (c : Q × Fin 4) {a b : ℝ} (ha : a ∈ Ico (0 : ℝ) 1) (hb : b ∈ Ico (0 : ℝ) 1) :
    nearS (cpt G c a b) = cpt G c 0 0 := by
  rw [cpt, nearS_pt _ (loc_mem _ (Ico_subset_Icc_self ha) (Ico_subset_Icc_self hb)), nearV,
    nearI_loc _ ha.2 hb.2]

lemma unloc_lt {p : Plane} (hr : rad p < 1) : (unloc (nearI p) p).1 < 1 ∧ (unloc (nearI p) p).2 < 1 := by
  obtain ⟨h1, h2⟩ := (rad_lt_iff p).1 hr
  unfold nearI; split_ifs with a b b <;> simp only [unloc] <;> constructor
  all_goals first | linarith | (have := lt_of_le_of_ne (not_lt.1 a) (fun e => h1 (by linarith)); linarith) | (have := lt_of_le_of_ne (not_lt.1 b) (fun e => h2 (by linarith)); linarith)

lemma exists_cpt (r : Q) {p : Plane} (hp : p ∈ unitSq) (hr : rad p < 1) :
    ∃ a ∈ Ico (0 : ℝ) 1, ∃ b ∈ Ico (0 : ℝ) 1, cpt G (r, nearI p) a b = pt G r p :=
  ⟨_, ⟨(unloc_nonneg hp).1, (unloc_lt hr).1⟩, _, ⟨(unloc_nonneg hp).2, (unloc_lt hr).2⟩, by
    rw [cpt, loc_unloc]⟩

/-- The open quadrant of corner `i`. -/
def quad (i : Fin 4) : Set Plane := {p | (unloc i p).1 < 1 ∧ (unloc i p).2 < 1}

lemma continuous_unloc (i : Fin 4) : Continuous (unloc i) := by
  rcases fin4 i with rfl | rfl | rfl | rfl
  · exact (show Continuous fun p : Plane => (2 * p.1, 2 * p.2) by fun_prop)
  · exact (show Continuous fun p : Plane => (2 * p.2, 2 - 2 * p.1) by fun_prop)
  · exact (show Continuous fun p : Plane => (2 - 2 * p.1, 2 - 2 * p.2) by fun_prop)
  · exact (show Continuous fun p : Plane => (2 - 2 * p.2, 2 * p.1) by fun_prop)

lemma isOpen_quad (i : Fin 4) : IsOpen (quad i) :=
  (isOpen_lt (continuous_unloc i).fst continuous_const).inter
    (isOpen_lt (continuous_unloc i).snd continuous_const)

lemma mem_quad (i : Fin 4) {p : Plane} (hp : p ∈ unitSq) : p ∈ quad i ↔ rad p < 1 ∧ nearI p = i := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨⟨_, _⟩, _, _⟩ := mem_unitSq.1 hp
    have : (unloc i p).1 ≤ 1 ∧ (unloc i p).2 ≤ 1 := ⟨h1.le, h2.le⟩
    rw [← loc_unloc i p, rad_loc i this.1 this.2, nearI_loc i h1 h2]
    exact ⟨max_lt h1 h2, rfl⟩
  · rintro ⟨h, rfl⟩; exact unloc_lt h

lemma isOpen_star (q : Q) : IsOpen (star G q) := by
  refine isOpen_iff.2 fun r => ⟨⋃ i ∈ {i | cpt G (r, i) 0 0 = pt G q (0, 0)}, quad i,
    isOpen_biUnion fun i _ => isOpen_quad i, fun p hp => ?_⟩
  simp only [star, mem_setOf_eq, radS_pt r hp, nearS_pt r hp, nearV, mem_iUnion, mem_quad _ hp, exists_prop]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨_, h2, h1, rfl⟩
  · rintro ⟨i, h2, h1, rfl⟩; exact ⟨h1, h2⟩

end Space

end
end Fried.Surface
