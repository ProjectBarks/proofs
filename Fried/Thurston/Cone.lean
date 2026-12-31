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

public import Fried.Thurston.Sector

/-! The flat cone around a vertex, in polar coordinates. -/

@[expose] public section


namespace Fried.Thurston

open Set Filter Topology Real Function
open Fried.Surface (Space Param loc unloc nxt fin4 loc0 loc1 loc2 loc3 nxt0 nxt1 nxt2 nxt3
  row_left col_down row_right col_up nsec nsec_pos nxt_iter_add nearI loc_mem loc_unloc
  continuous_loc reach)

noncomputable section

variable {A B Q : Type} {G : Gluing A B Q}

namespace Geom
variable (Γ : Geom G)

/-- The sector at a corner. -/
def sec : Q × Fin 4 → Sec
  | (q, 0) => ⟨(1 / 2 : ℝ) • Γ.ex q, (1 / 2 : ℝ) • Γ.ey q, by
      have := Γ.pos q; simp [crs] at *; nlinarith⟩
  | (q, 1) => ⟨(1 / 2 : ℝ) • Γ.ey q, (-1 / 2 : ℝ) • Γ.ex q, by
      have := Γ.pos q; simp [crs] at *; nlinarith⟩
  | (q, 2) => ⟨(-1 / 2 : ℝ) • Γ.ex q, (-1 / 2 : ℝ) • Γ.ey q, by
      have := Γ.pos q; simp [crs] at *; nlinarith⟩
  | (q, 3) => ⟨(-1 / 2 : ℝ) • Γ.ey q, (1 / 2 : ℝ) • Γ.ex q, by
      have := Γ.pos q; simp [crs] at *; nlinarith⟩

theorem sec_nxt (c : Q × Fin 4) : (Γ.sec (nxt G c)).u = (Γ.sec c).v := by
  obtain ⟨q, i⟩ := c
  rcases fin4 i with rfl | rfl | rfl | rfl
  · show (1 / 2 : ℝ) • Γ.ey _ = (1 / 2 : ℝ) • Γ.ey q
    rw [← Γ.ey_right (G.right.symm q), Equiv.apply_symm_apply]
  · show (-1 / 2 : ℝ) • Γ.ex _ = (-1 / 2 : ℝ) • Γ.ex q
    rw [← Γ.ex_up (G.up.symm q), Equiv.apply_symm_apply]
  · show (-1 / 2 : ℝ) • Γ.ey _ = (-1 / 2 : ℝ) • Γ.ey q
    rw [Γ.ey_right]
  · show (1 / 2 : ℝ) • Γ.ex _ = (1 / 2 : ℝ) • Γ.ex q
    rw [Γ.ex_up]

theorem co_loc (c : Q × Fin 4) (a b : ℝ) :
    Γ.co c.1 (loc c.2 a b) = comb2 (Γ.sec c).u (Γ.sec c).v (a, b) + Γ.co c.1 (loc c.2 0 0) := by
  obtain ⟨q, i⟩ := c
  rcases fin4 i with rfl | rfl | rfl | rfl <;>
    ext <;> simp [sec, co, comb2] <;> ring

/-- A radius inside which every sector stays in its quarter cell. -/
theorem exists_rad : ∃ r : ℝ, 0 < r ∧ ∀ (c : Q × Fin 4) (p : ℝ × ℝ),
    ‖cplx (comb2 (Γ.sec c).u (Γ.sec c).v p)‖ ≤ r → p.1 < 1 ∧ p.2 < 1 := by
  have := G.finite
  have h : ∀ c : Q × Fin 4, ∀ᶠ w in 𝓝 (0 : ℂ),
      (crd (Γ.sec c).u (Γ.sec c).v (ofC w)).1 < 1 ∧ (crd (Γ.sec c).u (Γ.sec c).v (ofC w)).2 < 1 := by
    intro c
    have hc : Continuous fun w => crd (Γ.sec c).u (Γ.sec c).v (ofC w) :=
      (continuous_crd _ _).comp continuous_ofC
    have h0 : crd (Γ.sec c).u (Γ.sec c).v (ofC 0) = 0 := by simp [crd, crs]
    have := hc.tendsto 0
    rw [h0] at this
    exact this.eventually ((isOpen_Iio.prod isOpen_Iio).mem_nhds
      (show (0 : Plane) ∈ Iio (1 : ℝ) ×ˢ Iio (1 : ℝ) by simp))
  obtain ⟨ε, hε, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (eventually_all.2 h)
  refine ⟨ε, hε, fun c p hp => ?_⟩
  have := hb (mem_closedBall_zero_iff.2 hp) c
  rwa [ofC_cplx, crd_comb (Γ.sec c).pos.ne'] at this

def rad : ℝ := Γ.exists_rad.choose
theorem rad_pos : 0 < Γ.rad := Γ.exists_rad.choose_spec.1
theorem rad_spec (c : Q × Fin 4) (p : ℝ × ℝ)
    (hp : ‖cplx (comb2 (Γ.sec c).u (Γ.sec c).v p)‖ ≤ Γ.rad) : p.1 < 1 ∧ p.2 < 1 :=
  Γ.exists_rad.choose_spec.2 c p hp

/-! ### The cycle of sectors -/

variable (q : Q)

def cor (G : Gluing A B Q) (q : Q) (k : ℕ) : Q × Fin 4 := (nxt G)^[k] (q, 0)

def sk (k : ℕ) : Sec := Γ.sec (cor G q k)

theorem cor_succ (k : ℕ) : cor G q (k + 1) = nxt G (cor G q k) := iterate_succ_apply' _ _ _
theorem cor_add (k : ℕ) : cor G q (k + nsec G q) = cor G q k := nxt_iter_add G q k

/-- Cumulative angle. -/
def Θ : ℕ → ℝ
  | 0 => 0
  | k + 1 => Θ k + (Γ.sk q k).α

theorem Θ_succ (k : ℕ) : Γ.Θ q (k + 1) = Γ.Θ q k + (Γ.sk q k).α := rfl

theorem Θ_mono : StrictMono (Γ.Θ q) :=
  strictMono_nat_of_lt_succ fun k => by rw [Θ_succ]; linarith [(Γ.sk q k).α_pos]

theorem Θ_nonneg (k : ℕ) : 0 ≤ Γ.Θ q k := (Γ.Θ_mono q).monotone (Nat.zero_le k)

def T : ℝ := Γ.Θ q (nsec G q)

theorem T_pos : 0 < Γ.T q := Γ.Θ_mono q (nsec_pos G q)

theorem Θ_add (k : ℕ) : Γ.Θ q (k + nsec G q) = Γ.Θ q k + Γ.T q := by
  induction k with
  | zero => simp [T, Θ]
  | succ k ih =>
    rw [Nat.succ_add, Θ_succ, Θ_succ, ih, sk, cor_add, sk]; ring

theorem angle_Θ (k : ℕ) :
    (((Γ.sk q 0).t0 + Γ.Θ q k : ℝ) : Real.Angle) = ((Γ.sk q k).t0 : Real.Angle) := by
  induction k with
  | zero => simp [Θ]
  | succ k ih =>
    rw [Θ_succ, ← add_assoc, Real.Angle.coe_add, ih]
    have e : (Γ.sk q (k + 1)).u = (Γ.sk q k).v := by rw [sk, cor_succ, sec_nxt]; rfl
    rw [Sec.α, Complex.arg_div_coe_angle (Γ.sk q k).v_ne (Γ.sk q k).u_ne, Sec.t0, Sec.t0, e]
    abel

theorem dir_Θ (k : ℕ) (s : ℝ) : dir ((Γ.sk q 0).t0 + (Γ.Θ q k + s)) = dir ((Γ.sk q k).t0 + s) := by
  obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Γ.angle_Θ q k)
  rw [show (Γ.sk q 0).t0 + (Γ.Θ q k + s) = (Γ.sk q k).t0 + s + m * (2 * π) by linarith, dir_add]

theorem exists_turns : ∃ M : ℕ, 0 < M ∧ Γ.T q = M * (2 * π) := by
  have key := Γ.angle_Θ q (0 + nsec G q)
  rw [show Γ.sk q (0 + nsec G q) = Γ.sk q 0 by rw [sk, cor_add]; rfl, zero_add] at key
  obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 key
  have hT : Γ.T q = 2 * π * m := by unfold T; linarith
  have hm0 : (0 : ℝ) < m := pos_of_mul_pos_right (hT ▸ Γ.T_pos q) (by positivity)
  have hm1 : 0 < m := by exact_mod_cast hm0
  lift m to ℕ using hm1.le
  exact ⟨m, by exact_mod_cast hm1, by rw [hT]; push_cast; ring⟩

def turns : ℕ := (Γ.exists_turns q).choose
theorem turns_pos : 0 < Γ.turns q := (Γ.exists_turns q).choose_spec.1
theorem T_eq : Γ.T q = Γ.turns q * (2 * π) := (Γ.exists_turns q).choose_spec.2

/-! ### Points in polar coordinates -/

/-- The point at relative radius `ρ` and relative angle `s` in sector `k`. -/
def spt (k : ℕ) (ρ s : ℝ) : Space G :=
  Space.cpt G (cor G q k) ((Γ.sk q k).ab (Γ.rad * ρ) s).1 ((Γ.sk q k).ab (Γ.rad * ρ) s).2

variable {q}

theorem ab_mem {k : ℕ} {ρ s : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc 0 (Γ.sk q k).α) :
    ((Γ.sk q k).ab (Γ.rad * ρ) s).1 ∈ Ico (0 : ℝ) 1 ∧
      ((Γ.sk q k).ab (Γ.rad * ρ) s).2 ∈ Ico (0 : ℝ) 1 := by
  have h0 : 0 ≤ Γ.rad * ρ := mul_nonneg Γ.rad_pos.le hρ.1
  have a := Sec.ab_nonneg h0 hs
  have b := Γ.rad_spec (cor G q k) ((Γ.sk q k).ab (Γ.rad * ρ) s) (by
    rw [show Γ.sec (cor G q k) = Γ.sk q k from rfl, Sec.norm_ab h0]
    exact mul_le_of_le_one_right Γ.rad_pos.le hρ.2)
  exact ⟨⟨a.1, b.1⟩, ⟨a.2, b.2⟩⟩

theorem spt_glue {k : ℕ} {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    Γ.spt q k ρ (Γ.sk q k).α = Γ.spt q (k + 1) ρ 0 := by
  have h := (Γ.ab_mem (k := k) hρ ⟨(Γ.sk q k).α_pos.le, le_rfl⟩).2
  rw [Sec.ab_α] at h
  have e : (Γ.sk q (k + 1)).lu = (Γ.sk q k).lv := by rw [Sec.lu, sk, cor_succ, sec_nxt]; rfl
  rw [spt, spt, Sec.ab_α, Sec.ab_zero, e, cor_succ]
  exact Space.cpt_nxt _ (Ico_subset_Icc_self h)

theorem spt_add (k : ℕ) (ρ s : ℝ) : Γ.spt q (k + nsec G q) ρ s = Γ.spt q k ρ s := by
  rw [spt, spt, sk, cor_add]; rfl

theorem spt_zero (k : ℕ) (s : ℝ) : Γ.spt q k 0 s = Space.pt G q (0, 0) := by
  rw [spt, mul_zero, Sec.ab_r0]; exact Space.cpt_iter_zero q k

/-- `(k, s)` represents the angle `φ`. -/
def Rep (q : Q) (φ : ℝ) (k : ℕ) (s : ℝ) : Prop :=
  k < nsec G q ∧ s ∈ Ico 0 (Γ.sk q k).α ∧ ∃ m : ℤ, φ = Γ.Θ q k + s + m * Γ.T q

theorem exists_idx {φ : ℝ} (hφ : φ ∈ Ico 0 (Γ.T q)) :
    ∃ k < nsec G q, φ - Γ.Θ q k ∈ Ico 0 (Γ.sk q k).α := by
  have : ∀ n, φ ∈ Ico 0 (Γ.Θ q n) → ∃ k < n, φ - Γ.Θ q k ∈ Ico 0 (Γ.sk q k).α := by
    intro n
    induction n with
    | zero => intro h; exact absurd h.2 (not_lt.2 h.1)
    | succ n ih =>
      intro h
      rcases lt_or_ge φ (Γ.Θ q n) with h' | h'
      · obtain ⟨k, hk, h⟩ := ih ⟨h.1, h'⟩; exact ⟨k, by omega, h⟩
      · rw [mem_Ico, Θ_succ] at h
        exact ⟨n, by omega, by linarith, by linarith [h.2]⟩
  exact this _ hφ

theorem exists_rep (φ : ℝ) : ∃ ks : ℕ × ℝ, Γ.Rep q φ ks.1 ks.2 := by
  obtain ⟨k, hk, hs⟩ := Γ.exists_idx (toIcoMod_mem_Ico' (Γ.T_pos q) φ)
  refine ⟨(k, _), hk, hs, toIcoDiv (Γ.T_pos q) 0 φ, ?_⟩
  have := toIcoMod_add_toIcoDiv_zsmul (Γ.T_pos q) 0 φ
  rw [zsmul_eq_mul] at this
  simp only; linarith

theorem Rep.mem {φ s : ℝ} {k : ℕ} (h : Γ.Rep q φ k s) : Γ.Θ q k + s ∈ Ico 0 (Γ.T q) := by
  refine ⟨add_nonneg (Γ.Θ_nonneg q k) h.2.1.1, ?_⟩
  have : Γ.Θ q (k + 1) ≤ Γ.T q := (Γ.Θ_mono q).monotone h.1
  rw [Θ_succ] at this; linarith [h.2.1.2]

theorem Rep.unique {φ s s' : ℝ} {k k' : ℕ} (h : Γ.Rep q φ k s) (h' : Γ.Rep q φ k' s') :
    k = k' ∧ s = s' := by
  have red : ∀ {k s}, Γ.Rep q φ k s → toIcoMod (Γ.T_pos q) 0 φ = Γ.Θ q k + s := by
    intro k s h
    refine (toIcoMod_eq_iff _).2 ⟨by simpa using h.mem, ?_⟩
    obtain ⟨m, hm⟩ := h.2.2
    exact ⟨m, by rw [zsmul_eq_mul, hm]⟩
  have e := (red h).symm.trans (red h')
  obtain rfl : k = k' := by
    have aux : ∀ {k k' s s'}, Γ.Rep q φ k s → Γ.Rep q φ k' s' →
        Γ.Θ q k + s = Γ.Θ q k' + s' → ¬ k < k' := by
      intro k k' s s' h h' e hlt
      have : Γ.Θ q (k + 1) ≤ Γ.Θ q k' := (Γ.Θ_mono q).monotone hlt
      rw [Θ_succ] at this; linarith [h.2.1.2, h'.2.1.1]
    rcases lt_trichotomy k k' with l | l | l
    exacts [absurd l (aux h h' e), l, absurd l (aux h' h e.symm)]
  exact ⟨rfl, by linarith⟩

/-- The development in polar coordinates. -/
def D (q : Q) (p : ℝ × ℝ) : Space G :=
  Γ.spt q (Γ.exists_rep (q := q) p.2).choose.1 p.1 (Γ.exists_rep (q := q) p.2).choose.2

theorem D_rep {φ s : ℝ} {k : ℕ} (h : Γ.Rep q φ k s) (ρ : ℝ) : Γ.D q (ρ, φ) = Γ.spt q k ρ s := by
  obtain ⟨e1, e2⟩ := Rep.unique Γ (Γ.exists_rep (q := q) φ).choose_spec h
  rw [D, e1, e2]

theorem D_per (ρ φ : ℝ) (m : ℤ) : Γ.D q (ρ, φ + m * Γ.T q) = Γ.D q (ρ, φ) := by
  obtain ⟨⟨k, s⟩, h⟩ := Γ.exists_rep (q := q) φ
  obtain ⟨n, hn⟩ := h.2.2
  rw [Γ.D_rep h, Γ.D_rep (k := k) (s := s) ⟨h.1, h.2.1, n + m, by rw [hn]; push_cast; ring⟩]

theorem rep_add {φ s : ℝ} {k : ℕ} (hs : s ∈ Ico 0 (Γ.sk q k).α)
    (m : ℤ) (hφ : φ = Γ.Θ q k + s + m * Γ.T q) :
    ∃ k', Γ.Rep q φ k' s ∧ ∀ ρ, Γ.spt q k' ρ s = Γ.spt q k ρ s := by
  induction k using Nat.strong_induction_on generalizing m with
  | _ k ih =>
  rcases lt_or_ge k (nsec G q) with h | h
  · exact ⟨k, ⟨h, hs, m, hφ⟩, fun _ => rfl⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [sk, cor_add] at hs
  obtain ⟨k', hr, e⟩ := ih j (by have := nsec_pos G q; omega) hs (m + 1)
    (by rw [hφ, Θ_add]; push_cast; ring)
  exact ⟨k', hr, fun ρ => (e ρ).trans (Γ.spt_add j ρ s).symm⟩

theorem D_sec {k : ℕ} {ρ s : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Icc 0 (Γ.sk q k).α) (m : ℤ) :
    Γ.D q (ρ, Γ.Θ q k + s + m * Γ.T q) = Γ.spt q k ρ s := by
  rcases hs.2.eq_or_lt with rfl | h
  · obtain ⟨k', hr, e⟩ := Γ.rep_add (k := k + 1) (s := 0) ⟨le_rfl, (Γ.sk q _).α_pos⟩ m
      (φ := Γ.Θ q k + (Γ.sk q k).α + m * Γ.T q) (by rw [Θ_succ]; ring)
    rw [Γ.D_rep hr, e, Γ.spt_glue hρ]
  · obtain ⟨k', hr, e⟩ := Γ.rep_add ⟨hs.1, h⟩ m rfl
    rw [Γ.D_rep hr, e]

theorem continuous_spt (k : ℕ) : Continuous fun p : ℝ × ℝ => Γ.spt q k p.1 p.2 :=
  (Space.continuous_pt _).comp ((continuous_loc _).comp
    ((Γ.sk q k).continuous_ab.comp (f := fun p : ℝ × ℝ => (Γ.rad * p.1, p.2)) (by fun_prop)))

/-- Continuity of the development over `n` consecutive sectors. -/
theorem continuousOn_D (a n : ℕ) (m : ℤ) :
    ContinuousOn (Γ.D q) (Icc 0 1 ×ˢ Icc (Γ.Θ q a + m * Γ.T q) (Γ.Θ q (a + n) + m * Γ.T q)) := by
  let slab : ℕ → Set (ℝ × ℝ) := fun k =>
    Icc 0 1 ×ˢ Icc (Γ.Θ q k + m * Γ.T q) (Γ.Θ q (k + 1) + m * Γ.T q)
  have hc : ∀ k, ContinuousOn (Γ.D q) (slab k) := by
    intro k
    refine ((Γ.continuous_spt (q := q) k).comp (f := fun p : ℝ × ℝ =>
      (p.1, p.2 - (Γ.Θ q k + m * Γ.T q))) (by fun_prop)).continuousOn.congr ?_
    rintro ⟨ρ, φ⟩ ⟨hρ, h1, h2⟩
    rw [Θ_succ] at h2
    have := Γ.D_sec hρ (s := φ - (Γ.Θ q k + m * Γ.T q)) ⟨by simp at h1; linarith,
      by simp at h2; linarith⟩ m
    rw [show Γ.Θ q k + (φ - (Γ.Θ q k + m * Γ.T q)) + m * Γ.T q = φ by ring] at this
    exact this
  induction n with
  | zero =>
    refine (hc a).mono (prod_mono subset_rfl (Icc_subset_Icc_right ?_))
    have := (Γ.Θ_mono q).monotone (show a + 0 ≤ a + 1 by omega); linarith
  | succ n ih =>
    have h1 := (Γ.Θ_mono q).monotone (show a ≤ a + n by omega)
    have h2 := (Γ.Θ_mono q).monotone (show a + n ≤ a + n + 1 by omega)
    rw [← add_assoc, ← Icc_union_Icc_eq_Icc (a := Γ.Θ q a + m * Γ.T q) (b := Γ.Θ q (a + n) + m * Γ.T q) (by linarith)
      (by linarith), prod_union]
    exact ih.union_of_isClosed (hc _)
      (isClosed_Icc.prod isClosed_Icc) (isClosed_Icc.prod isClosed_Icc)


theorem spt_ne_center {k : ℕ} {ρ s : ℝ} (hρ : ρ ∈ Ioc (0 : ℝ) 1) (hs : s ∈ Ico 0 (Γ.sk q k).α) :
    Γ.spt q k ρ s ≠ Space.pt G q (0, 0) := by
  intro h
  obtain ⟨ha, hb⟩ := Γ.ab_mem (Ioc_subset_Icc_self hρ) (Ico_subset_Icc_self hs)
  have hpos := Sec.ab_fst_pos (mul_pos Γ.rad_pos hρ.1) hs
  have := congrArg Space.radS h
  rw [spt, Space.radS_cpt _ (Ico_subset_Icc_self ha) (Ico_subset_Icc_self hb),
    Space.radS_pt _ Space.zero_mem_sq] at this
  simp [Fried.Surface.rad] at this
  linarith [le_max_left ((Γ.sk q k).ab (Γ.rad * ρ) s).1 ((Γ.sk q k).ab (Γ.rad * ρ) s).2]

theorem spt_inj {k k' : ℕ} {ρ ρ' s s' : ℝ} (hk : k < nsec G q) (hk' : k' < nsec G q)
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hρ' : ρ' ∈ Icc (0 : ℝ) 1) (hs : s ∈ Ico 0 (Γ.sk q k).α)
    (hs' : s' ∈ Ico 0 (Γ.sk q k').α) (h : Γ.spt q k ρ s = Γ.spt q k' ρ' s') :
    k = k' ∧ ρ = ρ' ∧ s = s' := by
  rcases hρ'.1.eq_or_lt with rfl | h0
  · rw [spt_zero] at h; exact absurd h (Γ.spt_ne_center ⟨hρ.1, hρ.2.le⟩ hs)
  obtain ⟨ha, hb⟩ := Γ.ab_mem (Ioo_subset_Icc_self hρ) (Ico_subset_Icc_self hs)
  obtain ⟨ha', hb'⟩ := Γ.ab_mem hρ' (Ico_subset_Icc_self hs')
  obtain ⟨e, e1, e2⟩ := Space.cpt_inj ⟨Sec.ab_fst_pos (mul_pos Γ.rad_pos hρ.1) hs, ha.2⟩ hb
    ⟨Sec.ab_fst_pos (mul_pos Γ.rad_pos h0) hs', ha'.2⟩ hb' h
  obtain rfl := iterate_injOn_Iio_minimalPeriod hk hk' e
  obtain ⟨e3, e4⟩ := Sec.ab_inj (mul_pos Γ.rad_pos hρ.1) (mul_pos Γ.rad_pos h0).le
    (Ico_subset_Icc_self hs) (Ico_subset_Icc_self hs') (Prod.ext e1 e2)
  exact ⟨rfl, mul_left_cancel₀ Γ.rad_pos.ne' e3, e4⟩

/-- Flat distance from corner `c`. -/
def dist (c : Q × Fin 4) (p : Plane) : ℝ := ‖cplx (Γ.co c.1 p - Γ.co c.1 (loc c.2 0 0))‖

theorem dist_loc (c : Q × Fin 4) (a b : ℝ) :
    Γ.dist c (loc c.2 a b) = ‖cplx (comb2 (Γ.sec c).u (Γ.sec c).v (a, b))‖ := by
  rw [dist, Γ.co_loc, add_sub_cancel_right]

theorem continuous_dist (c : Q × Fin 4) : Continuous (Γ.dist c) :=
  (continuous_cplx.comp ((Γ.continuous_co _).sub continuous_const)).norm

/-- The open disc around the vertex. -/
def disc (q : Q) : Set (Space G) :=
  {x | ∃ k < nsec G q, ∃ ρ ∈ Ico (0 : ℝ) 1, ∃ s ∈ Ico 0 (Γ.sk q k).α, Γ.spt q k ρ s = x}

theorem cpt_mem_disc {k : ℕ} (hk : k < nsec G q) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : ‖cplx (comb2 (Γ.sk q k).u (Γ.sk q k).v (a, b))‖ < Γ.rad) :
    Space.cpt G (cor G q k) a b ∈ Γ.disc q := by
  obtain ⟨s, hs, e⟩ := Sec.exists_ab (σ := Γ.sk q k) ha hb
  set d := ‖cplx (comb2 (Γ.sk q k).u (Γ.sk q k).v (a, b))‖
  have hρ : d / Γ.rad ∈ Ico (0 : ℝ) 1 :=
    ⟨div_nonneg (norm_nonneg _) Γ.rad_pos.le, (div_lt_one Γ.rad_pos).2 hd⟩
  have e' : Γ.spt q k (d / Γ.rad) s = Space.cpt G (cor G q k) a b := by
    rw [spt, mul_div_cancel₀ _ Γ.rad_pos.ne', e]
  rw [← e']
  rcases hs.2.eq_or_lt with rfl | h
  · obtain ⟨k', hr, e2⟩ := Γ.rep_add (k := k + 1) (s := 0) ⟨le_rfl, (Γ.sk q _).α_pos⟩ 0 rfl
    exact ⟨k', hr.1, _, hρ, 0, hr.2.1, by rw [e2, Γ.spt_glue (Ico_subset_Icc_self hρ)]⟩
  · exact ⟨k, hk, _, hρ, s, ⟨hs.1, h⟩, rfl⟩

theorem disc_of_mem {c : Q × Fin 4} (hc : Space.cpt G c 0 0 = Space.pt G q (0, 0)) {p : Plane}
    (hp : p ∈ unitSq) (hd : Γ.dist c p < Γ.rad) : Space.pt G c.1 p ∈ Γ.disc q := by
  rw [Space.cpt_zero] at hc
  obtain ⟨k, hk, e⟩ := reach G (Space.vert_eq_of_pt hc.symm)
  change cor G q k = c at e
  subst e
  rw [← loc_unloc (cor G q k).2 p] at hd ⊢
  rw [dist_loc] at hd
  have hnn : 0 ≤ (unloc (cor G q k).2 p).1 ∧ 0 ≤ (unloc (cor G q k).2 p).2 := by
    obtain ⟨⟨_, _⟩, _, _⟩ := hp
    rcases fin4 (cor G q k).2 with e | e | e | e <;> rw [e] <;> simp only [unloc] <;>
      constructor <;> linarith
  exact Γ.cpt_mem_disc hk hnn.1 hnn.2 hd

theorem dist_eq (r : Q) (i : Fin 4) (p : Plane) :
    Γ.dist (r, i) p = ‖cplx (comb2 (Γ.ex r) (Γ.ey r) (p - loc i 0 0))‖ := by
  rw [dist]; simp only [co, comb_sub]

/-- The truncated flat distance to the nearest vertex. -/
def tdist (r : Q) (p : Plane) : ℝ :=
  min Γ.rad (min (min (Γ.dist (r, 0) p) (Γ.dist (r, 1) p)) (min (Γ.dist (r, 2) p) (Γ.dist (r, 3) p)))

theorem continuous_tdist (r : Q) : Continuous (Γ.tdist r) :=
  continuous_const.min (((Γ.continuous_dist _).min (Γ.continuous_dist _)).min
    ((Γ.continuous_dist _).min (Γ.continuous_dist _)))

theorem quad_of_dist {r : Q} {i : Fin 4} {p : Plane} (h : Γ.dist (r, i) p ≤ Γ.rad) :
    p ∈ Space.quad i := by
  rw [← loc_unloc i p, show Γ.dist (r, i) _ = _ from Γ.dist_loc (r, i) _ _] at h
  exact Γ.rad_spec (r, i) _ h

theorem tdist_lt {r : Q} {p : Plane} {d : ℝ} (hd : d ≤ Γ.rad) :
    Γ.tdist r p < d ↔ ∃ i, Γ.dist (r, i) p < d := by
  simp only [tdist, min_lt_iff, not_lt.2 hd, false_or]
  constructor
  · rintro ((h | h) | h | h) <;> exact ⟨_, h⟩
  · rintro ⟨i, h⟩
    rcases fin4 i with rfl | rfl | rfl | rfl <;> simp [h]

theorem tdist_eq {r : Q} {i : Fin 4} {p : Plane} (hp : p ∈ unitSq) (h : Γ.dist (r, i) p ≤ Γ.rad) :
    Γ.tdist r p = Γ.dist (r, i) p := by
  have hi := ((Space.mem_quad i hp).1 (Γ.quad_of_dist h)).2
  have le : ∀ j, Γ.dist (r, i) p ≤ min Γ.rad (Γ.dist (r, j) p) := fun j => by
    refine le_min h ?_
    rcases le_total (Γ.dist (r, j) p) Γ.rad with h' | h'
    · rw [← ((Space.mem_quad j hp).1 (Γ.quad_of_dist h')).2, hi]
    · exact h.trans h'
  have l0 := le 0; have l1 := le 1; have l2 := le 2; have l3 := le 3
  simp only [le_min_iff] at l0 l1 l2 l3
  refine le_antisymm ?_ (by simp only [tdist, le_min_iff]; tauto)
  rcases fin4 i with rfl | rfl | rfl | rfl <;> simp [tdist]

theorem compat_tdist : Space.Compat G Γ.tdist := by
  have gen : ∀ {r r' : Q} {p p' : Plane}, p ∈ unitSq → p' ∈ unitSq →
      (∀ i, Γ.dist (r, i) p < Γ.rad → ∃ j, Γ.dist (r', j) p' = Γ.dist (r, i) p) →
      Γ.tdist r' p' ≤ Γ.tdist r p := by
    intro r r' p p' hp hp' H
    by_contra hc
    have hle : Γ.tdist r' p' ≤ Γ.rad := min_le_left _ _
    obtain ⟨i, hi⟩ := (Γ.tdist_lt hle).1 (not_le.1 hc)
    obtain ⟨j, hj⟩ := H i (hi.trans_le hle)
    have := (Γ.tdist_lt (r := r') (p := p') hle).2 ⟨j, hj ▸ hi⟩
    exact lt_irrefl _ this
  have one : ∀ {r : Q} {i : Fin 4} {p : Plane}, p ∈ unitSq → Γ.dist (r, i) p < Γ.rad →
      nearI p = i := fun hp h => ((Space.mem_quad _ hp).1 (Γ.quad_of_dist h.le)).2
  constructor
  · intro r y hy
    have m1 : ((1 : ℝ), y) ∈ unitSq := ⟨⟨zero_le_one, le_rfl⟩, hy⟩
    have m0 : ((0 : ℝ), y) ∈ unitSq := ⟨⟨le_rfl, zero_le_one⟩, hy⟩
    have e1 : Γ.dist (G.right r, 0) (0, y) = Γ.dist (r, 1) (1, y) := by
      simp [dist_eq, comb2, Γ.ey_right]
    have e2 : Γ.dist (G.right r, 3) (0, y) = Γ.dist (r, 2) (1, y) := by
      simp [dist_eq, comb2, Γ.ey_right]
    refine le_antisymm (gen m0 m1 fun i h => ?_) (gen m1 m0 fun i h => ?_)
    · have := one m0 h
      rcases fin4 i with rfl | rfl | rfl | rfl
      exacts [⟨1, e1.symm⟩, by simp [nearI] at this; split_ifs at this <;> simp at this,
        by simp [nearI] at this; split_ifs at this <;> simp at this, ⟨2, e2.symm⟩]
    · have := one m1 h
      rcases fin4 i with rfl | rfl | rfl | rfl
      exacts [by norm_num [nearI] at this; split_ifs at this <;> simp at this, ⟨0, e1⟩, ⟨3, e2⟩,
        by norm_num [nearI] at this; split_ifs at this <;> simp at this]
  · intro r x hx
    have m1 : (x, (1 : ℝ)) ∈ unitSq := ⟨hx, ⟨zero_le_one, le_rfl⟩⟩
    have m0 : (x, (0 : ℝ)) ∈ unitSq := ⟨hx, ⟨le_rfl, zero_le_one⟩⟩
    have e1 : Γ.dist (G.up r, 0) (x, 0) = Γ.dist (r, 3) (x, 1) := by
      simp [dist_eq, comb2, Γ.ex_up]
    have e2 : Γ.dist (G.up r, 1) (x, 0) = Γ.dist (r, 2) (x, 1) := by
      simp [dist_eq, comb2, Γ.ex_up]
    refine le_antisymm (gen m0 m1 fun i h => ?_) (gen m1 m0 fun i h => ?_)
    · have := one m0 h
      rcases fin4 i with rfl | rfl | rfl | rfl
      exacts [⟨3, e1.symm⟩, ⟨2, e2.symm⟩,
        by simp [nearI] at this; split_ifs at this <;> simp at this,
        by simp [nearI] at this; split_ifs at this <;> simp at this]
    · have := one m1 h
      rcases fin4 i with rfl | rfl | rfl | rfl
      exacts [by norm_num [nearI] at this; split_ifs at this <;> simp at this,
        by norm_num [nearI] at this; split_ifs at this <;> simp at this, ⟨1, e2⟩, ⟨0, e1⟩]

def tdistS : Space G → ℝ := Space.lift Γ.tdist Γ.compat_tdist

theorem tdistS_pt (r : Q) {p : Plane} (hp : p ∈ unitSq) :
    Γ.tdistS (Space.pt G r p) = Γ.tdist r p := Space.lift_pt _ r hp

theorem disc_eq : Γ.disc q = {x | Γ.tdistS x < Γ.rad ∧ Space.nearS x = Space.pt G q (0, 0)} := by
  ext x
  constructor
  · rintro ⟨k, -, ρ, hρ, s, hs, rfl⟩
    obtain ⟨ha, hb⟩ := Γ.ab_mem (Ico_subset_Icc_self hρ) (Ico_subset_Icc_self hs)
    refine ⟨?_, by rw [spt, Space.nearS_cpt _ ha hb]; exact Space.cpt_iter_zero q k⟩
    rw [spt, Space.cpt, tdistS_pt _ _ (loc_mem _ (Ico_subset_Icc_self ha) (Ico_subset_Icc_self hb)),
      Γ.tdist_lt le_rfl]
    refine ⟨(cor G q k).2, ?_⟩
    rw [Prod.mk.eta, dist_loc]
    show ‖cplx (comb2 (Γ.sk q k).u (Γ.sk q k).v ((Γ.sk q k).ab _ _))‖ < _
    rw [Sec.norm_ab (mul_nonneg Γ.rad_pos.le hρ.1)]
    exact mul_lt_of_lt_one_right Γ.rad_pos hρ.2
  · rintro ⟨h1, h2⟩
    induction x using Space.ind with | h r p hp => ?_
    rw [tdistS_pt _ _ hp, Γ.tdist_lt le_rfl] at h1
    obtain ⟨i, hi⟩ := h1
    rw [Space.nearS_pt r hp, Space.nearV, ((Space.mem_quad i hp).1 (Γ.quad_of_dist hi.le)).2] at h2
    exact Γ.disc_of_mem h2 hp hi

theorem isOpen_disc : IsOpen (Γ.disc q) := by
  rw [disc_eq]
  have hc : Continuous Γ.tdistS := Space.continuous_lift _ fun r => (Γ.continuous_tdist r).continuousOn
  have : {x | Γ.tdistS x < Γ.rad ∧ Space.nearS x = Space.pt G q (0, 0)} =
      {x | Γ.tdistS x < Γ.rad} ∩ Space.star G q := by
    ext x
    refine ⟨fun h => ⟨h.1, ?_, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
    induction x using Space.ind with | h r p hp => ?_
    have h1 := h.1
    rw [tdistS_pt _ _ hp, Γ.tdist_lt le_rfl] at h1
    obtain ⟨i, hi⟩ := h1
    rw [Space.radS_pt r hp]
    exact ((Space.mem_quad i hp).1 (Γ.quad_of_dist hi.le)).1
  rw [this]
  exact (isOpen_lt hc continuous_const).inter (Space.isOpen_star q)

end Geom
end
end Fried.Thurston
