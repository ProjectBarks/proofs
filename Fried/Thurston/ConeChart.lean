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

public import Fried.Thurston.Cone

/-! Every vertex is a cone point of the flat atlas. -/

@[expose] public section


namespace Fried.Thurston

open Set Filter Topology Real
open Fried.Surface (Space Param loc fin4 loc0 loc1 loc2 loc3 nsec nsec_pos)

noncomputable section

/-- The point of the disc whose `M`-th power has polar coordinates `p`. -/
def polM (M : ℕ) (p : ℝ × ℝ) : ℂ :=
  ((p.1 ^ ((M : ℝ)⁻¹) : ℝ) : ℂ) * Complex.exp ((p.2 / M : ℝ) * Complex.I)

theorem continuous_polM (M : ℕ) : Continuous (polM M) := by
  unfold polM
  have : Continuous fun p : ℝ × ℝ => p.1 ^ ((M : ℝ)⁻¹) :=
    (continuous_rpow_const (by positivity)).comp continuous_fst
  fun_prop

theorem norm_polM (M : ℕ) {p : ℝ × ℝ} (h : 0 ≤ p.1) : ‖polM M p‖ = p.1 ^ ((M : ℝ)⁻¹) := by
  rw [polM, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (rpow_nonneg h _)]

theorem norm_polM_pow {M : ℕ} (hM : 0 < M) {p : ℝ × ℝ} (h : 0 ≤ p.1) : ‖polM M p‖ ^ M = p.1 := by
  rw [norm_polM M h, rpow_inv_natCast_pow h hM.ne']

theorem polM_add {M : ℕ} (hM : 0 < M) (ρ t : ℝ) (m : ℤ) :
    polM M (ρ, t + m * (M * (2 * π))) = polM M (ρ, t) := by
  have : (M : ℝ) ≠ 0 := by positivity
  unfold polM; congr 1
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨m, ?_⟩
  have e : (t + m * (M * (2 * π))) / M = t / M + m * (2 * π) := by field_simp
  simp only [e]; push_cast; ring

theorem polM_inj {M : ℕ} (hM : 0 < M) {ρ t s : ℝ} (hρ : 0 < ρ)
    (h : polM M (ρ, t) = polM M (ρ, s)) : ∃ m : ℤ, t = s + m * (M * (2 * π)) := by
  have hM' : (M : ℝ) ≠ 0 := by positivity
  unfold polM at h
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1
    (mul_left_cancel₀ (by exact_mod_cast (rpow_pos_of_pos hρ _).ne') h)
  have hm' : t / M = s / M + m * (2 * π) := by
    have := congrArg Complex.im hm
    simpa using this
  refine ⟨m, ?_⟩
  field_simp at hm'
  linarith

theorem polM_exp {M : ℕ} (hM : 0 < M) (z : ℂ) :
    polM M (exp (M * z.re), M * z.im) = Complex.exp z := by
  have : (M : ℝ) ≠ 0 := by positivity
  rw [polM]
  simp only
  rw [show (M : ℝ) * z.im / M = z.im by field_simp, ← exp_mul,
    show (M : ℝ) * z.re * (M : ℝ)⁻¹ = z.re by field_simp]
  conv_rhs => rw [← Complex.re_add_im z, Complex.exp_add, ← Complex.ofReal_exp]

variable {A B Q : Type} {G : Gluing A B Q}

theorem loc_open (i : Fin 4) {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) :
    loc i a b ∈ openSq := by
  obtain ⟨_, _⟩ := ha; obtain ⟨_, _⟩ := hb
  rcases fin4 i with rfl | rfl | rfl | rfl <;>
    simp only [loc0, loc1, loc2, loc3] <;>
    exact ⟨⟨by dsimp; linarith, by dsimp; linarith⟩, by dsimp; linarith, by dsimp; linarith⟩

namespace Geom
variable (Γ : Geom G) (q : Q)

def K : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 (Γ.T q)

theorem continuousOn_K : ContinuousOn (Γ.D q) (Γ.K q) := by
  have := Γ.continuousOn_D (q := q) 0 (nsec G q) 0
  simpa [K, T, Θ] using this

/-- The angle of a point of the disc. -/
def ang (q : Q) (w : ℂ) : ℝ := Γ.turns q * Complex.arg w

/-- The map on the disc. -/
def g (w : ℂ) : Space G := Γ.D q (‖w‖ ^ Γ.turns q, Γ.ang q w)

theorem pol_g (w : ℂ) : polM (Γ.turns q) (‖w‖ ^ Γ.turns q, Γ.ang q w) = w := by
  have : (Γ.turns q : ℝ) ≠ 0 := by have := Γ.turns_pos q; positivity
  rw [polM]
  simp only [pow_rpow_inv_natCast (norm_nonneg w) (Γ.turns_pos q).ne']
  rw [ang, mul_div_cancel_left₀ _ this]
  exact Complex.norm_mul_exp_arg_mul_I w

variable {q}

theorem D_zero (φ : ℝ) : Γ.D q (0, φ) = Space.pt G q (0, 0) := Γ.spt_zero _ _

theorem pol_per (ρ φ : ℝ) (m : ℤ) :
    polM (Γ.turns q) (ρ, φ + m * Γ.T q) = polM (Γ.turns q) (ρ, φ) := by
  rw [T_eq, polM_add (Γ.turns_pos q)]

theorem g_pol {ρ : ℝ} (hρ : 0 ≤ ρ) (φ : ℝ) :
    Γ.g q (polM (Γ.turns q) (ρ, φ)) = Γ.D q (ρ, φ) := by
  have h := Γ.pol_g q (polM (Γ.turns q) (ρ, φ))
  rw [norm_polM_pow (Γ.turns_pos q) hρ] at h
  unfold g
  rw [norm_polM_pow (Γ.turns_pos q) hρ]
  rcases hρ.eq_or_lt with rfl | h0
  · rw [D_zero, D_zero]
  obtain ⟨m, hm⟩ := polM_inj (Γ.turns_pos q) h0 h
  rw [hm, ← T_eq, D_per]

theorem pow_le {w : ℂ} (hw : ‖w‖ ≤ 1) : ‖w‖ ^ Γ.turns q ∈ Icc (0 : ℝ) 1 :=
  ⟨by positivity, pow_le_one₀ (norm_nonneg _) hw⟩

/-- A representative in the fundamental rectangle. -/
theorem exists_K (w : ℂ) (hw : ‖w‖ ≤ 1) :
    ∃ p ∈ Γ.K q, polM (Γ.turns q) p = w ∧ Γ.D q p = Γ.g q w := by
  obtain ⟨⟨k, s⟩, h⟩ := Γ.exists_rep (q := q) (Γ.ang q w)
  obtain ⟨m, hm⟩ := h.2.2
  refine ⟨(‖w‖ ^ Γ.turns q, Γ.Θ q k + s), ⟨Γ.pow_le hw, Ico_subset_Icc_self h.mem⟩, ?_, ?_⟩
  · rw [← Γ.pol_per _ _ m, ← hm]; exact Γ.pol_g q w
  · rw [← Γ.D_per _ _ m, ← hm]; rfl

theorem continuousOn_g : ContinuousOn (Γ.g q) (Metric.closedBall 0 1) := by
  rw [continuousOn_iff_isClosed]
  intro C hC
  have hK : IsCompact (Γ.K q) := isCompact_Icc.prod isCompact_Icc
  refine ⟨polM (Γ.turns q) '' (Γ.K q ∩ Γ.D q ⁻¹' C), ?_, ?_⟩
  · exact ((hK.of_isClosed_subset
      ((Γ.continuousOn_K q).preimage_isClosed_of_isClosed hK.isClosed hC)
      inter_subset_left).image (continuous_polM _)).isClosed
  · ext w
    simp only [mem_inter_iff, mem_preimage, mem_image, mem_closedBall_zero_iff]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨p, hp, e1, e2⟩ := Γ.exists_K w h2
      exact ⟨⟨p, ⟨hp, by rw [e2]; exact h1⟩, e1⟩, h2⟩
    · rintro ⟨⟨⟨ρ, φ⟩, ⟨hp, hc⟩, rfl⟩, h2⟩
      exact ⟨by rwa [Γ.g_pol hp.1.1], h2⟩

theorem g_inj {u w : ℂ} (hu : ‖u‖ < 1) (hw : ‖w‖ ≤ 1) (h : Γ.g q w = Γ.g q u) : w = u := by
  have hM := (Γ.turns_pos q).ne'
  obtain ⟨⟨k, s⟩, r1⟩ := Γ.exists_rep (q := q) (Γ.ang q u)
  obtain ⟨⟨k', s'⟩, r2⟩ := Γ.exists_rep (q := q) (Γ.ang q w)
  unfold g at h
  rw [Γ.D_rep r1, Γ.D_rep r2] at h
  rcases (norm_nonneg u).eq_or_lt with h0 | h0
  · rw [← h0, zero_pow hM, spt_zero] at h
    rcases (norm_nonneg w).eq_or_lt with h0' | h0'
    · rw [norm_eq_zero.1 h0.symm, norm_eq_zero.1 h0'.symm]
    · exact absurd h (Γ.spt_ne_center ⟨pow_pos h0' _, (Γ.pow_le hw).2⟩ r2.2.1)
  obtain ⟨rfl, e, rfl⟩ := Γ.spt_inj r1.1 r2.1 ⟨pow_pos h0 _, pow_lt_one₀ h0.le hu hM⟩
    (Γ.pow_le hw) r1.2.1 r2.2.1 h.symm
  obtain ⟨m, hm⟩ := r1.2.2
  obtain ⟨m', hm'⟩ := r2.2.2
  rw [← Γ.pol_g q u, ← Γ.pol_g q w, hm, hm', e, Γ.pol_per, Γ.pol_per]

theorem image_g : Γ.g q '' Metric.ball 0 1 = Γ.disc q := by
  ext x
  simp only [mem_image, mem_ball_zero_iff]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨⟨k, s⟩, r⟩ := Γ.exists_rep (q := q) (Γ.ang q w)
    exact ⟨k, r.1, _, ⟨by positivity, pow_lt_one₀ (norm_nonneg _) hw (Γ.turns_pos q).ne'⟩, s,
      r.2.1, (Γ.D_rep r _).symm⟩
  · rintro ⟨k, hk, ρ, hρ, s, hs, rfl⟩
    refine ⟨polM (Γ.turns q) (ρ, Γ.Θ q k + s), ?_, ?_⟩
    · rw [norm_polM _ hρ.1]
      exact rpow_lt_one hρ.1 hρ.2 (by have := Γ.turns_pos q; positivity)
    rw [Γ.g_pol hρ.1]
    exact Γ.D_rep ⟨hk, hs, 0, by simp⟩ _

def param (q : Q) : Param ℂ (Space G) where
  g := Γ.g q
  U := Metric.ball 0 1
  K := Metric.closedBall 0 1
  isOpen := Metric.isOpen_ball
  isCompact := isCompact_closedBall _ _
  sub := Metric.ball_subset_closedBall
  cont := Γ.continuousOn_g
  inj _ hu _ hw h := Γ.g_inj (mem_ball_zero_iff.1 hu) (mem_closedBall_zero_iff.1 hw) h
  isOpen_image := by rw [image_g]; exact Γ.isOpen_disc

theorem g_exp (z : ℂ) :
    Γ.g q (Complex.exp z) = Γ.D q (exp (Γ.turns q * z.re), Γ.turns q * z.im) := by
  rw [← Γ.g_pol (exp_pos _).le, polM_exp (Γ.turns_pos q)]

/-! ### Reading the cone in the flat charts -/

/-- The flat vector at polar coordinates. -/
def vec (q : Q) (p : ℝ × ℝ) : Plane := (Γ.rad * p.1) • dir ((Γ.sk q 0).t0 + p.2)

theorem dir_per (φ : ℝ) (m : ℤ) : dir ((Γ.sk q 0).t0 + (φ + m * Γ.T q)) = dir ((Γ.sk q 0).t0 + φ) := by
  rw [show (Γ.sk q 0).t0 + (φ + m * Γ.T q) = (Γ.sk q 0).t0 + φ + ((m * Γ.turns q : ℤ) : ℝ) * (2 * π)
    by rw [T_eq]; push_cast; ring, dir_add]

theorem co_spt (k : ℕ) (ρ s : ℝ) (m : ℤ) :
    Γ.co (cor G q k).1 (loc (cor G q k).2 ((Γ.sk q k).ab (Γ.rad * ρ) s).1
      ((Γ.sk q k).ab (Γ.rad * ρ) s).2) =
      Γ.vec q (ρ, Γ.Θ q k + s + m * Γ.T q) + Γ.co (cor G q k).1 (loc (cor G q k).2 0 0) := by
  rw [Γ.co_loc, vec]
  simp only [dir_per, dir_Θ]
  rw [← Sec.comb_ab]; rfl

/-- Development in logarithmic coordinates. -/
def E (q : Q) (p : Plane) : Space G := Γ.D q (exp p.1, p.2)
def evec (q : Q) (p : Plane) : Plane := Γ.vec q (exp p.1, p.2)

theorem continuous_evec : Continuous (Γ.evec q) := by
  unfold evec vec dir; fun_prop

theorem continuousOn_E (a n : ℕ) (m : ℤ) :
    ContinuousOn (Γ.E q) (Iic 0 ×ˢ Icc (Γ.Θ q a + m * Γ.T q) (Γ.Θ q (a + n) + m * Γ.T q)) :=
  (Γ.continuousOn_D a n m).comp (f := fun p : Plane => (exp p.1, p.2)) (by fun_prop)
    fun _ hp => ⟨⟨(exp_pos _).le, exp_le_one_iff.2 hp.1⟩, hp.2⟩

variable {S : Surface} (R : Realization G S)

theorem E_not_vert {p : Plane} (hp : p.1 < 0) : bridge R (Γ.E q p) ∉ verts R := by
  obtain ⟨⟨k, s⟩, r⟩ := Γ.exists_rep (q := q) p.2
  have hρ : exp p.1 ∈ Ioo (0 : ℝ) 1 := ⟨exp_pos _, exp_lt_one_iff.2 hp⟩
  rw [E, Γ.D_rep r]
  rintro ⟨y, hy, e⟩
  rw [(bridge R).injective e] at hy
  obtain ⟨ha, hb⟩ := Γ.ab_mem (Ioo_subset_Icc_self hρ) (Ico_subset_Icc_self r.2.1)
  have hpos := Sec.ab_fst_pos (mul_pos Γ.rad_pos hρ.1) r.2.1
  obtain ⟨r, hr⟩ := hy
  have := congrArg Space.radS hr
  rw [spt, Space.radS_cpt _ (Ico_subset_Icc_self ha) (Ico_subset_Icc_self hb),
    Space.radS_pt _ Space.zero_mem_sq] at this
  simp [Fried.Surface.rad] at this
  linarith [le_max_left ((Γ.sk q k).ab (Γ.rad * exp p.1) s).1 ((Γ.sk q k).ab (Γ.rad * exp p.1) s).2]

/-- Inside a sector, a flat chart reads the cone up to translation. -/
theorem E_inner {k : ℕ} {m : ℤ} {p : Plane} (hp : p.1 < 0)
    (hs : p.2 - (Γ.Θ q k + m * Γ.T q) ∈ Ioo 0 (Γ.sk q k).α) {r : Q} {i : Fin 3}
    (hc : bridge R (Γ.E q p) ∈ (Γ.chart R r i).source) :
    ∀ᶠ p' in 𝓝 p, Γ.chart R r i (bridge R (Γ.E q p')) - Γ.evec q p' =
      Γ.chart R r i (bridge R (Γ.E q p)) - Γ.evec q p := by
  let o := Γ.Θ q k + m * Γ.T q
  let ab : Plane → ℝ × ℝ := fun p => (Γ.sk q k).ab (Γ.rad * exp p.1) (p.2 - o)
  let L : Plane → Plane := fun p => loc (cor G q k).2 (ab p).1 (ab p).2
  have hL : Continuous L := (Fried.Surface.continuous_loc _).comp
    ((Γ.sk q k).continuous_ab.comp (f := fun p : Plane => (Γ.rad * exp p.1, p.2 - o)) (by fun_prop))
  have spec : ∀ p : Plane, p.1 < 0 → p.2 - o ∈ Ioo 0 (Γ.sk q k).α →
      L p ∈ openSq ∧ bridge R (Γ.E q p) = R.cell (cor G q k).1 (L p) ∧
        Γ.co (cor G q k).1 (L p) = Γ.evec q p + Γ.co (cor G q k).1 (loc (cor G q k).2 0 0) := by
    rintro ⟨x, φ⟩ hx hφ
    have hρ : exp x ∈ Icc (0 : ℝ) 1 := ⟨(exp_pos _).le, (exp_lt_one_iff.2 hx).le⟩
    have hpos : 0 < Γ.rad * exp x := mul_pos Γ.rad_pos (exp_pos _)
    obtain ⟨ha, hb⟩ := Γ.ab_mem hρ (Ioo_subset_Icc_self hφ)
    have hopen : L (x, φ) ∈ openSq := loc_open _
      ⟨Sec.ab_fst_pos hpos (Ioo_subset_Ico_self hφ), ha.2⟩ ⟨Sec.ab_snd_pos hpos hφ, hb.2⟩
    have e : Γ.Θ q k + (φ - o) + m * Γ.T q = φ := by simp only [o]; ring
    refine ⟨hopen, ?_, ?_⟩
    · rw [← bridge_pt R _ (openSq_sub hopen), E]
      have := Γ.D_sec hρ (Ioo_subset_Icc_self hφ) m
      rw [e] at this
      exact congrArg _ this
    · have := Γ.co_spt (q := q) k (exp x) (φ - o) m
      rw [e] at this; exact this
  obtain ⟨a1, a2, a3⟩ := spec p hp hs
  rw [a2] at hc ⊢
  obtain ⟨t, ht⟩ := Γ.chart_near R a1 hc
  have h1 : ∀ᶠ p' : Plane in 𝓝 p, p'.1 < 0 :=
    (isOpen_lt continuous_fst continuous_const).mem_nhds hp
  have h2 : ∀ᶠ p' : Plane in 𝓝 p, p'.2 - o ∈ Ioo 0 (Γ.sk q k).α :=
    (isOpen_Ioo.preimage (f := fun p' : Plane => p'.2 - o) (by fun_prop)).mem_nhds hs
  filter_upwards [h1, h2, hL.continuousAt.eventually ht] with p' b1 b2 b3
  obtain ⟨-, c2, c3⟩ := spec p' b1 b2
  rw [c2, b3, ht.self_of_nhds, c3, a3]; abel

theorem E_near {p : Plane} (hp : p.1 < 0) {r : Q} {i : Fin 3}
    (hc : bridge R (Γ.E q p) ∈ (Γ.chart R r i).source) :
    ∃ t, ∀ᶠ p' in 𝓝 p, Γ.chart R r i (bridge R (Γ.E q p')) = Γ.evec q p' + t := by
  obtain ⟨⟨k, s⟩, hk, hs, m, hm⟩ := Γ.exists_rep (q := q) p.2
  -- window over sectors `a, a+1, a+2` with the middle one containing `p`
  let a := k + nsec G q - 1
  have ha : a + 1 = k + nsec G q := Nat.sub_add_cancel (by have := nsec_pos G q; omega)
  let m' : ℤ := m - 1
  let o : ℕ → ℝ := fun j => Γ.Θ q j + m' * Γ.T q
  have ho : ∀ j, o (j + 1) = o j + (Γ.sk q j).α := fun j => by simp only [o, Θ_succ]; ring
  have hmid : o (a + 1) = Γ.Θ q k + m * Γ.T q := by
    simp only [o, m', ha, Θ_add]; push_cast; ring
  have hα : (Γ.sk q (a + 1)).α = (Γ.sk q k).α := by rw [ha, sk, cor_add]; rfl
  have hlt : ∀ j, o j < o (j + 1) := fun j => by rw [ho]; linarith [(Γ.sk q j).α_pos]
  let W : Set Plane := Iio 0 ×ˢ Ioo (o a) (o (a + 3))
  have hW : IsOpen W := isOpen_Iio.prod isOpen_Ioo
  have hpW : p ∈ W := by
    have l0 := hlt a
    have l1 := ho (a + 1)
    have l2 := hlt (a + 2)
    rw [hα] at l1
    change o (a + 2) = _ at l1
    change o (a + 2) < o (a + 3) at l2
    exact ⟨hp, by linarith [hs.1], by linarith [hs.2]⟩
  have hcont : ContinuousOn (fun p => bridge R (Γ.E q p)) W :=
    (bridge R).continuous.comp_continuousOn ((Γ.continuousOn_E a 3 m').mono
      (prod_mono Iio_subset_Iic_self Ioo_subset_Icc_self))
  let U : Set Plane := W ∩ (fun p => bridge R (Γ.E q p)) ⁻¹' (Γ.chart R r i).source
  have hU : U ∈ 𝓝 p := (hcont.isOpen_inter_preimage hW (Γ.chart R r i).open_source).mem_nhds
    ⟨hpW, hc⟩
  refine ⟨Γ.chart R r i (bridge R (Γ.E q p)) - Γ.evec q p, ?_⟩
  have := eventually_const_of_lines [((0, 1), o (a + 1)), ((0, 1), o (a + 2))]
    (d := fun p => Γ.chart R r i (bridge R (Γ.E q p)) - Γ.evec q p) (by simp) hU
    (((Γ.chart R r i).continuousOn.comp (hcont.mono inter_subset_left) fun _ h => h.2).sub
      Γ.continuous_evec.continuousOn) ?_
  · filter_upwards [this] with p' e
    rw [← e]; abel
  rintro p' ⟨⟨b1, b2, b3⟩, b4⟩ hoff
  have n1 : p'.2 ≠ o (a + 1) := fun e => hoff ⟨_, List.mem_cons_self, by simp [dot, e]⟩
  have n2 : p'.2 ≠ o (a + 2) := fun e =>
    hoff ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp [dot, e]⟩
  have go : ∀ j, o j < p'.2 → p'.2 < o (j + 1) →
      ∀ᶠ y in 𝓝 p', Γ.chart R r i (bridge R (Γ.E q y)) - Γ.evec q y =
        Γ.chart R r i (bridge R (Γ.E q p')) - Γ.evec q p' := fun j h1 h2 => by
    rw [ho] at h2
    exact Γ.E_inner R (k := j) (m := m') b1 ⟨sub_pos.2 h1, by simp only [o] at h2; linarith⟩ b4
  rcases n1.lt_or_gt with h | h
  · exact go a b2 h
  rcases n2.lt_or_gt with h' | h'
  · exact go (a + 1) h h'
  · exact go (a + 2) h' b3

/-- The chart at the vertex. -/
def coneChart (q : Q) : Chart S :=
  ((bridge R).symm.transOpenPartialHomeomorph (Γ.param q).oph.symm).transHomeomorph
    Complex.equivRealProdCLM.toHomeomorph

theorem coneChart_symm (w : ℂ) : (Γ.coneChart R q).symm (ofC w) = bridge R (Γ.g q w) := rfl

theorem mem_coneChart {w : ℂ} (hw : ‖w‖ < 1) : ofC w ∈ (Γ.coneChart R q).target :=
  mem_ball_zero_iff.2 hw

/-- The linear identification of the cone. -/
def coneL (q : Q) : Mat2 :=
  !![Γ.rad * cos (Γ.sk q 0).t0, -(Γ.rad * sin (Γ.sk q 0).t0);
     Γ.rad * sin (Γ.sk q 0).t0, Γ.rad * cos (Γ.sk q 0).t0]

theorem det_coneL : 0 < (Γ.coneL q).det := by
  rw [det_mat2]; simp only [coneL, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  have := mul_pos Γ.rad_pos Γ.rad_pos
  nlinarith [sin_sq_add_cos_sq (Γ.sk q 0).t0]

theorem coneL_exp (z : ℂ) :
    act (Γ.coneL q) (ofC (Complex.exp (((2 * Γ.turns q : ℕ) : ℂ) / 2 * z))) =
      Γ.evec q (Γ.turns q * z.re, Γ.turns q * z.im) := by
  have : ((2 * Γ.turns q : ℕ) : ℂ) / 2 * z = ((Γ.turns q : ℝ) : ℂ) * z := by push_cast; ring
  rw [this]
  ext <;> simp [act, coneL, ofC, Complex.exp_re, Complex.exp_im, evec, vec, dir, cos_add,
    sin_add] <;> ring

theorem isConePoint (q : Q) :
    IsConePoint (Γ.atlas R) (bridge R (Space.pt G q (0, 0))) (2 * Γ.turns q) := by
  have h0 : (Γ.coneChart R q).symm 0 = bridge R (Space.pt G q (0, 0)) := by
    rw [← ofC_zero, coneChart_symm, g, norm_zero, zero_pow (Γ.turns_pos q).ne', D_zero]
  have ht0 : (0 : Plane) ∈ (Γ.coneChart R q).target := Γ.mem_coneChart R (w := 0) (by simp)
  refine ⟨Γ.coneChart R q, 0, Γ.coneL q, h0 ▸ (Γ.coneChart R q).map_target ht0,
    by rw [← h0]; exact (Γ.coneChart R q).right_inv ht0, Γ.det_coneL,
    fun w hw => Γ.mem_coneChart R (by simpa using hw), fun z hz => ?_⟩
  let P : ℂ → Plane := fun z => (Γ.turns q * z.re, Γ.turns q * z.im)
  have hP : Continuous P := by
    have := Complex.continuous_re; have := Complex.continuous_im
    simp only [P]; fun_prop
  have hE : ∀ z, (Γ.coneChart R q).symm (ofC (Complex.exp z)) = bridge R (Γ.E q (P z)) :=
    fun z => by rw [coneChart_symm, g_exp]; rfl
  have hneg : (P z).1 < 0 := mul_neg_of_pos_of_neg (by exact_mod_cast Γ.turns_pos q) hz
  obtain ⟨r, i, hc⟩ := Γ.exists_chart R (Γ.E_not_vert R hneg)
  obtain ⟨t, ht⟩ := Γ.E_near R hneg hc
  refine ⟨Γ.chart R r i, ⟨r, i, rfl⟩, by rwa [hE], 1, t, Or.inl rfl, ?_⟩
  filter_upwards [hP.continuousAt.eventually ht] with z' e
  rw [hE, e, one_smul, coneL_exp]

end Geom
end
end Fried.Thurston
